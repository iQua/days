import Proof.Pfc.Order
import Proof.Pfc.Controllers
import Proof.Pfc.Restart
import Proof.Time.Obligations
import Proof.Time.Path

namespace PfcControl

open Aeneas.Std (U64 Usize)
open DaysExecutor
open EventProof (Batch Children Destination Keys Recorded)

/-- Represent a local child in the actual Rust event types. Its origin and
destination are the receiving LP. There is no physical hop or wire mark. -/
private theorem encode (parent : RustTime.event.Event) (seq : Nat) (e : Event)
    (time : e.key.timeNs ≤ U64.max) (payload : e.payload ≤ U64.max) (pos : seq ≤ U64.max)
    (origin : e.key.originNode = parent.target.val) (slot : e.key.originSeq = seq)
    (target : e.target = parent.target.val) (phase : e.key.phase = eventPhase e.kind)
    (clear : e.ecnMarked = false) (later : EventProof.key parent.key < e.key) :
    ∃ r : Recorded, r.wire = e ∧ EventProof.KeyAt parent r.event seq ∧
      Destination parent r := by
  obtain ⟨t, ht⟩ := TimeProof.word time
  obtain ⟨id, hid⟩ := TimeProof.word payload
  obtain ⟨i, hi⟩ := TimeProof.word pos
  let k := EventProof.rustKind e.kind
  have hk : EventProof.kind k = e.kind := by
    cases h : e.kind <;> simp [k, h, EventProof.rustKind, EventProof.kind]
  obtain ⟨ph, _, hph⟩ := EventProof.event_phase_refines k
  let r : Recorded := ⟨⟨⟨t, ph, parent.target, i⟩, parent.target, k, id⟩, none, false⟩
  have key : EventProof.key r.event.key = e.key := by
    simp only [EventProof.key, r, ht, hph, hk, hi, ← phase, ← origin, ← slot]
  refine ⟨r, ?_, ⟨rfl, hi, hph, key.symm ▸ later⟩, .inr (.inr ⟨rfl, rfl⟩)⟩
  simp only [Recorded.wire, EventProof.wire, key]
  change Event.mk e.key parent.target.val (EventProof.kind k) id.val false = e
  rw [← target, hk, hid, ← clear]

private theorem encode_all (parent : RustTime.event.Event) (seq : Nat) (xs : List Event)
    (numbered : ChildrenUseOriginSequence parent.target.val seq xs)
    (room : seq + xs.length ≤ U64.max)
    (headers : ∀ e ∈ xs, e.key.timeNs ≤ U64.max ∧ e.payload ≤ U64.max ∧
      e.target = parent.target.val ∧ e.key.phase = eventPhase e.kind ∧
      e.ecnMarked = false ∧ EventProof.key parent.key < e.key) :
    ∃ rs : List Recorded, rs.map Recorded.wire = xs ∧ Keys parent seq rs ∧
      ∀ r ∈ rs, Destination parent r := by
  induction xs generalizing seq with
  | nil => exact ⟨[], rfl, trivial, by simp⟩
  | cons e xs ih =>
    obtain ⟨origin, slot, rest⟩ := numbered
    obtain ⟨time, id, owner, phase, clear, later⟩ := headers e List.mem_cons_self
    obtain ⟨r, eq, key, dest⟩ :=
      encode parent seq e time id (by omega) origin slot owner phase clear later
    rw [List.length_cons] at room
    obtain ⟨rs, mapped, keys, localChildren⟩ :=
      ih (seq + 1) rest (by omega) fun a h => headers a (List.mem_cons_of_mem e h)
    refine ⟨r :: rs, by simp [eq, mapped], ⟨key, keys⟩, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | inside
    · exact dest
    · exact localChildren c inside

def Owner.role : Owner → NodeKind
  | .host .. => .host
  | .switch => .switch

/-- Only payloads that can become child arguments and intervals used
for restart need bounds here. The parent already has Rust word types. -/
structure InputsFit (o : Owner) (p : Port) : Prop where
  queue : ∀ w ∈ p.waiting, w.payload ≤ maxWord
  parked : ∀ stop qs, o = .host stop qs → ∀ q ∈ qs, 0 < q.interval ∧ q.token ≤ maxWord

private theorem local_issue (f : Frame) (seq : Nat) (rs : List Request)
    (e : Event) (he : e ∈ issue f seq rs) :
    e.target = f.node ∧ e.key.phase = eventPhase e.kind ∧ e.ecnMarked = false := by
  induction rs generalizing seq with
  | nil => contradiction
  | cons r rs ih =>
    rw [issue, List.mem_cons] at he
    rcases he with rfl | later
    · cases r <;> exact ⟨rfl, rfl, rfl⟩
    · exact ih _ later

theorem arrival_supported (o : Owner) (f : Frame) (parent : RustTime.event.Event)
    (incoming : EventProof.wire parent false = f.event) :
    ∃ h, RustTime.model.resolve_transition (EventProof.rustRole o.role) parent.kind =
      .ok (some h) ∧ EventProof.handler h = (o.role, .remoteArrival) := by
  have kind : EventProof.kind parent.kind = .remoteArrival := congrArg Event.kind incoming
  have same : EventProof.role (EventProof.rustRole o.role) = o.role := by cases o <;> rfl
  obtain ⟨h, found⟩ := (EventProof.supported_iff (EventProof.rustRole o.role) parent.kind).mpr
    (by rw [same, kind]; cases o <;> trivial)
  refine ⟨h, found, ?_⟩
  rw [(EventProof.handler_iff _ _ _).mp found, kind, same]

/-- Role selection uses the extracted dispatch table. A same-time token
advances the parent by phase. A timer advances it strictly in time. -/
theorem child_headers (o : Owner) (p : Port) (f : Frame)
    (bounds : InputsFit o p) (time : f.now ≤ maxWord)
    (ok : (step o p f).failure = none) (e : Event) (he : e ∈ (step o p f).children) :
    EventProof.hasHandler o.role e.kind ∧ e.target = f.node ∧
      e.key.phase = eventPhase e.kind ∧ e.ecnMarked = false ∧
      f.event.key < e.key ∧ e.key.timeNs ≤ maxWord ∧ e.payload ≤ maxWord := by
  obtain ⟨dst, phase, clear⟩ := local_issue f p.cursor
    (requests (wake p f) (step o p f).resumes) e he
  rw [EventProof.handler_correct]
  rcases child_source o p f e he with ⟨ready, kind, now⟩ | ⟨r, mem, _, kind, token, tick⟩
  · obtain ⟨_, _, _, _, w, _, ⟨l, r, eq, _⟩, val⟩ := (wake_iff p f _).mp ready
    refine ⟨by rw [kind]; cases o <;> trivial, dst, phase, clear, ?_, now ▸ time,
      val ▸ bounds.queue w (by simp [eq])⟩
    exact Or.inr ⟨now.symm, Or.inl (by rw [phase, kind]; exact Nat.zero_lt_succ _)⟩
  · have lim := ((failure_none_iff _).mp ok).1 r mem
    cases o with
    | switch => simp [(step_switch p f).2] at mem
    | host stop qs =>
      obtain ⟨inQs, _, _, eq⟩ := (step_resume_iff stop qs p f r).mp mem
      obtain ⟨positive, id⟩ := bounds.parked stop qs rfl r.pair inQs
      have later := restart_later r.pair f.now stop positive
      rw [← eq] at later
      exact ⟨by rw [kind]; trivial, dst, phase, clear, Or.inl (tick ▸ later),
        tick ▸ lim, token ▸ id⟩

open private LeanGuard.Days.LinkReplay.checkOrigin from LeanGuard.Days.LinkReplay

/-- Exactly when a control response can be written to the given buffer.
The right side constructs the Rust headers instead of assuming a batch
whose contents match the specification. Even a stopped restart must fit
its sender row. The batch uses the live phase and insertion functions,
composed as in Proof.Time.Emit. It does not execute either Rust caller. -/
theorem emission_iff (o : Owner) (p : Port) (f : Frame)
    (bounds : InputsFit o p) (parent : RustTime.event.Event) (seq : U64)
    (before : Children) (incoming : EventProof.wire parent false = f.event)
    (cursor : seq.val = p.cursor) :
    let s := step o p f
    (s.failure = none ∧ before.val.length + s.children.length ≤ Usize.max) ↔
      (∀ r ∈ s.resumes, r.tick ≤ maxWord) ∧
      ∃ rs last out, Batch parent seq before rs last out ∧
        rs.map Recorded.wire = s.children ∧ last.val = s.port.cursor ∧
        out.val = before.val ++ rs.map Recorded.event ∧
        (out.val.drop before.val.length).map (fun e => EventProof.wire e false) = s.children ∧
        UniqueEventKeys s.children ∧
        ∀ line (n : LeanGuard.Days.LinkReplay.Node), n.origin = p.cursor →
          LeanGuard.Days.LinkReplay.checkOrigin line n (EventProof.witness parent none)
            (rs.map Recorded.witness) = .ok () := by
  let s := step o p f
  have owner : parent.target.val = f.node := congrArg Event.target incoming
  have key : EventProof.key parent.key = f.event.key := congrArg Event.key incoming
  have time : f.now ≤ maxWord := by
    have now : parent.key.time_ns.val = f.now := congrArg EventKey.timeNs key
    rw [← now]
    exact U64.le_max _
  have numbered : ChildrenUseOriginSequence parent.target.val seq.val s.children := by
    rw [owner, cursor]
    exact step_origin o p f
  have count : s.port.cursor = seq.val + s.children.length := by rw [cursor]; rfl
  constructor
  · rintro ⟨ok, space⟩
    obtain ⟨ticks, limit⟩ := (failure_none_iff s).mp ok
    have room : seq.val + s.children.length ≤ U64.max := by
      rw [← count, U64.max_eq]
      exact limit
    obtain ⟨rs, same, keys, localChildren⟩ := encode_all parent seq.val s.children numbered room
      fun e member => by
        obtain ⟨_, dst, phase, clear, later, t, id⟩ := child_headers o p f bounds time ok e member
        rw [U64.max_eq, key, owner]
        exact ⟨t, id, dst, phase, clear, later⟩
    have len : rs.length = s.children.length := by rw [← same, List.length_map]
    obtain ⟨last, out, batch⟩ := (EventProof.batch_iff parent seq before rs).mpr
      ⟨by rwa [len], by rwa [len], keys⟩
    obtain ⟨_, final, written⟩ := EventProof.batch_result batch
    rw [len, ← count] at final
    refine ⟨ticks, rs, last, out, batch, same, final, written, ?_, ?_, ?_⟩
    · rw [written, List.drop_left, List.map_map, ← same]
      apply List.map_congr_left
      intro r hr
      have member : r.wire ∈ s.children := same ▸ List.mem_map_of_mem hr
      have clear : r.marked = false := (child_headers o p f bounds time ok r.wire member).2.2.2.1
      simp [Recorded.wire, clear]
    · exact same ▸ EventProof.keys_unique keys
    · intro line n start
      exact ((EventProof.emission_iff line n parent none seq before rs (start.trans cursor.symm)).mpr
        ⟨⟨last, out, batch⟩, localChildren⟩).1
  · rintro ⟨ticks, rs, last, out, batch, same, final, _⟩
    have space := ((EventProof.batch_iff parent seq before rs).mp ⟨last, out, batch⟩).2.1
    have len : rs.length = s.children.length := by rw [← same, List.length_map]
    rw [len] at space
    refine ⟨(failure_none_iff s).mpr ⟨ticks, ?_⟩, space⟩
    rw [← final]
    exact U64.le_max _

end PfcControl
