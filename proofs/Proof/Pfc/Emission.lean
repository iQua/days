import Proof.Pfc.Order
import Proof.Pfc.Controllers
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

theorem arrival_supported (role : NodeKind) (f : Frame) (parent : RustTime.event.Event)
    (incoming : EventProof.wire parent false = f.event) :
    ∃ h, RustTime.model.resolve_transition (EventProof.rustRole role) parent.kind =
      .ok (some h) ∧ EventProof.handler h = (role, .remoteArrival) := by
  have kind : EventProof.kind parent.kind = .remoteArrival := congrArg Event.kind incoming
  have same : EventProof.role (EventProof.rustRole role) = role := by cases role <;> rfl
  obtain ⟨h, found⟩ := (EventProof.supported_iff (EventProof.rustRole role) parent.kind).mpr
    (by rw [same, kind]; cases role <;> trivial)
  refine ⟨h, found, ?_⟩
  rw [(EventProof.handler_iff _ _ _).mp found, kind, same]

/-- Role selection uses the extracted dispatch table. The ready event
advances its parent by phase. -/
theorem child_headers (p : Port) (f : Frame) (queue : ∀ w ∈ p.waiting, w.payload ≤ maxWord)
    (time : f.now ≤ maxWord) (e : Event) (he : e ∈ (step p f).children) :
    EventProof.hasHandler .switch e.kind ∧ e.target = f.node ∧
      e.key.phase = eventPhase e.kind ∧ e.ecnMarked = false ∧
      f.event.key < e.key ∧ e.key.timeNs ≤ maxWord ∧ e.payload ≤ maxWord := by
  obtain ⟨id, ready, rfl⟩ := (child_source p f e).mp he
  obtain ⟨_, _, _, _, w, _, ⟨l, r, eq, _⟩, val⟩ := (wake_iff p f id).mp ready
  rw [EventProof.handler_correct]
  exact ⟨trivial, rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl (Nat.zero_lt_succ _)⟩, time,
    val ▸ queue w (by simp [eq])⟩

open private LeanGuard.Days.LinkReplay.checkOrigin from LeanGuard.Days.LinkReplay

/-- Exactly when a control response can be written to the given buffer.
The right side constructs the Rust headers instead of assuming a batch
whose contents match the specification. The batch uses the live phase and
insertion functions, composed as in Proof.Time.Emit. It does not execute
the Rust caller. -/
theorem emission_iff (p : Port) (f : Frame) (queue : ∀ w ∈ p.waiting, w.payload ≤ maxWord)
    (parent : RustTime.event.Event) (seq : U64)
    (before : Children) (incoming : EventProof.wire parent false = f.event)
    (cursor : seq.val = p.cursor) :
    let s := step p f
    (s.fits ∧ before.val.length + s.children.length ≤ Usize.max) ↔
      ∃ rs last out, Batch parent seq before rs last out ∧
        rs.map Recorded.wire = s.children ∧ last.val = s.port.cursor ∧
        out.val = before.val ++ rs.map Recorded.event ∧
        (out.val.drop before.val.length).map (fun e => EventProof.wire e false) = s.children ∧
        UniqueEventKeys s.children ∧
        ∀ line (n : LeanGuard.Days.LinkReplay.Node), n.origin = p.cursor →
          LeanGuard.Days.LinkReplay.checkOrigin line n (EventProof.witness parent none)
            (rs.map Recorded.witness) = .ok () := by
  let s := step p f
  have owner : parent.target.val = f.node := congrArg Event.target incoming
  have key : EventProof.key parent.key = f.event.key := congrArg Event.key incoming
  have time : f.now ≤ maxWord := by
    have now : parent.key.time_ns.val = f.now := congrArg EventKey.timeNs key
    rw [← now]
    exact U64.le_max _
  have count : s.port.cursor = seq.val + s.children.length := by rw [cursor]; rfl
  constructor
  · rintro ⟨ok, space⟩
    have room : seq.val + s.children.length ≤ U64.max := by
      rw [← count, U64.max_eq]
      exact of_decide_eq_true ok
    have encoded : ∃ rs : List Recorded, rs.map Recorded.wire = s.children ∧
        Keys parent seq.val rs ∧ ∀ r ∈ rs, Destination parent r := by
      cases ready : wake p f with
      | none => exact ⟨[], by simp [s, step, ready], trivial, by simp⟩
      | some id =>
        have one : s.children = [child f p.cursor id] := by simp [s, step, ready]
        obtain ⟨_, dst, phase, clear, later, t, small⟩ :=
          child_headers p f queue time _ (one ▸ List.mem_singleton.mpr rfl)
        obtain ⟨r, eq, at_seq, dest⟩ := encode parent seq.val (child f p.cursor id)
          (by rw [U64.max_eq]; exact t) (by rw [U64.max_eq]; exact small)
          (by omega) owner.symm cursor.symm (dst.trans owner.symm) phase clear (key ▸ later)
        exact ⟨[r], by simp [one, eq], ⟨at_seq, trivial⟩, by simpa using dest⟩
    obtain ⟨rs, same, keys, localChildren⟩ := encoded
    have len : rs.length = s.children.length := by rw [← same, List.length_map]
    obtain ⟨last, out, batch⟩ := (EventProof.batch_iff parent seq before rs).mpr
      ⟨by rwa [len], by rwa [len], keys⟩
    obtain ⟨_, final, written⟩ := EventProof.batch_result batch
    rw [len, ← count] at final
    refine ⟨rs, last, out, batch, same, final, written, ?_, ?_, ?_⟩
    · rw [written, List.drop_left, List.map_map, ← same]
      apply List.map_congr_left
      intro r hr
      have member : r.wire ∈ s.children := same ▸ List.mem_map_of_mem hr
      have clear : r.marked = false := (child_headers p f queue time r.wire member).2.2.2.1
      simp [Recorded.wire, clear]
    · exact same ▸ EventProof.keys_unique keys
    · intro line n start
      exact ((EventProof.emission_iff line n parent none seq before rs (start.trans cursor.symm)).mpr
        ⟨⟨last, out, batch⟩, localChildren⟩).1
  · rintro ⟨rs, last, out, batch, same, final, _⟩
    have space := ((EventProof.batch_iff parent seq before rs).mp ⟨last, out, batch⟩).2.1
    have len : rs.length = s.children.length := by rw [← same, List.length_map]
    rw [len] at space
    refine ⟨decide_eq_true ?_, space⟩
    change s.port.cursor ≤ maxWord
    rw [← final]
    exact U64.le_max _

end PfcControl
