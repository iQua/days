import Proof.Dispatch.CompletionArm
import Proof.Dispatch.CreditChoice

/-! # Discipline of the port named by a switch completion -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion

variable {H : Type} {sentBits : SentBits} {hosts : Rust → List (Row H)} {x y : Rust}

/-- What the queue rows owe this arm, on the LPs that satisfy `good`: the
    port's control names its token, and the discipline's step is `finish`. -/
structure Supplied (sentBits : SentBits) (hosts : Rust → List (Row H)) (disc : Discipline (Role H))
    (good : Kept → Prop) : Prop where
  focus : disc.focus .switch = Kept.focus
  install : disc.install .switch = Kept.finish
  chooses : ∀ {x : Rust} {node} {parent : event.Event} {c q} {k : Kept} {cursor : Nat},
    Answer x node q c → k.queues = [erase q] → k.net = x.image →
    k.order = orderAt x.switch_pfc_orders c.state_slot.val c.queue_slot.val →
    StoreProof.StoreInv StoreProof.payloadOf x.packets →
    let ids := (waitingPackets q).map (·.val)
    let seen := seenOf x (waitingPackets q)
    good k → seen.map (fun x => x.map fun y => y.2.id.val) = ids.map some →
    Lines k cursor seen → c.next.map (·.val) = disc.token .switch k parent ids seen ∧
      ∀ token, c.next = some token → token.val ∈ ids
  advances : ∀ {q q' : image.SwitchQueueState} {e : StoreSpec.Entry image.PacketDescriptor}
    {parent : event.Event} {rate : U64} {node : event.NodeId} {kept : Kept},
    kept.queues = [erase q] → good kept → node = parent.target →
    (∀ wfq, q.scheduler = .WeightedFairQueue wfq → rate = rateOf kept.net q.egress_link) →
    Advanced q e.descriptor parent.key.time_ns rate node q' →
    { kept with queues := [erase q'] } =
      disc.finish .switch kept [some (resident e).seen] parent
  remains : ∀ {kept : Kept} {seen : List Seen} {parent : event.Event},
    good kept → good (disc.finish .switch kept seen parent)
  lines : ∀ {kept : Kept} {cursor : Nat} {later : U64} {ids : List Nat} {payload : Nat}
    {waiting : List Seen} {last : Seen} {parent : event.Event}, Lines kept cursor waiting →
    cursor ≤ later.val → Clock kept (ids ++ [payload]) (waiting ++ [last]) → payload ∉ ids →
    (∀ wfq, wfqOf kept = some wfq → wfq.last_updated_ns.val ≤ parent.key.time_ns.val) →
    Lines (disc.finish .switch kept [last] parent) later.val waiting
  ticks : ∀ {kept : Kept} {ids : List Nat} {payload : Nat} {waiting : List Seen} {last : Seen}
    {parent : event.Event}, Clock kept (ids ++ [payload]) (waiting ++ [last]) → payload ∉ ids →
    (∀ wfq, wfqOf kept = some wfq → wfq.last_updated_ns.val ≤ parent.key.time_ns.val) →
    Clock (disc.finish .switch kept [last] parent) ids waiting ∧
      ∀ wfq, wfqOf (disc.finish .switch kept [last] parent) = some wfq →
        wfq.last_updated_ns.val ≤ parent.key.time_ns.val

/-! ## Every switch queue -/

/-- **The packet a switch port wakes for**, for every discipline and control.
    Under PFC it is the first packet whose class is not paused. With credits it
    is the discipline's winner, if the credits pay for it. Otherwise it is the
    head. HPCC's telemetry may stand beside any control and changes nothing. -/
def wakes (kept : Kept) (queue : List Nat) (seen : List Seen) : Option Nat :=
  match kept.queues with
  | [q] =>
    match pfcOf q.pfc, creditOf q.pfc with
    | some control, _ => firstOpen kept.net control.paused_by_controller seen
    | none, some control => afforded control q.scheduler seen
    | none, none => queue.head?
  | _ => queue.head?

/-- The switch part of the discipline. `host` is the host's part. -/
def ports (host : Discipline (Role H)) : Discipline (Role H) where
  token k := match k with
    | .host => host.token .host
    | .switch => fun kept _ queue seen => wakes kept queue seen
  finish k := match k with
    | .host => host.finish .host
    | .switch => stepped
  focus k := match k with
    | .host => host.focus .host
    | .switch => Kept.focus
  install k := match k with
    | .host => host.install .host
    | .switch => Kept.finish

/-- A completion changes no control, class order or image. -/
theorem stepped_keeps (kept : Kept) (seen : List Seen) (parent : event.Event) :
    (∀ q', (stepped kept seen parent).queues = [q'] → ∃ q, kept.queues = [q] ∧ q'.pfc = q.pfc) ∧
      (stepped kept seen parent).net = kept.net ∧ (stepped kept seen parent).order = kept.order := by
  unfold stepped
  split
  · rename_i q _ packet queues
    split
    · split
      · exact ⟨fun q' one => ⟨q, queues, by obtain rfl := List.singleton_inj.mp one; rfl⟩, rfl, rfl⟩
      · exact ⟨fun q' one => ⟨q', one, rfl⟩, rfl, rfl⟩
    · exact ⟨fun q' one => ⟨q', one, rfl⟩, rfl, rfl⟩
  · exact ⟨fun q' one => ⟨q', one, rfl⟩, rfl, rfl⟩

theorem stepped_headers (kept : Kept) (seen : List Seen) (parent : event.Event) :
    headers (stepped kept seen parent) = headers kept := by
  unfold stepped
  split
  · rename_i q _ packet queues
    split
    · split
      · simp only [headers, queues]
      · rfl
    · rfl
  · rfl

theorem ports_supplied (hosts : Rust → List (Row H)) (host : Discipline (Role H)) {good : Kept → Prop}
    (remains : ∀ {kept seen parent}, good kept → good (stepped kept seen parent)) :
    Supplied sentBits hosts (ports host) good where
  focus := rfl
  install := rfl
  chooses := by
    intro x node parent c q k cursor answer queues net order inv ids seen _ named lines
    change _ = wakes k ids seen ∧ _
    simp only [wakes, queues, erase, pfcOf_unrecorded, creditOf_unrecorded]
    change _ = (match pfcOf q.pfc, creditOf q.pfc with
      | some control, _ => firstOpen k.net control.paused_by_controller seen
      | none, some control => afforded control q.scheduler seen
      | none, none => ids.head?) ∧ _
    have queued : ∀ id ∈ waitingPackets q, id.val ∈ ids :=
      fun id waits => List.mem_map.mpr ⟨id, waits, rfl⟩
    cases which : pfcOf q.pfc with
    | some control =>
      have mix : Compatible q.pfc := (compatible_unrecorded _).mp (lines.controls (erase q) queues)
      have plain := no_high_pause (q := q) mix which
      have lined := lines.classes (erase q) control queues ((pfcOf_unrecorded _).trans which)
      dsimp only [seen, ids] at lined named queued ⊢
      rw [plain] at lined named queued ⊢
      obtain ⟨first, reads, run, next⟩ := answer.pfc control which
      rw [net, order] at lined
      rw [net]
      obtain ⟨chosen, at'⟩ := first_open_at run inv named lined
      rw [next, Option.map_map]
      refine ⟨chosen, fun id is => ?_⟩
      obtain ⟨hit, first, rfl⟩ := Option.map_eq_some_iff.mp is
      exact queued hit.2 (List.mem_of_getElem? (at' hit first))
    | none =>
      cases credit : creditOf q.pfc with
      | none =>
        rw [answer.open_ which credit]
        unfold ids
        rw [List.head?_map]
        exact ⟨rfl, fun id hit => List.mem_map.mpr ⟨id, List.mem_of_mem_head? hit, rfl⟩⟩
      | some control =>
        have plain := no_high_credit (q := q) credit
        dsimp only [seen, ids] at named queued ⊢
        rw [plain] at named queued ⊢
        obtain ⟨chosen, inside⟩ := paid_queued (answer.credit control credit) inv named
        exact ⟨chosen, fun id is => queued id (inside id is)⟩
  lines := by
    intro kept cursor later ids payload waiting last parent lines le clock absent behind
    obtain ⟨queues, net, order⟩ := stepped_keeps kept [last] parent
    have headed : headers (stepped kept [last] parent) = headers kept := stepped_headers kept [last] parent
    refine ⟨lines.classes.later le queues net order, by
      change InOrder (stepped kept [last] parent) (SwitchArm.behind (stepped kept [last] parent) waiting)
      rw [behind_same headed]
      exact lines.order.completed (List.drop_sublist _ _) clock absent behind, ?_⟩
    intro q' one'
    obtain ⟨q, one, same⟩ := queues q' one'
    rw [same]; exact lines.controls q one
  advances := by
    intro q q' e parent rate node kept queues good home rated step
    subst home
    change _ = stepped kept [some (resident e).seen] parent
    unfold Advanced at step
    split at step
    · rename_i wfq kind
      obtain ⟨after, run, rfl⟩ := step
      rw [rated wfq kind] at run
      have run' : scalar.wfq.complete Rational.arithmetic Library.tagOps wfq (resident e).packet
          parent.key.time_ns (rateOf kept.net (erase q).egress_link) parent.target =
          ok (.Ok (), after) := run
      have kind' : (erase q).scheduler = .WeightedFairQueue wfq := kind
      simp only [stepped, queues, Resident.seen, kind', run', Result.match.ok]
      rfl
    · have step : q' = q := step
      rw [step]
      have same' : (erase q).scheduler = q.scheduler := rfl
      simp only [stepped, queues, Resident.seen, same']
      rw [← queues]
  remains := remains
  ticks := stepped_clock

end DispatchProof.SwitchArm
