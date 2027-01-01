import Proof.Dispatch.FalconAnswers

/-! # The arrival of Falcon data in the shipped driver -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

def FalconData (x : Rust) (_ : image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .FalconData header

def AckTokens (image : SimulationImage (family (Role Kept))) (reached : Reached Kept) : Prop :=
  ∀ {x m} {slot : Nat} {s : RustTime.image.HostState}, reached x m → (states x.hosts)[slot]? = some s →
    ∀ r ∈ (receiversOf s).falcon, (image.packetIdentity r.2.ack_timer_payload.val).kind = .rocePacingTimer

theorem ack_slot {p : event.FlowId} {r r' : falcon.FalconReceiver} {t : image.HostState} {ends : Option image.SwiftHostReceivers}
    (put : PutRx p r r' t.swift_receivers ends) : (p, r) ∈ (receiversOf t).falcon := by
  obtain ⟨_, _, before, _⟩ := put.place
  change _ ∈ falconReceivers t.swift_receivers
  rw [before]; simp

section
variable {image : SimulationImage (family (Role Kept))} {SPRAY TRIM : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

theorem falcon_data_arrival
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (enters : Into.Enters d (Into.swiftly SPRAY TRIM)) (sprayer : Sprayer SPRAY net)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (includes : ∀ {input a plan timer}, falconDataReplies fix.content fix.label .host input a plan timer → replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (given : Fits image net reached) (tokens : AckTokens image reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival FalconData := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  obtain ⟨e, header, stored, data⟩ := case
  have host := hosted_by (Prod.mk.inj role).1
  have still := run.still there
  obtain ⟨f, label, ack, u, causes, w, z, mid, y, out, target, here, read, step, deliver, post, timer, act⟩ :=
    falcon_data_call (Into.falcon_data enters host call real.store stored data ran)
  obtain ⟨t, i, r, trip, r', ends, counted, start, size, stages, index, next, sourced, wake, seat, receive, put,
    total, moved, counts, issue, T, logged⟩ := falcon_landed real.whole real.store step deliver
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (identity_whole stored (by rw [data]; simp [kindOf]))
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; simp [factsOf, data, kindOf]
  have current : ¬Spent x a.payload.val := fun done => by
    have gone : (packets x a.payload.val).map _ = none := run.spent there _ done
    rw [stored] at gone; cases gone
  have label' : label = fix.label a := by
    rw [named] at read
    exact (echoed_label still.choosing current read).trans (congrArg Prod.fst (run.observe there ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩)).symm
  let s : RustTime.image.HostState := { t with
    stages := keptStages stages, swift_receivers := ends, received_packets := counted,
    next_payload_seq := next, sourced_packets := sourced, tx_ready_pending := wake }
  have fields := fun q is => (issue.fields.2 q is).1
  have made : ∀ q ∈ ack, Made x a e.descriptor t s q.packet false := by
    intro q is
    have M := fields q is
    exact ⟨by rw [← own]; exact M.id, M.grows, M.unmarked, M.replies.fields.1, M.sent⟩
  have fresh := fun q is => (made q is).unissued returns still.image.symm mem kindN owner sync T.host
  have free : ∀ q ∈ ack, q.packet.id.val ≠ e.descriptor.id.val := fun q is eq => fresh q is (by
    rw [eq, named]
    exact sync.valid.2.2.2.2.2.2.2.1.flying _ live.1 (.inl (by change kind a.kind = _; rw [call]; rfl)))
  have seated : (states w.hosts)[n.state_slot.val]? = some s := by
    rw [T.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp T.host).1]
  obtain ⟨v, rows, t', posted⟩ := post.posted (T.whole.trans real.whole) host own seated T.store T.net
    (sprayer.steers still) T.paths stored (.inr ⟨_, data⟩) fields
    (fun q is => unnoted (run.unnoted there _ (.inl (fresh q is))))
  have was : FalconProof.receiverAt s.swift_receivers e.descriptor.flow = some r' := by
    change FalconProof.receiverAt ends _ = _
    rw [put.changed.2.receivers, ite_eq_left rfl]
  obtain ⟨last, cursor, arm, finish, pulse⟩ := posted.rearm was timer
  have grows : t.next_payload_seq.val ≤ s.next_payload_seq.val := by
    change _ ≤ next.val
    cases is : ack with
    | none => rw [(issue.fields.1 is).1]
    | some q => rw [(fields q is).grows]; exact Nat.le_succ _
  obtain ⟨F, timers⟩ := posted.answered real.whole named T ⟨rfl, rfl, rfl, rfl⟩ grows free
  obtain ⟨path, wrote, unchanged⟩ := posted.follows finish ⟨e, stored, logged⟩
  obtain ⟨events, batch, wires, number, rings⟩ := ack_rows own posted pulse
  have G := F.rearmed finish number
  let t₀ : RustTime.image.HostState := { t with
    swift_receivers := last, received_packets := counted, next_payload_seq := next, sourced_packets := sourced,
    tx_ready_pending := wake }
  have token : r'.ack_timer_payload = r.ack_timer_payload := arrival_token _ receive
  have tick : (image.packetIdentity r'.ack_timer_payload.val).kind = .rocePacingTimer := by
    rw [token]; exact tokens there T.host _ (ack_slot put)
  have updated := RxUpdate.private_part put posted.same arm
  have hears : Reception net t t₀ := by
    refine ⟨rfl, rfl, id, ?_, rfl, rfl, ⟨rfl, fun _ => rfl⟩⟩
    rw [← receivers_erased t, ← receivers_erased t₀]
    exact updated.fixed token (erase t) rfl
  have sameRow : ({ t' with swift_receivers := last, next_origin_seq := cursor } : RustTime.image.HostState) =
      { t₀ with stages := keptStages stages, queue := t'.queue, next_origin_seq := cursor } := by
    rw [posted.row]
  refine started_reply (SPRAY := SPRAY) (out := ackWake ack) (t₀ := t₀) (bitmap := ackBits ack)
    (hops := none) (blocks := none) (ends := some .Delivered) (echoes := false) owned ids distinct listed returns begin'
    (fun t => (sized t).2) run given buf held rest' sync wf live mem owner rfl role ran own call seat counts sameRow G batch wires
    ?_ ?_ ?_ (unchanged.trans timers) path act rfl other target here ?_ ?_ hears rfl rfl ?_ ?_ nofun wrote
    (delivered_whole stored (by rw [data]; simp [kindOf])) nofun (.inl rfl)
  · intro b mem
    obtain ⟨at', mark, sent⟩ := rings b mem
    refine ⟨at', mark, sent.imp_right fun ⟨k, id⟩ => .inl ⟨k, by rw [id, tick]⟩⟩
  · intro o mem is
    exact (List.mem_append.mp mem).elim (fun mem => wakes_due o mem is) fun mem => drainOps_due o mem is
  · intro o mem is
    exact (List.mem_append.mp mem).elim (fun mem => F.named image o mem is) fun mem => absurd is (drainOps_timer mem)
  · cases eq : ack with
    | none => exact (issue.fields.1 eq).1
    | some q =>
      have M := made q eq
      exact ⟨M.id, M.counter, M.mark, M.kind, M.flow⟩
  · intro q is
    obtain ⟨reply, answer, rfl⟩ := Option.map_eq_some_iff.mp is
    have M := fields reply answer
    obtain ⟨dated', edge, nscc⟩ := M.replies.plain
    have keep : Reception net t t := .same rfl rfl rfl
    exact keep.answer_fits (made := reply.packet) sized run there T.host stored (by rw [data]; rfl)
      M.replies.fields.1 M.sent (by simp [dated']) (by rw [M.replies.fields.2.1, data]; rfl)
      (by rw [M.sent]; exact put.size M.size) (by simp [nscc]) (by simp [edge])
  · have bits := posted.bits
    change AddsReply (bitmapsOf ends) _ _ _ at bits
    rw [put.private_part.1, ← arm.private_part.1] at bits
    simpa only [ackPacket, ackWake, Option.map_map, Function.comp_def] using bits
  · intro s' ms c eq input first arrived
    rw [own, label'] at issue
    rw [label'] at receive
    refine includes ⟨e.descriptor, header, r, trip, r', withoutBitmaps last, counted, start, size,
      next, sourced, wake, ack, i, ms, c, _, (brought run there live.1 call stored).1, data, updated,
      receive, total, moved, ?_, seat, rfl, ?_, ?_, rfl⟩
    · rw [occupied_host]; exact issue
    · simp only [first, input] at arrived
      rw [eq] at arrived
      exact arrived
    · simp only [first]; rw [eq]; rfl

end

end DispatchProof.HostArm
