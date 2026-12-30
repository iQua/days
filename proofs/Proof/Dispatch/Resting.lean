import Proof.Dispatch.Ways

/-! # The packets that the store has at the start

`Starts.residing` is the start of `Residing`: each packet that `new` stored waits in a queue, comes with a
pending event, or goes nowhere (`Spare`). It needs no check beyond those of the validator. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm
open HostArm (kindOf)

variable {bits : SentBits} {im : Image} {c : Caches} {net : SimulationImage (family (Role HostArm.Kept))}
  {course : Course} {fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind}
  {mode : scalar.ObservationMode} {x : State}

/-- **The table of sent segments that `new` builds** has packets of the image, each at its own flow. -/
theorem Starts.listed (start : Starts im mode x) : ∀ e ∈ x.tcp_sent_segments.entries, ∀ s ∈ e.2.entries,
    ∃ q ∈ im.initial_packets.val, q.id = s.2.id ∧ q.flow = e.1 ∧ s.2.flow = e.1 ∧ s.2.ecn_marked = false ∧ kindOf q.kind = .data ∧ kindOf s.2.kind = .data := by
  refine start.segmented (P := fun l => ∀ e ∈ l.entries, ∀ s ∈ e.2.entries, ∃ q ∈ im.initial_packets.val,
    q.id = s.2.id ∧ q.flow = e.1 ∧ s.2.flow = e.1 ∧ s.2.ecn_marked = false ∧ kindOf q.kind = .data ∧ kindOf s.2.kind = .data) ?_ (fun l none' e mem => by rw [none'] at mem; cases mem) ?_
  · intro l l' flow ack r old run e mem s inside
    rcases TcpLedger.acknowledged_adds run e mem s inside with ⟨f, mf, same, t, it, id, flow', bit⟩ | ⟨p, none', _⟩
    · obtain ⟨q, mq, id', at', own, clean, data, kind⟩ := old f mf t it
      exact ⟨q, mq, id'.trans id, at'.trans same, (flow'.symm.trans own).trans same, bit.1.symm.trans clean, data, bit.2.symm.trans kind⟩
    · cases none'
  · intro p mp l l' r old run e mem s inside
    rcases TcpLedger.seeded_adds run e mem s inside with ⟨f, mf, same, t, it, id, flow', bit⟩ | ⟨q, mq, more⟩
    · obtain ⟨q, mq, id', at', own, clean, data, kind⟩ := old f mf t it
      exact ⟨q, mq, id'.trans id, at'.trans same, (flow'.symm.trans own).trans same, bit.1.symm.trans clean, data, bit.2.symm.trans kind⟩
    · obtain rfl := List.mem_singleton.mp mq
      exact ⟨q, mp, more⟩

theorem Starts.once (start : Starts im mode x) (ids : (im.initial_packets.val.map (·.id.val)).Nodup) : HostArm.SentOnce x := by
  have same {p q : Packet} (mp : p ∈ im.initial_packets.val) (mq : q ∈ im.initial_packets.val) (id : p.id.val = q.id.val) : p = q :=
    List.inj_on_of_nodup_map ids mp mq id
  refine ⟨fun e me s ms => (start.listed e me s ms).elim fun _ h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩, fun e me f mf s ms t mt id => ?_, fun e me s ms r stored => ?_⟩
  · obtain ⟨p, mp, idP, flowP, _⟩ := start.listed e me s ms
    obtain ⟨q, mq, idQ, flowQ, _⟩ := start.listed f mf t mt
    obtain rfl := same mp mq (congrArg UScalar.val (idP.trans (id.trans idQ.symm)))
    exact flowP.symm.trans flowQ
  · obtain ⟨p, mp, idP, flowP, _⟩ := start.listed e me s ms
    obtain ⟨own, id, _⟩ := start.entry stored
    obtain rfl := same mp (image_packet own) ((congrArg UScalar.val idP).trans id.symm)
    exact flowP

/-- **No header of the image is among the sent segments**, because a segment is data and each packet of the image has its own id. -/
theorem Starts.unlisted (start : Starts im mode x) (ids : (im.initial_packets.val.map (·.id.val)).Nodup)
    (loaded : ∀ q, net.cut q = some .imported → IsHeader x q) (p : Nat) (has : HostArm.SentHas x p) : net.cut p ≠ some .imported := by
  obtain ⟨e, me, s, ms, rfl⟩ := has
  intro cut
  obtain ⟨q, mq, id, _, _, _, data, _⟩ := start.listed e me s ms
  obtain ⟨r, stored, header⟩ := loaded _ cut
  obtain ⟨own, id', _⟩ := start.entry stored
  obtain rfl := List.inj_on_of_nodup_map ids mq (image_packet own) ((congrArg UScalar.val id).trans id'.symm)
  rw [data] at header; cases header

section Machine

variable (h : Imports bits im c net) (owned : ExactStateOwnership net) (one : OneQueue im)
  (positions : Positions im course)
  (claims : ((Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val).map Prod.fst).Nodup)
  (outside : ∀ e ∈ im.initial_events.val,
    Owners.Outside (Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val) e)
  {T : Type} {siblings : core.ops.function.Fn T (Raw × Raw) Bool} {s : T} {via : Wiring.Choices}
  (single : Placed.Single siblings s im.initial_events.val) (pairs : Siblings im via siblings s)
  (ids : (im.initial_packets.val.map (·.id.val)).Nodup)
  (targets : ∀ e ∈ im.initial_events.val, ∃ d ∈ im.nodes.val, d.id.val = e.target.val)

include h owned one positions claims outside single pairs ids targets in
/-- **`Stage.start`'s `rests`**. -/
theorem Starts.residing {SPRAY : Bool} {fits : SwitchArm.Facts → Prop} {cut : Option Nat} (start : Starts im mode x) (raised : Raised im) :
    Residing net (reads SPRAY im fits HostArm.payloads) cut (Spare net (reads SPRAY im fits HostArm.payloads) x) x x
      (prepared net fallback) := by
  have there {q : Packet} (mem : q ∈ imported im) : content x q.id.val ≠ none := by
    obtain ⟨e, stored, _⟩ := start.stored mem
    simp [content, stored, (start.entry stored).2.2]
  have held {d : image.NodeDescriptor} (md : d ∈ im.nodes.val) {p : Nat} {w : Bool} (own : (p, w) ∈ heldAt im d) : content x p ≠ none := by
    obtain ⟨q, mq, rfl⟩ := positions.known p (.inl ⟨d, md, w, own⟩)
    exact there (held_import raised mq own)
  have state : ∀ m ∈ net.nodes, stateAt? net m = some ((prepared net fallback).localState m) := fun m declared =>
    (h.toProjects.opening (fallback := fallback) owned one declared).elim fun _ all => all.2.2.1
  have low : ∀ p, content x p ≠ none → Below net (counters HostArm.payloads) (prepared net fallback) p := by
    intro p has
    unfold content at has
    cases stored : packets x p with
    | none => simp [stored] at has
    | some e =>
      obtain ⟨own, rfl, _⟩ := start.entry stored
      exact h.below owned one positions (image_packet own)
  refine ⟨fun m declared p waits => ?_, fun p has => ?_, fun p spare => ?_, fun m declared p serves => ?_, fun b mem done _ => ?_,
    fun b mem wake => ?_, start.once ids, fun p has => ?_⟩
  · obtain ⟨d, md, _, w, own⟩ := h.holder owned one declared (List.mem_append_left _ waits)
    exact held md own
  · by_cases waits : ∃ m ∈ net.nodes, p ∈ ((prepared net fallback).localState m).serviceQueue
    · exact .inl waits
    by_cases comes : ∃ b ∈ (prepared net fallback).pending, (Arrives b ∨ Books net b) ∧ b.payload = p
    · exact .inr (.inl comes)
    · exact .inr (.inr ⟨has, fun m declared v is inside => waits ⟨m, declared, by
        rw [state m declared] at is; rw [Option.some.inj is]; exact inside⟩, fun b mem is same => comes ⟨b, mem, is, same⟩⟩)
  · refine ⟨rfl, low p spare.1, fun m declared waits => spare.2.1 m declared _ (state m declared) waits, spare.2.2, fun b mem done is => ?_⟩
    obtain ⟨a, _, rfl⟩ := h.pending mem
    have bit : (project (bitOf im) a).ecnMarked = bitOf im a := rfl
    rw [bit, h.marked, ← is]
    simp only [bitOf, completes.mp done]
    rfl
  · obtain ⟨d, md, id, _, _, busy, _⟩ := h.toProjects.opening (fallback := fallback) owned one declared
    obtain ⟨e, me, kind, target, payload⟩ := positions.served d md p ((busy p).mp serves)
    refine ⟨project (bitOf im) e, ?_, completes.mpr kind, target.trans id, payload⟩
    change _ ∈ net.initialEvents
    rw [h.events]; exact List.mem_map_of_mem me
  · obtain ⟨a, ma, rfl⟩ := h.pending mem
    have kind := completes.mp done
    by_cases arrives : ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload.val = a.payload.val
    · obtain ⟨e, me, kindE, same'⟩ := arrives
      obtain ⟨q, _, _, path, terminal, _, run⟩ := pairs a ma kind e (single.siblings a ma e me kind kindE same'.symm)
      refine .inr ⟨project (bitOf im) e, ?_, by simp [project, wire, kindE, EventProof.kind], same', (Placed.one_transmission run).later, ?_⟩
      · change _ ∈ net.initialEvents
        rw [h.events]; exact List.mem_map_of_mem me
      change bitOf im e = bitOf im a
      simp only [bitOf, kindE, kind, same']
    · refine .inl ?_
      obtain ⟨d, md, own⟩ : ∃ d ∈ im.nodes.val, (a.payload.val, false) ∈ heldAt im d := by
        obtain ⟨n, declared, home⟩ := targets a ma
        exact ⟨n, declared, positions.serving a ma kind n declared home⟩
      refine ⟨held md own, fun m declared v is inside => ?_, fun b mb is same' => ?_⟩
      · rw [state m declared] at is
        obtain rfl := Option.some.inj is
        obtain ⟨d', md', _, _, queue, _⟩ := h.toProjects.opening (fallback := fallback) owned one declared
        have twice := List.inj_on_of_nodup_map claims (List.mem_flatMap.mpr ⟨d, md, own⟩)
          (List.mem_flatMap.mpr ⟨d', md', (queue _).mp inside⟩) rfl
        simp at twice
      · obtain ⟨e, me, rfl⟩ := h.pending (fallback := fallback) mb
        rcases is with came | books
        · rcases brings.mp came with k | k
          · exact arrives ⟨e, me, k, same'⟩
          · cases kind.symm.trans (single.input e me a ma k same')
        · rcases single.timer e me a ma (timer.mp books.1) same' with k | k <;> cases kind.symm.trans k
  · obtain ⟨a, ma, rfl⟩ := h.pending mem
    exact absurd (kind_injective (x := a.kind) (y := .TxReady) wake) (single.quiet a ma)
  · obtain ⟨e, me, s, ms, rfl⟩ := has
    obtain ⟨q, mq, id, _⟩ := start.listed e me s ms
    exact congrArg UScalar.val id ▸ h.below owned one positions mq

end Machine

end DispatchProof.Start
