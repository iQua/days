import Proof.Dispatch.FalconTick
import Proof.Dispatch.FalconLoss
import Proof.Falcon.Host

/-! # The Falcon timeout at a host

The extracted step first compares the token and the time. A stale event
leaves the borrowed row untouched. Only a live timeout asks the card. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm
open FalconProof (expired_ran)

variable {sentBits : SentBits} {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
  {e : StoreSpec.Entry image.PacketDescriptor} {blank out : Children}

theorem FalconSettled.expiry_spares {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle}
    {s s' : falcon.FalconSender} {t : scalar.qp.Timers} {now stop : U64} {sel : Option roce_selective.HostSelectiveRoceState}
    (kind : g.kind = .Falcon h) (old : Idle g → FalconCovered s) (run : falcon.on_timer s now = ok s')
    (step : FalconSettled g { h with timer_ns := none } s' now stop t g' h') :
    Spares sel g ⟨g', sel, t.tick_ns, t.timer_ns⟩ := by
  have done : Idle g → FalconCovered s' := fun idle => timer_covered run (old idle)
  refine ⟨?_, rfl, fun _ => id, ?_, fun idle => (step.finished done).mpr (done idle)⟩
  · simp only [fixedOf, kind, step.kind, step.flow]
    rw [step.handle]
  · simp [Counted, step.kind]

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

theorem falcon_expiry_rung (real : Real (hostStorage sentBits) x) (still : Still x.image x)
    (owner : node.id = a.target) (stored : packets x a.payload.val = some e) (names : e.descriptor.flow.val = flowOf a)
    (time : a.kind = .RetransmissionTimeout) (order : a.key.time_ns.val ≤ x.image.stop_time_ns.val)
    (before : AlarmReady x node e.descriptor.flow a)
    (outer : scalar.host.falcon.TransitionState.host_falcon_timeout x node a blank = ok (.Ok (), y, out)) :
    DoesRing sentBits (falconRings flowOf) x y node a blank out := by
  unfold scalar.host.falcon.TransitionState.host_falcon_timeout at outer
  obtain ⟨⟨r, z, middle⟩, alarm, run⟩ := bound outer
  clear outer
  cases r with
  | Err _ => simp at run
  | Ok live =>
  obtain ⟨token, class', pos, sv, back, h, s, row, prio, look, kind, found, said_, result⟩ := expired_ran alarm
  obtain ⟨_, read, rfl⟩ := packet_read real.store row
  cases stored.symm.trans read
  obtain ⟨state, i, g, L, rfl⟩ := lent real.whole look
  have own := L.owns still
  change g.kind = .Falcon h at kind
  cases live with
  | false =>
    have off : ¬OnTime a h := by
      intro due
      simp [due.1, due.2] at said_
    obtain ⟨rfl, rfl⟩ := result
    simp at run
    obtain ⟨_, _, last⟩ := bound run
    cases same last
    exact ⟨_, _, _, _, _, L.stale real, e.descriptor.flow, pos, i, g, h, none, names, L.index, L.first,
      L.generator, own, kind, .stale time off, rfl, rfl, rfl⟩
  | true =>
    have due : OnTime a h := by unfold OnTime; exact of_decide_eq_true said_.symm
    obtain ⟨s', g', t, waited, pfc, cursor, ends, ticked, settle, waits, seat, sent, _, put, rfl⟩ := result
    have put : PutTx e.descriptor.flow s s' state.swift_receivers ends := put
    obtain ⟨h', step⟩ := settled_of order settle
    have keep : t.superseded_ns = none := by simp [step.replaces.superseded]
    obtain ⟨_, _, other, read, covered, _⟩ := before L.state (List.mem_of_getElem? L.generator) own
    rw [own] at read
    cases read.symm.trans found
    simp at run
    rw [← own] at put
    obtain ⟨bits, _, update⟩ := put.private_part
    obtain ⟨N, token, E, place, told⟩ :=
      L.live (new := ⟨g', state.roce_selective, t.tick_ns, t.timer_ns⟩) real still owner prio waits step.flow
        seat sent bits (transitions := _) run
    refine ⟨_, _, _, _, _, E, e.descriptor.flow, pos, i, g, h, some ⟨g', withoutBitmaps ends, t⟩, names, L.index,
      L.first, L.generator, own, kind, .expire time due update ticked settle keep, rfl, place, told, ?_, ?_⟩
    · exact FalconSettled.expiry_spares kind covered ticked step
    · exact PutTx.receivers (old := erase state) update

end DispatchProof.HostArm
