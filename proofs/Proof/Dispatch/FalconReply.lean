import Proof.Dispatch.FalconSettled
import Proof.Dispatch.SwiftFeedback
import Proof.Dispatch.SackTable
import Proof.Falcon.Host

/-! # What a Falcon sender hears

The label hook is accounted for in the sprayer. The sender reads the same
bitmap as the arriving packet, the scale table created at launch, and its
private endpoint. Completion uses the size of the last packet. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

def FalconBits (k : image.PacketKind) (row : Option image.SackReply) (b : Array U64 2#usize) : Prop :=
  if SackTable.carries k then ∃ v, row = some v ∧ image.SackReply.bitmap v = ok b
  else b = Array.repeat 2#usize 0#u64

theorem FalconBits.once {k row b b'} (one : FalconBits k row b) (two : FalconBits k row b') : b = b' := by
  unfold FalconBits at one two
  split at one <;> rename_i tag
  · rw [ite_eq_left tag] at two
    obtain ⟨v, rfl, read⟩ := one
    obtain ⟨u, eq, read'⟩ := two
    cases eq
    exact same (read.symm.trans read')
  · rw [ite_eq_right tag] at two
    exact one.trans two.symm

theorem falcon_says_once {k said said' header header'}
    (one : Into.FalconSays k said header) (two : Into.FalconSays k said' header') :
    said = said' ∧ header = header' := by
  cases k <;> cases said <;> first
    | exact one.elim
    | (cases said' <;> first
        | exact two.elim
        | (obtain rfl : _ = header := one
           obtain rfl : _ = header' := two
           exact ⟨rfl, rfl⟩))

/-- The table at a position was built from that position in the image. -/
def RootTable (nodes : List NodeDescriptor) (net : image.SimulationImage) (target : event.NodeId)
    (position : Usize) (table : swift.SwiftScaleTable) : Prop :=
  ∃ n host g, nodes.find? (fun n => n.id = target.val) = some n ∧
    net.host_states.val[n.stateSlot]? = some host ∧ host.generators.val[position.val]? = some g ∧
    scalar.swift.sender_table host g = ok (some table)

theorem RootTable.once {nodes net target position table table'}
    (one : RootTable nodes net target position table) (two : RootTable nodes net target position table') :
    table = table' := by
  obtain ⟨_, _, _, id, slot, gen, read⟩ := one
  obtain ⟨_, _, _, id', slot', gen', read'⟩ := two
  cases id.symm.trans id'
  cases slot.symm.trans slot'
  cases gen.symm.trans gen'
  exact Option.some.inj (same (read.symm.trans read'))

def finalBytes (s : falcon.FalconSender) : Result U64 := do
  let n ← s.packets - 1#u64
  let offset ← n * s.control.mtu_bytes
  swift.packet_size s.control.mtu_bytes s.control.total_bytes offset

def ending (completed : Bool) (total t1 last : U64) : Option (U64 × U64 × U64) :=
  if completed then some (total, t1, last) else none

def falconHears (nodes : List NodeDescriptor) (spray : Bool) : Listener :=
  fun bits was ends net packet _ sel link position g a out =>
    ∃ said header b h table s g₁ result s' t g' last,
      Into.FalconSays packet.kind said header ∧ FalconBits packet.kind bits b ∧
      g.kind = .Falcon h ∧ RootTable nodes net a.target position table ∧
      PutTx packet.flow s s' was ends ∧
      scalar.qp.note_feedback g a.target = ok (.Ok (), g₁) ∧
      falcon.on_reply s table ⟨said, header, b⟩ a.key.time_ns spray = ok (.Ok result, s') ∧
      scalar.host.falcon.settle g₁ h s' a.key.time_ns a.key.time_ns net.stop_time_ns = ok (.Ok t, g') ∧
      finalBytes s' = ok last ∧
      out = ⟨⟨g', sel, t.tick_ns, t.timer_ns⟩, link, h.pacing_timer_payload, t.superseded_ns,
        ending result.completed s'.control.total_bytes header.t1_ns last⟩

theorem falconHears_once {nodes spray bits was ends ends' net packet hops sel link position g a out out'}
    (one : falconHears nodes spray bits was ends net packet hops sel link position g a out)
    (two : falconHears nodes spray bits was ends' net packet hops sel link position g a out') :
    out = out' ∧ ends = ends' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, says1, opt, kind, read, put, note, step, settle, last, rfl⟩ := one
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, says', opt', kind', read', put', note', step', settle', last', rfl⟩ := two
  obtain ⟨rfl, rfl⟩ := falcon_says_once says1 says'
  cases opt.once opt'
  cases kind.symm.trans kind'
  cases read.once read'
  obtain ⟨rfl, written⟩ := put.once put'
  cases same (note.symm.trans note')
  cases same (step.symm.trans step')
  cases same (settle.symm.trans settle')
  cases same (last.symm.trans last')
  exact ⟨rfl, written rfl⟩

end DispatchProof.HostArm
