import Proof.Dispatch.OnSpec.PortMarks
import Proof.Dispatch.OnSpec.Neighbours

/-! # Starting service at one output port

The selected packet comes from the local discipline, not necessarily
from the head of the LP list. The bit acquired on departure follows it
onto both events. The counter used by the policy is the counter of that
port after debiting the selected packet. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady

/-- A wire observes the queue policy at the link index and the packet's old bit. -/
def WireBit (j : Nat) (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch)
    (q : image.SwitchQueueState) (d : image.PacketDescriptor) (payload : Nat) (bit : Bool) : Prop :=
  let left := res.nextState.privateState.rest.bytes.bind (·.val[j]?)
  ∃ tag : U64, tag.val = j ∧
    bit = (input.marked.contains payload || departureMarkAt tag input.privateState.rest.net a.target q d left) ∧
    ∃ done ∈ res.children, ∃ child ∈ res.children, done.kind = .txComplete ∧ child.kind = .remoteArrival ∧
      done.payload = payload ∧ child.payload = payload ∧ done.ecnMarked = bit ∧ child.ecnMarked = bit

/-- The entire scheduling decision at the port, expressed in local coordinates. -/
def StartsHere (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch)
    (ps : List PortRow) (j : Nat) (p : PortRow) (i payload : Nat) (bit : Bool) : Prop :=
  let k := input.privateState.rest.focus j
  let line := waitingAt ps j p input.privateState.waiting
  ∃ q after time d, k.queues = [q] ∧ QueueRole.Admitted q.drop_mark ∧
    Picked k q line i payload after ∧ p.queue[i]? = some payload ∧ line[i]? = some (some (time, d)) ∧
    res.nextState.privateState.layout = some (ps.set j (p.start i payload bit)) ∧
    res.nextState.privateState.waiting = input.privateState.waiting.eraseIdx (PortRow.offset ps j + i) ∧
    (res.nextState.privateState.rest.focus j) = { leaving k line i with
      queues := [after], bytes := if SwitchArm.headers k = 0 then charged k.bytes line i else k.bytes } ∧
    res.nextState.committedService[(PortRow.committed (ps.take j)).length]? = some payload ∧
    WireBit j a input res q d payload bit

/-- A wake with no eligible packet changes only the reservation. -/
def RestsHere (input : RoleState Rows .switch) (res : TransitionResult Rows .switch)
    (ps : List PortRow) (j : Nat) (p : PortRow) : Prop :=
  let k := input.privateState.rest.focus j
  let line := waitingAt ps j p input.privateState.waiting
  SwitchArm.headers k = 0 ∧
  (∀ q id after, k.queues = [q] → ¬Chosen q (fun _ => true) line id after) ∧
  res.nextState.privateState.layout = some (ps.set j {p with wake := false}) ∧
  res.nextState.privateState.waiting = input.privateState.waiting ∧
  res.nextState.privateState.rest = input.privateState.rest ∧ res.children = []

def PortReady (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch)
    (ps : List PortRow) (j : Nat) : Prop :=
  ∃ p, ps[j]? = some p ∧ p.busy = none ∧
    (RestsHere input res ps j p ∨ ∃ i payload bit, StartsHere a input res ps j p i payload bit)

variable {H M A Y : Type} {r : Setting H M A Y} {t j i payload : Nat} {ps : List PortRow}
    {p : PortRow} {input : RoleState Rows .switch} {q : image.SwitchQueueState}
    {k : Kept} {time : Option Nat} {packet : image.PacketDescriptor} {line : List Seen}

theorem LocalPorts.tag (links : LocalPorts r t input ps) (found : ps[j]? = some p) :
    (⟨BitVec.ofNat _ j⟩ : U64).val = j := by
  have bound : j ≤ Usize.max := le_trans (Nat.le_of_lt (List.getElem?_eq_some_iff.mp found).1) links.size
  have back := port_tag (Usize.ofNatCore j (by scalar_tac))
  rw [Usize.ofNatCore_val_eq] at back
  rw [← back, slot_back, Usize.ofNatCore_val_eq]

theorem byte_read (bytes : Option (alloc.vec.Vec U64)) (j : Nat) :
    (Kept.byteAt bytes j).bind (·.val[0]?) = bytes.bind (·.val[j]?) := by
  cases bytes with
  | none => rfl
  | some v =>
    simp only [Kept.byteAt, Option.bind_some]
    cases v.val[j]? <;> rfl

theorem byte_debit (bytes : Option (alloc.vec.Vec U64)) (j : Nat)
    (wait : line[i]? = some (some (time, packet))) :
    let part := charged (Kept.byteAt bytes j) line i
    Kept.byteAt (Kept.writeByte bytes j part) j = part := by
  cases bytes with
  | none => rfl
  | some v =>
    simp only [Kept.byteAt, Option.bind_some]
    cases at' : v.val[j]? with
    | none => simp [charged, Kept.writeByte, at']
    | some b =>
      have fit := (List.getElem?_eq_some_iff.mp at').1
      simp only [charged, wait, Option.map_some, Kept.oneByte, alloc.vec.Vec.from_val,
        List.getElem?_cons_zero]
      cases U64.checked_sub b packet.size_bytes <;>
        simp [Kept.writeByte, List.getElem?_set_self fit, alloc.vec.Vec.set, Kept.oneByte]

theorem start_focus (links : LocalPorts r t input ps) (found : ps[j]? = some p)
    (wait : line[i]? = some (some (time, packet))) (after : image.SwitchQueueState) :
    let k := input.privateState.rest
    let part := { leaving (k.focus j) line i with
      queues := [after]
      bytes := if SwitchArm.headers (k.focus j) = 0 then charged (k.focus j).bytes line i else (k.focus j).bytes }
    (k.install j part).focus j = part := by
  have idx := (List.getElem?_eq_some_iff.mp found).1
  have size := (links.aligned ps links.layout).2.2
  refine Kept.focus_install (by omega) (links.lengths.symm ▸ idx) (q := after) rfl ?_ rfl rfl rfl
  dsimp only
  split
  · exact byte_debit _ _ wait
  · exact congrArg (fun v => Kept.byteAt v j) (Kept.writeByte_same _ _)

theorem eligible_none {via : HostArm.Paths} {queue : List Nat} {hpcc : Bool}
    (plain : Plain hpcc k) (pick : (disciplined via).pick k queue line = none)
    (one : k.queues = [q]) {after : image.SwitchQueueState} :
    ¬Chosen q (fun _ => true) line payload after := by
  have open' : unpaused k = fun _ => true := by
    funext d
    have none' : pfcOf q.pfc = none := by simpa [SwitchReady.paused, one] using plain.2.1
    simp only [unpaused, one, none']; rfl
  rw [← open']
  exact fun choice => Bool.false_ne_true (plain.1.symm.trans (picks_chosen one choice pick).1)

end DispatchProof.OnSpec
