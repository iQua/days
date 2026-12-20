import Proof.Credit.Capacity
import Proof.Credit.Monitor
import Proof.Credit.Release

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec

abbrev Insertion (T : Type) := core.ops.function.FnMut T Unit
  (core.result.Result Bool ExecutionError)

def action (mark : Bool) : QueueAdmissionAction := if mark then .Mark else .Enqueue

/-- Physical effect of the fast path. A switch already holding waiters
on a controlled output must ask the discipline for the winner. A singleton
is its own winner. A direct token never starts service. -/
def signal (attached : Bool) (busy : Option PayloadId) (pending single : Bool)
    (output : Option CreditEgressState) (bytes : Nat) : credit.Wake × Bool :=
  if !attached || busy.isSome || pending then (.None, pending)
  else match output with
  | none => (.Direct, true)
  | some c =>
    if !single then (.Select, false)
    else if bytes ≤ c.available_credits.val * c.unit_bytes.val then (.Direct, true)
    else (.None, false)

inductive Charge (bytes : U64) :
    Option CreditIngressState → Option CreditIngressState → Prop where
  | absent : Charge bytes none none
  | hit {i : CreditIngressState} {n held : U64} :
      i.packet_units bytes = ok n → U64.checked_add i.occupancy_units n = some held →
      Charge bytes (some i) (some { i with occupancy_units := held })

variable {T : Type} {ins : Insertion T} {x x' : T} {single : Bool}
  {ms : Trackers} {input : Option LinkId} {pkt : PacketDescriptor}
  {out : Option CreditEgressState} {e : Event}

set_option maxHeartbeats 1800000 in
/-- The live transition on either kind of successful admission, including
an unmonitored input. Its only queue operation is the discipline insertion,
whose result states whether the newly placed packet is alone. -/
theorem accepted (e : Event) (mark attached : Bool) (busy : Option PayloadId)
    (pending : Bool) (drops depth : U64) {after : Option CreditIngressState}
    (write : ins.call_mut x () = ok (.Ok single, x'))
    (bill : Charge pkt.size_bytes (lookup ms input) after)
    (valid : ∀ c ∈ out, 0 < c.unit_bytes.val)
    (fits : depth.val + pkt.size_bytes.val ≤ U64.max) :
    let wake := signal attached busy pending single out pkt.size_bytes.val
    ∃ next total, credit.arrive ins e pkt (action mark) input ms out attached busy pending drops
        depth x = ok (.Ok ⟨true, mark, wake.1⟩, next, wake.2, drops, total, x') ∧
      next.val = replaced ms input after ∧ total.val = depth.val + pkt.size_bytes.val := by
  obtain ⟨back, get, _, set⟩ := monitor_refines ms input
  obtain ⟨total, add, sum⟩ := plus fits
  refine ⟨back after, total, ?_, set _, sum⟩
  generalize eq : lookup ms input = found at get bill
  cases mark <;> simp only [action, Bool.false_eq_true, ↓reduceIte, credit.arrive, write,
    bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch, get]
  all_goals cases bill
  all_goals
    try
      rename_i i n held units inc
      simp only [units, bind_ok, lift, inc, core.option.Option.ok_or]
  all_goals simp only [lift, add, core.option.Option.ok_or, bind_ok, signal]
  all_goals
    cases attached
    · simp
    cases busy
    case some => simp [core.option.Option.is_some]
    cases pending
    case true => simp [core.option.Option.is_some]
    cases out
    case none => simp [core.option.Option.is_some]
    case some c =>
      cases single
      · simp [core.option.Option.is_some]
      have q := valid c (by simp)
      obtain ⟨n, units, val⟩ := egress_units c pkt.size_bytes q
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.not_true,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, units, bind_ok,
        UScalar.lt_equiv, val, ← cost_le q]
      split_ifs <;> simp [uncurry] <;> omega

/-- The admission guard, actual queue decision and charged arrival
joined at the same packet. Orders within and between input projections
are irrelevant to their additive statistics. The selected input owns one
part of a conserved link. All other entries are unchanged. -/
theorem arrival_conserves {i : CreditIngressState} {rest : Ledger} {g : Grant}
    {gs : List Grant} {waiting : List Nat} {others bytes : Nat}
    {pol : model.DropMarkPolicy} {cap count depth drops seed slot : U64}
    {reserved : validate.credit.Reservation} {busy : Option PayloadId} {pending attached : Bool}
    (acceptedTable : Accounts reserved (g :: gs))
    (admitted : reserved.fits pol cap = ok true) (policy : QueueRole.Admitted pol)
    (covered : lookup ms input = some i) (q : 0 < g.quantum)
    (agree : i.unit_bytes.val = g.quantum) (bounded : g.units ≤ U64.max)
    (positive : ∀ b ∈ waiting, 0 < b) (size : 0 < pkt.size_bytes.val)
    (held : i.occupancy_units.val = (waiting.map (cost g.quantum)).sum)
    (whole : (rest.withPool (pool i)).conserved g)
    (flight : cost g.quantum pkt.size_bytes.val ≤ rest.forward)
    (other : Reserved gs others bytes)
    (length : count.val = waiting.length + others) (used : depth.val = waiting.sum + bytes)
    (write : ins.call_mut x () = ok (.Ok single, x'))
    (valid : ∀ c ∈ out, 0 < c.unit_bytes.val) :
    let wake := signal attached busy pending single out pkt.size_bytes.val
    ∃ mark next total j, queue.decide pol cap count depth pkt seed e slot = ok (.Ok (action mark)) ∧
      credit.arrive ins e pkt (action mark) input ms out attached busy pending drops depth x =
        ok (.Ok ⟨true, mark, wake.1⟩, next, wake.2, drops, total, x') ∧
      next.val = replaced ms input (some j) ∧ total.val = depth.val + pkt.size_bytes.val ∧
      pool j = (pool i).accept (cost g.quantum pkt.size_bytes.val) ∧
      ((rest.withPool (pool i)).arrive (cost g.quantum pkt.size_bytes.val)).conserved g := by
  have capOk := (fits_iff acceptedTable pol cap).mp admitted
  obtain ⟨line, conserved⟩ := reserve_arrival q positive size held whole flight other
  rw [← length, ← used] at line
  have kept := lossless policy capOk line seed e slot
  obtain ⟨mark, decision⟩ : ∃ mark, queue.decide pol cap count depth pkt seed e slot =
      ok (.Ok (action mark)) := by
    rcases kept with enqueue | mark
    · exact ⟨false, enqueue⟩
    · exact ⟨true, mark⟩
  obtain ⟨n, units, costEq⟩ := ingress_units i pkt.size_bytes (by omega)
  rw [agree] at costEq
  have bound := tracker_bound whole
  simp only [pool] at bound
  obtain ⟨a, inc, value⟩ := plus (a := i.occupancy_units) (b := n) (by omega)
  have room : depth.val + pkt.size_bytes.val ≤ U64.max := by
    have h := (reserved_limits line).2.1
    simp only [byteLimit] at h
    cases pol with
    | TailDrop => rw [U64.max_eq]; exact h.trans (show _ ∧ _ from capOk).2
    | EcnRamp ramp =>
      change (List.map (fun z => z.units * z.quantum) (g :: gs)).sum ≤ ramp.capacity_bytes.val at capOk
      exact h.trans (capOk.trans (by scalar_tac))
  have bill : Charge pkt.size_bytes (lookup ms input) (some {i with occupancy_units := a}) :=
    covered.symm ▸ Charge.hit units inc
  obtain ⟨next, total, run, effect, final⟩ := accepted e mark attached busy pending drops depth
    write bill valid room
  exact ⟨mark, next, total, _, decision, run, effect, final,
    by simp [pool, Pool.accept, value, costEq], conserved⟩

end CreditProof
