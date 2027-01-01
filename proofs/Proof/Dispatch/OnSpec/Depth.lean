import Proof.Dispatch.OnSpec.PortStart
import Proof.Dispatch.AdaptiveTally

/-! # Occupancy at a queue boundary

Split the waiting snapshots at the length of the high FIFO. Both
counters are specified by sums of packet lengths. The discipline
controls the order of the data, which does not enter the sum. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open scoped HostArm

def sizeOfCopy (v : Seen) : Nat := (v.map fun p => p.2.size_bytes.val).getD 0

def volume (line : List Seen) := (line.map sizeOfCopy).sum

def Totals (k : Kept) (line : List Seen) : Prop :=
  ∃ q, k.queues = [q] ∧
    let cut := (high q.pfc).length
    cut ≤ line.length ∧ (AdaptiveArm.high q).val = volume (line.take cut) ∧
    ∃ m, k.bytes.bind (·.val[0]?) = some m ∧ m.val = volume (line.drop cut)

def BalancedPorts (st : RoleState Rows .switch) : Prop :=
  ∀ ps, st.privateState.layout = some ps → ∀ j p, ps[j]? = some p →
    Totals (st.privateState.rest.focus j) (waitingAt ps j p st.privateState.waiting)

def PortPairs (st : RoleState Rows .switch) : Prop :=
  Aligned st ∧ ∃ f : Nat → Seen, st.privateState.waiting = st.serviceQueue.map f

variable {s t : RoleState Rows .switch} {ps : List PortRow} {p : PortRow} {i j : Nat}
  {H M A Y : Type} {r : Setting H M A Y} {st : MachineState Rows} {x : Rust} {id slot : Nat}

theorem paired (sync : Synced r.image r.shape x st)
    (member : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes) :
    PortPairs (st.localState ⟨id, .switch, slot⟩) := by
  have read := sync.arena _ member
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at read
  obtain ⟨w, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ read)
  refine ⟨aligned sync member, ?_⟩
  rw [← eq]
  exact ⟨_, rfl⟩

theorem PortPairs.line (atQueue : PortPairs s) (layout : s.privateState.layout = some ps)
    (found : ps[j]? = some p) :
    (waitingAt ps j p s.privateState.waiting).length = p.queue.length := by
  obtain ⟨ok, f, map⟩ := atQueue
  rw [map, (ok _ layout).1]
  exact (congrArg List.length (port_waiting found f)).trans (List.length_map _)

private theorem paired_mem {xs : List Nat} {f : Nat → Seen} {v : Seen} :
    (id, v) ∈ xs.zip (xs.map f) ↔ id ∈ xs ∧ f id = v := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨member, rfl⟩)
      · exact ⟨.inl rfl, rfl⟩
      · exact ⟨.inr member, rfl⟩
    · rintro ⟨rfl | member, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨member, rfl⟩

theorem BalancedPorts.update (before : BalancedPorts s) (input : PortPairs s) (output : PortPairs t)
    (layout : s.privateState.layout = some ps) (beside : Neighbours s t ps j)
    (selected : ∀ qs, t.privateState.layout = some qs → ∀ w, qs[j]? = some w →
      Totals (t.privateState.rest.focus j) (waitingAt qs j w t.privateState.waiting)) :
    BalancedPorts t := by
  intro qs after k w found
  by_cases equal : j = k
  · subst k; exact selected _ after _ found
  obtain ⟨_, written, _, rest⟩ := beside
  cases Option.some.inj (written.symm.trans after)
  obtain ⟨same, fields, copies⟩ := rest k equal
  have old := same.symm.trans found
  obtain ⟨yes, f, map⟩ := input
  obtain ⟨now, g, map'⟩ := output
  have values : w.queue.map g = w.queue.map f := by
    apply List.map_congr_left
    intro u waits
    have both := ((copies w old u (List.mem_append_left _ waits)).2 (f u)).1
    rw [map, map', paired_mem, paired_mem] at both
    exact (both.mpr ⟨(yes _ layout).1.symm ▸ waiting_mem old waits, rfl⟩).2
  have previous := before _ layout _ _ old
  rw [map, (yes _ layout).1] at previous
  rw [map', (now _ written).1, fields]
  unfold waitingAt PortRow.offset at previous ⊢
  rw [port_waiting found g, values]
  rw [port_waiting old f] at previous
  exact previous

end DispatchProof.OnSpec
