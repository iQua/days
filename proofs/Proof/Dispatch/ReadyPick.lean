import Proof.Dispatch.ReadyAt

/-! # Moving between local and global service positions

The event supplies a queue number. The scheduler returns a position
inside that queue. Only the latter is shifted by the number of waiting
packets on earlier ports. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

variable {bits : SentBits} {x y : Rust} {slot j : Nat} {R N L K : Row Kept} {p : PortRow}

theorem Installed.singlePort (M : Installed bits x y slot j R N p L K) (one : R.layout = none) :
    j = 0 ∧ p = fieldsOf R ∧ L = R := by
  have hit := M.found
  rw [fields_one one] at hit
  cases j with
  | succ i => simp at hit
  | zero =>
    cases hit
    exact ⟨rfl, rfl, by rw [M.input, localRow, atPort_one one]; exact (R.single (fields_one one)).2.2.2.2.2.2.symm⟩

theorem Installed.atIndex (M : Installed bits x y slot j R N p L K) {i id : Nat}
    (at_i : L.queue[i]? = some id) : R.queue[PortRow.offset R.ports j + i]? = some id := by
  rw [M.input] at at_i
  exact PortRow.found_at M.found at_i

theorem Installed.free (M : Installed bits x y slot j R N p L K) (free : L.busy = none)
    {k : Private Kept} (layout : k.layout = R.layout) : R.committed = k.occupied ∧ k.free .switch j := by
  simp only [Private.free, Private.occupied, layout]
  by_cases one : R.layout = none
  · rw [one, R.committed_one one, ← (M.singlePort one).2.2, free]
    exact ⟨rfl, trivial⟩
  rw [M.input] at free
  rw [Row.layout_some one, Row.committed_eq]
  exact ⟨rfl, trivial, p, M.found, free⟩

structure Access (x : Rust) (R L : Row Kept) (a : Raw) (j : Nat) (P Q : Port (Role H)) : Prop where
  picks : P.pick .switch R.rest a R.queue (seenIn x R.queue) =
    (Q.pick .switch L.rest a L.queue (seenIn x L.queue)).map (PortRow.offset R.ports j + ·)
  path : P.path .switch R.rest = Q.path .switch L.rest
  start : ∀ i, P.start .switch R.rest (seenIn x R.queue) (PortRow.offset R.ports j + i) a =
    putPort R j (Q.start .switch L.rest (seenIn x L.queue) i a)
  ahead : ∀ i, P.ahead .switch R.rest (seenIn x R.queue) (PortRow.offset R.ports j + i) a =
    Q.ahead .switch L.rest (seenIn x L.queue) i a
  hands : ∀ i, P.hands .switch R.rest (seenIn x R.queue) (PortRow.offset R.ports j + i) =
    Q.hands .switch L.rest (seenIn x L.queue) i
  confirmed : ∀ i next, P.confirmed .switch R.rest next (seenIn x R.queue) (PortRow.offset R.ports j + i) =
    Q.confirmed .switch L.rest next (seenIn x L.queue) i
  notes : ∀ i, P.notes .switch R.rest (seenIn x R.queue) (PortRow.offset R.ports j + i) =
    Q.notes .switch L.rest (seenIn x L.queue) i
  departure : ∀ i, P.departure .switch R.rest (seenIn x R.queue) (PortRow.offset R.ports j + i) a 0#u64 =
    Q.departure .switch L.rest (seenIn x L.queue) i a ⟨BitVec.ofNat _ j⟩
  sends : ∀ w, P.sends .switch w a = w

theorem Installed.access {hpcc trim : Bool} {policy : Policy}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)} {other : Port (Role H)} {a : Raw}
    (M : Installed bits x y slot (fix.slot a) R N p L K) :
    let Q := portOf hpcc trim fix policy other
    Access x R L a (fix.slot a) (Q.select R.layout a)
      (portOf hpcc trim fix (policy.atRow R (fix.slot a)) other) := by
  dsimp only
  by_cases one : R.layout = none
  · obtain ⟨zero, _, eq⟩ := M.singlePort one
    rw [Policy.atRow_one one, one, Port.select_one, zero, eq]
    have off : PortRow.offset R.ports 0 = 0 := rfl
    constructor
    · simp only [off, Nat.zero_add, Option.map_id_fun', id_eq]
    · rfl
    · intro i; simp only [putPort, one, off, Nat.zero_add]
    · intro i; rw [off, Nat.zero_add]
    · intro i; rw [off, Nat.zero_add]
    · intro i next; rw [off, Nat.zero_add]
    · intro i; rw [off, Nat.zero_add]
    · intro i; rw [off, Nat.zero_add]; rfl
    · exact fun _ => rfl
  have wait := port_waiting M.found (fun id => ((packets x id).map resident).map Resident.seen)
  have take : ((seenIn x R.queue).drop (PortRow.offset R.ports (fix.slot a))).take p.queue.length =
      seenIn x p.queue := wait
  unfold PortRow.offset at take
  rw [M.input]
  simp only [localRow, atPort, Row.layout_some one, Port.select]
  constructor
  · simp only [portOf, switchPort, M.found, Option.map_some, Option.getD_some, PortRow.offset, take]; rfl
  · rfl
  case sends => exact fun _ => rfl
  all_goals
    intros
    simp only [portOf, switchPort, M.found, Option.map_some, Option.getD_some, PortRow.offset,
      take, Nat.add_sub_cancel_left, putPort, Policy.atRow, Row.layout_some one]
    rfl

end DispatchProof.SwitchReady
