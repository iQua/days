import Proof.Dispatch.OnSpec.BbrBook

/-! # A step of another sender leaves the rows of the flow alone

The senders of a host with SACK or BBR are in two maps by flow. A step reads and writes the entry of its own flow. -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Sizes

variable {flow k : event.FlowId}

/-- The two rows of the flow are the same. -/
structure Aside (flow : event.FlowId) (o o' : Scores) : Prop where
  board : boardOf o' flow = boardOf o flow
  row : rowOf o' flow = rowOf o flow

theorem Aside.refl {o : Scores} : Aside flow o o := ⟨rfl, rfl⟩

theorem Aside.trans {o o' o'' : Scores} (one : Aside flow o o') (two : Aside flow o' o'') : Aside flow o o'' :=
  ⟨two.board.trans one.board, two.row.trans one.row⟩

theorem find_middle {V : Type} {before later : List (event.FlowId × V)} {v v' : V} (off : k ≠ flow) :
    (before ++ (k, v') :: later).find? (·.1 = flow) = (before ++ (k, v) :: later).find? (·.1 = flow) := by
  simp [List.find?_append, off]

theorem find_own {V : Type} {before later : List (event.FlowId × V)} {v : V} (first : ∀ e ∈ before, e.1 ≠ k) :
    (before ++ (k, v) :: later).find? (·.1 = k) = some (k, v) := by
  rw [List.find?_append, List.find?_eq_none.mpr (fun e mem => by simpa using first e mem)]
  simp

private theorem compared (k t : event.FlowId) : event.FlowId.Insts.CoreCmpOrd.cmp k t = ok (compare k.val t.val) := by
  simp [event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]

private theorem split_flow {V : Type} (k : event.FlowId) (es : List (event.FlowId × V)) :
    Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok none ∨
    ∃ before w later, Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok (some (before, k, w, later)) ∧
      es = before ++ (k, w) :: later := by
  induction es with
  | nil => exact .inl rfl
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases h : k = t
    · subst h
      exact .inr ⟨[], w, es, by simp [Entries.split, compared], rfl⟩
    · have ne : compare k.val t.val ≠ .eq := fun c => h (UScalar.eq_of_val_eq (compare_eq_iff_eq.mp c))
      rcases ih with look | ⟨before, w', later, look, rfl⟩
      · exact .inl (by simp [Entries.split, compared, ne, look])
      · exact .inr ⟨(t, w) :: before, w', later, by simp [Entries.split, compared, ne, look], rfl⟩

/-- An entry that is lent and written back. -/
theorem lent_aside {V : Type} {m : alloc.collections.btree.map.BTreeMap event.FlowId V alloc.alloc.Global} {o : Option V}
    {back : Option V → alloc.collections.btree.map.BTreeMap event.FlowId V alloc.alloc.Global}
    (lend : alloc.collections.btree.map.BTreeMap.get_mut alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m k = ok (o, back))
    (off : k ≠ flow) : ∀ v, (back v).entries.find? (·.1 = flow) = m.entries.find? (·.1 = flow) := by
  simp only [alloc.collections.btree.map.BTreeMap.get_mut] at lend
  rcases split_flow k m.entries with look | ⟨before, w, later, look, eq⟩
  · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp k m.entries = _ := look
    simp only [look, bind_ok] at lend
    cases same lend
    exact fun _ => rfl
  · have look : Entries.split core.borrow.Borrow.Blanket.borrow event.FlowId.Insts.CoreCmpOrd.cmp k m.entries = _ := look
    simp only [look, bind_ok] at lend
    have lend := same lend
    simp only [Prod.mk.injEq] at lend
    obtain ⟨rfl, rfl⟩ := lend
    intro v
    cases v with
    | none => rfl
    | some v => rw [eq]; exact find_middle off

/-- **A step of a sender with SACK.** -/
theorem sack_aside {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {input : scalar.sack.Input} {step : scalar.sack.Step}
    (run : scalar.sack.step src h pos input = ok (.Ok step, h')) (off : src.flow ≠ flow) :
    Aside flow (scores h.tcp_receivers) (scores h'.tcp_receivers) := by
  have all : Holds (scalar.sack.step src h pos input) fun r => ∀ st, r.1 = .Ok st → Aside flow (scores h.tcp_receivers) (scores r.2.tcp_receivers) := by
    unfold scalar.sack.step
    cases rows : h.tcp_receivers with
    | Plain => simp only [image.TcpReceivers.sack_mut, bind_ok]; unwind <;> (intro st eq; cases eq)
    | WithSack table =>
      simp only [image.TcpReceivers.sack_mut, bind_ok]
      unwind
      all_goals intro st eq
      all_goals first
        | (cases eq; done)
        | exact ⟨congrArg (Option.map Prod.snd) (lent_aside ‹alloc.collections.btree.map.BTreeMap.get_mut _ _ _ _ _ _ = ok _› off _), rfl⟩
  exact all _ run _ rfl

/-- **The start of a sender with BBR.** -/
theorem start_aside {src : BbrProof.Host.Source} {h h' : image.HostState} {pos : Usize} {step : scalar.host.bbr.Step}
    (run : scalar.host.bbr.step src h pos .Start = ok (.Ok step, h')) (off : src.flow ≠ flow) :
    Aside flow (scores h.tcp_receivers) (scores h'.tcp_receivers) := by
  have all : Holds (scalar.host.bbr.step src h pos .Start) fun r => ∀ st, r.1 = .Ok st →
      Aside flow (scores h.tcp_receivers) (scores r.2.tcp_receivers) := by
    unfold scalar.host.bbr.step
    cases rows : h.tcp_receivers with
    | Plain => simp only [image.TcpReceivers.sack_mut, bind_ok]; unwind <;> (intro st eq; cases eq)
    | WithSack table =>
      simp only [image.TcpReceivers.sack_mut, bind_ok]
      unwind
      all_goals intro st eq
      all_goals first
        | (cases eq; done)
        | exact ⟨congrArg (Option.map Prod.snd) (lent_aside ‹alloc.collections.btree.map.BTreeMap.get_mut _ _ _ _ table.senders _ = ok _› off _), by
            simp only [rowOf, scores, Option.bind_some, ‹table.bbr = some _›, Option.map_some, Option.getD_some]
            exact congrArg (Option.map Prod.snd) (lent_aside ‹alloc.collections.btree.map.BTreeMap.get_mut _ _ _ _ (image.BbrHost.senders _) _ = ok _› off _)⟩
  exact all _ run _ rfl

/-- **A step of a sender with BBR.** -/
theorem bbr_aside {src : BbrProof.Host.Source} {host host' : image.HostState} {pos : Usize} {a o : BbrProof.Host.Rows} {old live arrivals completed step out}
    (W : BbrCall.Went src host pos a old live arrivals completed step host' o out) (off : src.flow ≠ flow) :
    Aside flow (scores host.tcp_receivers) (scores host'.tcp_receivers) := by
  obtain ⟨t, bbr, entries⟩ := W.rows.bbr
  rw [W.left.frame, W.rows.mode]
  constructor
  · change ((a.boards.1 ++ (src.flow, o.board) :: a.boards.2).find? _).map _ = (a.table.senders.entries.find? _).map _
    rw [W.rows.senders]
    exact congrArg _ (find_middle off)
  · simp only [rowOf, scores, Option.bind_some, bbr, Option.map_some, Option.getD_some, entries]
    exact congrArg _ (find_middle off)

/-- The rows of the step are those of its flow. -/
theorem at_rows {src : BbrProof.Host.Source} {host : image.HostState} {pos : Usize} {a : BbrProof.Host.Rows} (w : BbrProof.Host.At src host pos a) :
    boardOf (scores host.tcp_receivers) src.flow = some a.board ∧ rowOf (scores host.tcp_receivers) src.flow = some a.row := by
  obtain ⟨t, bbr, entries⟩ := w.bbr
  rw [w.mode]
  constructor
  · change (a.table.senders.entries.find? _).map _ = _
    rw [w.senders, find_own w.boards]; rfl
  · simp only [rowOf, scores, Option.bind_some, bbr, Option.map_some, Option.getD_some, entries]
    rw [find_own w.rows]; rfl

end DispatchProof.OnSpec.Bbr
