import Proof.Dispatch.HostState

/-! # Does a flow have a SACK row at its host?

`sack_endpoint` reads the two tables of SACK endpoints of one host, by flow. Its answer selects the handler of a TCP packet. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

private theorem slice_read {v : alloc.vec.Vec image.HostState} {slot : Usize} {s : image.HostState}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice image.HostState)
      (alloc.vec.Vec.deref v) slot = ok (some s)) : v.val[slot.val]? = some s := by
  simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    alloc.vec.Vec.deref] using run

/-- `host_state` reads the row of the host. -/
theorem state_read {x : Rust} {node : image.NodeDescriptor} {s : image.HostState} (whole : x.local_node = none)
    (run : scalar.TransitionState.host_state x node = ok (.Ok s)) :
    (states x.hosts)[node.state_slot.val]? = some s := by
  unfold scalar.TransitionState.host_state at run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨o, read, run⟩ := bound run
  cases o with
  | none => simp [core.option.Option.ok_or] at run
  | some t =>
  have : t = s := by simpa [core.option.Option.ok_or] using run
  subst this
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  have zero : ∀ {k : Usize}, k = 0#usize → k.val = 0 := fun h => by rw [h]; rfl
  rw [← at']
  unfold scalar.HostStore.state at read
  cases store : x.hosts with
  | Empty => rw [store] at read; simp at read
  | Local e =>
    rw [store] at read; dsimp only at read; split at read
    · rename_i h; cases same read; rw [zero h]; rfl
    · simp at read
  | Table t => rw [store] at read; exact slice_read read
  | LocalSwift e =>
    rw [store] at read; dsimp only at read; split at read
    · rename_i h; cases same read; rw [zero h]; rfl
    · simp at read
  | TableSwift t => rw [store] at read; exact slice_read read

private abbrev lookup {T : Type} (rows : alloc.collections.btree.map.BTreeMap event.FlowId T alloc.alloc.Global) (flow : event.FlowId) :
    Result (Option T) :=
  alloc.collections.btree.map.BTreeMap.get alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.FlowId)
    event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd rows flow

/-- What `sack_endpoint` asks of the tables of the host. -/
def asksRow (table : image.TcpReceivers) (flow : event.FlowId) (sender : Bool) : Result Bool :=
  match table with
  | .Plain _ => ok false
  | .WithSack rows => if sender then do let o ← lookup rows.senders flow; ok o.isSome else do let o ← lookup rows.receivers flow; ok o.isSome

/-- **The flow has a SACK row at this host**, as its sender or as its receiver. -/
def sacked (table : image.TcpReceivers) (flow : event.FlowId) (sender : Bool) : Bool :=
  match (asksRow table flow sender).match with
  | .ok b => b
  | _ => false

/-- The replies in flight are not read. -/
@[simp] theorem sacked_withoutOptions (table : image.TcpReceivers) (flow : event.FlowId) (sender : Bool) :
    sacked (withoutOptions table) flow sender = sacked table flow sender := by cases table <;> rfl

/-- What a host keeps of its TCP senders beside their generators: the scoreboards, and the rows of those with BBR. -/
structure SenderTables where
  senders : alloc.collections.btree.map.BTreeMap event.FlowId sack.SackSender alloc.alloc.Global
  bbr : Option image.BbrHost

/-- The tables of a host without SACK are absent. -/
abbrev Scores := Option SenderTables

/-- The rows of the senders in the side tables of a host. -/
def scores : image.TcpReceivers → Scores
  | .Plain _ => none
  | .WithSack table => some ⟨table.senders, table.bbr⟩

/-- Side tables that hold these rows and nothing else. -/
def scored : Scores → image.TcpReceivers
  | none => .Plain (Slice.from [] (by scalar_tac))
  | some t => .WithSack { rows := Slice.from [] (by scalar_tac), senders := t.senders, receivers := ⟨[]⟩, live := ⟨[]⟩, bbr := t.bbr }

/-- The side tables of a host with other rows of the senders. -/
def rescored (o : Scores) : image.TcpReceivers → image.TcpReceivers
  | .Plain rows => .Plain rows
  | .WithSack table => .WithSack { table with
      senders := (o.map (·.senders)).getD table.senders
      bbr := (o.map (·.bbr)).getD table.bbr }

/-- The senders with BBR and the packets of their departure events. No call changes them. -/
def tickersOf (o : Scores) : List (event.FlowId × event.PayloadId) :=
  (((o.bind (·.bbr)).map fun host => host.senders.entries.map fun e => (e.1, e.2.token))).getD []

/-- The flow is a sender with BBR. -/
def WithBbr (o : Scores) (flow : event.FlowId) : Prop := ∃ e ∈ tickersOf o, e.1 = flow

@[simp] theorem scores_scored (o : Scores) : scores (scored o) = o := by cases o <;> rfl

@[simp] theorem rescored_self (table : image.TcpReceivers) : rescored (scores table) table = table := by cases table <;> rfl

@[simp] theorem scores_withoutOptions (table : image.TcpReceivers) : scores (withoutOptions table) = scores table := by cases table <;> rfl

/-- The step of a sender leaves the options of the replies. -/
theorem withoutOptions_rescored (o : Scores) (table : image.TcpReceivers) :
    withoutOptions (rescored o table) = rescored o (withoutOptions table) := by cases table <;> rfl

@[simp] theorem tcpRows_rescored (o : Scores) (table : image.TcpReceivers) : tcpRows (rescored o table) = tcpRows table := by cases table <;> rfl

theorem optionsOf_rescored (o : Scores) (table : image.TcpReceivers) : optionsOf (rescored o table) = optionsOf table := by cases table <;> rfl

/-- Whether a flow has a scoreboard depends on the scoreboards only. -/
@[simp] theorem sacked_scored (table : image.TcpReceivers) (flow : event.FlowId) :
    sacked (scored (scores table)) flow true = sacked table flow true := by cases table <;> rfl

/-- The probe of the shipped code gives this row. -/
theorem sacked_probe {x : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {sender hit : Bool} {s : image.HostState}
    (whole : x.local_node = none) (host : (states x.hosts)[node.state_slot.val]? = some s)
    (run : scalar.sack.TransitionState.sack_endpoint x node flow sender = ok (.Ok hit)) : sacked s.tcp_receivers flow sender = hit := by
  unfold scalar.sack.TransitionState.sack_endpoint at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err _ => cases same run
  | Ok h =>
  have here := state_read whole read
  obtain rfl := Option.some.inj (here.symm.trans host)
  unfold sacked
  have asks : asksRow h.tcp_receivers flow sender = ok hit := by
    unfold asksRow
    cases table : h.tcp_receivers with
    | Plain rows => simp only [table, image.TcpReceivers.sack, bind_ok] at run; cases same run; rfl
    | WithSack rows =>
      simp only [table, image.TcpReceivers.sack, bind_ok] at run
      cases sender
      · obtain ⟨o, got, run⟩ := bound run
        cases same run
        simp only [Bool.false_eq_true, ite_false]; rw [show lookup rows.receivers flow = ok o from got, bind_ok]; rfl
      · obtain ⟨o, got, run⟩ := bound run
        cases same run
        simp only [ite_true]; rw [show lookup rows.senders flow = ok o from got, bind_ok]; rfl
  rw [asks]; rfl

end DispatchProof.HostArm
