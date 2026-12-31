import Proof.Local.Handover

/-! # The serial state without the reply rows that are on their way

The serial engine moves TCP SACK blocks or a Falcon bitmap to the next LP within the call that starts its transmission. A worker sends them with
the event, and the owner of the next LP puts them into its table when it merges the messages. So during a round some rows are on their way:
`Owing R g k` says that `k` is the serial state `g` without these rows `R`. This is the same idea as `Ahead` for the telemetry of a run with HPCC. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (states layout)
open DispatchProof.SwitchArm (ReplyTable replyIn)

/-- The rows on their way to one LP, by the number of the packet. -/
abbrev Rows := Nat → Option image.SackReply

/-- At hosts TCP and Falcon have independent reply tables. Switches share a table. -/
abbrev ReplyDebts := Bool → Rows

structure Owed where
  host : Nat → ReplyDebts
  port : Nat → Rows

def Owed.none : Owed := ⟨fun _ _ _ => .none, fun _ _ => .none⟩

/-- A host uses the packet kind when reading a row and its tag when writing it. -/
def Owed.table (R : Owed) (t : Node) (bitmap : Bool) : Rows := match t.kind with
  | .Host => R.host (home t).val bitmap
  | .Switch => R.port (home t).val

/-- For a queued packet whose kind is not known yet, check both tables. -/
def Owed.at (R : Owed) (t : Node) : Rows := match t.kind with
  | .Host => fun p => (R.host (home t).val false p).or (R.host (home t).val true p)
  | .Switch => R.port (home t).val

theorem Owed.clear {R : Owed} {t : Node} {p : Nat} (empty : R.at t p = .none) (bitmap : Bool) :
    R.table t bitmap p = .none := by
  cases kind : t.kind <;> simp only [Owed.at, Owed.table, kind] at empty ⊢
  · cases a : R.host (home t).val false p <;> rw [a] at empty
    · cases bitmap <;> assumption
    · cases empty
  · exact empty

def Owed.set (R : Owed) (t : Node) (bitmap : Bool) (q : Nat) (v : Option image.SackReply) : Owed := match t.kind with
  | .Host => { R with host := fun i b p => if i = (home t).val ∧ b = bitmap ∧ p = q then v else R.host i b p }
  | .Switch => { R with port := fun i p => if i = (home t).val ∧ p = q then v else R.port i p }

abbrev Owed.add (R : Owed) (t : Node) (q : Nat) (row : image.SackReply) : Owed :=
  R.set t (HostArm.SackTable.tagged row) q (some row)
abbrev Owed.drop (R : Owed) (t : Node) (q : Nat) (row : image.SackReply) : Owed :=
  R.set t (HostArm.SackTable.tagged row) q .none

/-- The table without the rows `F`. -/
def lessRows (F : Rows) (t : ReplyTable) : ReplyTable := ⟨t.entries.filter fun e => (F e.1.val).isNone⟩

/-- The receivers of a host without the rows `F`. -/
def lessReceivers (F : Rows) : image.TcpReceivers → image.TcpReceivers
  | .Plain l => .Plain l
  | .WithSack h => .WithSack { h with live := lessRows F h.live }

def lessFalcon (F : Rows) (e : image.FalconHost) : image.FalconHost := { e with live := lessRows F e.live }

def lessSwift (F : Rows) (rs : image.SwiftHostReceivers) : image.SwiftHostReceivers :=
  { rs with falcon := rs.falcon.map (lessFalcon F) }

def lessEnds (F : Rows) (rs : Option image.SwiftHostReceivers) := rs.map (lessSwift F)

def lessHost (F : ReplyDebts) (s : image.HostState) : image.HostState :=
  { s with tcp_receivers := lessReceivers (F false) s.tcp_receivers, swift_receivers := lessEnds (F true) s.swift_receivers }

/-- The control of a port without the rows `F`. -/
def lessControl (F : Rows) : Option image.SwitchLinkControl → Option image.SwitchLinkControl
  | some (.Sack p) => some (.Sack { p with live := lessRows F p.live })
  | c => c

/-- The rows of a host, and of the port of a switch. -/
def hostRows (s : image.HostState) (bitmap : Bool) : ReplyTable :=
  if bitmap then HostArm.bitmapsOf s.swift_receivers else HostArm.optionsOf s.tcp_receivers
def portRows (q : image.SwitchQueueState) : ReplyTable := SwitchArm.optionsOf q.pfc

/-- A table is in the order of the packets, and it has each row that is on its way to it. -/
structure Holding (F : Rows) (t : ReplyTable) : Prop where
  sorted : t.entries.Pairwise fun a b => a.1.val < b.1.val
  has : ∀ p r, F p = some r → replyIn t p = some r

/-- **`k` is `g` without the rows that are on their way**, and the tables of `g` have these rows. The first port of a switch has its table. -/
structure Owing (R : Owed) (g k : State) : Prop where
  /-- The filter uses the image slot. A local state would address its LP at zero instead. -/
  whole : g.local_node = none
  rest : k = { g with hosts := k.hosts, switch_states := k.switch_states }
  hosts : states k.hosts = (states g.hosts).mapIdx fun i s => lessHost (R.host i) s
  laid : layout k.hosts = layout g.hosts
  size : k.switch_states.val.length = g.switch_states.val.length
  ports : ∀ (i : Nat) s s', g.switch_states.val[i]? = some s → k.switch_states.val[i]? = some s' → ∃ v, s' = { s with queues := v } ∧
    v.val = s.queues.val.mapIdx fun c q => { q with pfc := if c = 0 then lessControl (R.port i) q.pfc else q.pfc }
  hostHas : ∀ (i : Nat) s, (states g.hosts)[i]? = some s → ∀ b, Holding (R.host i b) (hostRows s b)
  portHas : ∀ (i : Nat) (s : image.SwitchState) q, g.switch_states.val[i]? = some s → s.queues.val[0]? = some q → Holding (R.port i) (portRows q)

/-- **No row that the call reads is on its way**: that of the packet that arrives, or that of a packet that waits and may start now. A packet that a host builds
    when its transmitter is due is not in the packet table before. -/
def Undue (R : Owed) (n : Node) (g : State) (p : event.PayloadId) : model.TransitionHandler → Prop
  | .HostTxReady => (∀ s, (states g.hosts)[(home n).val]? = some s → ∀ q ∈ s.queue.contents, R.at n q.val = none) ∧
      ∀ q, DispatchProof.SwitchArm.packets g q = none → R.at n q = none
  | .SwitchTxReady => ∀ s, vec g.switch_states (home n).val = some s → ∀ q ∈ lined s, R.at n q = none
  | .HostRemoteArrival => ∀ b, R.host (home n).val b p.val = none
  | .SwitchRemoteArrival => R.port (home n).val p.val = none
  | _ => True

/-! ## A state without rows on their way -/

theorem rows_none (t : ReplyTable) : lessRows (fun _ => none) t = t := by simp [lessRows]
theorem receivers_none (r : image.TcpReceivers) : lessReceivers (fun _ => none) r = r := by cases r <;> simp [lessReceivers, rows_none]
theorem ends_none (r : Option image.SwiftHostReceivers) : lessEnds (fun _ => none) r = r := by
  rcases r with _ | ⟨_, _ | _⟩ <;> simp [lessEnds, lessSwift, lessFalcon, rows_none]

theorem control_whole (c : Option image.SwitchLinkControl) : lessControl (fun _ => none) c = c := by
  rcases c with _ | c
  · rfl
  · cases c <;> simp [lessControl, rows_none]

/-! ## What the rows do not touch -/

theorem Relinked.less (F : Rows) (c : Option image.SwitchLinkControl) : Relinked c (lessControl F c) := by
  rcases c with _ | c
  · exact .inl rfl
  · cases c with
    | Sack p => exact .inr ⟨p, _, rfl, rfl⟩
    | _ => exact .inl rfl

theorem less_host (F : ReplyDebts) (s : image.HostState) : ∃ t, lessHost F s = reblock s t := by
  refine ⟨(lessReceivers (F false) s.tcp_receivers, some (lessRows (F true) (HostArm.bitmapsOf s.swift_receivers))), ?_⟩
  unfold reblock lessHost lessEnds
  rcases s.swift_receivers with _ | ⟨_, _ | _⟩ <;> rfl

variable {R : Owed} {g k : State}

/-- The two states differ in tables of blocks only. -/
theorem Owing.rowed (O : Owing R g k) : Rowed g k where
  rest := O.rest
  rows := fun j s' h => by
    rw [O.hosts, List.getElem?_mapIdx] at h
    obtain ⟨s, here, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨t, eq⟩ := less_host (R.host j) s
    exact ⟨s, t, here, eq⟩
  many := by rw [O.hosts, List.length_mapIdx]
  laid := O.laid
  size := O.size
  ports := fun j s' h => by
    obtain ⟨s, here⟩ : ∃ s, g.switch_states.val[j]? = some s := ⟨_, List.getElem?_eq_getElem (O.size ▸ (List.getElem?_eq_some_iff.mp h).1)⟩
    obtain ⟨v, rfl, eq⟩ := O.ports j s s' here h
    refine ⟨s, here, rfl, by dsimp only; rw [eq, List.length_mapIdx], fun q u' h => ?_⟩
    dsimp only at h
    rw [eq, List.getElem?_mapIdx] at h
    obtain ⟨u, there, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨u, _, there, rfl, ?_⟩
    split
    · exact .less (R.port j) u.pfc
    · exact .inl rfl

/-- Strict key order in the host tables and in the first queue of each switch. -/
structure RowsSorted (g : State) : Prop where
  hosts : ∀ (i : Nat) s, (states g.hosts)[i]? = some s →
    ∀ b, (hostRows s b).entries.Pairwise (·.1.val < ·.1.val)
  ports : ∀ (i : Nat) (s : image.SwitchState) q, g.switch_states.val[i]? = some s →
    s.queues.val[0]? = some q → (portRows q).entries.Pairwise (·.1.val < ·.1.val)

theorem Owing.sorted (O : Owing R g k) : RowsSorted g :=
  ⟨fun i s h b => (O.hostHas i s h b).sorted, fun i s q h e => (O.portHas i s q h e).sorted⟩

theorem Owing.hostAt (O : Owing R g k) {i : Nat} {s} (h : (states g.hosts)[i]? = some s) :
    (states k.hosts)[i]? = some (lessHost (R.host i) s) := by
  rw [O.hosts, List.getElem?_mapIdx, h]; rfl

theorem Owing.switchAt (O : Owing R g k) {i : Nat} {s} (h : g.switch_states.val[i]? = some s) :
    ∃ v, k.switch_states.val[i]? = some { s with queues := v } ∧
      v.val = s.queues.val.mapIdx fun c q => { q with pfc := if c = 0 then lessControl (R.port i) q.pfc else q.pfc } := by
  have inside := (List.getElem?_eq_some_iff.mp h).1
  have there := List.getElem?_eq_getElem (l := k.switch_states.val) (i := i) (by rw [O.size]; exact inside)
  obtain ⟨v, eq, rows⟩ := O.ports i _ _ h there
  exact ⟨v, eq ▸ there, rows⟩

/-- The filter determines the entire state, including the layout of a Swift store. -/
theorem Owing.unique {l} (O : Owing R g k) (P : Owing R g l) : k = l := by
  have hs := store_same (O.laid.trans P.laid.symm) (O.hosts.trans P.hosts.symm)
  have ss : k.switch_states = l.switch_states := by
    apply alloc.vec.Vec.ext
    apply List.ext_getElem?
    intro i
    cases h : g.switch_states.val[i]? with
    | none =>
      have out := List.getElem?_eq_none_iff.mp h
      rw [List.getElem?_eq_none (by rw [O.size]; exact out), List.getElem?_eq_none (by rw [P.size]; exact out)]
    | some s =>
      obtain ⟨v, a, x⟩ := O.switchAt h
      obtain ⟨w, b, y⟩ := P.switchAt h
      rw [a, b, alloc.vec.Vec.ext v w (x.trans y.symm)]
  rw [O.rest, P.rest, hs, ss]

/-- At the start of a round no row is in flight. -/
theorem Owing.start (sorted : RowsSorted g) (whole : g.local_node = none) : Owing .none g g := by
  refine ⟨whole, rfl, ?_, rfl, rfl, fun i s s' h h' => ?_,
    fun i s h b => ⟨sorted.hosts i s h b, nofun⟩, fun i s q h e => ⟨sorted.ports i s q h e, nofun⟩⟩
  · exact (List.mapIdx_eq_iff.mpr fun i => by simp [Owed.none, lessHost, receivers_none, ends_none]).symm
  · cases h.symm.trans h'
    exact ⟨s.queues, rfl, (List.mapIdx_eq_iff.mpr fun i => by simp [Owed.none, control_whole]).symm⟩

/-- After the last delivery the state is exactly the serial state. -/
theorem Owing.over (O : Owing Owed.none g k) : k = g := O.unique (.start O.sorted O.whole)

theorem Owing.none (O : Owing .none g k) : k = g := O.over

end LocalProof
