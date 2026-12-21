import Proof.Broadcast.Capture

/-!
Each first send waits on the timer at the physical root. The terminal
timer has no local send to acknowledge. Its two witnesses are the actual
last deliveries, each to host 3 and together covering all the bytes.
-/

namespace BroadcastWitness

open BroadcastSpec

def roles (rows : List Row) (ids : List Nat) :=
  ids.mapM fun i => rows[i]?.map RecursiveWitness.Row.role

def Starts (rows : List Row) : Prop :=
  ∀ e ∈ edges p, e.wait p = none →
    ∃ raw, rows[flowId p e]? = some raw ∧ raw.flow[1]? = some 1 ∧ raw.acks = [8] ∧
      raw.inbound = [] ∧ raw.progress = [0,0,0,0] ∧ roles rows raw.acks = some [[1,0,1,0,2000]]

theorem entry_timer_roles : Starts captured.rows := by
  intro e he hw
  have root : e.rank = p.root := received_none.mp hw
  refine ⟨_,table e he,?_⟩
  simp only [sent,transfer,waits,hw,root]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def Ends (rows : List Row) : Prop :=
  ∃ raw, rows[9]? = some raw ∧ raw.role = [1,1,1,0,1000] ∧ raw.flow[1]? = some 3 ∧
    raw.acks = [] ∧ raw.inbound = [0,6] ∧ raw.progress = [5003,0,0,0] ∧
    roles rows raw.inbound = some ((receipts p 1).map (fun e => (sent p hosts enter e).role)) ∧
    ∀ e ∈ receipts p 1, e ∈ edges p ∧ e.target p = 1 ∧ e.step = p.ranks - 1 ∧
      (rows[flowId p e]?.map (·.flow[2]?)) = some (some 3)

theorem exit_timer_roles : Ends captured.rows := by
  refine ⟨_,out_table 0 3 rfl,?_⟩
  decide +kernel

structure TimerRoles (x : Capture) : Prop where
  initial : Starts x.rows
  terminal : Ends x.rows

theorem timer_roles : TimerRoles captured := ⟨entry_timer_roles,exit_timer_roles⟩

end BroadcastWitness
