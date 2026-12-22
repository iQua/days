import Proof.Nvls.Capture

/-!
Check the complete set of release times, including the host timers before
and after the NVLS group. A local acknowledgement takes the sender lead,
while a receipt also traverses its reserved directed lane.
-/

namespace NvlsWitness

open NvlsSpec

def roles (rows : List Row) (ids : List Nat) :=
  ids.mapM fun i => rows[i]?.map RecursiveWitness.Row.role

def Starts (rows : List Row) : Prop :=
  ∀ e ∈ p.actions, e.entry = true →
    let h := hosts.getD (e.source p) 0
    (rows[flowId p e]?.map fun x => (x.flow[1]?, x.acks, roles rows x.acks)) =
      some (some h,[28+h],some [[1,0,4,h,2000]])

theorem entry_timer_roles : Starts captured.rows := by
  unfold Starts
  decide +kernel

def Heads (rows : List Row) : Prop :=
  ∀ j ∈ List.range p.stripes,
    let timer := flowId p (.reduce j)
    rows[timer]?.map (·.role) = some [1,timerId 0 j,1,0,p.duration a j] ∧
    rows[timer]?.map (·.inbound) = some ((p.inputs j).map (flowId p)) ∧
    rows[timer]?.map (·.progress) = some [(p.ranks - 1)*(p.range j).2,0,0,0] ∧
    rows[timer]?.bind (fun x => roles rows x.inbound) = some ((p.inputs j).map (role p a)) ∧
    ∀ e ∈ p.returns j, (rows[flowId p e]?.map fun x => (x.acks,x.inbound,x.progress)) =
      some ([timer],[],[0,0,0,0])

theorem head_timer_roles : Heads captured.rows := by
  simp only [Heads]
  decide +kernel

def Ends (rows : List Row) : Prop :=
  ∀ h ∈ timerHosts,
    let r := hosts.idxOf h
    rows[32+h]?.map (·.role) = some [1,1,4,h,1000] ∧
    rows[32+h]?.bind (·.flow[1]?) = some h ∧
    rows[32+h]?.bind (fun x => roles rows x.acks) = some ((p.sends r).map (role p a)) ∧
    rows[32+h]?.bind (fun x => roles rows x.inbound) = some ((p.receipts r).map (role p a)) ∧
    rows[32+h]?.map (·.progress) = some [payload p (p.receipts r),0,0,0]

theorem exit_timer_roles : Ends captured.rows := by
  simp only [Ends]
  decide +kernel

def service (e : Action) := a.service (p.range e.index).2

def launch (e : Action) : Nat :=
  match e with
  | .send .. => 2000
  | .reduce _ => 2000 + service e
  | .deliver j _ => 2000 + service e + p.duration a j

def exitTime (h : Nat) : Nat :=
  let r := hosts.idxOf h
  let localTimes := (p.sends r).map fun e =>
    launch e + (service e - lane p a (e.source p) (e.target p))
  let inbound := (p.receipts r).map fun e => launch e + service e
  (localTimes ++ inbound).foldl max 0

/-- The four root timers are active at construction. They do not have
a release row in the progress CSV. -/
def activations : List (Nat × Nat) :=
  p.actions.map (fun e => (flowId p e, launch e)) ++
    timerHosts.map (fun h => (32+h, exitTime h))

def Timing (ts : List (Nat × Nat)) : Prop :=
  ts.length = 32 ∧
  (∀ e ∈ p.actions, ts.lookup (flowId p e) = some (launch e)) ∧
  (∀ j ∈ List.range p.stripes,
    let ready := launch (.reduce j) + p.duration a j
    p.ready a j 2000 ((p.inputs j).map fun e => launch e + service e) = some ready ∧
    ∀ e ∈ p.returns j, ts.lookup (flowId p e) = some ready ∧
      p.arrival a j ready = some (launch e + service e)) ∧
  ∀ h ∈ timerHosts, ts.lookup (32+h) = some (exitTime h) ∧ exitTime h = 3022

theorem activation_times : Timing activations := by
  unfold Timing
  decide +kernel

structure TimerRoles (x : Capture) (ts : List (Nat × Nat)) : Prop where
  initial : Starts x.rows
  reduction : Heads x.rows
  terminal : Ends x.rows
  timing : Timing ts

theorem timer_roles : TimerRoles captured activations :=
  ⟨entry_timer_roles,head_timer_roles,exit_timer_roles,activation_times⟩

end NvlsWitness
