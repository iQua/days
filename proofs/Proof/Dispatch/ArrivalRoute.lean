import Proof.Dispatch.CompletionArm
import Proof.Dispatch.Facts
import Proof.Dispatch.HostChoice

/-! # The two early exits of a host arrival

An arrival can finish at the selective RoCE check, then at the SACK check after
the flow lookup. Otherwise the same packet reaches the ordinary kind switch. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

abbrev ArrivalResult (α : Type) :=
  Result (core.result.Result α scalar.ExecutionError × Rust × Children)

/-- Invert a read followed by the Rust `?` operator without reducing its continuation. -/
macro "arrival_read " value:ident read:ident " at " run:ident : tactic => `(tactic| (
  obtain ⟨r, $read:ident, $run:ident⟩ := Completion.bound $run
  rcases r with $value:ident | _
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $run:ident
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at $run:ident))

/-- A successful early exit, or the state and children passed to the next check. -/
theorem probe {enabled : Bool} {test : ArrivalResult Bool} {x y : Rust} {blank out : Children}
    {next : Rust → Children → ArrivalResult Unit}
    (run : (if enabled then do
      let (r, w, mid) ← test
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue hit =>
        if hit then ok (.Ok (), w, mid) else next w mid
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame scalar.ExecutionError) residual
        ok (err, w, mid)
      else next x blank) = ok (.Ok (), y, out)) :
    (enabled = true ∧ test = ok (.Ok true, y, out)) ∨
    ∃ w mid, ((enabled = false ∧ w = x ∧ mid = blank) ∨
      (enabled = true ∧ test = ok (.Ok false, w, mid))) ∧ next w mid = ok (.Ok (), y, out) := by
  cases enabled
  · exact .inr ⟨x, blank, .inl ⟨rfl, rfl, rfl⟩, run⟩
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨r, w, mid⟩, call, run⟩ := bound run
  rcases r with (_|_) | err <;>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true,
      ite_false, ite_true] at run
  · exact .inr ⟨w, mid, .inr ⟨rfl, call⟩, run⟩
  · have eq : (w, mid) = (y, out) := congrArg Prod.snd (same run)
    cases eq
    exact .inl ⟨rfl, call⟩
  · simp at run

/-- When a kind is outside a check, bypassing that check changes neither output. -/
theorem bypass {enabled : Bool} {test : ArrivalResult Bool} {x w : Rust} {blank mid : Children}
    (passed : (enabled = false ∧ w = x ∧ mid = blank) ∨
      (enabled = true ∧ test = ok (.Ok false, w, mid)))
    (off : enabled = true → test = ok (.Ok false, x, blank)) : w = x ∧ mid = blank := by
  rcases passed with ⟨_, eq⟩ | ⟨on, run⟩
  · exact eq
  · simpa using run.symm.trans (off on)

/-- The two kinds of ACK consult the sender. Only data consults the receiver. -/
def sackRole : image.PacketKind → Option Bool
  | .TcpData _ => some false
  | .TcpAck _ | .TcpSackAck _ => some true
  | _ => none

/-- Only the packets of TCP can end at the SACK check. -/
theorem unsacked {SPRAY : Bool} {x : Rust} {node : image.NodeDescriptor} {a : Raw} {p : image.PacketDescriptor} {blank : Children}
    (kind : sackRole p.kind = none) :
    scalar.host.TransitionState.try_sack_arrival SPRAY x node a p blank = ok (.Ok false, x, blank) := by
  unfold scalar.host.TransitionState.try_sack_arrival
  cases tag : p.kind <;> rw [tag] at kind <;> first | rfl | cases kind

/-- The kinds that the check of selective RoCE handles. Go-back-N data passes it after a lookup of the receiver. -/
def selectiveKind : image.PacketKind → Bool
  | .RoceSelectiveAck _ | .RoceNsccAck _ | .RoceSelectiveNack _ | .RoceTrimmed _ | .RoceData _ => true
  | _ => false

theorem unselected {SPRAY : Bool} {x : Rust} {node : image.NodeDescriptor} {a : Raw} {p : image.PacketDescriptor} {blank : Children}
    (kind : selectiveKind p.kind = false) :
    scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY x node a p blank = ok (.Ok false, x, blank) := by
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective
  cases tag : p.kind <;> rw [tag] at kind <;> first | rfl | cases kind

/-- The operator `?` returns an error. -/
theorem residual_error {α : Type} {x : core.result.Result Never scalar.ExecutionError} {r : core.result.Result α scalar.ExecutionError}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame scalar.ExecutionError) x = ok r) {a : α} : r ≠ .Ok a := by
  rintro rfl
  cases x with
  | Ok n => cases n
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run

private theorem miss_step {α : Type} {m : Result α} {f : α → ArrivalResult Bool}
    {v : core.result.Result Bool scalar.ExecutionError × Rust × Children} {x : Rust}
    (call : Std.bind m f = ok v)
    (next : ∀ a, m = ok a → f a = ok v → v.1 = .Ok false → v.2.1 = x) :
    v.1 = .Ok false → v.2.1 = x := by
  obtain ⟨a, read, rest⟩ := bound call
  exact next a read rest

/-- A selective RoCE call that passes a packet on leaves the state unchanged. -/
theorem selective_miss (SPRAY : Bool) (self : Rust) (node : image.NodeDescriptor) (parent : Raw)
    (packet : image.PacketDescriptor) (children : alloc.vec.Vec event.Event) :
    ∀ a, scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY self node parent packet children = ok a →
      a.1 = .Ok false → a.2.1 = self := by
  intro a call
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at call
  repeat' first
    | (refine miss_step call ?_; intro b run call)
    | (cases same call; done)
    | split at call
    | dsimp only [uncurry] at call
  all_goals cases same call
  all_goals first
    | exact fun _ => rfl
    | exact fun is => (residual_error run is).elim
    | (intro is; simp at is)

/-- A driver can omit the SACK probe when the host has no table. The selective RoCE
    check runs first and either completes the call or preserves the host. -/
theorem arrival_enabled {HPCC SPRAY PORTS : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (off : PORTS = false → scalar.sack.TransitionState.sack_host x node = ok (.Ok false))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY PORTS x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_remote_arrival HPCC SPRAY true x node a blank = ok (.Ok (), y, out) := by
  cases PORTS with
  | true => exact run
  | false =>
  unfold scalar.host.TransitionState.host_remote_arrival at run ⊢
  obtain ⟨r, read, run⟩ := bound run
  rw [read, bind_ok]
  rcases r with packet | err <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
  swap
  · exact run
  by_cases sel : x.has_selective_roce = true
  case' pos =>
    rw [ite_eq_left sel] at run ⊢
    obtain ⟨⟨r, w, mid⟩, test, run⟩ := bound run
    rw [test, bind_ok]
    rcases r with (_ | _) | err <;>
      simp only [uncurry, bind_ok, Bool.false_eq_true, ↓reduceIte] at run ⊢
    case' _ =>
      have same : w = x := selective_miss _ _ _ _ _ _ _ test rfl
      subst w
    all_goals try exact run
  case' neg => rw [ite_eq_right sel] at run ⊢
  all_goals
    obtain ⟨flow, lookup, run⟩ := bound run
    rw [lookup, bind_ok]
    rcases flow with flow | err <;>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, off rfl] at run ⊢ <;>
      exact run

/-- A node that dispatches to the host arm has a slot in the synchronized state. -/
theorem arrival_slot {sentBits : SentBits} {image : SimulationImage (family (Role Kept))}
    {good : SwitchArm.Kept → Prop} {course : Course} {reached : Reached Kept} {x : Rust} {before}
    {n : RustTime.image.NodeDescriptor} {a : Raw}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before)
    (mem : descriptor n ∈ image.nodes) (role : handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind)) :
    ∃ s, (states x.hosts)[n.state_slot.val]? = some s := by
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have row := sync.arena _ mem
  have some' : (((hostStorage sentBits).rows x (descriptor n).kind).map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)))[n.state_slot.val]? ≠ none := fun none' => by
    rw [show (((hostStorage sentBits).rows x (descriptor n).kind).map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)))[n.state_slot.val]? = some _ from row] at none'
    cases none'
  rw [kindN] at some'
  change ((hosts sentBits x).map _)[n.state_slot.val]? ≠ none at some'
  cases here : (states x.hosts)[n.state_slot.val]? with
  | some s => exact ⟨s, rfl⟩
  | none =>
    have gone : (hosts sentBits x)[n.state_slot.val]? = none := by rw [hosts, List.getElem?_mapIdx, here]; rfl
    exact absurd ((List.getElem?_map ..).trans (congrArg (Option.map _) gone)) some'

/-- The enabled arrival proof applies to a reachable host at either setting.
    The raw dispatcher still takes the exact flag selected for this image. -/
def ArrivalRoutes {A Y : Type} (d : Driver A Rust Y) (HPCC SPRAY : Bool) (reached : Reached Kept) : Prop :=
  ∀ {sentBits : SentBits} {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop}
    {course : Course} {x before n} {a : Raw} {old y out},
    Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before →
    descriptor n ∈ image.nodes → handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind) →
    d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), y, out) →
    ∃ blank, blank.val = [] ∧ scalar.host.TransitionState.host_remote_arrival HPCC SPRAY true x n a blank = ok (.Ok (), y, out)

/-- A real host on the plain path has a readable row with no SACK table. -/
theorem Still.sack_host_off {net : image.SimulationImage} {x : Rust} {n : image.NodeDescriptor} {s : image.HostState}
    (still : Still net x) (whole : x.local_node = none)
    (off : ∀ h ∈ net.host_states.val, (scores h.tcp_receivers).isSome = false)
    (slot : (states x.hosts)[n.state_slot.val]? = some s) : scalar.sack.TransitionState.sack_host x n = ok (.Ok false) := by
  have absent := still.plain_host off (List.mem_of_getElem? slot)
  have read : scalar.TransitionState.host_state x n = ok (.Ok s) := by
    have form := still.form
    simp only [scalar.TransitionState.host_state, scalar.TransitionState.local_state_slot, scalar.state_slot, whole,
      lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases store : x.hosts <;> rw [store] at slot form <;> try cases form
    all_goals
      simp only [states] at slot
      simp [scalar.HostStore.state, core.slice.Slice.get, core.slice.index.Usize.get,
        alloc.vec.Vec.deref, slot, core.option.Option.ok_or]
  unfold scalar.sack.TransitionState.sack_host
  simp only [read, bind_ok]
  cases table : s.tcp_receivers with
  | Plain => simp [image.TcpReceivers.sack, core.option.Option.is_some]
  | WithSack => rw [table] at absent; cases absent

theorem arrival_routes {A Y : Type} {d : Driver A Rust Y} {HPCC SPRAY PORTS : Bool}
    {net : image.SimulationImage} {reached : Reached Kept}
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY PORTS))
    (still : ∀ {x s}, reached x s → Still net x)
    (off : PORTS = false → ∀ h ∈ net.host_states.val, (scores h.tcp_receivers).isSome = false) :
    ArrivalRoutes d HPCC SPRAY reached := by
  intro sentBits image good course x before n a old y out sync mem role ran
  obtain ⟨blank, empty, call⟩ := routes ran
  refine ⟨blank, empty, arrival_enabled (fun plain => ?_) call⟩
  obtain ⟨s, host⟩ := arrival_slot (a := a) sync mem role
  exact (still sync.valid.2.2.2.2.2.2.2.2.2).sack_host_off sync.valid.2.2.1.whole (off plain) host

/-- **The arrival of a packet that ends at neither check.** `off` says that it passes the check of selective RoCE, and `kind`
    names its kind. `look` is the lookup of its flow, and `last` the branch of its kind. -/
macro "kind_lookup " store:ident stored:ident off:term:max kind:ident " at " run:ident " with " flow:ident look:ident last:ident : tactic =>
  `(tactic| (
  unfold scalar.host.TransitionState.host_remote_arrival at $run:ident
  arrival_read packet read at $run:ident
  obtain ⟨entry, stored', got⟩ := packet_read $store read
  subst packet
  have eq := Option.some.inj (stored'.symm.trans $stored)
  subst entry
  obtain hit | ⟨w, mid, tested, more⟩ := probe $run
  · exact absurd (hit.2.symm.trans ($off hit.1)) (by simp)
  obtain ⟨back, sameOut⟩ := bypass tested $off
  subst w mid
  arrival_read $flow $look at more
  arrival_read enabled host at more
  unfold scalar.TransitionState.flow at $look:ident
  obtain ⟨_, sack⟩ | ⟨w, mid, tried, $last:ident⟩ := probe more
  · exact absurd (sack.symm.trans (unsacked (by rw [$kind:ident]; rfl))) (by simp)
  obtain ⟨back, sameOut⟩ := bypass tried fun _ => (unsacked (by rw [$kind:ident]; rfl))
  subst w mid
  simp only [$kind:ident] at $last:ident))

end DispatchProof.HostArm
