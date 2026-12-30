import Proof.Dispatch.PacketWalks

/-! # What the validator says about the delay of a cut packet

The last loop of `validate_packets_and_derive_delays` is `validate::packets::shortened`. `cut_delays` gives `Wiring.Shortened`: a hop
behind the first link of a selective sender has at most the delay of a cut packet. -/

namespace DispatchProof.Accept.Trims

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec Model Completion SwitchArm HostArm Wiring
open DispatchProof.Route (next_step)
open DispatchProof.Start (below Spreading routeHops entryOf)

variable {T P : Type} {n : Notebook T} {note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit}
  {hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId))} {im : RustTime.image.SimulationImage} {p : P}

/-- What the loop leaves for one hop. A delay that is not representable bounds nothing. -/
def Cut (n : Notebook T) (y : T) (source : event.NodeId) (bytes : ℕ) (l : image.LinkDescriptor) (u : event.NodeId) : Prop :=
  l.source ≠ source → (∀ d : U64, d.val ≤ linkDelayNs (TimeProof.link l) bytes) ∨
    ∃ m, n.limit y (l.id, u) = some m ∧ m.val ≤ linkDelayNs (TimeProof.link l) bytes

theorem Cut.later {x y : T} {source : event.NodeId} {bytes : ℕ} {l : image.LinkDescriptor} {u : event.NodeId}
    (cut : Cut n x source bytes l u) (later : n.Later x y) : Cut n y source bytes l u := fun behind => by
  rcases cut behind with all | ⟨m, limit, le⟩
  · exact .inl all
  · obtain ⟨m', limit', le'⟩ := later.1 _ _ limit
    exact .inr ⟨m', limit', le'.trans le⟩

theorem Cut.bound {y : T} {source : event.NodeId} {bytes : ℕ} {l : image.LinkDescriptor} {u : event.NodeId}
    (cut : Cut n y source bytes l u) (behind : l.source ≠ source) {m : U64} (at' : n.limit y (l.id, u) = some m) :
    m.val ≤ linkDelayNs (TimeProof.link l) bytes := by
  rcases cut behind with all | ⟨m', limit, le⟩
  · exact all m
  · cases Option.some.inj (at'.symm.trans limit); exact le


private theorem whole {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref, Slice.from_val]

private theorem exact_or_long {l : image.LinkDescriptor} (rate : 0 < l.rate_bps.val) {bytes : U64} {r : core.result.Result U64 time.TimeError}
    (took : image.LinkDescriptor.delay_ns l bytes = ok r) :
    match r with
    | .Ok delay => delay.val = linkDelayNs (TimeProof.link l) bytes.val
    | .Err _ => ∀ d : U64, d.val ≤ linkDelayNs (TimeProof.link l) bytes.val := by
  have spec := TimeProof.delay_ns_refines l bytes
  have rate : (TimeProof.link l).rateBps ≠ 0 := Nat.pos_iff_ne_zero.mp rate
  have long {e : ℕ} (over : U64.max < e) (le : e ≤ linkDelayNs (TimeProof.link l) bytes.val) :
      ∀ d : U64, d.val ≤ linkDelayNs (TimeProof.link l) bytes.val := fun d => by
        have : d.val ≤ U64.max := by scalar_tac
        omega
  unfold TimeProof.Refines at spec
  rw [ite_eq_right rate] at spec
  split_ifs at spec with a b
  · cases same (took.symm.trans spec); exact long a (Nat.le_add_right _ _)
  · cases same (took.symm.trans spec); exact long b le_rfl
  · obtain ⟨v, eq, val⟩ := spec
    cases same (took.symm.trans eq); exact val

/-- A link that `link_at` finds. -/
private theorem link_found {links : Slice image.LinkDescriptor} {id : event.LinkId} {l : image.LinkDescriptor}
    (run : validate.route.link_at links id = ok (some l)) : id = l.id ∧ links.val[id.val]? = some l := by
  unfold validate.route.link_at at run
  simp only [lift, bind_ok] at run
  split at run
  · rename_i index
    split at run
    · obtain ⟨d, read, run⟩ := bound run
      obtain ⟨b, own, run⟩ := bound run
      split at run
      swap
      · simp at run
      · rename_i yes
        cases same run
        subst yes
        have own : l.id = id := by
          simp only [event.LinkId.Insts.CoreCmpPartialEqLinkId.eq] at own
          exact of_decide_eq_true (same own)
        have at' := Route.slice_at read
        have : (UScalar.cast .Usize id).val = id.val := by
          have := congrArg UScalar.val index
          rwa [slot_back] at this
        exact ⟨own.symm, this ▸ at'⟩
    · simp at run
  · simp at run

/-- One hop of a cut packet. -/
theorem hop_noted (notes : n.Notes note) {links : Slice image.LinkDescriptor} (rates : ∀ l ∈ links.val, 0 < l.rate_bps.val) {source target : event.NodeId}
    {id : event.LinkId} {bytes : U64} {x y : T} (run : validate.packets.cut_hop note links source id target bytes x = ok y) :
    n.Later x y ∧ ∃ l, id = l.id ∧ links.val[id.val]? = some l ∧ Cut n y source bytes.val l target := by
  unfold validate.packets.cut_hop at run
  obtain ⟨o, find, run⟩ := bound run
  obtain ⟨l, got, onward⟩ := bound run
  cases Route.expected got
  obtain ⟨own, look⟩ := link_found find
  have rate := rates l (List.mem_of_getElem? look)
  obtain ⟨away, test, run⟩ := bound onward
  have is : away = true ↔ l.source ≠ source := by
    cases away with
    | false => simpa using congrArg UScalar.val (Route.same_node test)
    | true =>
      simp only [true_iff]
      rintro rfl
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] at test
  cases away with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases same run
    exact ⟨.refl n _, l, own, look, fun other => by simp [other] at is⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨r, took, run⟩ := bound run
    have size := exact_or_long rate took
    cases r with
    | Err e => cases same run; exact ⟨.refl n _, l, own, look, fun _ => .inl size⟩
    | Ok delay =>
      obtain ⟨⟨_, _⟩, noted, run⟩ := bound run
      cases same run
      obtain ⟨later, _, m, limit, le⟩ := notes.put (own ▸ noted)
      exact ⟨later, l, own, look, fun _ => .inr ⟨m, limit, le.trans size.le⟩⟩

/-- The hops of all paths. -/
private theorem spread_noted (notes : n.Notes note) {links : Slice image.LinkDescriptor} (rates : ∀ l ∈ links.val, 0 < l.rate_bps.val) {source : event.NodeId}
    {all : Slice (event.LinkId × event.NodeId)} {bytes : U64} (left : ℕ) : ∀ {x y : T} {i : Usize}, all.val.length - i.val = left →
    validate.packets.cut_spread_loop note links source all bytes x i = ok y →
    n.Later x y ∧ ∀ step : ℕ, i.val ≤ step → ∀ l u, all.val[step]? = some (l.id, u) → links.val[l.id.val]? = some l → Cut n y source bytes.val l u := by
  induction left with
  | zero =>
    intro x y i gap run
    rw [validate.packets.cut_spread_loop] at run
    have stop : ¬ i < all.len := by rw [below]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨.refl n _, fun step le l u at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro x y i gap run
    rw [validate.packets.cut_spread_loop] at run
    have here : i < all.len := by rw [below]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨⟨id, u⟩, read, run⟩ := bound run
    obtain ⟨mid, one, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨before, k, own, look, first⟩ := hop_noted notes rates one
    obtain ⟨after, rest⟩ := ih (by omega) run
    refine ⟨before.trans after, fun step le l u' at' look' => ?_⟩
    rcases Nat.lt_or_ge i.val step with less | less
    · exact rest step (by omega) l u' at' look'
    · obtain rfl : i.val = step := by omega
      have pair := Option.some.inj ((Route.slice_at read).symm.trans at')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      cases Option.some.inj (look.symm.trans look')
      exact first.later after

/-- The hops of one path. -/
private theorem path_noted (notes : n.Notes note) {links : Slice image.LinkDescriptor} (rates : ∀ l ∈ links.val, 0 < l.rate_bps.val) {source terminal : event.NodeId}
    {path : Slice event.LinkId} {bytes : U64} (left : ℕ) : ∀ {x y : T} {i : Usize}, path.val.length - i.val = left →
    validate.packets.cut_path_loop note links source path terminal bytes x i = ok y →
    n.Later x y ∧ ∀ step : Usize, i.val ≤ step.val → ∀ l u, path.val[step.val]? = some l.id → links.val[l.id.val]? = some l →
      validate.route.direct_target links path step terminal = ok u → Cut n y source bytes.val l u := by
  induction left with
  | zero =>
    intro x y i gap run
    rw [validate.packets.cut_path_loop] at run
    have stop : ¬ i < path.len := by rw [below]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨.refl n _, fun step le l u at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro x y i gap run
    rw [validate.packets.cut_path_loop] at run
    have here : i < path.len := by rw [below]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨v, leads, run⟩ := bound run
    obtain ⟨id, read, run⟩ := bound run
    obtain ⟨mid, one, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨before, k, own, look, first⟩ := hop_noted notes rates one
    obtain ⟨after, rest⟩ := ih (by omega) run
    refine ⟨before.trans after, fun step le l u at' look' leads' => ?_⟩
    rcases Nat.lt_or_ge i.val step.val with less | less
    · exact rest step (by omega) l u at' look' leads'
    · obtain rfl : i = step := UScalar.eq_of_val_eq (by omega)
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      cases same (leads.symm.trans leads')
      cases Option.some.inj (look.symm.trans look')
      exact first.later after

/-- What the loop leaves for a flow. -/
private def Done (n : Notebook T) (y : T) (hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId)))
    (p : P) (links : Slice image.LinkDescriptor) (sprayed : Bool) (bytes : ℕ) (f : image.FlowDescriptor) : Prop :=
  if sprayed then ∃ all, hops.call p (f, false) = ok all ∧
    ∀ (step : ℕ) l u, all.val[step]? = some (l.id, u) → links.val[l.id.val]? = some l → Cut n y f.source bytes l u
  else ∀ (step : Usize) l u, f.route.val[step.val]? = some l.id → links.val[l.id.val]? = some l →
    validate.route.direct_target links f.route.deref step f.target = ok u → Cut n y f.source bytes l u

private theorem Done.later {x y : T} {links : Slice image.LinkDescriptor} {sprayed : Bool} {bytes : ℕ} {f : image.FlowDescriptor}
    (done : Done n x hops p links sprayed bytes f) (later : n.Later x y) : Done n y hops p links sprayed bytes f := by
  unfold Done at done ⊢
  cases sprayed with
  | true =>
    simp only [↓reduceIte] at done ⊢
    obtain ⟨all, run, each⟩ := done
    exact ⟨all, run, fun step l u a b => (each step l u a b).later later⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at done ⊢
    exact fun step l u a b c => (done step l u a b c).later later

private theorem senders_noted (notes : n.Notes note) {links : Slice image.LinkDescriptor} (rates : ∀ l ∈ links.val, 0 < l.rate_bps.val)
    {flows : Slice image.FlowDescriptor} {rows : Slice roce_selective.RoceSelectiveSenderState} {sprayed : Bool} {bytes : U64} (left : ℕ) :
    ∀ {x y : T} {i : Usize}, rows.val.length - i.val = left → validate.packets.cut_senders_loop hops note links flows rows sprayed bytes p x i = ok y →
    n.Later x y ∧ ∀ step : ℕ, i.val ≤ step → ∀ r, rows.val[step]? = some r → ∃ f, flows.val[(UScalar.cast .Usize r.flow).val]? = some f ∧ Done n y hops p links sprayed bytes.val f := by
  induction left with
  | zero =>
    intro x y i gap run
    rw [validate.packets.cut_senders_loop] at run
    have stop : ¬ i < rows.len := by rw [below]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨.refl n _, fun step le r at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro x y i gap run
    rw [validate.packets.cut_senders_loop] at run
    have here : i < rows.len := by rw [below]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨r, read, run⟩ := bound run
    simp only [lift, bind_ok] at run
    obtain ⟨f, flow, run⟩ := bound run
    obtain ⟨mid, one, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨after, rest⟩ := ih (by omega) run
    have first : n.Later x mid ∧ Done n mid hops p links sprayed bytes.val f := by
      unfold Done
      cases sprayed with
      | true =>
        simp only [↓reduceIte] at one ⊢
        obtain ⟨all, list, one⟩ := bound one
        obtain ⟨later, each⟩ := spread_noted notes rates _ rfl one
        exact ⟨later, all, list, fun step l u a b => each step (Nat.zero_le _) l u (by simpa [alloc.vec.Vec.deref, Slice.from_val] using a) b⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at one ⊢
        obtain ⟨later, each⟩ := path_noted notes rates _ rfl one
        exact ⟨later, fun step l u a b c => each step (Nat.zero_le _) l u (by simpa [alloc.vec.Vec.deref, Slice.from_val] using a) b c⟩
    refine ⟨first.1.trans after, fun step le r' at' => ?_⟩
    rcases Nat.lt_or_ge i.val step with less | less
    · exact rest step (by omega) r' at'
    · obtain rfl : i.val = step := by omega
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      exact ⟨f, Route.slice_at flow, first.2.later after⟩

private theorem hosts_noted (notes : n.Notes note) {links : Slice image.LinkDescriptor} (rates : ∀ l ∈ links.val, 0 < l.rate_bps.val)
    {flows : Slice image.FlowDescriptor} {hosts : Slice image.HostState} {sprayed : Bool} {bytes : U64} (left : ℕ) :
    ∀ {x y : T} {i : Usize}, hosts.val.length - i.val = left → validate.packets.shortened_loop hops note links flows hosts sprayed bytes p x i = ok y →
    n.Later x y ∧ ∀ step : ℕ, i.val ≤ step → ∀ s own, hosts.val[step]? = some s → s.roce_selective = some own → ∀ r ∈ own.senders.val,
      ∃ f, flows.val[(UScalar.cast .Usize r.flow).val]? = some f ∧ Done n y hops p links sprayed bytes.val f := by
  induction left with
  | zero =>
    intro x y i gap run
    rw [validate.packets.shortened_loop] at run
    have stop : ¬ i < hosts.len := by rw [below]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨.refl n _, fun step le s own at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro x y i gap run
    rw [validate.packets.shortened_loop] at run
    have here : i < hosts.len := by rw [below]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨s, read, run⟩ := bound run
    obtain ⟨mid, one, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨after, rest⟩ := ih (by omega) run
    have first : n.Later x mid ∧ ∀ own, s.roce_selective = some own → ∀ r ∈ own.senders.val,
        ∃ f, flows.val[(UScalar.cast .Usize r.flow).val]? = some f ∧ Done n mid hops p links sprayed bytes.val f := by
      cases has : s.roce_selective with
      | none => rw [has] at one; cases same one; exact ⟨.refl n _, fun own no => by simp at no⟩
      | some own =>
        simp only [has, SelectiveProof.deref_refines, bind_ok] at one
        obtain ⟨later, each⟩ := senders_noted notes rates _ rfl one
        refine ⟨later, fun own' is r mem => ?_⟩
        cases Option.some.inj is
        obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
        exact each k (Nat.zero_le _) r at'
    refine ⟨first.1.trans after, fun step le s' own at' has r mem => ?_⟩
    rcases Nat.lt_or_ge i.val step with less | less
    · exact rest step (by omega) s' own at' has r mem
    · obtain rfl : i.val = step := by omega
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      obtain ⟨f, look, done⟩ := first.2 own has r mem
      exact ⟨f, look, done.later after⟩

/-- **The validator bounds the delay of each cut packet** (`Shortened`). `numbered` and `rates` are from the checks of the tables of flows and
links, and `spreads` is what the walks of a spray plan already need. -/
theorem cut_delays (notes : n.Notes note) (rates : ∀ l ∈ im.links.val, 0 < l.rate_bps.val)
    (numbered : ∀ (i : ℕ) (f : image.FlowDescriptor), im.flows.val[i]? = some f → f.id.val = i)
    (spreads : ∀ plan, im.spray = some plan → Spreading hops im p plan) {bytes : U64} {x y : T}
    (run : validate.packets.shortened hops note im.links.deref im.flows.deref im.host_states.deref im.spray.isSome bytes p x = ok y) :
    n.Later x y ∧ Shortened n y im bytes.val := by
  unfold validate.packets.shortened at run
  obtain ⟨later, each⟩ := hosts_noted notes (by simpa [alloc.vec.Vec.deref, Slice.from_val] using rates) _ rfl run
  refine ⟨later, fun flow f chosen found via offered path is step inside l u look' look leads behind m limit => ?_⟩
  obtain ⟨s, mem, own, has, r, row, rfl⟩ : ∃ s ∈ im.host_states.val, ∃ own, s.roce_selective = some own ∧ ∃ r ∈ own.senders.val, r.flow = flow := by
    obtain ⟨s, mem, own, has, inside⟩ := chosen
    -- `Shortened` names the pair by `Paired`. The first case is its form before the merge with Dispatch.
    first
      | exact ⟨s, mem, own, has, inside⟩
      | (obtain ⟨own, is, rfl⟩ := Option.map_eq_some_iff.mp has
         obtain ⟨r, row, same⟩ := List.mem_map.mp inside
         exact ⟨s, mem, own, is, r, row, same⟩)
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨g, slot, done⟩ := each k (Nat.zero_le _) s own (whole _ ▸ place) has r row
  obtain ⟨known, named⟩ := flow_known found
  rw [whole] at known slot
  have : g = f := by
    obtain ⟨i, at''⟩ := List.mem_iff_getElem?.mp known
    have e := numbered i f at''
    have small : f.id.val < 2 ^ UScalarTy.Usize.numBits := by
      have := (List.getElem?_eq_some_iff.mp at'').1
      have := im.flows.property
      have := im.flows.len.hBounds
      simp only [alloc.vec.Vec.len_val] at this
      rw [e]; exact lt_of_lt_of_le ‹i < _› (by simpa using this.le)
    have place : (UScalar.cast .Usize r.flow).val = i := by rw [UScalar.cast_val_eq, ← named, Nat.mod_eq_of_lt small, e]
    have slot : im.flows.val[(UScalar.cast .Usize r.flow).val]? = some g := slot
    rw [place] at slot
    exact Option.some.inj (slot.symm.trans at'')
  subst this
  refine Cut.bound ?_ behind limit
  unfold Done at done
  cases on : im.spray with
  | none =>
    rw [on] at done
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at done
    cases via with
    | some way => obtain ⟨plan, _, _, some', _⟩ := offered; rw [on] at some'; cases some'
    | none =>
      have route : path = g.route.deref := by
        have : path.val = g.route.deref.val := by rw [whole]; simpa [trip] using is
        exact Slice.ext _ _ this
      subst route
      exact done step l u (whole _ ▸ look') look leads
  | some plan =>
    rw [on] at done
    simp only [Option.isSome_some, ↓reduceIte] at done
    obtain ⟨all, list, done⟩ := done
    have sp := spreads plan on
    have listed := sp.hops g (by simpa using known) _ all list
    simp only [routeHops, on, Option.bind_some, Option.bind_eq_bind, Bool.not_false, ↓reduceIte] at listed
    cases via with
    | none =>
      have none' : (entryOf plan g.id).filter usesPaths = none := by
        have : fanned im r.flow = false := offered
        rw [← named] at this
        cases at'' : entryOf plan g.id <;> simp_all [fanned]
      have route : path.val = g.route.val := by simpa [trip] using is
      rw [none'] at listed
      by_cases empty : g.route.val.isEmpty = true
      · rw [route, List.isEmpty_iff.mp empty] at inside; simp at inside
      · simp only [empty, Bool.false_eq_true, ↓reduceIte] at listed; cases listed
    | some way =>
      obtain ⟨plan', t, rank, is', entry, routed, decode⟩ := offered
      cases Option.some.inj (on.symm.trans is')
      obtain ⟨here, there⟩ := sp.woven.charted.slots t (List.mem_of_getElem? entry) routed
      obtain ⟨a, b⟩ := slot_bounds true here there
      have room : (alloc.vec.Vec.new (event.LinkId × Option event.LinkId)).length + 3 * plan.fabric.param_b.val * plan.fabric.param_b.val +
          2 * plan.fabric.param_b.val + 3 ≤ Usize.max := by
        have := sp.narrow
        have : plan.fabric.param_b.val * plan.fabric.param_b.val ≤ 2 ^ 15 * 2 ^ 15 := Nat.mul_le_mul sp.narrow sp.narrow
        have large : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
        have none' : (alloc.vec.Vec.new (event.LinkId × Option event.LinkId)).length = 0 := by simp
        rw [none', Nat.mul_assoc]
        omega
      obtain ⟨out, collect, _, covers⟩ := SprayProof.collect_pair_forward_hops_covers_all_ranks plan.fabric _ sp.woven.joined.wired
        (fromSlot t true) (toSlot t true) a b _ room
      rw [entry] at listed
      simp only [Option.filter_some, routed, ↓reduceIte, collect, Result.match.ok] at listed
      have pairs := List.mapM_eq_some_iff_forall₂.mp listed
      have walk : path.val = SprayProof.decodedLinks way := by simpa [trip, SprayProof.decodedLinks] using is
      obtain ⟨j, inner, eq⟩ := List.mem_iff_getElem.mp (covers rank way decode _ (hop_at (walk ▸ look')))
      have inner' : j < all.val.length := pairs.length_eq ▸ inner
      have pair := pairs.get inner inner'
      simp only [List.get_eq_getElem, eq] at pair
      suffices all.val[j]'inner' = (l.id, u) from done j l u (by rw [List.getElem?_eq_getElem inner', this]) look
      unfold validate.route.direct_target at leads
      obtain ⟨more, add, leads⟩ := bound leads
      have value := next_step add
      dsimp only at leads
      cases after : (SprayProof.decodedLinks way)[step.val + 1]? with
      | none =>
        have stop : ¬ more < path.len := by
          have := List.getElem?_eq_none_iff.mp after
          rw [below, walk]; omega
        rw [ite_eq_right stop] at leads
        simp only [after, Option.some.injEq] at pair
        rw [← pair, same leads]
      | some id =>
        have go : more < path.len := by
          have := (List.getElem?_eq_some_iff.mp after).1
          rw [below, walk]; omega
        rw [ite_eq_left go] at leads
        obtain ⟨id', read, leads⟩ := bound leads
        obtain ⟨o, find, leads⟩ := bound leads
        obtain ⟨k, got, leads⟩ := bound leads
        have last := same leads
        cases Route.expected got
        obtain ⟨_, look''⟩ := link_found find
        have : id' = id := Option.some.inj (((walk ▸ value ▸ Route.slice_at read)).symm.trans after)
        subst this
        rw [whole] at look''
        simp only [after, look'', Option.map_some, Option.some.injEq] at pair
        rw [← pair, ← last]
/-! ## The first two loops, read from the notes that the last loop leaves -/

/-- **The walks stay noted when more hops are noted.** -/
theorem walks_later {x y : T} (walks : Walks n x im) (later : n.Later x y) : Walks n y im := by
  have walked {via flow data cut bytes} (h : Walked n x im via flow data cut bytes) : Walked n y im via flow data cut bytes := fun f found => by
    obtain ⟨path, terminal, least, bounded, put, a, b, same', small, own, run, rest⟩ := h f found
    exact ⟨path, terminal, least, bounded, put, a, b, same', small, own, run, rest.trans later⟩
  have fanned' {flow data cut bytes} (h : Fanned n x im flow data cut bytes) : Fanned n y im flow data cut bytes := fun f found plan s is at' => by
    obtain ⟨out, out', room, run, each⟩ := h f found plan s is at'
    refine ⟨out, out', room, run, fun hop mem => ?_⟩
    obtain ⟨l, id, look, told⟩ := each hop mem
    refine ⟨l, id, look, fun behind => ?_⟩
    obtain ⟨u, m, leads, need, limit, le⟩ := told behind
    obtain ⟨m', limit', le'⟩ := later.1 _ _ limit
    exact ⟨u, m', leads, later.2 _ need, limit', le'.trans le⟩
  refine ⟨fun q mem travels has => walked (walks.given q mem travels has), fun q mem on off => fanned' (walks.early q mem on off),
    fun s ms g mg busy off => walked (walks.data s ms g mg busy off), fun s ms g mg busy on => fanned' (walks.fans s ms g mg busy on), fun s ms row mr cause => ?_⟩
  have := walks.answers s ms row mr cause
  split at this
  · next on => rw [ite_eq_left on]; exact fanned' this
  · next off => rw [ite_eq_right off]; exact walked this

end DispatchProof.Accept.Trims
