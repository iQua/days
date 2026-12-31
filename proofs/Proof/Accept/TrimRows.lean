import Proof.Dispatch.Route
import Proof.Dispatch.Started

/-! # What `validate::trim` says about the ports and the senders of an image

* `alike`: each port has the settings of the image, or no port trims.
* `admitted`: in an image that trims no port has a weighted fair queue, PFC or credits, no host has credits, and no sender is of Swift or HPCC.
* `held`, `arrives`: a packet that a port cut never waits at its source, and it arrives only from a switch. -/

namespace DispatchProof.Accept.Trims

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Completion
open DispatchProof.Route (next_step)

/-! ## The ports -/

/-- The trimming settings of a port. -/
def settings (q : image.SwitchQueueState) : Option trim.TrimConfig :=
  match q.pfc with
  | some (.Trim port) => some port.config
  | some (.Sack port) => port.trim.map (·.config)
  | _ => none

theorem trim_state_run {q : image.SwitchQueueState} {o : Option trim.TrimQueueState} (run : image.SwitchQueueState.trim_state q = ok o) :
    o.map (·.config) = settings q := by
  unfold image.SwitchQueueState.trim_state at run
  unfold settings
  cases kind : q.pfc with
  | none => rw [kind] at run; cases same run; rfl
  | some control =>
    rw [kind] at run
    cases control with
    | Sack port =>
      simp only at run
      cases is : port.trim with
      | none => rw [is] at run; simp only [core.option.Option.as_deref] at run; cases same run; simp [is]
      | some t =>
        rw [is] at run
        simp only [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, bind_ok, alloc.boxed.Box.deref] at run
        cases same run; simp [is]
    | _ => cases same run; rfl

/-- **All ports have the settings of the image.** -/
theorem alike {q : image.SwitchQueueState} {config : Option trim.TrimConfig} (run : validate.trim.alike q config = ok true) : settings q = config := by
  unfold validate.trim.alike at run
  obtain ⟨o, state, run⟩ := bound run
  rw [← trim_state_run state]
  cases o with
  | none => cases config with
    | none => rfl
    | some c => simp at run
  | some port => cases config with
    | none => simp at run
    | some c =>
      simp only [trim.TrimConfig.Insts.CoreCmpPartialEqTrimConfig.eq] at run
      split_ifs at run with a b
      · have d := same run
        simp only [decide_eq_true_eq] at d
        obtain ⟨_, _, _⟩ := c
        cases h : port.config
        simp_all
      all_goals simp at run

private theorem inside {α : Type} {v : alloc.vec.Vec α} : v.val = v.deref.val := by simp [alloc.vec.Vec.deref, Slice.from_val]

/-- **`trim_config` reads a port of the image.** -/
theorem somewhere {im : image.SimulationImage} {c : trim.TrimConfig} (run : image.SimulationImage.trim_config im = ok (some c)) :
    ∃ s ∈ im.switch_states.val, ∃ q ∈ s.queues.val, settings q = some c := by
  unfold image.SimulationImage.trim_config at run
  simp only [core.slice.Slice.first, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    alloc.vec.Vec.deref, Slice.from_val, bind_ok] at run
  cases switches : im.switch_states.val with
  | nil => simp [switches] at run
  | cons s rest =>
    simp only [switches, List.head?_cons, bind_ok] at run
    cases ports : s.queues.val with
    | nil => simp [ports] at run
    | cons q more =>
      simp only [ports, List.head?_cons, bind_ok] at run
      obtain ⟨o, state, run⟩ := bound run
      cases o with
      | none => simp at run
      | some port =>
        refine ⟨s, List.mem_cons_self, q, ports ▸ List.mem_cons_self, ?_⟩
        rw [← trim_state_run state]
        simpa using run

/-! ## The facts of an image -/

/-- A fact that a check found stays. The smallest packet that a port may cut has a value only if it had one, or if `from'` holds. -/
def Grows (from' : Prop) (f g : trim.TrimScenario) : Prop := (f.weighted_fair = true → g.weighted_fair = true) ∧ (f.lossless = true → g.lossless = true) ∧
  (∀ n, Least f n → Least g n) ∧ (g.smallest_trimmable_bytes ≠ none → f.smallest_trimmable_bytes ≠ none ∨ from')
where
  /-- The smallest packet that a port may cut has at most `n` bytes. -/
  Least (f : trim.TrimScenario) (n : ℕ) : Prop := ∃ w, f.smallest_trimmable_bytes = some w ∧ w.val ≤ n

open Grows (Least)

variable {P Q : Prop}

theorem Grows.refl (f : trim.TrimScenario) : Grows P f f := ⟨id, id, fun _ => id, .inl⟩
theorem Grows.trans {f g h : trim.TrimScenario} (a : Grows P f g) (b : Grows P g h) : Grows P f h :=
  ⟨b.1 ∘ a.1, b.2.1 ∘ a.2.1, fun n => b.2.2.1 n ∘ a.2.2.1 n, fun is => (b.2.2.2 is).elim a.2.2.2 .inr⟩
theorem Grows.weaken {f g : trim.TrimScenario} (a : Grows P f g) (le : P → Q) : Grows Q f g := ⟨a.1, a.2.1, a.2.2.1, fun is => (a.2.2.2 is).imp_right le⟩

/-- What one port adds. -/
def Told (q : image.SwitchQueueState) (f : trim.TrimScenario) : Prop :=
  (∀ w, q.scheduler = .WeightedFairQueue w → f.weighted_fair = true) ∧
  (∀ o, image.SwitchQueueState.pfc_state q = ok (some o) → f.lossless = true) ∧ ∀ o, image.SwitchQueueState.credit_state q = ok (some o) → f.lossless = true

theorem Told.more {q : image.SwitchQueueState} {f g : trim.TrimScenario} (t : Told q f) (le : Grows P f g) : Told q g :=
  ⟨fun w is => le.1 (t.1 w is), fun o is => le.2.1 (t.2.1 o is), fun o is => le.2.1 (t.2.2 o is)⟩

private theorem queues_run {queues : Slice image.SwitchQueueState} (left : ℕ) : ∀ {f g : trim.TrimScenario} {i : Usize}, queues.val.length - i.val = left →
    validate.trim.queues_loop queues f i = ok g → Grows P f g ∧ ∀ k, i.val ≤ k → ∀ q, queues.val[k]? = some q → Told q g := by
  induction left with
  | zero =>
    intro f g i gap run
    rw [validate.trim.queues_loop] at run
    have stop : ¬ i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨.refl _, fun k le q at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro f g i gap run
    rw [validate.trim.queues_loop] at run
    have here : i < queues.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨q, read, run⟩ := bound run
    obtain ⟨loss, lossRun, run⟩ := bound run
    obtain ⟨⟨q1, fair⟩, fairRun, run⟩ := bound run
    obtain ⟨⟨b2, o⟩, _, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨grows, rest⟩ := ih (by omega) run
    have fairs : (f.weighted_fair = true → fair = true) ∧ ∀ w, q.scheduler = .WeightedFairQueue w → fair = true := by
      cases h : f.weighted_fair with
      | true => rw [h] at fairRun; simp only [↓reduceIte] at fairRun; cases same fairRun; simp
      | false =>
        rw [h] at fairRun
        simp only [Bool.false_eq_true, ↓reduceIte] at fairRun
        obtain ⟨b, test, fairRun⟩ := bound fairRun
        cases same fairRun
        refine ⟨by simp, fun w is => ?_⟩
        unfold validate.trim.weighted_fair at test
        rw [is] at test
        exact (same test).symm
    have losses : (f.lossless = true → loss = true) ∧ (∀ o, image.SwitchQueueState.pfc_state q = ok (some o) → loss = true) ∧
        ∀ o, image.SwitchQueueState.credit_state q = ok (some o) → loss = true := by
      cases h : f.lossless with
      | true => rw [h] at lossRun; simp only [↓reduceIte] at lossRun; cases same lossRun; simp
      | false =>
        rw [h] at lossRun
        simp only [Bool.false_eq_true, ↓reduceIte] at lossRun
        obtain ⟨a, pause, lossRun⟩ := bound lossRun
        refine ⟨by simp, fun o is => ?_, fun o is => ?_⟩
        · cases same (pause.symm.trans is)
          simp only [core.option.Option.is_some] at lossRun
          exact (same lossRun).symm
        · split at lossRun
          · exact (same lossRun).symm
          · rw [is, bind_ok] at lossRun
            exact (same lossRun).symm
    refine ⟨⟨fun h => grows.1 (fairs.1 h), fun h => grows.2.1 (losses.1 h), fun n h => grows.2.2.1 n h, grows.2.2.2⟩, fun k le q' at' => ?_⟩
    rcases Nat.lt_or_ge i.val k with less | less
    · exact rest k (by omega) q' at'
    · obtain rfl : i.val = k := by omega
      cases Option.some.inj ((Route.slice_at read).symm.trans at')
      exact ⟨fun w is => grows.1 (fairs.2 w is), fun o is => grows.2.1 (losses.2.1 o is), fun o is => grows.2.1 (losses.2.2 o is)⟩

private theorem smaller_run {least o : Option U64} {v : U64} (run : validate.trim.smaller least v = ok o) :
    ∃ w, o = some w ∧ w.val ≤ v.val ∧ ∀ u, least = some u → w.val ≤ u.val := by
  unfold validate.trim.smaller at run
  cases least with
  | none => cases same run; exact ⟨v, rfl, le_rfl, by simp⟩
  | some u =>
    simp only at run
    split at run <;> cases same run
    · rename_i low
      exact ⟨u, rfl, low, fun _ is => by cases is; exact le_rfl⟩
    · rename_i high
      exact ⟨v, rfl, le_rfl, fun _ is => by cases is; simp only [UScalar.le_equiv] at high; omega⟩

/-- A sender whose packets a port may cut: a RoCE pair with selective recovery. -/
def Cuttable (h : image.HostState) (g : image.FlowGeneratorState) (mtu : ℕ) : Prop :=
  ∃ r row, g.kind = .Roce r ∧ r.pacer.mtu_bytes.val = mtu ∧ scalar.selective.find_sender h.roce_selective g.flow = ok (some row)

private theorem sender_run {net : image.SimulationImage} {h : image.HostState} {g : image.FlowGeneratorState} {f f' : trim.TrimScenario}
    (run : validate.trim.sender net h g f = ok f') : Grows (h.roce_selective.isSome = true) f f' ∧ ∀ mtu, Cuttable h g mtu → Least f' mtu := by
  unfold validate.trim.sender at run
  obtain ⟨⟨f1, data, control⟩, first, run⟩ := bound run
  simp only [lift, bind_ok] at run
  cases same run
  suffices Grows (h.roce_selective.isSome = true) f f1 ∧ ∀ mtu, Cuttable h g mtu → Least f1 mtu from ⟨⟨this.1.1, this.1.2.1, this.1.2.2.1, this.1.2.2.2⟩, this.2⟩
  have other (no : ∀ r, g.kind ≠ .Roce r) : ∀ mtu, Cuttable h g mtu → Least f1 mtu := fun _ ⟨r, _, is, _⟩ => absurd is (no r)
  cases kind : g.kind <;> rw [kind] at first <;> simp only [lift, bind_ok] at first
  case Roce pair =>
    obtain ⟨o, find, first⟩ := bound first
    obtain ⟨⟨f2, p⟩, second, first⟩ := bound first
    cases same first
    split at second
    · rename_i some'
      obtain ⟨o1, least, second⟩ := bound second
      obtain ⟨_, _, second⟩ := bound second
      cases same second
      obtain ⟨w, rfl, low, keeps⟩ := smaller_run least
      refine ⟨⟨id, id, fun n ⟨u, is, le⟩ => ⟨w, rfl, (keeps u is).trans le⟩, fun _ => .inr ?_⟩, fun mtu ⟨r, _, is, size, _⟩ => ?_⟩
      · cases own : h.roce_selective with
        | none =>
          unfold scalar.selective.find_sender at find
          rw [own] at find
          cases same find
          simp [core.option.Option.is_some] at some'
        | some _ => rfl
      cases kind.symm.trans is
      exact ⟨w, rfl, size ▸ low⟩
    · rename_i none'
      cases same second
      refine ⟨.refl _, fun mtu ⟨_, _, _, _, has⟩ => ?_⟩
      cases same (find.symm.trans has)
      simp [core.option.Option.is_some] at none'
  case Tcp | Falcon => obtain ⟨_, _, first⟩ := bound first; cases same first; exact ⟨.refl _, other (by simp [kind])⟩
  all_goals cases same first; exact ⟨.refl _, other (by simp [kind])⟩

private theorem senders_run {net : image.SimulationImage} {h : image.HostState} (left : ℕ) : ∀ {f g : trim.TrimScenario} {i : Usize},
    h.generators.val.length - i.val = left → validate.trim.senders_loop net h f i = ok g → Grows (h.roce_selective.isSome = true) f g ∧
    ∀ k, i.val ≤ k → ∀ s, h.generators.val[k]? = some s → validate.trim.local net.flows.deref s.flow = ok false → ∀ mtu, Cuttable h s mtu → Least g mtu := by
  induction left with
  | zero =>
    intro f g i gap run
    rw [validate.trim.senders_loop] at run
    have stop : ¬ i < alloc.vec.Vec.len h.generators := by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run; exact ⟨.refl _, fun k le s at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro f g i gap run
    rw [validate.trim.senders_loop] at run
    have here : i < alloc.vec.Vec.len h.generators := by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨v, read, run⟩ := bound run
    obtain ⟨b, place, run⟩ := bound run
    obtain ⟨f1, one, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨after, rest⟩ := ih (by omega) run
    have first : Grows (h.roce_selective.isSome = true) f f1 ∧ (b = false → ∀ mtu, Cuttable h v mtu → Least f1 mtu) := by
      cases b with
      | true => simp only [↓reduceIte] at one; cases same one; exact ⟨.refl _, by simp⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at one; exact ⟨(sender_run one).1, fun _ => (sender_run one).2⟩
    refine ⟨first.1.trans after, fun k le s at' away mtu cuts => ?_⟩
    rcases Nat.lt_or_ge i.val k with less | less
    · exact rest k (by omega) s at' away mtu cuts
    · obtain rfl : i.val = k := by omega
      cases Option.some.inj ((Start.vec_at read).symm.trans at')
      exact after.2.2.1 _ (first.2 (same (place.symm.trans away)) mtu cuts)

private theorem host_run {net : image.SimulationImage} {h : image.HostState} {f g : trim.TrimScenario} (run : validate.trim.host net h f = ok g) :
    Grows (h.roce_selective.isSome = true) f g ∧ (∀ o, image.HostState.credit_state h = ok (some o) → g.lossless = true) ∧
      ∀ s ∈ h.generators.val, validate.trim.local net.flows.deref s.flow = ok false → ∀ mtu, Cuttable h s mtu → Least g mtu := by
  unfold validate.trim.host at run
  obtain ⟨b, credit, run⟩ := bound run
  obtain ⟨f1, inner, run⟩ := bound run
  obtain ⟨i, _, run⟩ := bound run
  cases same run
  obtain ⟨grows, all⟩ := senders_run _ rfl inner
  have ofs : (f.lossless = true → b = true) ∧ ∀ o, image.HostState.credit_state h = ok (some o) → b = true := by
    cases is : f.lossless with
    | true => rw [is] at credit; simp only [↓reduceIte] at credit; cases same credit; simp
    | false =>
      rw [is] at credit
      simp only [Bool.false_eq_true, ↓reduceIte] at credit
      refine ⟨by simp, fun o has => ?_⟩
      rw [has, bind_ok] at credit
      exact (same credit).symm
  refine ⟨⟨grows.1, fun h => grows.2.1 (ofs.1 h), grows.2.2.1, grows.2.2.2⟩, fun o has => grows.2.1 (ofs.2 o has), fun s mem away mtu cuts => ?_⟩
  obtain ⟨k, look⟩ := List.mem_iff_getElem?.mp mem
  exact all k (Nat.zero_le _) s look away mtu cuts

private theorem switches_run {net : image.SimulationImage} (left : ℕ) : ∀ {f : trim.TrimScenario} {i : Usize} {out}, net.switch_states.val.length - i.val = left →
    validate.trim.facts_loop0 net f i = ok out →
    ∃ g, out = (net.stop_time_ns, net.nodes, net.host_states, net.switch_states, net.flows, net.initial_packets, net.links, net.channels, net.initial_events,
      net.seed, net.stage_joins, net.seeded_all_to_alls, net.stage_streams, net.spray, g) ∧ Grows P f g ∧
    ∀ k, i.val ≤ k → ∀ s, net.switch_states.val[k]? = some s → ∀ q ∈ s.queues.val, Told q g := by
  induction left with
  | zero =>
    intro f i out gap run
    rw [validate.trim.facts_loop0] at run
    have stop : ¬ i < alloc.vec.Vec.len net.switch_states := by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    simp only [stop, ↓reduceIte] at run
    exact ⟨f, (same run).symm, .refl _, fun k le s at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega⟩
  | succ left ih =>
    intro f i out gap run
    rw [validate.trim.facts_loop0] at run
    have here : i < alloc.vec.Vec.len net.switch_states := by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨s, read, run⟩ := bound run
    obtain ⟨f1, one, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨g, shape, after, rest⟩ := ih (by omega) run
    obtain ⟨before, first⟩ := queues_run _ rfl one
    refine ⟨g, shape, before.trans after, fun k le s' at' q mem => ?_⟩
    rcases Nat.lt_or_ge i.val k with less | less
    · exact rest k (by omega) s' at' q mem
    · obtain rfl : i.val = k := by omega
      cases Option.some.inj ((Start.vec_at read).symm.trans at')
      obtain ⟨n, look⟩ := List.mem_iff_getElem?.mp mem
      exact (first n (Nat.zero_le _) q (inside ▸ look)).more after

/-- What one host adds. -/
private def Heard (net : image.SimulationImage) (s : image.HostState) (g : trim.TrimScenario) : Prop :=
  (∀ o, image.HostState.credit_state s = ok (some o) → g.lossless = true) ∧
    ∀ v ∈ s.generators.val, validate.trim.local net.flows.deref v.flow = ok false → ∀ mtu, Cuttable s v mtu → Least g mtu

private theorem hosts_run {i a b c d e f' g' h' j' k' l' m'} {hosts : alloc.vec.Vec image.HostState} (left : ℕ) : ∀ {f g : trim.TrimScenario} {at' : Usize},
    hosts.val.length - at'.val = left → validate.trim.facts_loop1 i a hosts b c d e f' g' h' j' k' l' m' f at' = ok g →
    Grows (∃ s ∈ hosts.val, s.roce_selective.isSome = true) f g ∧ ∀ k, at'.val ≤ k → ∀ s, hosts.val[k]? = some s → Heard ⟨i, a, hosts, b, c, d, e, f', g', h', j', k', l', m'⟩ s g := by
  induction left with
  | zero =>
    intro f g at' gap run
    rw [validate.trim.facts_loop1] at run
    have stop : ¬ at' < alloc.vec.Vec.len hosts := by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨.refl _, fun k le s look => by have := (List.getElem?_eq_some_iff.mp look).1; omega⟩
  | succ left ih =>
    intro f g at' gap run
    rw [validate.trim.facts_loop1] at run
    have here : at' < alloc.vec.Vec.len hosts := by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨s, read, run⟩ := bound run
    obtain ⟨f1, one, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨before, first⟩ := host_run one
    obtain ⟨after, rest⟩ := ih (by omega) run
    refine ⟨(before.weaken fun own => ⟨s, List.mem_of_getElem? (Start.vec_at read), own⟩).trans after, fun k le s' look => ?_⟩
    rcases Nat.lt_or_ge at'.val k with less | less
    · exact rest k (by omega) s' look
    · obtain rfl : at'.val = k := by omega
      cases Option.some.inj ((Start.vec_at read).symm.trans look)
      exact ⟨fun o has => after.2.1 (first.1 o has), fun v mem away mtu cuts => after.2.2.1 _ (first.2 v mem away mtu cuts)⟩

/-! ## The refusals -/

/-- **An image that trims.** -/
structure Admitted (net : image.SimulationImage) (config : trim.TrimConfig) : Prop where
  /-- No port has a weighted fair queue. -/
  fifo : ∀ s ∈ net.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler ≠ .WeightedFairQueue w
  /-- No port has PFC. -/
  unpaused : ∀ s ∈ net.switch_states.val, ∀ q ∈ s.queues.val, ∀ o, image.SwitchQueueState.pfc_state q ≠ ok (some o)
  /-- No port and no host has credits. -/
  uncredited : (∀ s ∈ net.switch_states.val, ∀ q ∈ s.queues.val, ∀ o, image.SwitchQueueState.credit_state q ≠ ok (some o)) ∧
    ∀ s ∈ net.host_states.val, ∀ o, image.HostState.credit_state s ≠ ok (some o)
  /-- Swift and HPCC have no pair whose packets can be cut. -/
  senders : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, (∀ t, g.kind ≠ .Swift t) ∧ ∀ t, g.kind ≠ .Hpcc t
  /-- A cut packet has a size. -/
  positive : 0 < config.size_bytes.val
  /-- It is shorter than one MTU of each sender whose packets can be cut. A flow without links crosses no port. -/
  shorter : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, validate.trim.local net.flows.deref g.flow = ok false → ∀ mtu, Cuttable s g mtu →
    config.size_bytes.val < mtu
  /-- Some host has a pair with selective recovery (`TrimRefusal::NoSelectivePair`). -/
  selecting : net.host_states.val.any (·.roce_selective.isSome) = true

private theorem untrimmable_run {gs : Slice image.FlowGeneratorState} (left : ℕ) : ∀ {i : Usize}, gs.val.length - i.val = left →
    validate.trim.untrimmable_loop gs i = ok false → ∀ k, i.val ≤ k → ∀ g, gs.val[k]? = some g → (∀ t, g.kind ≠ .Swift t) ∧ ∀ t, g.kind ≠ .Hpcc t := by
  induction left with
  | zero => intro i gap _ k le g look; have := (List.getElem?_eq_some_iff.mp look).1; omega
  | succ left ih =>
    intro i gap run k le g look
    rw [validate.trim.untrimmable_loop] at run
    have here : i < gs.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨v, read, run⟩ := bound run
    obtain ⟨b, test, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨j, add, run⟩ := bound run
      have value := next_step add
      rcases Nat.lt_or_ge i.val k with less | less
      · exact ih (by omega) run k (by omega) g look
      · obtain rfl : i.val = k := by omega
        cases Option.some.inj ((Route.slice_at read).symm.trans look)
        cases kind : g.kind <;> rw [kind] at test <;> simp at test ⊢

private theorem refused {c : Prop} [Decidable c] {r : trim.TrimRefusal} {m : Result (Option trim.TrimRefusal)}
    (run : (if c then ok (some r) else m) = ok none) : ¬ c ∧ m = ok none := by
  split at run
  · simp at run
  · exact ⟨‹_›, run⟩

private theorem refusal_run {f : trim.TrimScenario} {config : trim.TrimConfig} (run : trim.refusal f config = ok none) :
    f.lossless = false ∧ f.weighted_fair = false ∧ 0 < config.size_bytes.val ∧ (∀ n, Least f n → config.size_bytes.val < n) ∧ f.smallest_trimmable_bytes ≠ none := by
  unfold trim.refusal at run
  obtain ⟨a, run⟩ := refused run
  obtain ⟨b, run⟩ := refused run
  refine ⟨by simpa using a, by simpa using b, ?_⟩
  cases small : f.smallest_trimmable_bytes with
  | none => rw [small] at run; simp at run
  | some s =>
    rw [small] at run
    obtain ⟨_, run⟩ := refused run
    obtain ⟨c, run⟩ := refused run
    obtain ⟨d, _⟩ := refused run
    have most : (trim.MIN_TRIM_SIZE_BYTES).val = 64 := by unfold trim.MIN_TRIM_SIZE_BYTES; rfl
    have : trim.MIN_TRIM_SIZE_BYTES.val ≤ config.size_bytes.val := by simpa [UScalar.lt_equiv] using c
    refine ⟨by omega, fun n ⟨w, is, le⟩ => ?_, nofun⟩
    cases small.symm.trans is
    simp only [UScalar.le_equiv] at d
    omega

private theorem admit_run {net : image.SimulationImage} {config : trim.TrimConfig} (left : ℕ) : ∀ {i : Usize}, net.host_states.val.length - i.val = left →
    validate.trim.allow_loop net config i = ok (.Ok ()) →
    (∃ f, validate.trim.facts net = ok f ∧ trim.refusal f config = ok none) ∧
    ∀ k, i.val ≤ k → ∀ s, net.host_states.val[k]? = some s → ∀ g ∈ s.generators.val, (∀ t, g.kind ≠ .Swift t) ∧ ∀ t, g.kind ≠ .Hpcc t := by
  induction left with
  | zero =>
    intro i gap run
    rw [validate.trim.allow_loop] at run
    have stop : ¬ i < alloc.vec.Vec.len net.host_states := by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    simp only [stop, ↓reduceIte] at run
    obtain ⟨f, facts, run⟩ := bound run
    obtain ⟨o, refuse, run⟩ := bound run
    cases o with
    | some r => simp at run
    | none => exact ⟨⟨f, facts, refuse⟩, fun k le s look => by have := (List.getElem?_eq_some_iff.mp look).1; omega⟩
  | succ left ih =>
    intro i gap run
    rw [validate.trim.allow_loop] at run
    have here : i < alloc.vec.Vec.len net.host_states := by simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨s, read, run⟩ := bound run
    obtain ⟨b, test, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨j, add, run⟩ := bound run
      have value := next_step add
      obtain ⟨facts, rest⟩ := ih (by omega) run
      refine ⟨facts, fun k le s' look g mem => ?_⟩
      rcases Nat.lt_or_ge i.val k with less | less
      · exact rest k (by omega) s' look g mem
      · obtain rfl : i.val = k := by omega
        cases Option.some.inj ((Start.vec_at read).symm.trans look)
        obtain ⟨n, place⟩ := List.mem_iff_getElem?.mp mem
        exact untrimmable_run _ rfl test n (Nat.zero_le _) g (inside ▸ place)

/-- **What `validate::trim::allow` found.** -/
theorem admitted {net : image.SimulationImage} {config : trim.TrimConfig} (run : validate.trim.allow net config = ok (.Ok ())) : Admitted net config := by
  obtain ⟨⟨f, facts, refuse⟩, senders⟩ := admit_run _ rfl run
  obtain ⟨lossless, fair, positive, short, least⟩ := refusal_run refuse
  unfold validate.trim.facts at facts
  obtain ⟨_, first, second⟩ := bound facts
  obtain ⟨f1, rfl, before, ports⟩ := switches_run (P := False) _ rfl first
  obtain ⟨grows, hosts⟩ := hosts_run _ rfl second
  have told {s} (ms : s ∈ net.switch_states.val) {q} (mq : q ∈ s.queues.val) : Told q f := by
    obtain ⟨k, look⟩ := List.mem_iff_getElem?.mp ms
    exact (ports k (Nat.zero_le _) s look q mq).more grows
  refine ⟨fun s ms q mq w is => ?_, fun s ms q mq o is => ?_, ⟨fun s ms q mq o is => ?_, fun s ms o is => ?_⟩, fun s ms g mg => ?_, positive, fun s ms g mg away mtu cuts => ?_, ?_⟩
  · simp [(told ms mq).1 w is] at fair
  · simp [(told ms mq).2.1 o is] at lossless
  · simp [(told ms mq).2.2 o is] at lossless
  · obtain ⟨k, look⟩ := List.mem_iff_getElem?.mp ms
    simp [(hosts k (Nat.zero_le _) s look).1 o is] at lossless
  · obtain ⟨k, look⟩ := List.mem_iff_getElem?.mp ms
    exact senders k (Nat.zero_le _) s look g mg
  · obtain ⟨k, look⟩ := List.mem_iff_getElem?.mp ms
    exact short _ ((hosts k (Nat.zero_le _) s look).2 g mg away mtu cuts)
  · rcases (grows.trans (.refl _)).2.2.2 least with old | ⟨s, ms, own⟩
    · exact ((before.2.2.2 old).elim (fun is => is rfl) id).elim
    · exact List.any_eq_true.mpr ⟨s, ms, own⟩

/-! ## Cut packets -/

/-- **A cut packet never waits at its source.** -/
theorem held {p : image.PacketDescriptor} {owner source : event.NodeId} (run : validate.trim.held p owner source = ok true) {h : image.RoceTrimmedHeader}
    (cut : p.kind = .RoceTrimmed h) : owner ≠ source := by
  unfold validate.trim.held validate.trim.is_trimmed at run
  rw [cut] at run
  rintro rfl
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] at run

/-- **A cut packet arrives only from a switch**, and one that crosses its last link arrives at the target of its flow. -/
theorem arrives {p : image.PacketDescriptor} {origin : model.NodeKind} {node target : event.NodeId} (run : validate.trim.arrives p origin node target = ok true)
    {h : image.RoceTrimmedHeader} (cut : p.kind = .RoceTrimmed h) : origin = .Switch ∧ (h.last_hop = true → node = target) := by
  unfold validate.trim.arrives at run
  rw [cut] at run
  cases origin with
  | Host => simp at run
  | Switch =>
    refine ⟨rfl, fun last => ?_⟩
    simp only [bind_ok, ↓reduceIte, last, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] at run
    simpa using run

end DispatchProof.Accept.Trims
