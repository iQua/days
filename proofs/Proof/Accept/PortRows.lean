import Proof.Accept.TrimRows
import Proof.Dispatch.Begin

/-! # What the image says of all its ports

* `flag`: the flag of the driver. Without it no port trims or marks at departure and no host has SACK or Falcon reply tables.
* `config`: `trim_config` returns the settings of a port of the image, so `Trims.alike` compares each port with a port.
* `departure`: an image that marks at departure has a selective RoCE pair and no link credits.
* `raised`: only cut packets and replies wait in the high queue of a port, and a cut packet has at most the trim size. -/

namespace DispatchProof.Accept.PortRows

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Completion
open DispatchProof.Route (next_step)
open DispatchProof.Accept.Trims (settings trim_state_run)

/-- A loop that looks for the first element with a property. -/
private theorem scan {α : Type} {l : List α} {F : Usize → Result Bool} {R : Usize → Result α} {p : α → Result Bool} {n : Usize} (len : n.val = l.length)
    (turn : ∀ i, F i = if i < n then (do let x ← R i; let b ← p x; if b = true then ok true else do let j ← i + 1#usize; F j) else ok false)
    (reads : ∀ i x, R i = ok x → l[i.val]? = some x) (left : ℕ) : ∀ {i : Usize} {b : Bool}, l.length - i.val = left → F i = ok b →
      (b = false → ∀ k, i.val ≤ k → ∀ x, l[k]? = some x → p x = ok false) ∧ (b = true → ∃ x ∈ l, p x = ok true) := by
  induction left with
  | zero =>
    intro i b gap run
    have stop : ¬ i < n := by simp only [UScalar.lt_equiv]; omega
    rw [turn, ite_eq_right stop] at run
    cases same run
    exact ⟨fun _ k le x look => by have := (List.getElem?_eq_some_iff.mp look).1; omega, by simp⟩
  | succ left ih =>
    intro i b gap run
    have here : i < n := by simp only [UScalar.lt_equiv]; omega
    rw [turn, ite_eq_left here] at run
    obtain ⟨x, read, run⟩ := bound run
    obtain ⟨c, test, run⟩ := bound run
    have look := reads i x read
    cases c with
    | true =>
      simp only [↓reduceIte] at run
      cases same run
      exact ⟨by simp, fun _ => ⟨x, List.mem_of_getElem? look, test⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨j, add, run⟩ := bound run
      have value := next_step add
      obtain ⟨none', some'⟩ := ih (by omega) run
      refine ⟨fun is k le y at' => ?_, some'⟩
      rcases Nat.lt_or_ge i.val k with less | less
      · exact none' is k (by omega) y at'
      · obtain rfl : i.val = k := by omega
        cases Option.some.inj (look.symm.trans at')
        exact test

private theorem whole {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref, Slice.from_val]

/-- The answer of such a loop for a whole list. -/
private def Answer {α : Type} (l : List α) (p : α → Result Bool) (b : Bool) : Prop :=
  (b = false → ∀ x ∈ l, p x = ok false) ∧ (b = true → ∃ x ∈ l, p x = ok true)

private theorem answer {α : Type} {l : List α} {p : α → Result Bool} {b : Bool}
    (h : (b = false → ∀ k, (0#usize).val ≤ k → ∀ x, l[k]? = some x → p x = ok false) ∧ (b = true → ∃ x ∈ l, p x = ok true)) : Answer l p b :=
  ⟨fun is x mem => (List.mem_iff_getElem?.mp mem).elim fun k look => h.1 is k (Nat.zero_le _) x look, h.2⟩

/-- A test of an optional value, as one step. -/
private theorem folded {α β : Type} (m : Result (Option α)) (a b : Result β) :
    (do let o ← m; if core.option.Option.is_some o = true then a else b) =
      (do let c ← (do let o ← m; ok (core.option.Option.is_some o)); if c = true then a else b) := by rw [Aeneas.Std.bind_assoc]; simp only [bind_ok]; rfl

private theorem turned {α β : Type} {c : Prop} [Decidable c] {m : Result α} {f g : α → Result β} {e : Result β} (h : ∀ x, f x = g x) :
    (if c then Std.bind m f else e) = (if c then Std.bind m g else e) := by rw [funext h]

/-! ## Marking at departure -/

private def marks (q : image.SwitchQueueState) : Result Bool :=
  match q.drop_mark with
  | .TailDrop => ok false
  | .EcnRamp _ => ok false
  | .EcnRampAtDeparture _ => ok true

private theorem ports_mark {queues : Slice image.SwitchQueueState} {b : Bool} (run : image.marks_at_departure queues = ok b) : Answer queues.val marks b :=
  answer (scan (F := image.marks_at_departure_loop queues) (R := fun i => Slice.index_usize queues i) (n := Slice.len queues) (by simp)
    (fun i => by rw [image.marks_at_departure_loop]; rfl) (fun _ _ => Route.slice_at) _ rfl run)

private theorem image_marks {im : image.SimulationImage} {b : Bool} (run : image.SimulationImage.marks_at_departure im = ok b) :
    Answer im.switch_states.val (fun s => image.marks_at_departure s.queues.deref) b :=
  answer (scan (F := image.SimulationImage.marks_at_departure_loop im) (n := alloc.vec.Vec.len im.switch_states) (by simp)
    (fun i => by rw [image.SimulationImage.marks_at_departure_loop]) (fun _ _ => Start.vec_at) _ rfl run)

/-- A port that marks at departure. -/
def Departs (q : image.SwitchQueueState) : Prop := ∃ ramp, q.drop_mark = .EcnRampAtDeparture ramp

private theorem departs_iff {q : image.SwitchQueueState} : marks q = ok true ↔ Departs q := by
  unfold marks Departs
  cases q.drop_mark <;> simp

theorem marked {im : image.SimulationImage} {b : Bool} (run : image.SimulationImage.marks_at_departure im = ok b) :
    b = true ↔ ∃ s ∈ im.switch_states.val, ∃ q ∈ s.queues.val, Departs q := by
  obtain ⟨none', some'⟩ := image_marks run
  constructor
  · intro is
    obtain ⟨s, ms, test⟩ := some' is
    obtain ⟨q, mq, test⟩ := (ports_mark test).2 rfl
    exact ⟨s, ms, q, whole s.queues ▸ mq, departs_iff.mp test⟩
  · rintro ⟨s, ms, q, mq, is⟩
    cases b with
    | true => rfl
    | false =>
      have := (ports_mark (none' rfl s ms)).1 rfl q (by rw [whole]; exact mq)
      rw [departs_iff.mpr is] at this
      simp at this

/-! ## Trimming -/

/-- **The settings of the image are those of its first port.** -/
theorem config {im : image.SimulationImage} {o : Option trim.TrimConfig} (run : image.SimulationImage.trim_config im = ok o) :
    o = none ∨ ∃ s ∈ im.switch_states.val, ∃ q ∈ s.queues.val, settings q = o := by
  unfold image.SimulationImage.trim_config at run
  simp only [core.slice.Slice.first, whole] at run
  cases first : im.switch_states.val.head? with
  | none => left; rw [first] at run; simpa [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] using run.symm
  | some s =>
    rw [first] at run
    simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch] at run
    cases port : s.queues.val.head? with
    | none => left; rw [port] at run; simpa [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] using run.symm
    | some q =>
      rw [port] at run
      simp only [bind_ok] at run
      obtain ⟨t, state, run⟩ := bound run
      right
      refine ⟨s, List.mem_of_mem_head? first, q, List.mem_of_mem_head? port, ?_⟩
      rw [← trim_state_run state]
      cases t with
      | none => simpa [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] using run
      | some t => simpa using run

/-! ## The flag -/

/-- A host with SACK receivers. -/
def Sacks (h : image.HostState) : Prop := ∃ t, h.tcp_receivers = .WithSack t

/-- What the flag of SACK says of the hosts. -/
theorem hosts_sack {im : image.SimulationImage} {b : Bool} (run : image.SimulationImage.has_sack im = ok b) :
    b = true ↔ ∃ h ∈ im.host_states.val, Sacks h := by
  have all := answer (scan (l := im.host_states.val) (F := image.SimulationImage.has_sack_loop im) (n := alloc.vec.Vec.len im.host_states)
    (p := fun h => do let o ← image.TcpReceivers.sack h.tcp_receivers; ok (core.option.Option.is_some o)) (by simp)
    (fun i => by rw [image.SimulationImage.has_sack_loop]; exact turned fun x => folded _ _ _) (fun _ _ => Start.vec_at) _ rfl run)
  have test (h : image.HostState) : (do let o ← image.TcpReceivers.sack h.tcp_receivers; ok (core.option.Option.is_some o)) = ok true ↔ Sacks h := by
    unfold image.TcpReceivers.sack Sacks
    cases h.tcp_receivers <;> simp
  constructor
  · intro is
    obtain ⟨h, mh, run⟩ := all.2 is
    exact ⟨h, mh, (test h).mp run⟩
  · rintro ⟨h, mh, is⟩
    cases b with
    | true => rfl
    | false =>
      have : (do let o ← image.TcpReceivers.sack h.tcp_receivers; ok (core.option.Option.is_some o)) = ok false := all.1 rfl h mh
      rw [(test h).mpr is] at this
      simp at this

/-- The ordinary port path has neither of the two host reply tables. -/
theorem plain {im : image.SimulationImage} (run : scalar.port_options im = ok false) :
    im.trim_config = ok none ∧ im.marks_at_departure = ok false ∧ im.has_sack = ok false ∧ im.has_falcon = ok false := by
  unfold scalar.port_options at run
  obtain ⟨o, trims, run⟩ := bound run
  cases o with
  | some c => simp [core.option.Option.is_some] at run
  | none =>
    simp only [core.option.Option.is_some] at run
    obtain ⟨b, marks, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      unfold image.SimulationImage.has_reply_rows at run
      obtain ⟨sacks, sack, run⟩ := bound run
      cases sacks with
      | true => simp at run
      | false => exact ⟨trims, marks, sack, run⟩

/-- **Without the flag of the driver no port trims, no port marks at departure and no host has SACK.** -/
theorem flag {im : image.SimulationImage} {o : Option trim.TrimConfig} (trims : image.SimulationImage.trim_config im = ok o)
    (each : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, validate.trim.alike q o = ok true)
    (run : scalar.port_options im = ok false) :
    (∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, settings q = none ∧ ¬ Departs q) ∧ ∀ h ∈ im.host_states.val, ¬ Sacks h := by
  obtain ⟨none', marks, sack, _⟩ := plain run
  cases same (none'.symm.trans trims)
  exact ⟨fun s ms q mq => ⟨Trims.alike (each s ms q mq), fun is => by simpa using (marked marks).mpr ⟨s, ms, q, mq, is⟩⟩,
    fun h mh is => by simpa using (hosts_sack sack).mpr ⟨h, mh, is⟩⟩

/-! ## The refusals of marking at departure -/

private theorem uncredited_ports {queues : Slice image.SwitchQueueState} (run : device_pfc.queues_have_credit queues = ok false) :
    ∀ q ∈ queues.val, ∀ o, image.SwitchQueueState.credit_state q ≠ ok (some o) := by
  have all := answer (scan (l := queues.val) (F := device_pfc.queues_have_credit_loop queues) (R := fun i => Slice.index_usize queues i) (n := Slice.len queues)
    (p := fun q => do let o ← image.SwitchQueueState.credit_state q; ok (core.option.Option.is_some o)) (by simp)
    (fun i => by rw [device_pfc.queues_have_credit_loop]; exact turned fun x => folded _ _ _) (fun _ _ => Route.slice_at) _ rfl run)
  intro q mq o is
  have := all.1 rfl q mq
  simp [is] at this

private theorem uncredited_switches {switches : Slice image.SwitchState} (run : device_pfc.switches_have_credit switches = ok false) :
    ∀ s ∈ switches.val, ∀ q ∈ s.queues.val, ∀ o, image.SwitchQueueState.credit_state q ≠ ok (some o) := by
  have all := answer (scan (l := switches.val) (F := device_pfc.switches_have_credit_loop switches) (R := fun i => Slice.index_usize switches i) (n := Slice.len switches)
    (p := fun s => device_pfc.queues_have_credit s.queues.deref) (by simp)
    (fun i => by rw [device_pfc.switches_have_credit_loop]) (fun _ _ => Route.slice_at) _ rfl run)
  exact fun s ms q mq => uncredited_ports (all.1 rfl s ms) q (by rw [whole]; exact mq)

private theorem uncredited_hosts {hosts : Slice image.HostState} (run : device_pfc.hosts_have_credit hosts = ok false) :
    ∀ h ∈ hosts.val, ∀ o, image.HostState.credit_state h ≠ ok (some o) := by
  have all := answer (scan (l := hosts.val) (F := device_pfc.hosts_have_credit_loop hosts) (R := fun i => Slice.index_usize hosts i) (n := Slice.len hosts)
    (p := fun h => do let o ← image.HostState.credit_state h; ok (core.option.Option.is_some o)) (by simp)
    (fun i => by rw [device_pfc.hosts_have_credit_loop]; exact turned fun x => folded _ _ _) (fun _ _ => Route.slice_at) _ rfl run)
  intro h mh o is
  have := all.1 rfl h mh
  simp [is] at this

/-- **An image that marks at departure** has a host with selective RoCE and no link credits. -/
theorem departure {im : image.SimulationImage} (run : validate.departure im = ok (.Ok ())) {s : image.SwitchState} (ms : s ∈ im.switch_states.val)
    {q : image.SwitchQueueState} (mq : q ∈ s.queues.val) (is : Departs q) :
    (∃ h ∈ im.host_states.val, h.roce_selective ≠ none) ∧
      (∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ o, image.SwitchQueueState.credit_state q ≠ ok (some o)) ∧
      ∀ h ∈ im.host_states.val, ∀ o, image.HostState.credit_state h ≠ ok (some o) := by
  unfold validate.departure at run
  obtain ⟨b, marks, run⟩ := bound run
  obtain rfl : b = true := (marked marks).mpr ⟨s, ms, q, mq, is⟩
  simp only [↓reduceIte] at run
  obtain ⟨b, selective, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨b, ports, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨b, hosts, run⟩ := bound run
      cases b with
      | true => simp at run
      | false =>
        refine ⟨?_, fun s ms => uncredited_switches ports s (by rw [whole]; exact ms), fun h mh => uncredited_hosts hosts h (by rw [whole]; exact mh)⟩
        obtain ⟨h, mh, test⟩ := (answer (scan (l := im.host_states.val) (F := image.SimulationImage.has_selective_roce_loop im) (n := alloc.vec.Vec.len im.host_states)
          (by simp) (fun i => by rw [image.SimulationImage.has_selective_roce_loop]) (fun _ _ => Start.vec_at) _ rfl selective)).2 rfl
        refine ⟨h, mh, fun none' => ?_⟩
        simp [image.HostState.has_selective_roce, none', core.option.Option.is_some] at test

/-! ## The high queue -/

section High

variable {T : Type} {call : core.ops.function.Fn T event.PayloadId (Option validate.trim.HighPacket)} {s : T}

/-- What the loop asks of a waiting packet. -/
private def Fine (call : core.ops.function.Fn T event.PayloadId (Option validate.trim.HighPacket)) (s : T) (size : U64) (id : event.PayloadId) : Prop :=
  ∃ f, call.call s id = ok (some f) ∧ (f.trimmed = true → f.size_bytes.val ≤ size.val)

private theorem count_run {ids : Slice event.PayloadId} {size : U64} (left : ℕ) : ∀ {i : Usize} {bytes total : U64}, ids.val.length - i.val = left →
    validate.trim.count_loop call ids bytes size s i = ok (.Ok total) → ∀ k, i.val ≤ k → ∀ id, ids.val[k]? = some id → Fine call s size id := by
  induction left with
  | zero => intro i _ _ gap _ k le g look; have := (List.getElem?_eq_some_iff.mp look).1; omega
  | succ left ih =>
    intro i bytes total gap run k le id look
    rw [validate.trim.count_loop] at run
    have here : i < ids.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨v, read, run⟩ := bound run
    obtain ⟨o, ask, run⟩ := bound run
    cases o with
    | none => simp at run
    | some f =>
      have both : (f.trimmed = true → f.size_bytes.val ≤ size.val) ∧ ∃ (j : Usize) (b' : U64), i + 1#usize = ok j ∧ validate.trim.count_loop call ids b' size s j = ok (.Ok total) := by
        simp only [lift, bind_ok] at run
        split at run
        · split at run
          · simp at run
          · rename_i small
            split at run
            · simp at run
            · obtain ⟨j, add, run⟩ := bound run
              exact ⟨fun _ => by simpa [UScalar.lt_equiv] using small, j, _, add, run⟩
        · rename_i plain
          split at run
          · simp at run
          · obtain ⟨j, add, run⟩ := bound run
            exact ⟨fun is => absurd is plain, j, _, add, run⟩
      obtain ⟨small, j, b', add, run⟩ := both
      have value := next_step add
      rcases Nat.lt_or_ge i.val k with less | less
      · exact ih (by omega) run k (by omega) id look
      · obtain rfl : i.val = k := by omega
        cases Option.some.inj ((Route.slice_at read).symm.trans look)
        exact ⟨f, ask, small⟩

private theorem sliced {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global}
    {a b : Slice event.PayloadId} (run : alloc.collections.vec_deque.VecDeque.as_slices q = ok (a, b)) : a.val ++ b.val = q.contents := by
  unfold alloc.collections.vec_deque.VecDeque.as_slices at run
  split at run
  · obtain ⟨rfl, rfl⟩ : _ = a ∧ _ = b := by simpa using run
    simp [Slice.from_val]
  · simp at run

private theorem high_run {port : trim.TrimQueueState} (run : validate.trim.high call port s = ok (.Ok ())) :
    ∀ id ∈ port.high.contents, Fine call s port.config.size_bytes id := by
  unfold validate.trim.high at run
  obtain ⟨⟨a, b⟩, cut, run⟩ := bound run
  obtain ⟨r, first, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok n =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨r, second, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok m =>
      intro id mem
      rw [← sliced cut] at mem
      rcases List.mem_append.mp mem with inside | inside <;> obtain ⟨k, look⟩ := List.mem_iff_getElem?.mp inside
      · exact count_run _ rfl first k (Nat.zero_le _) id look
      · exact count_run _ rfl second k (Nat.zero_le _) id look

/-- What may wait in a high queue: a cut packet, or a reply. -/
theorem waits {q : image.PacketDescriptor} {f : validate.trim.HighPacket} (run : validate.trim.waits q = ok (some f)) :
    Start.isTcpData q = false ∧ (∀ h, q.kind = .RoceTrimmed h → f.trimmed = true ∧ f.size_bytes = q.size_bytes) := by
  unfold validate.trim.waits validate.trim.is_trimmed at run
  cases kind : q.kind <;> rw [kind] at run <;> simp [image.PacketKind.is_feedback, image.PacketKind.is_control_frame] at run <;>
    simp [Start.isTcpData, kind, ← run]

/-- **No data waits in a high queue, and a cut packet there has at most the trim size.** The reader is the one of
    `validate::trim::check_port`: it finds the packet of the image with this id. -/
theorem raised {im : image.SimulationImage} (reads : ∀ id o, call.call s id = ok o → ∀ q ∈ im.initial_packets.val, q.id = id → validate.trim.waits q = ok o)
    (each : ∀ t ∈ im.switch_states.val, ∀ u ∈ t.queues.val, ∀ port, image.SwitchQueueState.trim_state u = ok (some port) →
      validate.trim.high call port s = ok (.Ok ())) :
    Start.Raised im ∧ ∀ t ∈ im.switch_states.val, ∀ u ∈ t.queues.val, ∀ c, settings u = some c → ∀ q ∈ im.initial_packets.val, q.id ∈ Completion.high u.pfc →
      ∀ h, q.kind = .RoceTrimmed h → q.size_bytes.val ≤ c.size_bytes.val := by
  have one {t} (mt : t ∈ im.switch_states.val) {u} (mu : u ∈ t.queues.val) {q} (mq : q ∈ im.initial_packets.val) (inside : q.id ∈ Completion.high u.pfc) :
      ∃ port, image.SwitchQueueState.trim_state u = ok (some port) ∧ ∃ f, validate.trim.waits q = ok (some f) ∧ (f.trimmed = true → f.size_bytes.val ≤ port.config.size_bytes.val) := by
    obtain ⟨o, state⟩ : ∃ o, image.SwitchQueueState.trim_state u = ok o := by
      unfold image.SwitchQueueState.trim_state
      cases u.pfc with
      | none => exact ⟨_, rfl⟩
      | some c => cases c <;> try exact ⟨_, rfl⟩
                  rename_i p
                  cases is : p.trim <;> simp [is, core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
    rw [Owners.high_read state] at inside
    cases o with
    | none => simp at inside
    | some port =>
      obtain ⟨f, ask, small⟩ := high_run (each t mt u mu port state) q.id (by simpa using inside)
      exact ⟨port, state, f, reads _ _ ask q mq rfl, small⟩
  refine ⟨fun t mt u mu q mq inside => ?_, fun t mt u mu c set q mq inside h cut => ?_⟩
  · obtain ⟨_, _, f, ask, _⟩ := one mt mu mq inside
    exact (waits ask).1
  · obtain ⟨port, state, f, ask, small⟩ := one mt mu mq inside
    have := trim_state_run state
    rw [set] at this
    cases Option.some.inj this
    obtain ⟨is, size⟩ := (waits ask).2 h cut
    exact size ▸ small is

end High

end DispatchProof.Accept.PortRows
