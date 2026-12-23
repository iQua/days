import Proof.Dispatch.AnswerCase
import Proof.Dispatch.Sizes

/-! # The restart of parked queue pairs, on the shipped code

A resume frame and a credit return let parked pairs send again. `restart_all`
(`executor/src/scalar/pfc/resume.rs`) restarts them one by one. `restarted_all` says what a
successful call keeps of the senders of the host, for Go-back-N, selective repeat and HPCC, and
that each timer it asks for carries the token of a sender. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The packet of a queue pair's timers. -/
def tokenOf (g : image.FlowGeneratorState) : Option event.PayloadId :=
  match (fixedOf g).2 with
  | .roce token _ _ => some token
  | .hpcc token _ _ _ => some token
  | _ => none

/-- **What a restart keeps of a sender**, for what the run says of it. -/
structure Restarted (sel : Option roce_selective.HostSelectiveRoceState) (g g' : image.FlowGeneratorState) : Prop where
  fixed : fixedOf g' = fixedOf g
  idle : Idle g → Idle g'
  counted : Counted sel g'
  /-- Only a queue pair starts again. -/
  tcp : (∃ t, g.kind = .Tcp t) → g' = g

/-! ## The three pacers -/

/-- The parts of a RoCE pair that its pacer does not write. -/
structure Unmoved (r r' : image.RoceGenerator) : Prop where
  token : r'.pacing_timer_payload = r.pacing_timer_payload
  mtu : r'.pacer.mtu_bytes = r.pacer.mtu_bytes
  total : r'.pacer.total_bytes = r.pacer.total_bytes
  una : r'.snd_una = r.snd_una
  next : r'.next_psn = r.next_psn
  rto : r'.rto_ns = r.rto_ns

private theorem roce_paced {g : image.FlowGeneratorState} {r : image.RoceGenerator} {now stop : U64} :
    Holds (scalar.restart_roce_pacer g r now stop false) fun v => Stays g v.2.1 ∧ Unmoved r v.2.2 := by
  unfold scalar.restart_roce_pacer
  simp only [core.mem.replace, Bool.false_eq_true, ite_false]
  unwind
  all_goals
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    first
    | exact .refl _
    | exact ⟨rfl, rfl, id⟩
    | exact ⟨rfl, rfl, fun idle => by simp [Idle] at idle⟩

private theorem selective_paced {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {now stop : U64} :
    Holds (scalar.selective.restart_selective_pacer g r s now stop false) fun v => Stays g v.2.1 ∧ Unmoved r v.2.2 := by
  unfold scalar.selective.restart_selective_pacer
  simp only [Bool.false_eq_true, ite_false]
  unwind
  all_goals
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    first
    | exact .refl _
    | exact ⟨rfl, rfl, id⟩
    | exact ⟨rfl, rfl, fun idle => by simp [Idle] at idle⟩

private theorem hpcc_paced {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now stop : U64} :
    Holds (scalar.hpcc.restart_pacer g q now stop false) fun v => Stays g v.2.1 ∧
      v.2.2.pacing_timer_payload = q.pacing_timer_payload ∧ v.2.2.pacer.mtu_bytes = q.pacer.mtu_bytes ∧
      v.2.2.int_wire_bytes = q.int_wire_bytes ∧ v.2.2.pacer.total_bytes = q.pacer.total_bytes ∧
      v.2.2.snd_una = q.snd_una ∧ v.2.2.next_psn = q.next_psn := by
  unfold scalar.hpcc.restart_pacer
  simp only [Bool.false_eq_true, ite_false]
  unwind
  all_goals
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    first
    | exact .refl _
    | exact ⟨rfl, rfl, id⟩
    | exact ⟨rfl, rfl, fun idle => by simp [Idle] at idle⟩

/-! ## The status after the restart -/

/-- A settled sender that is done has everything acknowledged, or was done before. -/
structure Finishes (done : Prop) (g g' : image.FlowGeneratorState) : Prop where
  flow : g'.flow = g.flow
  bytes : g'.bytes_emitted = g.bytes_emitted
  over : done → Idle g'
  just : Idle g' → done ∨ Idle g

private theorem roce_settled {g : image.FlowGeneratorState} {r : image.RoceGenerator} :
    Holds (scalar.settle_roce_sender g r g.next_emission.status)
      (Finishes (r.pacer.total_bytes.val ≤ r.snd_una.val) g) := by
  intro g' run
  unfold scalar.settle_roce_sender at run
  rw [RoceProof.settled_status_all, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  refine ⟨rfl, rfl, fun done => by simp [Idle, RoceProof.machineSettled, done], fun idle => ?_⟩
  change RoceProof.machineSettled r g.next_emission.status = .Finished at idle
  unfold RoceProof.machineSettled RoceProof.machineArmed at idle
  split at idle
  · rename_i done; exact .inl done
  · split at idle
    · split at idle
      · cases idle
      · split at idle <;> cases idle
    · exact .inr idle

private theorem hpcc_settled {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} :
    Holds (scalar.hpcc.settle_sender g q g.next_emission.status)
      (Finishes (q.pacer.total_bytes.val ≤ q.snd_una.val) g) := by
  intro g' run
  unfold scalar.hpcc.settle_sender at run
  obtain ⟨status, settle, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  have busy : Holds (scalar.hpcc.armed_status q) (· ≠ .Finished) := by
    unfold scalar.hpcc.armed_status
    unwind
    all_goals simp
  unfold scalar.hpcc.settled_status at settle
  simp only [ge_iff_le, UScalar.le_equiv] at settle
  split at settle
  · rename_i done
    cases same settle
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => .inl done⟩
  · rename_i more
    refine ⟨rfl, rfl, fun done => absurd done more, fun idle => .inr ?_⟩
    change status = .Finished at idle
    split at settle
    · exact absurd idle (busy _ settle)
    · cases same settle; exact idle

private theorem selective_settled {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {parked : image.GeneratorStatus} {total : U64}
    (count : roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total)
    (kept : parked = .Stopped ∨ parked = g.next_emission.status) :
    Holds (scalar.selective.settle_selective_sender g r s parked) (Finishes (total.val ≤ s.una_ord.val) g) := by
  intro g' run
  unfold scalar.selective.settle_selective_sender at run
  obtain ⟨status, settle, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  have busy : Holds (roce_selective.selective_armed_status r s) (· ≠ .Finished) := by
    unfold roce_selective.selective_armed_status
    unwind
    all_goals simp
  unfold roce_selective.settled_selective_status roce_selective.is_complete at settle
  simp only [count, bind_ok, ge_iff_le, UScalar.le_equiv, decide_eq_true_eq] at settle
  split at settle
  · rename_i done
    cases same settle
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => .inl done⟩
  · rename_i more
    refine ⟨rfl, rfl, fun done => absurd done more, fun idle => .inr ?_⟩
    change status = .Finished at idle
    split at settle
    · exact absurd idle (busy _ settle)
    · split at settle
      · cases same settle; cases idle
      · cases same settle
        rcases kept with stopped | same'
        · rw [stopped] at idle; cases idle
        · exact same'.symm.trans idle

/-! ## One pair -/

/-- The pacer that starts again rings with the token of its pair. -/
private theorem token_named {F : Type} {inst : core.ops.function.FnOnce F U64 (event.PayloadId × U64)}
    {token : F → event.PayloadId} (pair : ∀ c time, inst.call_once c time = ok (token c, time)) {c : F}
    {tick : Option U64} {o : Option (event.PayloadId × U64)} (run : core.option.Option.map inst tick c = ok o) :
    ∀ t ∈ o, t.1 = token c := by
  intro t mem
  cases tick with
  | none => cases same run; cases mem
  | some time =>
    unfold core.option.Option.map at run
    dsimp only at run
    rw [pair] at run
    obtain ⟨m, eq, run⟩ := bound run
    cases same eq
    cases same run
    obtain rfl := Option.some.inj mem
    rfl

/-- Reading and borrowing the selective record of a flow find the same one. -/
theorem found_same {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {found lent : Option roce_selective.RoceSelectiveSenderState} {back}
    (read : scalar.selective.find_sender sel flow = ok found)
    (borrow : scalar.selective.find_sender_mut sel flow = ok (lent, back)) : lent = found := by
  unfold scalar.selective.find_sender at read
  unfold scalar.selective.find_sender_mut at borrow
  cases sel with
  | none => cases same read; cases same borrow; rfl
  | some state =>
  obtain ⟨o, position, read⟩ := bound read
  obtain ⟨o', position', borrow⟩ := bound borrow
  obtain rfl : o = o' := by simpa using position.symm.trans position'
  cases o with
  | none => cases same read; cases same borrow; rfl
  | some position =>
  obtain ⟨s, at', read⟩ := bound read
  obtain ⟨⟨s', put⟩, take, borrow⟩ := bound borrow
  cases same read
  cases same borrow
  unfold Slice.index_mut_usize at take
  obtain ⟨s0, again, take⟩ := bound take
  cases same take
  exact congrArg some (same (again.symm.trans at'))

section
variable {T : Type} {read : core.ops.function.Fn T event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : T}
  {sel : Option roce_selective.HostSelectiveRoceState} {a : Raw} {stop : U64}

private theorem selective_one {g g' : image.FlowGeneratorState} {s : roce_selective.RoceSelectiveSenderState}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} {o : Option (event.PayloadId × U64)}
    (found : scalar.selective.find_sender sel g.flow = ok (some s)) (counted : Counted sel g)
    (run : scalar.selective.resume_one read a stop g s ctx records = ok (.Ok o, g', records')) :
    Restarted sel g g' ∧ ∀ t ∈ o, tokenOf g = some t.1 := by
  unfold scalar.selective.resume_one at run
  cases kind : g.kind with
  | Roce r =>
    rw [kind] at run
    try dsimp only at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨s1, frozen⟩, mark, go⟩ := bound run
    obtain rfl : s1 = s := by split at mark <;> cases same mark <;> rfl
    have run := go
    obtain ⟨⟨o1, dc⟩, _, run⟩ := bound run
    try dsimp only [uncurry] at run
    obtain ⟨⟨records1, dc1⟩, _, run⟩ := bound run
    try dsimp only at run
    obtain ⟨⟨res, g1, r1⟩, pace, run⟩ := bound run
    obtain ⟨stays, keeps⟩ := selective_paced _ pace
    cases res with
    | Err e => simp at run
    | Ok tick =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨⟨g2, parked⟩, status, go⟩ := bound run
    obtain ⟨rfl, which⟩ : g2 = g1 ∧ (parked = .Stopped ∨ parked = g1.next_emission.status) := by
      split at status <;> cases same status
      · exact ⟨rfl, .inl rfl⟩
      · exact ⟨rfl, .inr rfl⟩
    have run := go
    try dsimp only at run
    obtain ⟨g3, settle, run⟩ := bound run
    obtain ⟨p, _, run⟩ := bound run
    cases p with
    | Err e => simp at run
    | Ok p =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨o2, timer, run⟩ := bound run
    cases same run
    have token : r1.pacing_timer_payload = r.pacing_timer_payload := keeps.token
    have mtu : r1.pacer.mtu_bytes = r.pacer.mtu_bytes := keeps.mtu
    have total' : r1.pacer.total_bytes = r.pacer.total_bytes := keeps.total
    unfold Counted at counted
    rw [kind] at counted
    dsimp only at counted
    have borrow : ∃ back, scalar.selective.find_sender_mut sel g.flow = ok (some s1, back) := by
      unfold scalar.selective.find_sender at found
      unfold scalar.selective.find_sender_mut
      cases sel with
      | none => cases same found
      | some state =>
      obtain ⟨o, position, found⟩ := bound found
      dsimp only
      rw [position]
      cases o with
      | none => cases same found
      | some place =>
      obtain ⟨s0, at', found⟩ := bound found
      cases same found
      have lend : Slice.index_mut_usize state.senders place = ok (s1, state.senders.set place) := by
        unfold Slice.index_mut_usize; rw [at', bind_tc_ok]
      rw [bind_ok]
      dsimp only
      rw [lend, bind_ok]
      exact ⟨_, rfl⟩
    obtain ⟨back, borrow⟩ := borrow
    obtain ⟨total, count, counts⟩ := counted.2 _ _ borrow
    have F := selective_settled (by rw [mtu, total']; exact count) which _ settle
    have flow : g3.flow = g.flow := F.flow.trans stays.flow
    refine ⟨⟨?_, fun idle => F.over (counts.1.all idle), ?_, fun ⟨_, is⟩ => nomatch kind.symm.trans is⟩, ?_⟩
    · simp only [fixedOf, kind, token, mtu, total', flow]
    · unfold Counted
      refine ⟨fun back' none' => ?_, fun s' back' some' => ⟨total, by rw [mtu, total']; exact count, ?_⟩⟩
      · exact absurd (found_same found (flow ▸ none')) (by simp)
      · obtain rfl : s' = s1 := Option.some.inj (found_same found (flow ▸ some'))
        exact ⟨⟨counts.1.within, fun idle => (F.just idle).elim id fun old => counts.1.all (stays.idle old)⟩, counts.2.1,
          keeps.rto ▸ counts.2.2.1, counts.2.2.2⟩
    · intro t mem
      rw [token_named (fun _ _ => rfl) timer t mem, token]
      simp only [tokenOf, fixedOf, kind]
  | _ => rw [kind] at run; cases same run

/-- **One successful restart.** -/
theorem restarted_one {g g' : image.FlowGeneratorState}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} {o : Option (event.PayloadId × U64)}
    (counted : Counted sel g)
    (run : scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records')) :
    Restarted sel g g' ∧ ∀ t ∈ o, tokenOf g = some t.1 := by
  unfold scalar.pfc.resume.restart_one at run
  obtain ⟨found, look, run⟩ := bound run
  cases found with
  | some s => exact selective_one look counted run
  | none =>
  try dsimp only at run
  cases kind : g.kind with
  | Roce r =>
    rw [kind] at run
    try dsimp only at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨dc, records1⟩, _, run⟩ := bound run
    try dsimp only [uncurry] at run
    obtain ⟨⟨res, g1, r1⟩, pace, run⟩ := bound run
    obtain ⟨stays, keeps⟩ := roce_paced _ pace
    cases res with
    | Err e => simp at run
    | Ok tick =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨g2, settle, run⟩ := bound run
    obtain ⟨p, _, run⟩ := bound run
    cases p with
    | Err e => simp at run
    | Ok p =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨o2, timer, run⟩ := bound run
    cases same run
    have token : r1.pacing_timer_payload = r.pacing_timer_payload := keeps.token
    have mtu : r1.pacer.mtu_bytes = r.pacer.mtu_bytes := keeps.mtu
    have total : r1.pacer.total_bytes = r.pacer.total_bytes := keeps.total
    have una : r1.snd_una = r.snd_una := keeps.una
    have next : r1.next_psn = r.next_psn := keeps.next
    have F := roce_settled _ settle
    rw [total, una] at F
    have flow : g2.flow = g.flow := F.flow.trans stays.flow
    have bytes : g2.bytes_emitted = g.bytes_emitted := F.bytes.trans stays.bytes
    unfold Counted at counted
    rw [kind] at counted
    dsimp only at counted
    have borrow : ∃ back, scalar.selective.find_sender_mut sel g.flow = ok (none, back) := by
      unfold scalar.selective.find_sender at look
      unfold scalar.selective.find_sender_mut
      cases sel with
      | none => exact ⟨_, rfl⟩
      | some state =>
      obtain ⟨o, position, look⟩ := bound look
      dsimp only
      rw [position, bind_ok]
      cases o with
      | none => exact ⟨_, rfl⟩
      | some position => obtain ⟨_, _, look⟩ := bound look; cases same look
    obtain ⟨back, borrow⟩ := borrow
    have mine := counted.1 _ borrow
    refine ⟨⟨?_, fun idle => F.over (mine.1.all idle), ?_, fun ⟨_, is⟩ => nomatch kind.symm.trans is⟩, ?_⟩
    · simp only [fixedOf, kind, token, mtu, total, flow]
    · unfold Counted
      refine ⟨fun back' _ => ?_, fun s back' some' => absurd (found_same look (flow ▸ some')) (by simp)⟩
      dsimp only
      rw [bytes, una, next, mtu, total]
      exact ⟨⟨mine.1.within, fun idle => (F.just idle).elim id fun old => mine.1.all (stays.idle old)⟩, mine.2⟩
    · intro t mem
      rw [token_named (fun _ _ => rfl) timer t mem, token]
      simp only [tokenOf, fixedOf, kind]
  | Hpcc q =>
    rw [kind] at run
    try dsimp only at run
    obtain ⟨⟨res, g1, q1⟩, pace, run⟩ := bound run
    obtain ⟨stays, token, mtu, wire, total, una, next⟩ := hpcc_paced _ pace
    cases res with
    | Err e => simp at run
    | Ok tick =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨g2, settle, run⟩ := bound run
    obtain ⟨o2, timer, run⟩ := bound run
    cases same run
    dsimp only at token mtu wire total una next
    have F := hpcc_settled _ settle
    rw [total, una] at F
    have flow : g2.flow = g.flow := F.flow.trans stays.flow
    have bytes : g2.bytes_emitted = g.bytes_emitted := F.bytes.trans stays.bytes
    unfold Counted at counted
    rw [kind] at counted
    dsimp only at counted
    refine ⟨⟨?_, fun idle => F.over (counted.1.all idle), ?_, fun ⟨_, is⟩ => nomatch kind.symm.trans is⟩, ?_⟩
    · simp only [fixedOf, kind, token, mtu, wire, total, flow]
    · unfold Counted
      dsimp only
      rw [bytes, una, next, mtu, total]
      exact ⟨⟨counted.1.within, fun idle => (F.just idle).elim id fun old => counted.1.all (stays.idle old)⟩, counted.2⟩
    · intro t mem
      rw [token_named (fun _ _ => rfl) timer t mem, token]
      simp only [tokenOf, fixedOf, kind]
  | _ => rw [kind] at run; cases same run

end

/-! ## All pairs that the host restarts -/

/-- **The senders `l` of a host become `l'`, and the restarts ask for `timers`.** -/
structure Restarts (sel : Option roce_selective.HostSelectiveRoceState) (l l' : List image.FlowGeneratorState)
    (timers : List (event.PayloadId × U64)) : Prop where
  length : l'.length = l.length
  each : ∀ (i : Nat) (g : image.FlowGeneratorState), l[i]? = some g →
    ∃ g' : image.FlowGeneratorState, l'[i]? = some g' ∧ Restarted sel g g'
  tokens : ∀ t ∈ timers, ∃ g ∈ l, tokenOf g = some t.1

theorem Restarts.none {sel : Option roce_selective.HostSelectiveRoceState} {l : List image.FlowGeneratorState}
    (counted : ∀ g ∈ l, Counted sel g) : Restarts sel l l [] :=
  ⟨rfl, fun _ g at' => ⟨g, at', rfl, id, counted g (List.mem_of_getElem? at'), fun _ => rfl⟩, by simp⟩

theorem Restarts.counted {sel : Option roce_selective.HostSelectiveRoceState} {l l' : List image.FlowGeneratorState}
    {timers : List (event.PayloadId × U64)} (R : Restarts sel l l' timers) : ∀ g ∈ l', Counted sel g := by
  intro g mem
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨g', at', one⟩ := R.each i _ (List.getElem?_eq_getElem (R.length ▸ inside))
  obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans at')
  exact one.counted

theorem Restarts.fixed {sel : Option roce_selective.HostSelectiveRoceState} {l l' : List image.FlowGeneratorState}
    {timers : List (event.PayloadId × U64)} (R : Restarts sel l l' timers) : l'.map fixedOf = l.map fixedOf := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases at' : l[i]? with
  | none => rw [List.getElem?_eq_none (R.length ▸ List.getElem?_eq_none_iff.mp at')]
  | some g =>
    obtain ⟨g', there, one⟩ := R.each i g at'
    rw [there]; exact congrArg some one.fixed

theorem Restarts.trans {sel : Option roce_selective.HostSelectiveRoceState} {l m n : List image.FlowGeneratorState}
    {t u : List (event.PayloadId × U64)} (R : Restarts sel l m t) (S : Restarts sel m n u) :
    Restarts sel l n (t ++ u) where
  length := S.length.trans R.length
  each i g at' := by
    obtain ⟨g', there, one⟩ := R.each i g at'
    obtain ⟨g'', last, two⟩ := S.each i g' there
    exact ⟨g'', last, two.fixed.trans one.fixed, two.idle ∘ one.idle, two.counted, fun is => (two.tcp (by rw [one.tcp is]; exact is)).trans (one.tcp is)⟩
  tokens a mem := by
    rcases List.mem_append.mp mem with old | new
    · exact R.tokens a old
    · obtain ⟨g', inside, token⟩ := S.tokens a new
      have : fixedOf g' ∈ l.map fixedOf := R.fixed ▸ List.mem_map_of_mem inside
      obtain ⟨g, there, eq⟩ := List.mem_map.mp this
      exact ⟨g, there, by unfold tokenOf at token ⊢; rw [eq]; exact token⟩

/-- A restart at one place of the list. -/
theorem Restarts.one {sel : Option roce_selective.HostSelectiveRoceState} {l : List image.FlowGeneratorState}
    {i : Nat} {g g' : image.FlowGeneratorState} {o : Option (event.PayloadId × U64)} (at' : l[i]? = some g)
    (counted : ∀ g ∈ l, Counted sel g) (one : Restarted sel g g') (token : ∀ t ∈ o, tokenOf g = some t.1) :
    Restarts sel l (l.set i g') o.toList where
  length := List.length_set
  each j h there := by
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
    by_cases same' : i = j
    · subst same'
      obtain rfl := Option.some.inj (at'.symm.trans there)
      exact ⟨g', by simp [inside], one⟩
    · exact ⟨h, by rw [List.getElem?_set_ne same']; exact there, rfl, id, counted h (List.mem_of_getElem? there), fun _ => rfl⟩
  tokens t mem := ⟨g, List.mem_of_getElem? at', token t (Option.mem_toList.mp mem)⟩

section
variable {T N : Type} {read : core.ops.function.Fn T event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : T}
  {turn : core.ops.function.FnMut N Unit (Option Usize)}
  {sel : Option roce_selective.HostSelectiveRoceState} {a : Raw} {stop : U64}

/-- The rule for the loop: `P` holds for a list that no turn changes, and each turn of `restart_one` extends it. `P` starts with the
    positions that are still to come. -/
private theorem loop_each {Good : List image.FlowGeneratorState → Prop}
    {P : N → List image.FlowGeneratorState → List image.FlowGeneratorState → List (event.PayloadId × U64) → Prop}
    (none' : ∀ {n n' l}, turn.call_mut n () = ok (none, n') → Good l → P n l l [])
    (more : ∀ {n n' : N} {l : List image.FlowGeneratorState} {i : Usize} {g g' o records records'},
      turn.call_mut n () = ok (some i, n') → Good l → l[i.val]? = some g →
      scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records') →
      Good (l.set i.val g') ∧ ∀ {m new}, P n' (l.set i.val g') m new → P n l m (o.toList ++ new)) : ∀ back s next records timers,
    Holds (scalar.pfc.resume.restart_all_loop turn read back a stop s sel next ctx records timers) fun v =>
      v.1 = .Ok () → Good s.val → ∃ s' new, v.2.2.2 = back s' ∧ v.2.2.1.val = timers.val ++ new ∧ P next s.val s'.val new := by
  apply scalar.pfc.resume.restart_all_loop.fixpoint_induct turn read a stop sel ctx
    (fun loop => ∀ back s next records timers, Holds (loop back s next records timers) fun v =>
      v.1 = .Ok () → Good s.val → ∃ s' new, v.2.2.2 = back s' ∧ v.2.2.1.val = timers.val ++ new ∧ P next s.val s'.val new)
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop step back s next records timers v run fine counted
    beta_reduce at run
    obtain ⟨⟨o, next1⟩, turns, run⟩ := bound run
    cases o with
    | none => cases same run; exact ⟨s, [], rfl, by simp, none' turns counted⟩
    | some position =>
    try dsimp only [uncurry] at run
    obtain ⟨g, at', run⟩ := bound run
    have at' : s.val[position.val]? = some g := by
      unfold stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index Slice.index_usize at at'
      split at at' <;> simp_all
    obtain ⟨⟨result, g1, records1⟩, restart, run⟩ := bound run
    try dsimp only at run
    obtain ⟨⟨table, put⟩, set', run⟩ := bound run
    obtain rfl : put = fun t => t := by
      unfold stage_index.ProbedTable.set at set'
      obtain ⟨⟨_, _⟩, _, set'⟩ := bound set'
      obtain ⟨_, _, set'⟩ := bound set'
      cases same set'; rfl
    have items : table.items.val = s.val.set position.val g1 := by
      unfold stage_index.ProbedTable.set Slice.index_mut_usize Slice.index_usize at set'
      obtain ⟨⟨t, put⟩, borrow, set'⟩ := bound set'
      obtain ⟨t', read', borrow⟩ := bound borrow
      cases same borrow
      obtain ⟨s1, write, set'⟩ := bound set'
      cases same set'
      unfold Slice.update at write
      split at write
      · simp at write
      · cases same write; simp [Slice.set, Slice.setAtNat]
    cases result with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨r, eq, run⟩ := bound run
      cases same run
      simp at eq
      rw [← eq] at fine; cases fine
    | Ok o =>
    obtain ⟨good, first⟩ := more turns counted at' restart
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    rw [← items] at good first
    cases o with
    | none =>
      obtain ⟨s', new, last, list, rest⟩ := step _ _ _ _ _ v run fine good
      exact ⟨s', new, last, list, first rest⟩
    | some t =>
      obtain ⟨timers1, push, run⟩ := bound run
      obtain ⟨s', new, last, list, rest⟩ := step _ _ _ _ _ v run fine good
      have pushed : timers1.val = timers.val ++ [t] := DispatchProof.Route.pushed push
      exact ⟨s', t :: new, last, by rw [list, pushed]; simp, first rest⟩

/-- **`restart_all` on the shipped code**, from its success alone. -/
theorem restarted_all {gens after : stage_index.ProbedTable image.FlowGeneratorState} {next : N}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    {timers' : alloc.vec.Vec (event.PayloadId × U64)}
    (run : scalar.pfc.resume.restart_all turn read a stop gens sel next ctx records (alloc.vec.Vec.new _) =
      ok (.Ok (), after, records', timers')) (counted : ∀ g ∈ gens.items.val, Counted sel g) :
    Restarts sel gens.items.val after.items.val timers'.val := by
  unfold scalar.pfc.resume.restart_all at run
  obtain ⟨⟨r, records1, timers1, last⟩, loop, run⟩ := bound run
  cases same run
  obtain ⟨s', new, rfl, list, all⟩ := loop_each (Good := fun l => ∀ g ∈ l, Counted sel g) (P := fun _ => Restarts sel) (fun _ => .none)
    (fun _ counted at' restart => by
      obtain ⟨one, token⟩ := restarted_one (counted _ (List.mem_of_getElem? at')) restart
      have first := Restarts.one at' counted one token
      exact ⟨first.counted, first.trans⟩) _ _ _ _ _ _ loop rfl counted
  have : timers'.val = new := by simpa using list
  exact this ▸ all

/-- **`restart_all` changes the senders only by calls of `restart_one`**, one after the other. -/
theorem restarted_each {gens after : stage_index.ProbedTable image.FlowGeneratorState} {next : N}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    {timers' : alloc.vec.Vec (event.PayloadId × U64)} {P : List image.FlowGeneratorState → List image.FlowGeneratorState → Prop}
    (run : scalar.pfc.resume.restart_all turn read a stop gens sel next ctx records (alloc.vec.Vec.new _) =
      ok (.Ok (), after, records', timers')) (none' : ∀ l, P l l)
    (more : ∀ {l m : List image.FlowGeneratorState} {i : Nat} {g g' o records records'}, l[i]? = some g →
      scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records') → P (l.set i g') m → P l m) :
    P gens.items.val after.items.val := by
  unfold scalar.pfc.resume.restart_all at run
  obtain ⟨⟨r, records1, timers1, last⟩, loop, run⟩ := bound run
  cases same run
  obtain ⟨s', new, rfl, list, all⟩ := loop_each (Good := fun _ => True) (P := fun _ l m _ => P l m) (fun _ _ => none' _)
    (fun _ _ at' restart => ⟨trivial, fun rest => more at' restart rest⟩) _ _ _ _ _ _ loop rfl trivial
  exact all

/-- **The senders `l` become `m`**: those at the places `ps` start again, one after the other, each by the step `One`, and they
    ask for the timers `ts`. -/
inductive Awakens (One : image.FlowGeneratorState → Option (event.PayloadId × U64) → image.FlowGeneratorState → Prop) :
    List Usize → List image.FlowGeneratorState → List image.FlowGeneratorState → List (event.PayloadId × U64) → Prop
  | done {l} : Awakens One [] l l []
  | more {p ps l m g o g' ts} (at' : l[p.val]? = some g) (one : One g o g') (rest : Awakens One ps (l.set p.val g') m ts) :
      Awakens One (p :: ps) l m (o.toList ++ ts)

/-- **`restart_all` for a list of places** calls `restart_one` for each of them, in this order. -/
theorem awakens {turn : core.ops.function.FnMut (alloc.vec.Vec Usize × Usize) Unit (Option Usize)} {positions : alloc.vec.Vec Usize}
    {gens after : stage_index.ProbedTable image.FlowGeneratorState}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} {timers' : alloc.vec.Vec (event.PayloadId × U64)}
    (next : ∀ ps i, turn.call_mut (ps, i) () = (do
      let (o, at1) ← scalar.pfc.resume.next (alloc.vec.Vec.deref ps) i
      ok (o, (ps, at1))))
    (run : scalar.pfc.resume.restart_all turn read a stop gens sel (positions, 0#usize) ctx records (alloc.vec.Vec.new _) =
      ok (.Ok (), after, records', timers')) :
    Awakens (fun g o g' => ∃ records records', scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records'))
      positions.val gens.items.val after.items.val timers'.val := by
  unfold scalar.pfc.resume.restart_all at run
  obtain ⟨⟨r, records1, timers1, last⟩, loop, run⟩ := bound run
  cases same run
  have list : ∀ ps : alloc.vec.Vec Usize, (alloc.vec.Vec.deref ps).val = ps.val := fun ps => by simp [alloc.vec.Vec.deref]
  obtain ⟨s', new, rfl, eq, all⟩ := loop_each (Good := fun _ => True) (P := fun n l m ts => Awakens (fun g o g' =>
      ∃ records records', scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records')) (n.1.val.drop n.2.val) l m ts)
    (fun {n n' l} turns _ => by
      obtain ⟨ps, i⟩ := n
      rw [next, scalar.pfc.resume.next] at turns
      split at turns <;> rename_i more
      · obtain ⟨_, step, turns⟩ := bound turns
        obtain ⟨_, inc, step⟩ := bound step
        obtain ⟨_, read, step⟩ := bound step
        cases same step
        cases same turns
      · have : ps.val.drop i.val = [] := by
          simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, list] at more
          exact List.drop_eq_nil_iff.mpr (by omega)
        simp only [this]
        exact .done)
    (fun {n n' l i g g' o _ _} turns _ at' restart => ⟨trivial, fun {m new} rest => by
      obtain ⟨ps, j⟩ := n
      rw [next, scalar.pfc.resume.next] at turns
      split at turns <;> rename_i more
      · obtain ⟨_, step, turns⟩ := bound turns
        obtain ⟨j1, inc, step⟩ := bound step
        obtain ⟨p, read, step⟩ := bound step
        cases same step
        cases same turns
        have inc : j1.val = j.val + 1 := by
          have := UScalar.add_equiv j 1#usize
          rw [inc] at this
          simpa using this.2.1
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, list] at read
        cases here : ps.val[j.val]? with
        | none => simp [here] at read
        | some q =>
          rw [here] at read
          obtain rfl : q = i := same read
          have : ps.val.drop j.val = q :: ps.val.drop j1.val := by
            obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp here
            rw [List.drop_eq_getElem_cons inside, eq, inc]
          simp only [this]
          exact .more at' ⟨_, _, restart⟩ rest
      · simp at turns⟩) _ _ _ _ _ _ loop rfl trivial
  have : timers'.val = new := by simpa using eq
  simpa [this] using all

end

/-! ## What the host then sends -/

/-- The wake of the transmitter, if there is one, and then the restarted pacers. -/
def restartOps (node : event.NodeId) (now : U64) (ready : Option event.PayloadId)
    (timers : List (event.PayloadId × U64)) : List scalar.ChildEmission :=
  (ready.map fun id => (⟨node, .TxReady, id, now⟩ : scalar.ChildEmission)).toList ++
    timers.map fun t => ⟨node, .PacingTimer, t.1, t.2⟩

/-- The wake is due at once. -/
theorem restartOps_due {node : event.NodeId} {now : U64} {ready : Option event.PayloadId} {timers : List (event.PayloadId × U64)} :
    ∀ o ∈ restartOps node now ready timers, o.kind = .TxReady → o.time_ns = now := by
  intro o inside is
  rcases List.mem_append.mp inside with inside | inside
  · cases ready <;> simp at inside
    subst inside; rfl
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp inside
    cases is

/-- A row of these. -/
def Resumes (a : Raw) (timers : List (event.PayloadId × U64)) (row : Recorded) : Prop :=
  row.event.target = a.target ∧ row.marked = false ∧
    (row.event.kind = .TxReady ∨ row.event.kind = .PacingTimer ∧ ∃ t ∈ timers, row.event.payload = t.1)

/-- The two copies of the loop of `issue` are the same function. -/
private theorem pacers {loop : U64 → Slice (event.PayloadId × U64) → Children → Usize →
      Result (core.result.Result Unit scalar.ExecutionError × U64 × Children)} {a : Raw}
    (unfolds : ∀ cursor timers children i, loop cursor timers children i =
      if i < Slice.len timers then do
        let p ← Slice.index_usize timers i
        let (r, cursor1, children1) ← scalar.switch.ChildEmission.emit ⟨a.target, .PacingTimer, p.1, p.2⟩ a.target cursor
          a children
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => do
          let i2 ← i + 1#usize
          loop cursor1 timers children1 i2
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
            (core.convert.FromSame scalar.ExecutionError) residual
          ok (r1, cursor1, children1)
      else ok (.Ok (), cursor, children))
    (timers : Slice (event.PayloadId × U64)) : ∀ (rest : List (event.PayloadId × U64)) (cursor : U64) (children : Children) (i : Usize) {last out},
      timers.val.drop i.val = rest → loop cursor timers children i = ok (.Ok (), last, out) →
      ∃ rows, Batch a cursor children rows last out ∧
        rows.map Recorded.wire = emits a cursor.val (rest.map fun t => ⟨a.target, .PacingTimer, t.1, t.2⟩) ∧
        ∀ row ∈ rows, Resumes a timers.val row := by
  intro rest
  induction rest with
  | nil =>
    intro cursor children i last out left run
    rw [unfolds] at run
    have done : ¬i < Slice.len timers := by
      have := List.drop_eq_nil_iff.mp left
      simp only [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length] ; omega
    rw [if_neg done] at run
    cases same run
    exact ⟨[], .nil .., rfl, by simp⟩
  | cons t rest ih =>
    intro cursor children i last out left run
    rw [unfolds] at run
    have at' : timers.val[i.val]? = some t := by
      have := congrArg (·[0]?) left
      simpa using this
    have more : i < Slice.len timers := by
      have := (List.getElem?_eq_some_iff.mp at').1
      simp only [UScalar.lt_equiv, Slice.len_val]; simpa only [Slice.length] using this
    rw [if_pos more] at run
    obtain ⟨p, read, run⟩ := bound run
    obtain rfl : p = t := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, at'] at read
      exact (same read).symm
    obtain ⟨⟨r, cursor1, children1⟩, send, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨i2, inc, run⟩ := bound run
    have inc : i2.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [inc] at this
      simpa using this.2.1
    have rest' : timers.val.drop i2.val = rest := by
      rw [inc, ← List.drop_drop, left]; rfl
    obtain ⟨phase, token_named, wrote⟩ := emitted_one rfl send
    obtain ⟨rows, batch, wires, all⟩ := ih cursor1 children1 i2 rest' run
    refine ⟨⟨⟨⟨p.2, phase, a.target, cursor⟩, a.target, .PacingTimer, p.1⟩, none, false⟩ :: rows, .cons wrote batch, ?_, ?_⟩
    · rw [List.map_cons, wires, (wrote_spec wrote).2.1]
      simp only [emits, Recorded.wire, EventProof.wire, EventProof.key, token_named, List.map_cons, List.mapIdx_cons, Nat.add_zero,
        Nat.add_assoc, Nat.add_comm 1]
    · intro row mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨rfl, rfl, .inr ⟨rfl, p, List.mem_of_getElem? at', rfl⟩⟩
      · exact all row mem

/-- **`issue` on the shipped code**, from its success alone. -/
theorem resumed {a : Raw} {seq last : U64} {ready : Option event.PayloadId} {timers : Slice (event.PayloadId × U64)}
    {before out : Children} (run : scalar.pfc.resume.issue a seq ready timers before = ok (.Ok (), last, out)) :
    ∃ rows, Batch a seq before rows last out ∧
      rows.map Recorded.wire = emits a seq.val (restartOps a.target a.key.time_ns ready timers.val) ∧
      ∀ row ∈ rows, Resumes a timers.val row := by
  unfold scalar.pfc.resume.issue at run
  cases ready with
  | none =>
    exact pacers (loop := fun c t ch i => scalar.pfc.resume.issue_loop0 a c t ch i)
      (fun _ _ _ _ => by rw [scalar.pfc.resume.issue_loop0]; rfl) timers timers.val _ _ 0#usize (by simp) run
  | some id =>
    obtain ⟨⟨r, cursor1, children1⟩, send, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨row, shape, target, plain, timer, inc, wrote⟩ := woken send
    obtain ⟨rows, batch, wires, all⟩ := pacers (a := a)
      (loop := fun c t ch i => scalar.pfc.resume.issue_loop1 a.key.time_ns a.key.phase a.key.origin_node
        a.key.origin_seq a.target a.kind a.payload c t ch i)
      (fun _ _ _ _ => by rw [scalar.pfc.resume.issue_loop1]; rfl) timers timers.val _ _ 0#usize (by simp) run
    refine ⟨row :: rows, .cons wrote batch, ?_, ?_⟩
    · rw [List.map_cons, shape, wires, inc]
      simp only [restartOps, emits, Option.map_some, Option.toList_some, List.singleton_append,
        List.mapIdx_cons, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
      rfl
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨target, plain, .inl timer⟩
      · exact all r mem

/-! ## The host -/

/-- A sender table as the host stores it. -/
def keptSenders (gens : stage_index.ProbedTable image.FlowGeneratorState) : alloc.vec.Vec image.FlowGeneratorState :=
  ⟨gens.items⟩

/-- The sender table that the host lends. -/
def lentSenders (gens : alloc.vec.Vec image.FlowGeneratorState) : stage_index.ProbedTable image.FlowGeneratorState :=
  ⟨gens.slice⟩

/-- The parts of a host, lent from any shape of the store, for a call that writes the
    senders, the port and the event counter. -/
theorem senders_lent {x : Rust} {node : image.NodeDescriptor} {v : scalar.HostView} {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (run : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back)) :
    ∃ s, (states x.hosts)[node.state_slot.val]? = some s ∧ v.generators = lentSenders s.generators ∧
      v.pfc = s.pfc ∧ v.roce_selective = s.roce_selective ∧ v.egress_link = s.egress_link ∧
      v.in_service = s.in_service ∧ v.tx_ready_pending = s.tx_ready_pending ∧ v.queue = s.queue ∧
      v.packets = x.packets ∧ v.next_origin_seq = s.next_origin_seq ∧
      ∀ gens wake seq pfc, Rehomed x (back (.Ok ({ v with
          generators := gens, tx_ready_pending := wake, next_origin_seq := seq, pfc := pfc }, index)))
        node.state_slot.val { s with
          generators := keptSenders gens, tx_ready_pending := wake, next_origin_seq := seq, pfc := pfc } := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  try dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
    image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at run
  cases same run
  exact ⟨s, at' ▸ E.state, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun gens wake seq pfc => rehomed E at' _⟩

/-- **A call that restarts pairs of the host owes this for the run.** -/
theorem Restarts.renewed {sentBits : SentBits} {indices : List stage_index.HostStageSlot} {ledger ledger' : Ledger}
    {net net' : image.SimulationImage} {slot : Nat} {s s' : image.HostState} {timers : List (event.PayloadId × U64)}
    (R : Restarts s.roce_selective s.generators.val s'.generators.val timers)
    (sel : s'.roce_selective = s.roce_selective) (receivers : receiversOf s' = receiversOf s)
    (stages : s'.stages = s.stages) :
    Renewed (row sentBits indices ledger net slot s).rest (row sentBits indices ledger' net' slot s').rest := by
  refine .sends (fun i g at' done => ?_) (fun _ g mem => ?_) R.fixed (congrArg recorded sel) rfl receivers
    (fun i g g' at' there tcp => ?_) (.of stages) (.still (congrArg (·.val) stages) rfl)
  · obtain ⟨g', there, one⟩ := R.each i g at'
    exact ⟨g', there, congrArg Prod.fst one.fixed, one.idle done⟩
  · change Counted s'.roce_selective g
    rw [sel]; exact R.counted g mem
  · obtain ⟨g2, there2, one⟩ := R.each i g at'
    obtain rfl := Option.some.inj (there.symm.trans there2)
    rw [one.tcp tcp]; exact .same

/-- The host keeps its part of the TCP ledger. -/
theorem Restarts.flows {sel : Option roce_selective.HostSelectiveRoceState} {l l' : List image.FlowGeneratorState}
    {timers : List (event.PayloadId × U64)} (R : Restarts sel l l' timers) (id : event.FlowId) :
    (l'.any fun g => decide (g.flow = id)) = l.any fun g => decide (g.flow = id) := by
  have reads : ∀ l : List image.FlowGeneratorState, (l.any fun g => decide (g.flow = id)) =
      (l.map fixedOf).any fun f => decide (f.1 = id) := fun l => by rw [List.any_map]; rfl
  rw [reads, reads, R.fixed]

/-- **The timer of a queue pair carries its token.** `Fits.tokens` says this for
    RoCE. A resume and a credit return also restart HPCC pairs. It is a fact about the image. -/
def Tokens (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ token, tokenOf g = some token →
    (image.packetIdentity token.val).kind = .rocePacingTimer

/-- A pair keeps its token, so this holds in every state that the run reaches. -/
theorem Tokens.here {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust}
    (tokens : Tokens image net) (still : Still net x) {h : RustTime.image.HostState} (host : h ∈ states x.hosts)
    {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) {token : event.PayloadId}
    (is : tokenOf g = some token) : (image.packetIdentity token.val).kind = .rocePacingTimer := by
  have here : h.generators.val.map fixedOf ∈ (senders x).map (·.map fixedOf) :=
    List.mem_map_of_mem (List.mem_map_of_mem (f := fun h : RustTime.image.HostState => h.generators.val) host)
  rw [still.fixed] at here
  obtain ⟨h0, first, same⟩ := List.mem_map.mp here
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := same ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  exact tokens h0 first g0 there token (by unfold tokenOf at is ⊢; rw [eq]; exact is)

/-- The token in the part of a sender that no call changes. -/
def tokenIn : event.FlowId × Transport → Option event.PayloadId
  | (_, .roce token _ _) => some token
  | (_, .hpcc token _ _ _) => some token
  | (_, .swift token ..) => some token
  | _ => none

/-- **The image names the token of each queue pair**, so no new packet has the id of a token. -/
def Pinned (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ token, tokenIn (fixedOf g) = some token →
    token.val ∈ initialPayloadIds image

theorem Pinned.here {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust}
    (pinned : Pinned image net) (still : Still net x) {h : RustTime.image.HostState} (host : h ∈ states x.hosts)
    {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) {token : event.PayloadId}
    (is : tokenIn (fixedOf g) = some token) : token.val ∈ initialPayloadIds image := by
  have here : h.generators.val.map fixedOf ∈ (senders x).map (·.map fixedOf) :=
    List.mem_map_of_mem (List.mem_map_of_mem (f := fun h : RustTime.image.HostState => h.generators.val) host)
  rw [still.fixed] at here
  obtain ⟨h0, first, same⟩ := List.mem_map.mp here
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := same ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  exact pinned h0 first g0 there token (eq ▸ is)

end DispatchProof.HostArm
