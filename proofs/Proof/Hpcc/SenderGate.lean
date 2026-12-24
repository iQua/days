import Proof.Hpcc.Sender
import Proof.Credit.Units

/-!
# The gate of the host link

Before a pacing tick, `gate_tick` reads the host link. A link with credit is closed for a sender if
its next packet costs more units than the credits. Any other link is closed if a controller pauses
the class of the flow. On a closed link the sender does nothing, and the host remembers it if it
has bytes to send.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime
open HpccSpec (Flow Sender Pacer Status)
open Run

/-- The controllers that pause class `cls` of the link. -/
def pausers (host : image.HostPfcState) (cls : Nat) : List event.NodeId :=
  (host.paused_by_controller.val[cls]?.map (·.entries)).getD []

/-- The units that the next packet of the sender costs. -/
def nextUnits (f : Flow) (s : Sender) (credit : image.CreditEgressState) : Nat :=
  if s.next < f.total then CreditSpec.cost credit.unit_bytes.val (f.wire s.next) else 0

/-- Whether the link is closed for class `cls` and this sender. -/
def linkClosed (host : image.HostPfcState) (cls : Nat) (f : Flow) (s : Sender) : Prop :=
  match host.extra with
  | some (.Credit credit) | some (.CreditHpcc credit _) => credit.available_credits.val < nextUnits f s credit
  | some (.Hpcc state) => state.link_pfc = true ∧ pausers host cls ≠ []
  | none => pausers host cls ≠ []

/-- `packet_units` that returned gives the cost in whole units. -/
theorem units_cost {credit : image.CreditEgressState} {size n : U64}
    (units : credit.packet_units size = ok n) : n.val = CreditSpec.cost credit.unit_bytes.val size.val := by
  rcases Nat.eq_zero_or_pos credit.unit_bytes.val with none' | unit
  · have zero : size = 0#u64 := by
      by_contra a
      have b : credit.unit_bytes = 0#u64 := UScalar.eq_of_val_eq (by simpa using none')
      simp [image.CreditEgressState.packet_units, a, b, core.num.U64.div_ceil, UScalar.div_ceil] at units
    simp only [image.CreditEgressState.packet_units, zero, ↓reduceIte] at units
    cases same units
    simp [CreditSpec.cost, DaysExecutor.ceilDiv, none', zero]
  · obtain ⟨m, run, value⟩ := CreditProof.egress_units credit size unit
    cases same (units.symm.trans run)
    exact value

/-- The test of a link with credit. -/
theorem credit_test {hops : Nat} {g q history} {credit : image.CreditEgressState} {blocked : Bool}
    (valid : SenderHolds hops g q history)
    (run : (do
      let needed ← if q.next_psn < q.pacer.total_bytes then do
          let o ← scalar.hpcc.packet_wire_bytes (disarmed q) q.next_psn
          let wire ← lift (core.option.Option.unwrap_or o core.num.U64.MAX)
          image.CreditEgressState.packet_units credit wire
        else ok 0#u64
      ok (decide (credit.available_credits < needed))) = ok blocked) :
    blocked = true ↔ credit.available_credits.val < nextUnits (flowOf q) (senderOf g q history) credit := by
  obtain ⟨n, cost, run⟩ := bound run
  have value : n.val = nextUnits (flowOf q) (senderOf g q history) credit := by
    unfold nextUnits
    by_cases more : q.next_psn < q.pacer.total_bytes
    · rw [ite_eq_left more] at cost
      rw [ite_eq_left (by exact (UScalar.lt_equiv _ _).mp more)]
      obtain ⟨o, size, cost⟩ := bound cost
      obtain ⟨w, wire, paid⟩ := bound cost
      obtain ⟨o', size', wirev⟩ := packet_wire_bytes_refines (disarmed q) q.next_psn
      cases same (size.symm.trans size')
      have fits : HpccSpec.packetPayloadBytes q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.next_psn.val +
          q.int_wire_bytes.val ≤ HpccSpec.maxU64 := by
        have := valid.flow.wire
        simp only [flowOf] at this
        unfold HpccSpec.packetPayloadBytes; omega
      simp only at wirev
      rw [ite_eq_left fits] at wirev
      obtain ⟨v, rfl, vv⟩ := Option.map_eq_some_iff.mp wirev
      rw [← same wire] at paid
      have paid : credit.packet_units v = ok n := paid
      rw [units_cost paid, vv]; rfl
    · rw [ite_eq_right more] at cost
      rw [ite_eq_right (by exact mt (UScalar.lt_equiv _ _).mpr more), ← same cost]; rfl
  rw [← same run, ← value]
  simp [UScalar.lt_equiv]

/-- The test of a link without credit. -/
theorem pause_test {host : image.HostPfcState} {cls : Usize} {blocked : Bool}
    (run : (do
      let set ← Array.index_usize host.paused_by_controller cls
      let n ← alloc.collections.btree.set.BTreeSet.len
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone set
      ok (n != 0#usize)) = ok blocked) :
    blocked = true ↔ pausers host cls.val ≠ [] := by
  obtain ⟨set, read, run⟩ := bound run
  obtain ⟨n, count, run⟩ := bound run
  have here : pausers host cls.val = set.entries := by
    unfold pausers
    have := read
    unfold Array.index_usize at this
    split at this
    · simp at this
    · rename_i x h
      rw [← same this]
      have h : host.paused_by_controller.val[cls.val]? = some x := h
      rw [h]; rfl
  rw [here, ← same run]
  unfold alloc.collections.btree.set.BTreeSet.len at count
  split at count
  · rename_i small
    have : n.val = set.entries.length := by
      rw [← same count]
      change (BitVec.ofNat _ _).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by
        have := Usize.max_def
        have : 0 < 2 ^ Usize.numBits := Nat.two_pow_pos _
        have same : UScalarTy.Usize.numBits = Usize.numBits := by simp [Usize.numBits]
        rw [same]; omega)
    simp [bne_iff_ne, UScalar.eq_equiv, this]
  · simp at count

/-- What the host stores for a sender that waits for the link: its position, in the set of its class. -/
def parkedAt (host : image.HostPfcState) (cls : Usize) (position : Usize) (host' : image.HostPfcState) : Prop :=
  ∃ set set' new, host.pause_parked.index_usize cls = ok set ∧
    alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      core.cmp.OrdUsize set position = ok (new, set') ∧
    host' = { host with pause_parked := host.pause_parked.set cls set' }

/-- What the gate leaves behind on `link`. -/
def Gated (hops : Nat) (position : Usize) (net : image.SimulationImage) (flow : event.FlowId)
    (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry)
    (link : Option image.HostPfcState) (closed : Bool) (g' : image.FlowGeneratorState)
    (link' : Option image.HostPfcState) : Prop :=
  (closed = false ∧ g' = g ∧ link' = link ∧ (∀ host, link = some host → ∀ cls : U8,
      scalar.image_flow_priority net flow = ok (.Ok cls) →
      ¬ linkClosed host cls.val (flowOf q) (senderOf g q history))) ∨
  (closed = true ∧ ∃ host host' : image.HostPfcState, ∃ cls : U8, link = some host ∧ link' = some host' ∧
      scalar.image_flow_priority net flow = ok (.Ok cls) ∧
      linkClosed host cls.val (flowOf q) (senderOf g q history) ∧
      senderOf g' (disarmed q) history = (senderOf g q history).pause ∧
      SenderHolds hops g' (disarmed q) history ∧ g'.kind = .Hpcc (disarmed q) ∧
      SenderStill g q g' (disarmed q) ∧
      if (senderOf g q history).waits (flowOf q) then
        parkedAt host (core.convert.num.FromUsizeU8.from cls) position host'
      else host' = host)

/-- The part of the gate after the test. -/
private theorem gated {hops : Nat} {position net flow g q closed g' link'} {history} {host : image.HostPfcState}
    {cls : U8} {blocked : Bool} {out : Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize →
      image.HostPfcState}
    (valid : SenderHolds hops g q history) (free : q.window_parked = false)
    (prio : scalar.image_flow_priority net flow = ok (.Ok cls))
    (test : blocked = true ↔ linkClosed host cls.val (flowOf q) (senderOf g q history))
    (put : ∀ p, out p = { host with pause_parked := p })
    (run : (if blocked = true then do
        let parked1 ← if q.next_psn < q.pacer.total_bytes then
            if q.snd_una < q.pacer.total_bytes then do
              let (bs, index_mut_back) ← Array.index_mut_usize host.pause_parked (core.convert.num.FromUsizeU8.from cls)
              let (_, bs1) ← alloc.collections.btree.set.BTreeSet.insert
                alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdUsize bs position
              ok (index_mut_back bs1)
            else ok host.pause_parked
          else ok host.pause_parked
        let generator1 ← scalar.hpcc.settle_sender
          { g with next_emission := { g.next_emission with status := image.GeneratorStatus.Blocked } } (disarmed q)
        ok ((core.result.Result.Ok true : core.result.Result Bool scalar.ExecutionError),
          { generator1 with kind := image.FlowGeneratorKind.Hpcc (disarmed q) }, some (out parked1))
      else ok (core.result.Result.Ok false, g, some (out host.pause_parked))) = ok (.Ok closed, g', link')) :
    Gated hops position net flow g q history (some host) closed g' link' := by
  cases blocked with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    refine .inl ⟨rfl, rfl, by rw [put], fun host1 eq cls1 prio1 shut => ?_⟩
    cases eq
    have := same (prio.symm.trans prio1)
    cases this
    exact absurd (test.mpr shut) (by simp)
  | true =>
    simp only [ite_true] at run
    obtain ⟨parked1, park, run⟩ := bound run
    obtain ⟨g1, store, run⟩ := bound run
    cases same run
    -- The sender without its tick.
    have base : senderOf { g with next_emission := { g.next_emission with status := image.GeneratorStatus.Blocked } } (disarmed q)
        history = (senderOf g q history).pause := by
      have p : pacerOf .Blocked g.next_emission.departure_time_ns (disarmed q) = .idle := by
        unfold pacerOf; simp only [free, Bool.false_eq_true, ite_false]
      show { senderOf g q history with pacer := pacerOf .Blocked g.next_emission.departure_time_ns (disarmed q) } = _
      rw [p]; rfl
    have core := settle (q := disarmed q) (hops := hops) (history := history) valid.flow
      (by rw [base]; exact HpccSpec.pause_valid valid.sender) store
      ⟨fun _ => free, fun _ => rfl, fun _ _ => .inl rfl⟩ (by rw [base]; exact valid.quiet) valid.token (.Hpcc (disarmed q))
    rw [base] at core
    have still := core.2.2
    refine .inr ⟨rfl, host, _, cls, rfl, rfl, prio, test.mp rfl, core.1, core.2.1, rfl,
      ⟨still.flow, still.rng, still.arrivals, still.payload, still.config, still.mtu, still.total, still.interval,
        still.overhead, still.rto, still.token⟩, ?_⟩
    have waits : (senderOf g q history).waits (flowOf q) =
        (decide (q.next_psn.val < q.pacer.total_bytes.val) && decide (q.snd_una.val < q.pacer.total_bytes.val)) := rfl
    rw [waits, put]
    by_cases a : q.next_psn < q.pacer.total_bytes
    · rw [ite_eq_left a] at park
      by_cases b : q.snd_una < q.pacer.total_bytes
      · rw [ite_eq_left b] at park
        rw [ite_eq_left (by simp [(UScalar.lt_equiv _ _).mp a, (UScalar.lt_equiv _ _).mp b])]
        obtain ⟨⟨set, back⟩, read, park⟩ := bound park
        obtain ⟨⟨new, set'⟩, insert, park⟩ := bound park
        unfold Array.index_mut_usize at read
        obtain ⟨x, get, eq⟩ := bound read
        cases same eq
        exact ⟨set, set', new, get, insert, by rw [← same park]⟩
      · rw [ite_eq_right b] at park
        rw [ite_eq_right (by simp [mt (UScalar.lt_equiv _ _).mpr b]), ← same park]
    · rw [ite_eq_right a] at park
      rw [ite_eq_right (by simp [mt (UScalar.lt_equiv _ _).mpr a]), ← same park]

/-- **The gate.** An open link changes nothing. A closed link stops the sender (`Sender.pause`),
and the host remembers it exactly if it has bytes to send (`Sender.waits`). -/
theorem gate_spec {hops : Nat} {position net flow g q link closed g' link'} {history}
    (valid : SenderHolds hops g q history) (free : q.window_parked = false)
    (run : scalar.hpcc.gate_tick position net flow g (disarmed q) link = ok (.Ok closed, g', link')) :
    Gated hops position net flow g q history link closed g' link' := by
  unfold scalar.hpcc.gate_tick at run
  cases link with
  | none =>
    cases same run
    exact .inl ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
  | some host =>
  obtain ⟨⟨o, back⟩, parts, run⟩ := bound run
  unfold image.HostPfcState.link_tick_parts_mut at parts
  -- A link without credit.
  have pauses (open' : ∀ cls : Nat, linkClosed host cls (flowOf q) (senderOf g q history) ↔ pausers host cls ≠ [])
      (o' : o = some (host.paused_by_controller, host.pause_parked, none))
      (put : ∀ p, back (some (host.paused_by_controller, p, none)) = { host with pause_parked := p }) :
      Gated hops position net flow g q history (some host) closed g' link' := by
    subst o'
    dsimp only at run
    obtain ⟨r, prio, run⟩ := bound run
    obtain ⟨cls, good, run⟩ | ⟨e, run⟩ := tried run
    rotate_left
    · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
    dsimp only at run
    rw [good] at prio
    obtain ⟨i, wide, run⟩ := bound run
    have wide := same wide
    subst wide
    obtain ⟨blocked, test, run⟩ := bound run
    exact gated valid free prio ((pause_test test).trans (by
      rw [core.convert.num.FromUsizeU8.from_val_eq]; exact (open' _).symm)) put run
  have credits (c : image.CreditEgressState) (open' : ∀ cls : Nat, linkClosed host cls (flowOf q) (senderOf g q history) ↔
        c.available_credits.val < nextUnits (flowOf q) (senderOf g q history) c)
      (o' : o = some (host.paused_by_controller, host.pause_parked, some c))
      (put : ∀ p, back (some (host.paused_by_controller, p, some c)) = { host with pause_parked := p }) :
      Gated hops position net flow g q history (some host) closed g' link' := by
    subst o'
    dsimp only at run
    obtain ⟨r, prio, run⟩ := bound run
    obtain ⟨cls, good, run⟩ | ⟨e, run⟩ := tried run
    rotate_left
    · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
    dsimp only at run
    rw [good] at prio
    obtain ⟨i, wide, run⟩ := bound run
    have wide := same wide
    subst wide
    obtain ⟨blocked, test, run⟩ := bound run
    exact gated valid free prio ((credit_test valid test).trans (open' _).symm) put run
  cases extra : host.extra with
  | none =>
    rw [extra] at parts
    cases same parts
    exact pauses (fun _ => by unfold linkClosed; rw [extra]) rfl (fun _ => by rw [extra])
  | some e =>
    rw [extra] at parts
    cases e with
    | Credit c =>
      cases same parts
      exact credits c (fun _ => by unfold linkClosed; rw [extra]) rfl (fun _ => by rw [extra])
    | CreditHpcc c h =>
      cases same parts
      exact credits c (fun _ => by unfold linkClosed; rw [extra]) rfl (fun _ => by rw [extra])
    | Hpcc h =>
      by_cases pfc : h.link_pfc = true
      · simp only [ite_true, pfc] at parts
        cases same parts
        exact pauses (fun _ => by unfold linkClosed; rw [extra]; simp [pfc]) rfl (fun _ => by rw [extra])
      · simp only [ite_true] at parts
        rw [ite_eq_right pfc] at parts
        cases same parts
        cases same run
        exact .inl ⟨rfl, rfl, rfl, fun host1 eq _ _ shut => by
          cases eq; unfold linkClosed at shut; rw [extra] at shut; exact pfc shut.1⟩

end HpccProof
