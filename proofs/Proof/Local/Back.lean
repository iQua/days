import Proof.Local.AheadBase

/-! # The barrier installs the records that were on their way

A worker installs each record that it finds in a batch into the state of its LP. The serial engine did this when it sent the packet. So
the record leaves the map of the records on their way, and `k` gets it. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {W : Way} {g k g' : State} {n : Node}

/-- The records on their way without the one that arrives. -/
def without (F : Moving) (r : hpcc.HpccPacketInt) : Moving := fun p => if p = r.payload.val then none else F p

/-- The record of `packet` is on its way to `n`, and it arrives now. -/
inductive Lands (net : image.SimulationImage) (W : Way) (n : Node) (packet : Packet) (r : hpcc.HpccPacketInt) : Way → Prop
  | host : n.kind = .Host → W.host (home n).val r.payload.val = some r →
      Lands net W n packet r ⟨fun i => if i = (home n).val then without (W.host i) r else W.host i, W.port⟩
  | switch {c} : n.kind = .Switch → Outlet net (W.port (home n).val).links n packet c → W.port (home n).val c r.payload.val = some r →
      Lands net W n packet r ⟨W.host, fun i => ⟨fun d => if i = (home n).val ∧ d = c then without (W.port i d) r else W.port i d, (W.port i).links⟩⟩

/-- The table without the records on their way takes the record. -/
theorem install_due {F : Moving} {t : Telemetry} {r : hpcc.HpccPacketInt} (f : Full F t.val) (due : F r.payload.val = some r) :
    hpcc.live_int_insert (thin F t) r = ok (true, thin (without F r) t) ∧ Full (without F r) t.val := by
  obtain ⟨mem, _⟩ := f.has _ _ due
  have room : (thin F t).val.length < Usize.max := by
    refine lt_of_lt_of_le ?_ t.property
    rw [thin_val]
    refine List.length_filter_lt_length_iff_exists.mpr ⟨r, mem, ?_⟩
    simp [due]
  obtain ⟨b, u, run, _⟩ := HpccProof.live_int_insert_spec (thin F t) r (sorted_iff.mp f.sorted.thin) room
  obtain ⟨rfl, rfl, full⟩ := insert_back (F' := without F r) f due (fun _ => rfl) run
  exact ⟨run, full⟩

/-- The part of the state without the records on their way takes the record too, and has it then as the serial state does. -/
theorem install_back {packet : Packet} {rec : hpcc.HpccPacketInt} {W' : Way} (A : Ahead W g k) (whole : g.local_node = none) (plain : g.image.spray = none) (due : Lands g.image W n packet rec W')
    (seated : n.kind = .Host → seats k.hosts (home n).val ≠ none) (place : n.kind = .Switch → g.switch_states.val[(home n).val]? ≠ none) :
    ∃ k', scalar.TransitionState.install_hpcc_int_at k n packet rec = ok (.Ok (), k') ∧ Beside W' g.image g k' := by
  have whole' : k.local_node = none := by rw [A.rest]; exact whole
  unfold scalar.TransitionState.install_hpcc_int_at
  simp only [scalar.TransitionState.local_state_slot, whole', scalar.state_slot, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases due with
  | host kind due =>
    simp only [kind]
    obtain ⟨o, back, enter, missing⟩ := entry_returns k.hosts (home n)
    cases o with
    | none =>
      refine absurd ?_ (seated kind)
      unfold seats
      rcases missing rfl with h | h <;> rw [h] <;> simp
    | some pair =>
    obtain ⟨s', j⟩ := pair
    have E := HostArm.entered enter
    have at' := E.state
    rw [A.hosts.rows, List.getElem?_mapIdx] at at'
    cases here : (HostArm.states g.hosts)[(home n).val]? with
    | none => rw [here] at at'; cases at'
    | some s =>
    rw [here] at at'
    cases at'
    have full := A.hosts.full _ _ here
    rw [enter]
    have mem := (full.has _ _ due).1
    have done : ∀ {l' : image.HostPfcState}, thinLink (without (W.host (home n).val) rec) s.pfc = some l' → Full (without (W.host (home n).val) rec) (linkRecords s.pfc) →
        Beside ⟨fun i => if i = (home n).val then without (W.host i) rec else W.host i, W.port⟩ g.image g { k with hosts := back (some ({ s with pfc := some l' }, j)) } := fun {l'} is full' => by
      refine ⟨⟨⟨?_, fun m u at' => ?_, ?_, ?_⟩, A.switches, ?_⟩, whole, rfl⟩
      · rw [E.stored, A.hosts.rows]
        apply List.ext_getElem?
        intro m
        have inside := (List.getElem?_eq_some_iff.mp here).1
        by_cases h : (home n).val = m
        · subst h
          rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left (by simpa using inside), List.getElem?_mapIdx, here]
          simp only [Option.map_some, ite_true, is]
        · rw [List.getElem?_set, ite_eq_right h, List.getElem?_mapIdx, List.getElem?_mapIdx]
          simp only [ite_eq_right (Ne.symm h)]
      · by_cases h : m = (home n).val
        · subst h
          cases here.symm.trans at'
          dsimp only; rw [ite_eq_left rfl]; exact full'
        · dsimp only; rw [ite_eq_right h]; exact A.hosts.full m u at'
      · rw [E.indexed, ← A.hosts.indices]
        obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.index
        rw [← eq]; exact List.set_getElem_self fits
      · rw [E.formed, A.hosts.tabled]
      · conv_lhs => rw [A.rest]
    cases link : s.pfc with
    | none => simp only [link, linkRecords] at mem; cases mem
    | some l =>
    rcases l with ⟨a, b, _ | _ | u | ⟨c, u⟩, nx⟩
    · simp only [link, linkRecords, records] at mem; cases mem
    · simp only [link, linkRecords, records] at mem; cases mem
    · simp only [link, linkRecords, records] at full
      obtain ⟨run, full'⟩ := install_due full due
      refine ⟨_, ?_, done (l' := ⟨a, b, some (.Hpcc (thinHpcc (without (W.host (home n).val) rec) u)), nx⟩) (by rw [link]) (by rw [link]; exact full')⟩
      simp only [bind_ok, image.HostState.hpcc_state_mut, image.HostPfcState.hpcc_state_mut, link, thinLink, thinPfc, thinExtra, thinHpcc, uncurry, run, ite_true, whole']
    · simp only [link, linkRecords, records] at full
      obtain ⟨run, full'⟩ := install_due full due
      refine ⟨_, ?_, done (l' := ⟨a, b, some (.CreditHpcc c (thinHpcc (without (W.host (home n).val) rec) u)), nx⟩) (by rw [link]) (by rw [link]; exact full')⟩
      simp only [bind_ok, image.HostState.hpcc_state_mut, image.HostPfcState.hpcc_state_mut, link, thinLink, thinPfc, thinExtra, thinHpcc, uncurry, run, ite_true, whole']
  | switch kind out due =>
    simp only [kind]
    obtain ⟨link, route, search, within⟩ := out plain
    have route' := route k (by rw [A.rest])
    obtain ⟨s, here⟩ := Option.ne_none_iff_exists'.mp (place kind)
    obtain ⟨qs, here', Q⟩ := A.switches.at' here
    obtain ⟨back, enter⟩ := mut_of here'
    obtain ⟨slot, search', rfl⟩ := search qs (by
      rw [← Q.links, Q.rows]
      apply List.ext_getElem?; intro m
      simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]; rfl)
    obtain ⟨q, hereQ⟩ : ∃ q, s.queues.val[slot.val]? = some q := ⟨_, List.getElem?_eq_getElem (by rwa [← Q.links, List.length_map] at within)⟩
    obtain ⟨hereQ', full⟩ := Q.at' hereQ
    obtain ⟨backQ, enterQ⟩ := mut_of hereQ'
    have wrote := (mut_get enter).2
    have wroteQ := (mut_get enterQ).2
    have mem := (full.has _ _ due).1
    have inside : ¬slot ≥ alloc.vec.Vec.len qs := by
      have := (List.getElem?_eq_some_iff.mp hereQ').1
      scalar_tac
    have done : ∀ {c' : image.SwitchLinkControl}, thinControl (without (W.port (home n).val slot.val) rec) q.pfc = some c' → Full (without (W.port (home n).val slot.val) rec) (portRecords q.pfc) →
        Beside ⟨W.host, fun i => ⟨fun d => if i = (home n).val ∧ d = slot.val then without (W.port i d) rec else W.port i d, (W.port i).links⟩⟩ g.image g
          { k with switch_states := back { s with queues := backQ { q with pfc := some c' } } } := fun {c'} is full' => by
      have Q' : Queues ⟨fun d => if (home n).val = (home n).val ∧ d = slot.val then without (W.port (home n).val d) rec else W.port (home n).val d, (W.port (home n).val).links⟩ s.queues
          (backQ { q with pfc := some c' }) := by
        refine ⟨?_, Q.links, fun m u at' => ?_⟩
        · rw [wroteQ, Q.rows]
          apply List.ext_getElem?
          intro m
          have inside := (List.getElem?_eq_some_iff.mp hereQ).1
          by_cases h : slot.val = m
          · subst h
            rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left (by simpa using inside), List.getElem?_mapIdx, hereQ]
            simp only [Option.map_some, and_self, ite_true, is]
          · rw [List.getElem?_set, ite_eq_right h, List.getElem?_mapIdx, List.getElem?_mapIdx]
            simp only [show ¬m = slot.val from fun e => h e.symm, and_false, ite_false]
        · by_cases h : m = slot.val
          · subst h
            cases hereQ.symm.trans at'
            dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩]; exact full'
          · dsimp only; rw [ite_eq_right fun e => h e.2]; exact Q.full m u at'
      refine ⟨⟨A.hosts, ⟨by rw [wrote]; simp [A.switches.size], fun m x x' at' at'' => ?_⟩, ?_⟩, whole, rfl⟩
      · rw [wrote, List.getElem?_set] at at''
        by_cases h : (home n).val = m
        · subst h
          rw [ite_eq_left rfl] at at''
          split at at'' <;> cases at''
          cases here.symm.trans at'
          exact ⟨_, rfl, Q'⟩
        · rw [ite_eq_right h] at at''
          obtain ⟨u, eq, U⟩ := A.switches.rows m x x' at' at''
          have : (⟨fun d => if m = (home n).val ∧ d = slot.val then without (W.port m d) rec else W.port m d, (W.port m).links⟩ : PortSet) = W.port m :=
            congrArg (PortSet.mk · (W.port m).links) (funext fun d => ite_eq_right fun e => h e.1.symm)
          exact ⟨u, eq, by dsimp only; rw [this]; exact U⟩
      · conv_lhs => rw [A.rest]
    rw [route']
    simp only [bind_ok, enter, uncurry]
    rw [show scalar.egress_slot (alloc.vec.Vec.deref qs) link = ok slot from search']
    simp only [bind_ok]
    rw [ite_eq_right inside, enterQ]
    cases control : q.pfc with
    | none => simp only [control, portRecords] at mem; cases mem
    | some c =>
    rcases c with p | c | u | ⟨p, u⟩ | ⟨c, u⟩ | t | ⟨r, p, _ | u, t⟩
    · simp only [control, portRecords] at mem; cases mem
    · simp only [control, portRecords] at mem; cases mem
    · simp only [control, portRecords] at full
      obtain ⟨run, full'⟩ := install_due full due
      refine ⟨_, ?_, done (c' := .Int (thinInt (without (W.port (home n).val slot.val) rec) u)) (by rw [control]) (by rw [control]; exact full')⟩
      simp only [bind_ok, image.SwitchQueueState.int_state_mut, thinControl, thinInt, uncurry, run, ite_true, whole']
    · simp only [control, portRecords] at full
      obtain ⟨run, full'⟩ := install_due full due
      refine ⟨_, ?_, done (c' := .PfcInt ⟨p, thinInt (without (W.port (home n).val slot.val) rec) u⟩) (by rw [control]) (by rw [control]; exact full')⟩
      simp only [bind_ok, image.SwitchQueueState.int_state_mut, thinControl, thinInt, uncurry, run, ite_true, whole']
    · simp only [control, portRecords] at full
      obtain ⟨run, full'⟩ := install_due full due
      refine ⟨_, ?_, done (c' := .CreditInt ⟨c, thinInt (without (W.port (home n).val slot.val) rec) u⟩) (by rw [control]) (by rw [control]; exact full')⟩
      simp only [bind_ok, image.SwitchQueueState.int_state_mut, thinControl, thinInt, uncurry, run, ite_true, whole']
    · simp only [control, portRecords] at mem; cases mem
    · simp only [control, portRecords] at mem; cases mem
    · simp only [control, portRecords, Option.map_some, Option.getD_some] at full
      obtain ⟨run, full'⟩ := install_due full due
      refine ⟨_, ?_, done (c' := .Sack ⟨r, p, some (thinInt (without (W.port (home n).val slot.val) rec) u), t⟩) (by rw [control]; rfl) (by rw [control]; exact full')⟩
      simp only [bind_ok, image.SwitchQueueState.int_state_mut, thinControl, thinInt, uncurry, run, ite_true, whole', Option.map_some]

end LocalProof
