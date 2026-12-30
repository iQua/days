import Proof.Local.Network
import Proof.Local.Returns
import Proof.Local.Hpcc
import Proof.Local.Manifest

/-! # A start at a switch while a telemetry record is on its way

The network of [Network.lean](Network.lean) with telemetry at both switches. Packet 7 waits at switch 2. Packet 9 left switch 2 in this round:
the serial engine has its record at switch 3 already, and the worker of switch 3 will get it at the barrier. The start at switch 2 serves
packet 7. After it, the records of both packets are on their way. -/

namespace LocalCase.Hpcc

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof hiding vec slice

def hop (n : U64) : hpcc.HpccIntHop := ⟨0#u64, n, 1000#u64⟩
def record₇ : hpcc.HpccPacketInt := ⟨7#u64, vec []⟩
def record₉ : hpcc.HpccPacketInt := ⟨9#u64, vec [hop 1#u64]⟩

/-- A switch with one FIFO port on `link` that keeps telemetry. -/
def meter (link : U64) (queue : List U64) (records : List hpcc.HpccPacketInt) (h : records.length ≤ 4294967295 := by decide) : image.SwitchState :=
  { physical_switch := link, next_origin_seq := 5#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some link, scheduler := .Fifo, queue_capacity_packets := 100#u64, drop_mark := .TailDrop,
      pfc := some (.Int ⟨1000#u64, true, vec records h⟩), queue := ⟨queue, queue.length⟩, in_service := none, tx_ready_pending := true }] (by simp) }

def piece (id seq : U64) : image.PacketDescriptor := ⟨id, 0#u64, 1000#u64, false, .HpccData ⟨seq, 0#u64, 1000#u32, false⟩⟩
def lies (id seq : U64) : scalar.ResidentPacket := ⟨piece id seq, some 0#u64, 0#u64, 0#u32, false⟩

def m₂ := meter 1#u64 [7#u64] [record₇]
/-- Switch 3 in the serial engine, and without the record that is on its way. -/
def m₃ := meter 2#u64 [] [record₉]
def m₃' := meter 2#u64 [] []

def hosts : scalar.HostStore := .Table ⟨vec [host 0#u64 [] none 0#u64, host 9#u64 [] none 0#u64], vec [seat, seat]⟩
def g : State := state .Summary none hosts [m₂, m₃] [vec [1000#u64], vec [0#u64]] [lies 7#u64 0#u64, lies 9#u64 1#u64] (by decide) (by decide) (by decide)
def k : State := state .Summary none hosts [m₂, m₃'] [vec [1000#u64], vec [0#u64]] [lies 7#u64 0#u64, lies 9#u64 1#u64] (by decide) (by decide) (by decide)
def l : State := state .Summary (some n₂) .Empty [m₂] [vec [1000#u64]] [lies 7#u64 0#u64] (by decide) (by decide) (by decide)

/-- The record of packet 9 is on its way to the port of switch 3. -/
def W : Way := ⟨fun _ _ => none, fun i => ⟨fun c p => if i = 1 ∧ c = 0 ∧ p = 9 then some record₉ else none, [some (if i = 0 then 1#u64 else 2#u64)]⟩⟩

def ready : event.Event := ⟨⟨5#u64, 2#u16, 2#u64, 4#u64⟩, 2#u64, .TxReady, 1#u64⟩

scoped notation "start" => scalar.TransitionState.dispatch_selected true false false

theorem start_local : ∃ l' c o, start l n₂ .SwitchTxReady ready (vec []) (some fresh) = ok (.Ok (), l', c, o) ∧ (o.map fun v => v.val.map fun m => (m.target.val, m.record.payload.val)) = some [(3, 7)] :=
  ⟨_, _, _, by runs [fresh], by simp [vlit]⟩

/-- The hops of a record are copied when the record moves in a table. -/
theorem copied : ∀ l : List hpcc.HpccIntHop, List.mapM_with_length (m := Result) hpcc.HpccIntHop.Insts.CoreCloneClone.clone l = ok ⟨l, rfl⟩
  | [] => rfl
  | h :: l => by
    unfold List.mapM_with_length
    rw [copied l]
    simp only [bind_tc_ok, hpcc.HpccIntHop.Insts.CoreCloneClone.clone]
    rfl

theorem start_serial : ∃ g' c, start g n₂ .SwitchTxReady ready (vec []) none = ok (.Ok (), g', c, none) ∧ ¬Tabled g' :=
  ⟨_, _, by runs [fresh, copied], by simp [Tabled, HostArm.states, vlit]⟩

theorem kept {F : Moving} {t : Telemetry} (no : ∀ r ∈ t.val, F r.payload.val = none) : thin F t = t := alloc.vec.Vec.ext _ _ (by
  rw [thin_val]; exact List.filter_eq_self.mpr fun r mem => by rw [no r mem]; rfl)

theorem ahead : Ahead W g k where
  hosts := by
    refine ⟨rfl, fun i s h => ?_, rfl, rfl⟩
    rcases i with _ | _ | i
    · cases h; exact ⟨.nil, nofun⟩
    · cases h; exact ⟨.nil, nofun⟩
    · cases h
  switches := by
    refine ⟨rfl, fun i s s' h h' => ?_⟩
    rcases i with _ | _ | i
    · cases h; cases h'
      refine ⟨_, rfl, ?_, rfl, fun c q here => ?_⟩
      · simp only [m₂, meter, vec_val, List.mapIdx_cons, List.mapIdx_nil, thinControl]
        rw [show thinInt ((W.port 0).due 0) ⟨1000#u64, true, vec [record₇]⟩ = ⟨1000#u64, true, vec [record₇]⟩ from
          congrArg (hpcc.SwitchIntState.mk _ _) (kept fun _ _ => rfl)]
      · rcases c with _ | c
        · cases here; exact ⟨List.pairwise_singleton _ _, nofun⟩
        · cases here
    · cases h; cases h'
      refine ⟨_, rfl, ?_, rfl, fun c q here => ?_⟩
      · simp only [m₃, meter, vec_val, List.mapIdx_cons, List.mapIdx_nil, thinControl]
        rw [show thinInt ((W.port (0 + 1)).due 0) ⟨1000#u64, true, vec [record₉]⟩ = ⟨1000#u64, true, vec []⟩ from
          congrArg (hpcc.SwitchIntState.mk _ _) (alloc.vec.Vec.ext _ _ (by rw [thin_val]; rfl))]
      · rcases c with _ | c
        · cases here
          refine ⟨List.pairwise_singleton _ _, fun p r h => ?_⟩
          simp only [W] at h
          split at h
          · cases h; exact ⟨List.mem_singleton.mpr rfl, by simp_all; rfl⟩
          · cases h
        · cases here
    · cases h
  rest := rfl

theorem lanes : Part n₂ k l where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ _ h => by simp [seats, HostArm.states, l, state] at h
  level := rfl
  scales := nofun
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, l, state] at h
  switches := fun a h => by simpa [LocalProof.vec, home, k, l, state, n₂, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, home, k, l, state, n₂, slice_val'] using h
  orders := fun _ _ => rfl
  store := by stores [k, lies, piece]
  lstore := by stores [l, lies, piece]
  bare := uncut
  rests := fun p h => by
    cases List.mem_singleton.mp (show p ∈ [7] from h); unfold Idle; simp only [l, entries]; exact ⟨_, rfl, rfl⟩
  held := each (by simp only [k, l, entries]; exact both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩)
    (by simp only [k, l, entries]; exact gone (quiet _)) (by simp only [k, l, entries]; exact gone (quiet _)) fun p a b c => by
    simp only [k, l, entries]; simp [lies, piece, Ne.symm a, Ne.symm c]; exact gone (quiet _)

/-- The packet that waits at switch 2 has no record on its way there. -/
theorem unsent : Unsent W n₂ g ready.payload .SwitchTxReady := by
  intro c s u _ _ p _
  simp [W, home, n₂]

/-- A state has as many tables of SACK blocks as the state with the records on their way. -/
theorem untabled {W : Way} {g k : State} (X : Ahead W g k) (none : ¬Tabled g) : ¬Tabled k := by
  rintro (⟨s, mem, t, has⟩ | ⟨s, mem, q, mem', p, has⟩)
  · rw [X.hosts.rows] at mem
    obtain ⟨i, inside, rfl⟩ := List.mem_mapIdx.mp mem
    exact none (.inl ⟨_, List.getElem_mem inside, t, has⟩)
  · obtain ⟨i, here⟩ := List.getElem?_of_mem mem
    obtain ⟨s₀, at'⟩ : ∃ s₀, g.switch_states.val[i]? = some s₀ := by
      have := (List.getElem?_eq_some_iff.mp here).1
      rw [X.switches.size] at this
      exact ⟨_, List.getElem?_eq_getElem this⟩
    obtain ⟨v, rfl, Q⟩ := X.switches.rows i s₀ s at' here
    dsimp only at mem'
    rw [Q.rows] at mem'
    obtain ⟨c, inside, rfl⟩ := List.mem_mapIdx.mp mem'
    refine none (.inr ⟨s₀, List.mem_of_getElem? at', _, List.getElem_mem inside, ?_⟩)
    revert has
    generalize (s₀.queues.val[c]).pfc = control
    intro has
    cases control with
    | none => cases has
    | some l => cases l <;> cases has; exact ⟨_, rfl⟩

/-- **The start at switch 2**: both calls return and schedule the same events. After it the records of packets 7 and 9 are on their way to
    switch 3, the worker has that of packet 7 in its outbox, and its state is the part of the state without the two records. -/
theorem start_case : ∃ g' l' c o W' k', start g n₂ .SwitchTxReady ready (vec []) none = ok (.Ok (), g', c, none) ∧
    start l n₂ .SwitchTxReady ready (vec []) (some fresh) = ok (.Ok (), l', c, some o) ∧
    Ahead W' g' k' ∧ Part n₂ k' l' ∧ o.val.length = 1 ∧ (W'.port 1 0 7).isSome ∧ (W'.port 1 0 9).isSome := by
  obtain ⟨g', c, serial, plain⟩ := start_serial
  obtain ⟨l', c', o', local', shown⟩ := start_local
  obtain ⟨rfl, W', k', z, ms, X, moved, T, sent, ⟨v, ms', rfl, eq, all⟩, _⟩ := call_hpcc ahead lanes rfl rfl rfl unsent (.switchReady rfl (by decide) uncut) serial local'
  have moved : Switched true false n₂ ready k (vec []) c z k' := moved
  cases (moved.handed T.whole).bare (untabled X plain)
  have eq : v.val = ms' := eq
  simp only [Option.map_some, Option.some.injEq, eq] at shown
  cases sent with
  | none => cases all; cases shown
  | @one t m _ mem aim named post =>
    cases all with | @cons _ m' _ rest near all =>
    cases all
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at shown
    have three : t.id.val = 3 := by rw [aim, ← near.1]; exact shown.1
    have seven : m.record.payload.val = 7 := by rw [← near.2.1]; exact shown.2
    have here : t = n₃ := by
      have mem : t ∈ nodes := mem
      simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd three (by decide)
    subst here
    refine ⟨g', l', c, v, W', k', serial, local', X, T.part, by rw [eq]; rfl, ?_⟩
    cases post with
    | host is => cases is
    | @switch d _ place _ =>
      obtain ⟨_, _, _, less⟩ := place rfl
      have zero : d = 0 := Nat.lt_one_iff.mp less
      subst zero
      exact ⟨by simp [more, home, n₃, seven], by simp [more, home, n₃, seven, W]⟩

/-! ## The barrier

The worker of switch 3 installs the record of packet 9. Then no record is on its way, and its state is a part of the serial state. -/

def l₃ : State := state .Summary (some n₃) .Empty [m₃'] [vec [0#u64]] [lies 9#u64 1#u64] (by decide) (by decide) (by decide)

theorem lanes₃ : Part n₃ k l₃ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ _ h => by simp [seats, HostArm.states, l₃, state] at h
  level := rfl
  scales := nofun
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, l₃, state] at h
  switches := fun a h => by simpa [LocalProof.vec, home, k, l₃, state, n₃, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, home, k, l₃, state, n₃, slice_val'] using h
  orders := fun _ _ => rfl
  store := by stores [k, lies, piece]
  lstore := by stores [l₃, lies, piece]
  bare := uncut
  rests := fun p h => by cases (show p ∈ [] from h)
  held := each (by simp only [k, l₃, entries]; exact gone (quiet _)) (by simp only [k, l₃, entries]; exact gone (quiet _))
    (by simp only [k, l₃, entries]; exact both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩) fun p a b c => by
    simp only [k, l₃, entries]; simp [lies, piece, Ne.symm c]; exact gone (quiet _)

theorem install_local : ∃ l', scalar.TransitionState.install_hpcc_int_at l₃ n₃ (piece 9#u64 1#u64) record₉ = ok (.Ok (), l') := ⟨_, by runs []⟩

/-- Packet 9 leaves switch 3 at its port for link 2. -/
theorem outlet : Outlet net (W.port 1).links n₃ (piece 9#u64 1#u64) 0 := fun _ => by
  refine ⟨2#u64, fun x eq => ?_, fun v links => ?_, by decide⟩
  · rw [route_same (g := l₃) eq rfl]; runs []
  · have run : scalar.egress_slot (alloc.vec.Vec.deref m₃.queues) 2#u64 = ok 0#usize := by runs []
    obtain ⟨b, run', rfl⟩ := egress_links (v := m₃.queues) (v' := v) links 2#u64 0#usize _ run trivial
    exact ⟨_, run', rfl⟩

def message : Message := ⟨3#u64, piece 9#u64 1#u64, record₉⟩

/-- The message for switch 3 has the only record on its way. -/
theorem manifest : Manifest g.image W [message] := by
  have one : (home n₃).val = 1 := by simp [home, n₃]
  refine .cons (t := n₃) (by simp [g, state, net, nodes, n₃, vec_val]) rfl (.switch (c := 0) rfl (by rw [one]; exact outlet) (by rw [one]; rfl)) (.nil (fun _ _ => rfl) fun i c q => ?_)
  show (if i = (home n₃).val ∧ c = 0 then without (W.port i c) record₉ else W.port i c) q = none
  rw [one]
  by_cases h : i = 1 ∧ c = 0
  · rw [ite_eq_left h]; by_cases h' : q = 9 <;> simp [without, W, record₉, h']
  · rw [ite_eq_right h]; simp only [W]; exact ite_eq_right fun a => h ⟨a.1, a.2.1⟩

/-- **The barrier at switch 3**: the worker installs the record, and then its state is its part of the serial state, telemetry included. -/
theorem barrier_case : ∃ l', scalar.TransitionState.install_hpcc_int_at l₃ n₃ message.packet message.record = ok (.Ok (), l') ∧ Part n₃ g l' := by
  obtain ⟨l', run⟩ := install_local
  obtain ⟨W', k', X, P, M, _⟩ := lanes₃.receives ahead manifest rfl (.refl _) (fun t mem same => by
    have mem : t ∈ nodes := mem
    simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> first | rfl | cases same) run
  exact ⟨l', run, M.over X P⟩

end LocalCase.Hpcc
