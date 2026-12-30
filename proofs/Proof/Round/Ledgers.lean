import Proof.Local.Part
import Proof.Dispatch.TcpLedger
import Proof.Dispatch.SackSender

/-! # The ledger of a worker at the start

The serial engine builds one ledger from the TCP segments of the image, and takes out of it what the hosts have acknowledged. A sender with a SACK row keeps its own scoreboard, so
its segments do not enter (`seeding`). The worker of a host does the same with the segments of the
flows that start there. The result is the part of the serial ledger that belongs to these flows (`segments_agree`), because each step changes the entry of one flow. -/

namespace RoundProof.Opening

open Aeneas Aeneas.Std Result RustTime DispatchProof LocalProof
open DispatchProof.Start hiding State Packet Table
open TcpLedger (Table Ordered Aside)

local notation "ledger" => alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal
local notation "part" => TcpLedger.slice

/-- The steps go through the list from the first table to the last. -/
inductive Through {α : Type} (step : Table → α → Table → Prop) : Table → List α → Table → Prop
  | nil {l} : Through step l [] l
  | cons {l m k x xs} : step l x m → Through step m xs k → Through step l (x :: xs) k

theorem Through.append {α : Type} {step : Table → α → Table → Prop} {l m k : Table} {xs ys : List α} (one : Through step l xs m) (two : Through step m ys k) :
    Through step l (xs ++ ys) k := by
  induction one with
  | nil => exact two
  | cons a _ ih => exact .cons a (ih two)

theorem Through.unique {α : Type} {step : Table → α → Table → Prop} (det : ∀ {l x a b}, step l x a → step l x b → a = b) {l a b : Table} {xs : List α}
    (one : Through step l xs a) (two : Through step l xs b) : a = b := by
  induction one with
  | nil => cases two; rfl
  | cons s _ ih => cases two with | cons s' rest => cases det s s'; exact ih rest

/-- The part of the last table is what the steps for the part give. -/
theorem Through.sliced {α : Type} {step : Table → α → Table → Prop} {keep : event.FlowId → Bool} (mine : α → Bool)
    (on : ∀ {l x m}, mine x = true → Ordered l.entries → step l x m → step (part keep l) x (part keep m))
    (off : ∀ {l x m}, mine x = false → Ordered l.entries → step l x m → part keep m = part keep l)
    (sorted : ∀ {l x m}, Ordered l.entries → step l x m → Ordered m.entries)
    {l k : Table} {xs : List α} (start : Ordered l.entries) (run : Through step l xs k) : Through step (part keep l) (xs.filter mine) (part keep k) ∧ Ordered k.entries := by
  induction run with
  | nil => exact ⟨.nil, start⟩
  | @cons l m k x xs s _ ih =>
    obtain ⟨rest, last⟩ := ih (sorted start s)
    refine ⟨?_, last⟩
    cases h : mine x with
    | true => rw [List.filter_cons_of_pos h]; exact .cons (on h start s) rest
    | false => rw [List.filter_cons_of_neg (by simp [h]), ← off h start s]; exact rest

def Put (l : Table) (p : Packet) (m : Table) : Prop := tcp_ledger.seed_segment ledger l p = ok (.Ok (), m)
def Acked (l : Table) (a : event.FlowId × U64) (m : Table) : Prop := tcp_ledger.acknowledge_segments ledger l a.1 a.2 = ok (.Ok (), m)

/-- The acknowledgments of the TCP senders of a host. -/
def acks (gs : List image.FlowGeneratorState) : List (event.FlowId × U64) := gs.filterMap fun g => match g.kind with
  | .Tcp t => some (g.flow, t.highest_ack)
  | _ => none

theorem acks_flow {gs : List image.FlowGeneratorState} {a} (mem : a ∈ acks gs) : ∃ g ∈ gs, g.flow = a.1 := by
  obtain ⟨g, mem, is⟩ := List.mem_filterMap.mp mem
  refine ⟨g, mem, ?_⟩
  split at is
  · cases is; rfl
  · cases is

private theorem host_loop {gs : Slice image.FlowGeneratorState} (n : Nat) : ∀ {i : Usize} {l m : Table}, gs.val.length - i.val = n →
    tcp_ledger.acknowledge_host_loop ledger l gs i = ok (.Ok (), m) → Through Acked l (acks (gs.val.drop i.val)) m := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l m left run
    rw [tcp_ledger.acknowledge_host_loop] at run
    split at run
    · obtain ⟨g, read, run⟩ := bound run
      obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
      rw [List.drop_eq_getElem_cons inside, is]
      have skip : (∀ t, g.kind ≠ .Tcp t) → (do let j ← i + 1#usize; tcp_ledger.acknowledge_host_loop ledger l gs j) = ok (.Ok (), m) →
          Through Acked l (acks (g :: gs.val.drop (i.val + 1))) m := fun no run => by
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        have rest := ih _ (by omega) rfl run
        rw [step] at rest
        have : acks (g :: gs.val.drop (i.val + 1)) = acks (gs.val.drop (i.val + 1)) := by
          unfold acks
          rw [List.filterMap_cons_none]
          split
          · rename_i t h; exact absurd h (no t)
          · rfl
        rwa [this]
      cases kind : g.kind with
      | Tcp t =>
        simp only [kind] at run
        obtain ⟨⟨r, l'⟩, one, run⟩ := bound run
        obtain ⟨c, branch, run⟩ := bound run
        rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        have rest := ih _ (by omega) rfl run
        rw [step] at rest
        have : acks (g :: gs.val.drop (i.val + 1)) = (g.flow, t.highest_ack) :: acks (gs.val.drop (i.val + 1)) := by
          unfold acks
          rw [List.filterMap_cons_some (b := (g.flow, t.highest_ack)) (by rw [kind])]
        rw [this]
        exact .cons one rest
      | _ => simp only [kind] at run; exact skip (fun t h => by rw [kind] at h; cases h) run
    · rename_i done
      cases same run
      rw [List.drop_eq_nil_of_le (by simpa [UScalar.lt_equiv] using done)]
      exact .nil

private theorem hosts_acked {hosts : Slice image.HostState} (n : Nat) : ∀ {i : Usize} {l m : Table}, hosts.val.length - i.val = n →
    tcp_ledger.normalize_image_loop ledger l hosts i = ok (.Ok (), m) → Through Acked l ((hosts.val.drop i.val).flatMap fun h => acks h.generators.val) m := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l m left run
    rw [tcp_ledger.normalize_image_loop] at run
    split at run
    · obtain ⟨h, read, run⟩ := bound run
      obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
      obtain ⟨⟨r, l'⟩, one, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      have rest := ih _ (by omega) rfl run
      rw [step] at rest
      rw [List.drop_eq_getElem_cons inside, is, List.flatMap_cons]
      have first := host_loop _ rfl one
      simp only [alloc.vec.Vec.deref, Slice.from_val, UScalar.ofNatCore_val_eq, List.drop_zero] at first
      exact first.append rest
    · rename_i done
      cases same run
      rw [List.drop_eq_nil_of_le (by simpa [UScalar.lt_equiv] using done)]
      exact .nil

private theorem borrow_empty (f : event.FlowId) :
    alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_mut ⟨[]⟩ f = ok (none, fun _ => ⟨[]⟩) := by
  unfold alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal.queue_mut
    alloc.collections.btree.map.BTreeMap.get_mut
  simp [Entries.split]

/-- An empty ledger has nothing to acknowledge. -/
private theorem idle_acks {l : Table} (none' : l.entries = []) : ∀ xs : List (event.FlowId × U64), Through Acked l xs l
  | [] => .nil
  | a :: xs => .cons (by obtain ⟨es⟩ := l; cases none'; unfold Acked tcp_ledger.acknowledge_segments; dsimp only; rw [borrow_empty, bind_ok]; rfl) (idle_acks none' xs)

private theorem normalized {hosts : Slice image.HostState} {l out : Table} (one : tcp_ledger.normalize_image ledger l hosts = ok (.Ok (), out)) :
    Through Acked l (hosts.val.flatMap fun h => acks h.generators.val) out := by
  unfold tcp_ledger.normalize_image at one
  obtain ⟨b, ask, one⟩ := bound one
  cases b with
  | true =>
    cases same one
    have none' : l.entries = [] := by
      change alloc.collections.btree.map.BTreeMap.is_empty alloc.alloc.Global.Insts.CoreAllocAllocatorClone l = _ at ask
      simpa [alloc.collections.btree.map.BTreeMap.is_empty] using ask
    exact idle_acks none' _
  | false => simpa using hosts_acked _ rfl one

private theorem packets_put {packets : Slice Packet} {hosts : Slice image.HostState} (n : Nat) : ∀ {i : Usize} {l out : Table}, packets.val.length - i.val = n →
    tcp_ledger.seed_loop ledger packets hosts l i = ok (.Ok out) →
      ∃ mid, Through Put l (packets.val.drop i.val) mid ∧ Through Acked mid (hosts.val.flatMap fun h => acks h.generators.val) out := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l out left run
    rw [tcp_ledger.seed_loop] at run
    split at run
    · obtain ⟨p, read, run⟩ := bound run
      obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
      obtain ⟨⟨r, l'⟩, one, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      obtain ⟨mid, first, rest⟩ := ih _ (by omega) rfl run
      rw [step] at first
      rw [List.drop_eq_getElem_cons inside, is]
      exact ⟨mid, .cons one first, rest⟩
    · rename_i done
      obtain ⟨⟨r, l'⟩, one, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      cases same run
      refine ⟨l, by rw [List.drop_eq_nil_of_le (by simpa [UScalar.lt_equiv] using done)]; exact .nil, ?_⟩
      exact normalized one

/-- **What a successful import did**, step by step. -/
theorem seeded_through {hosts : Slice image.HostState} {packets : Slice Packet} {out : Table} (run : tcp_ledger.seed_packets hosts packets = ok (.Ok out)) :
    ∃ mid, Through Put ⟨[]⟩ packets.val mid ∧ Through Acked mid (hosts.val.flatMap fun h => acks h.generators.val) out := by
  unfold tcp_ledger.seed_packets tcp_ledger.seed at run
  obtain ⟨l, new, run⟩ := bound run
  obtain rfl : (⟨[]⟩ : Table) = l := same new
  simpa using packets_put _ rfl run

/-- A packet without a sequence number does not change the ledger. -/
theorem Put.none {l m : Table} {p : Packet} (no : isTcpData p = false) (run : Put l p m) : m = l := by
  unfold Put tcp_ledger.seed_segment at run
  cases kind : p.kind <;> rw [kind] at run
  case TcpData => simp [isTcpData, kind] at no
  all_goals cases same run; rfl

/-- Steps that change nothing can be left out. -/
theorem Through.drop {α : Type} {step : Table → α → Table → Prop} (keep : α → Bool) {l k : Table} {xs : List α}
    (idle : ∀ x ∈ xs, keep x = false → ∀ {l m}, step l x m → m = l) (run : Through step l xs k) : Through step l (xs.filter keep) k := by
  induction run with
  | nil => exact .nil
  | @cons l m k x xs s _ ih =>
    have rest := ih fun y mem => idle y (List.mem_cons_of_mem _ mem)
    cases h : keep x with
    | true => rw [List.filter_cons_of_pos h]; exact .cons s rest
    | false => rw [List.filter_cons_of_neg (by simp [h]), ← idle x List.mem_cons_self h s]; exact rest

private theorem rowless {im : image.SimulationImage} (n : Nat) : ∀ {i : Usize}, im.host_states.val.length - i.val = n →
    image.SimulationImage.has_sack_loop im i = ok false → ∀ h ∈ im.host_states.val.drop i.val, image.TcpReceivers.sack h.tcp_receivers = ok none := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i left run
    rw [image.SimulationImage.has_sack_loop] at run
    split at run
    · obtain ⟨h, read, run⟩ := bound run
      obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp (vec_at read)
      obtain ⟨o, ask, run⟩ := bound run
      cases o with
      | some => cases same run
      | none =>
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        rw [List.drop_eq_getElem_cons inside, is]
        intro h' mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ask
        · rw [← step] at mem; exact ih _ (by omega) rfl run h' mem
    · rename_i done
      rw [List.drop_eq_nil_of_le (by simpa [UScalar.lt_equiv] using done)]
      exact fun _ mem => absurd mem List.not_mem_nil

/-- Without a SACK table at the hosts no sender has a row. -/
theorem unsacked {im : image.SimulationImage} (tables : ∀ h ∈ im.host_states.val, image.TcpReceivers.sack h.tcp_receivers = ok none) (f : event.FlowId) : sacked im f = false := by
  unfold sacked
  split
  swap; · rfl
  · rename_i s is
    have run := Result.match.isOk.mp is
    exfalso
    unfold image.SimulationImage.sack_sender at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Break => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at run
    | Continue w =>
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Break => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at run
    | Continue n =>
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨o, read, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases cf with
    | Break => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at run
    | Continue h =>
    have mem : h ∈ im.host_states.val := by
      cases o with
      | none => cases same branch
      | some h' => cases same branch; exact List.mem_of_getElem? (by simpa [core.slice.Slice.get, alloc.vec.Vec.deref] using read)
    dsimp only at run
    rw [tables h mem, bind_ok] at run
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at run

private theorem image_put {im : image.SimulationImage} (n : Nat) : ∀ {i : Usize} {l out : Table}, im.initial_packets.val.length - i.val = n →
    tcp_ledger.seed_image_loop im l i = ok (.Ok out) →
      ∃ mid, Through Put l ((im.initial_packets.val.drop i.val).filter (seeding im)) mid ∧
        Through Acked mid (im.host_states.val.flatMap fun h => acks h.generators.val) out := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i l out left run
    rw [tcp_ledger.seed_image_loop] at run
    split at run
    · obtain ⟨p, read, run⟩ := bound run
      obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp (vec_at read)
      rw [List.drop_eq_getElem_cons inside, is]
      have skip : seeding im p = false → (do let j ← i + 1#usize; tcp_ledger.seed_image_loop im l j) = ok (.Ok out) →
          ∃ mid, Through Put l ((p :: im.initial_packets.val.drop (i.val + 1)).filter (seeding im)) mid ∧
            Through Acked mid (im.host_states.val.flatMap fun h => acks h.generators.val) out := fun no run => by
        obtain ⟨j, step, run⟩ := bound run
        have step := next step
        obtain ⟨mid, first, rest⟩ := ih _ (by omega) rfl run
        rw [step] at first
        exact ⟨mid, by rw [List.filter_cons_of_neg (by simp [no])]; exact first, rest⟩
      obtain ⟨⟨pk, b⟩, ask, run⟩ := bound run
      obtain ⟨rfl, rfl⟩ : pk = p.kind ∧ b = isTcpData p := by
        unfold isTcpData
        cases kind : p.kind <;> rw [kind] at ask <;> cases same ask <;> exact ⟨rfl, rfl⟩
      dsimp only [uncurry] at run
      split at run
      case isFalse no => exact skip (by unfold seeding; simp [no]) run
      rename_i data
      obtain ⟨o, row, run⟩ := bound run
      split at run
      case isFalse has =>
        refine skip ?_ run
        unfold seeding; rw [sacked_read row]
        cases o <;> simp_all [core.option.Option.is_none]
      rename_i bare
      obtain ⟨⟨r, l'⟩, one, run⟩ := bound run
      dsimp only [uncurry] at run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      obtain ⟨mid, first, rest⟩ := ih _ (by omega) rfl run
      rw [step] at first
      have on : seeding im p = true := by
        unfold seeding; rw [sacked_read row, data]
        cases o <;> simp_all [core.option.Option.is_none]
      exact ⟨mid, by rw [List.filter_cons_of_pos on]; exact .cons one first, rest⟩
    · rename_i done
      obtain ⟨⟨r, l'⟩, one, run⟩ := bound run
      dsimp only [uncurry] at run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      cases same run
      exact ⟨l, by rw [List.drop_eq_nil_of_le (by simpa [UScalar.lt_equiv] using done)]; exact .nil, by simpa [alloc.vec.Vec.deref, Slice.from_val] using normalized (hosts := im.host_states.deref) one⟩

/-- **What a successful import of an image did**: it put the segments of the senders without a SACK row, and took out what the hosts have acknowledged. -/
theorem image_through {im : image.SimulationImage} {out : Table} (run : tcp_ledger.seed_image im = ok (.Ok out)) :
    ∃ mid, Through Put ⟨[]⟩ (im.initial_packets.val.filter (seeding im)) mid ∧ Through Acked mid (im.host_states.val.flatMap fun h => acks h.generators.val) out := by
  unfold tcp_ledger.seed_image at run
  obtain ⟨b, ask, run⟩ := bound run
  cases b with
  | true =>
    rw [ite_eq_left rfl] at run
    obtain ⟨l, new, run⟩ := bound run
    obtain rfl : (⟨[]⟩ : Table) = l := same new
    simpa using image_put _ rfl run
  | false =>
    rw [ite_eq_right (by decide)] at run
    obtain ⟨mid, puts, acked⟩ := seeded_through run
    simp only [alloc.vec.Vec.deref, Slice.from_val] at puts acked
    exact ⟨mid, puts.drop _ fun p _ no => Put.none (by rw [← seeding_plain (unsacked (by simpa using rowless _ rfl ask) p.flow)]; exact no), acked⟩

/-- The segments that the worker of LP `n` gets: those of its senders without a SACK row. -/
def seeds (im : image.SimulationImage) (n : Node) : List Packet := im.initial_packets.val.filter fun p => seeding im p && owns im n p.flow

/-- **The ledger of a worker is the part of the serial ledger that belongs to the flows of its host.** -/
theorem segments_agree {im : image.SimulationImage} {n : Node} {own : Slice image.HostState} {segments : Slice Packet} {g l : Table} {h : image.HostState}
    (serial : tcp_ledger.seed_image im = ok (.Ok g)) (mine : tcp_ledger.seed_packets own segments = ok (.Ok l))
    (one : own.val = [h]) (here : im.host_states.val[(home n).val]? = some h) (given : segments.val = seeds im n)
    (place : ∀ (i : Nat) h', im.host_states.val[i]? = some h' → ∀ v ∈ h'.generators.val, owns im n v.flow = decide (i = (home n).val)) :
    l = part (owns im n) g ∧ Ordered g.entries := by
  obtain ⟨mid, puts, acked⟩ := image_through serial
  obtain ⟨mid', puts', acked'⟩ := seeded_through mine
  obtain ⟨p, sorted⟩ := puts.sliced (step := Put) (keep := owns im n) (fun p => owns im n p.flow)
    (fun is sorted run => TcpLedger.seeded_slice is sorted run)
    (fun is sorted run => congrArg alloc.collections.btree.map.BTreeMap.mk ((TcpLedger.seeded sorted run).1 _ is))
    (fun sorted run => (TcpLedger.seeded sorted run).2) List.Pairwise.nil
  obtain ⟨a, sorted⟩ := acked.sliced (step := Acked) (keep := owns im n) (fun a => owns im n a.1)
    (fun is sorted run => TcpLedger.acknowledged_slice is sorted run)
    (fun is sorted run => congrArg alloc.collections.btree.map.BTreeMap.mk ((TcpLedger.acknowledged sorted run).1 _ is))
    (fun sorted run => (TcpLedger.acknowledged sorted run).2) sorted
  refine ⟨?_, sorted⟩
  rw [given, seeds, show (fun p => seeding im p && owns im n p.flow) = fun p => owns im n p.flow && seeding im p from funext fun _ => Bool.and_comm _ _,
    ← List.filter_filter] at puts'
  cases puts'.unique (fun a b => congrArg Prod.snd (same (a.symm.trans b))) p
  have flows : (im.host_states.val.flatMap fun h => acks h.generators.val).filter (fun a => owns im n a.1) = own.val.flatMap fun h => acks h.generators.val := by
    obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp here
    have cut : im.host_states.val = im.host_states.val.take (home n).val ++ h :: im.host_states.val.drop ((home n).val + 1) := by
      rw [← is, ← List.drop_eq_getElem_cons inside, List.take_append_drop]
    have away : ∀ (i : Nat) h', i ≠ (home n).val → im.host_states.val[i]? = some h' → (acks h'.generators.val).filter (fun a => owns im n a.1) = [] := fun i h' other at' => by
      refine List.filter_eq_nil_iff.mpr fun a mem => ?_
      obtain ⟨v, mem, eq⟩ := acks_flow mem
      rw [← eq, place i h' at' v mem]; simpa using other
    have all : (acks h.generators.val).filter (fun a => owns im n a.1) = acks h.generators.val := by
      refine List.filter_eq_self.mpr fun a mem => ?_
      obtain ⟨v, mem, eq⟩ := acks_flow mem
      rw [← eq, place _ h here v mem]; simp
    rw [cut, one, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append, all]
    have left : ((im.host_states.val.take (home n).val).flatMap fun h => acks h.generators.val).filter (fun a => owns im n a.1) = [] := by
      rw [List.filter_flatMap]
      refine List.flatMap_eq_nil_iff.mpr fun h' mem => ?_
      obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
      have low := (List.getElem?_eq_some_iff.mp at').1
      rw [List.length_take] at low
      rw [List.getElem?_take_of_lt (by omega)] at at'
      exact away i h' (by omega) at'
    have right : ((im.host_states.val.drop ((home n).val + 1)).flatMap fun h => acks h.generators.val).filter (fun a => owns im n a.1) = [] := by
      rw [List.filter_flatMap]
      refine List.flatMap_eq_nil_iff.mpr fun h' mem => ?_
      obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
      rw [List.getElem?_drop] at at'
      exact away _ h' (by omega) at'
    rw [left, right]; simp
  rw [flows] at a
  exact acked'.unique (fun a b => congrArg Prod.snd (same (a.symm.trans b))) a

end RoundProof.Opening
