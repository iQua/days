import Proof.Round.End.CaseGather
import Proof.Round.End.CaseSorts

/-! # The two results of the Reno case

Lean evaluates `finish` for the last state of the serial engine, and `assemble_result` for the LPs that the coordinator has. Packet 0 is at the host and at the switch port, so `gather` finds it twice,
and `distinct` keeps it once. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open LocalCase (run_bind)
open EndCode (ids_to events_to)
open scoped ThreadCase

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

/-! ## The sorts -/

/-- The two packets, and the events that are left, in the order of the result. -/
abbrev first₁ : image.PacketDescriptor := ⟨0#u64, 0#u64, 1000#u64, false, .TcpData ⟨0#u64, 0#u64, false⟩⟩
abbrev second₁ : image.PacketDescriptor := ⟨6#u64, 0#u64, 1000#u64, false, .TcpData ⟨1000#u64, 0#u64, false⟩⟩
abbrev waiting : List event.Event := [arrival, ending, timer]

theorem events_order : waiting.Pairwise fun a b => EventProof.key a.key ≤ EventProof.key b.key := by decide +kernel
theorem events_one : ∀ a ∈ waiting, ∀ b ∈ waiting, EventProof.key a.key = EventProof.key b.key → a = b := by
  intro a ma b mb same
  simp only [waiting, List.mem_cons, List.not_mem_nil, or_false] at ma mb
  rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl <;> first | rfl | exact absurd same (by decide +kernel)

/-- `fel.sorted` returns the events in the order of their keys. -/
theorem sorted_to {l : List event.Event} (small : Nat.ble l.length 4294967295 = true) (perm : waiting.Perm l) :
    fel.sorted fel.sort_events.closure.Insts.CoreOpsFunctionFnOnceTupleVecEventVecEvent ⟨lit l⟩ () = ok (.Ok ⟨lit waiting⟩) := by
  unfold fel.sorted
  apply run_bind (events_to small perm events_order events_one)
  evaluate [waiting, arrival, ending, timer]

theorem packet_one {l : List image.PacketDescriptor} (all : ∀ a ∈ l, a = first₁ ∨ a = second₁) : ∀ a ∈ l, ∀ b ∈ l, a.id.val = b.id.val → a = b := by
  intro a ma b mb same
  rcases all a ma with rfl | rfl <;> rcases all b mb with rfl | rfl <;> first | rfl | exact absurd same (by decide)

/-! ## The serial engine -/

calls left := (match two.out with | .Small q => fel.FutureEvents.into_events heap timers q | _ => fail .panic) using [two.out]
calls resumed := scalar.resumable_packets_loop0 two.state.tcp_sent_segments two.state.packets using [two.state]

theorem left_is : left = ⟨lit waiting⟩ := rfl
/-- **The serial engine sorts the events that are left.** -/
theorem drained₁ : fel.ScalarFutureEvents.into_sorted_with heap timers Lists.storage fel.sort_events.closure.Insts.CoreOpsFunctionFnOnceTupleVecEventVecEvent two.out () = ok (.Ok ⟨lit waiting⟩) := by
  have run := left_eq
  unfold fel.ScalarFutureEvents.into_sorted_with
  simp only [two.out] at run ⊢
  exact run_bind run (left_is ▸ sorted_to rfl (.refl _))

/-- The two packets, as the state of the serial engine has them. -/
abbrev held : List scalar.ResidentPacket := [⟨first₁, some 0#u64, 1#u64, false⟩, ⟨second₁, some 0#u64, 0#u64, false⟩]
theorem held_is : resumed = .Small ⟨lit held⟩ := rfl
theorem held_sorted : scalar.TransitionState.finish.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket.call_once () ⟨lit held⟩ = ok ⟨lit held⟩ := by
  have run := ids_to (key := packet_store.sort_by_payload.closure.Insts.CoreOpsFunctionFnMutTupleShared0VPayloadId scalar.ResidentPacket.Insts.Days_executorPacket_storeResident) (f := ())
    (k := fun a : scalar.ResidentPacket => a.descriptor.id) (fun _ => by
      simp only [packet_store.sort_by_payload.closure.Insts.CoreOpsFunctionFnMutTupleShared0VPayloadId.call_mut,
        scalar.ResidentPacket.Insts.Days_executorPacket_storeResident.payload, bind_ok]) (l := held) (r := held) rfl (.refl _) (by simp) (by
      intro a ma b mb same
      simp only [held, List.mem_cons, List.not_mem_nil, or_false] at ma mb
      rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> first | rfl | exact absurd same (by decide))
  unfold scalar.TransitionState.finish.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket.call_once packet_store.sort_by_payload
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, Std.uncurry_apply_pair, run]
calls described := scalar.descriptors (alloc.vec.Vec.deref ⟨lit held⟩) using [held]
theorem resumes : scalar.resumable_packets scalar.TransitionState.finish.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket two.state.packets two.state.tcp_sent_segments () =
    ok ⟨lit [first₁, second₁]⟩ := by
  unfold scalar.resumable_packets
  apply run_bind resumed_eq
  rw [held_is]
  refine run_bind (p := packet_store.PacketStore.into_sorted_with _ _ _ _ _) (by unfold packet_store.PacketStore.into_sorted_with; exact run_bind rfl held_sorted) ?_
  exact described_eq
calls served := scalar.HostStore.into_states two.state.hosts using [two.state]
noncomputable def parts₁ : result.RunParts := ⟨served, two.state.switch_states, two.state.summary, ⟨lit [first₁, second₁]⟩, two.state.observed_packets, two.state.departures, two.state.arrivals, none, ⟨lit waiting⟩, none⟩
theorem shuffled_nil {A : Type} : (Sorted.shuffled ([] : List A)).val = [] := List.perm_nil.mp (Sorted.shuffled _).property
theorem begun {α : Type} (l : List α) : alloc.vec.IntoIteratorVec.into_iter (⟨lit l⟩ : alloc.vec.Vec α) = ok (over l) := rfl
calls result₁ := result.run_result parts₁ using [parts₁, two.state, served, shuffled_nil, ↓begun, ↓ended]
/-- **The serial engine returns its result.** -/
theorem finishes : scalar.TransitionState.finish two.state ⟨lit waiting⟩ = ok result₁ := by
  unfold scalar.TransitionState.finish
  apply run_bind (a := ()) rfl
  apply run_bind served_eq
  apply run_bind resumes
  apply run_bind (a := none) rfl
  apply run_bind (a := none) rfl
  exact result₁_eq

/-! ## The multicore engine -/

abbrev sorting := cpu.end.sort_packets image.PacketDescriptor.Insts.Days_executorPacket_storeResident image.PacketDescriptor.Insts.CoreMarkerCopy image.PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor
abbrev distinctly := cpu.end.distinct image.PacketDescriptor.Insts.Days_executorPacket_storeResident image.PacketDescriptor.Insts.CoreMarkerCopy image.PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor
/-- `sort_packets` in two steps. -/
theorem sorting_to {l r t : List image.PacketDescriptor} {n : Usize} (small : Nat.ble l.length 4294967295 = true) (perm : r.Perm l) (order : r.Pairwise fun a b => a.id.val ≤ b.id.val)
    (all : ∀ a ∈ r, a = first₁ ∨ a = second₁) (keeps : distinctly (lit r) = ok (.Ok n, lit t)) {out} (cut : alloc.vec.Vec.truncate alloc.alloc.Global ⟨lit t⟩ n = ok out) : sorting ⟨lit l⟩ = ok (.Ok (), out) := by
  have run := ids_to (key := cpu.end.sort_packets.closure.Insts.CoreOpsFunctionFnMutTupleShared1TPayloadId image.PacketDescriptor.Insts.Days_executorPacket_storeResident image.PacketDescriptor.Insts.CoreMarkerCopy
    image.PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor) (f := ()) (k := fun a : image.PacketDescriptor => a.id) (fun _ => by
      simp only [cpu.end.sort_packets.closure.Insts.CoreOpsFunctionFnMutTupleShared1TPayloadId.call_mut, image.PacketDescriptor.Insts.Days_executorPacket_storeResident.payload, bind_ok]) small perm order (packet_one all)
  unfold sorting cpu.end.sort_packets
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, Std.uncurry_apply_pair, run, keeps, core.result.Result.Insts.CoreOpsTry.branch, cut]

/-! `distinct` keeps packet 0 once. -/

calls kept₃ := distinctly (lit [first₁, first₁, second₁]) using [distinctly]
calls kept₂ := distinctly (lit [first₁, second₁]) using [distinctly]

theorem cuts {A : Type} {l : List A} {n : Usize} (small : Nat.ble l.length 4294967295 = true) : alloc.vec.Vec.truncate alloc.alloc.Global ⟨lit l⟩ n = ok ⟨lit (l.take n.val)⟩ := by
  have val : (⟨lit l⟩ : alloc.vec.Vec A).val = l := lit_val _ small
  simp only [alloc.vec.Vec.truncate, val, from_lit]
theorem news {A : Type} : alloc.vec.Vec.new A = v [] := (alloc.vec.Vec.eq_iff _ _).mpr (Eq.trans (by simp) (lit_val [] rfl).symm)
theorem either : ∀ a ∈ [first₁, first₁, second₁], a = first₁ ∨ a = second₁ := by simp
theorem either' : ∀ a ∈ [first₁, second₁], a = first₁ ∨ a = second₁ := by simp
theorem residents : sorting gathered.2.1.resident_packets = ok (.Ok (), ⟨lit [first₁, second₁]⟩) :=
  sorting_to (l := [first₁, second₁, first₁]) (r := [first₁, first₁, second₁]) rfl (.cons _ (.swap ..)) (by simp) either kept₃_eq (cuts rfl)
theorem ledger : sorting gathered.2.1.tcp_segment_ledger = ok (.Ok (), ⟨lit [first₁, second₁]⟩) :=
  sorting_to (l := [second₁, first₁]) (r := [first₁, second₁]) rfl (.swap ..) (by simp) either' kept₂_eq (cuts rfl)
theorem pending : fel.sort_events gathered.2.1.pending_events = ok (.Ok ⟨lit waiting⟩) :=
  sorted_to (l := [ending, timer, arrival]) rfl ((List.Perm.swap ending arrival [timer]).trans (.cons ending (.swap timer arrival [])))
/-- The gathered parts after the sorts. -/
noncomputable abbrev parts₂ : cpu.end.GatheredLps := { gathered.2.1 with resident_packets := ⟨lit [first₁, second₁]⟩, tcp_segment_ledger := ⟨lit [first₁, second₁]⟩, pending_events := ⟨lit waiting⟩ }
theorem gathers_all : cpu.end.gather_lps heap timers compiled took₂.2.1.lps = ok (.Ok parts₂) := by
  unfold cpu.end.gather_lps
  apply run_bind hosts₁_eq
  apply run_bind ports₁_eq
  apply run_bind none₄_eq
  have run : cpu.end.gather heap timers took₂.2.1.lps empty₀ (v []) = ok (.Ok (), gathered.2.1, v []) := gathered_eq
  unfold empty₀ at run
  simp only [news, alloc.collections.btree.map.BTreeMapKVGlobal.new, bind_ok, run, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, residents, ledger, pending, spray_is,
    core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
calls hosts₂ := cpu.end.owned_states gathered.2.1.host_states using [gathered, ↓begun, ↓taken, ↓ended]
calls ports₂ := cpu.end.owned_states gathered.2.1.switch_states using [gathered, ↓begun, ↓taken, ↓ended]
calls joined := cpu.end.with_segments ⟨lit [first₁, second₁]⟩ (alloc.vec.Vec.deref ⟨lit [first₁, second₁]⟩) using [solo]
noncomputable def parts₃ : result.RunParts := ⟨hosts₂, ports₂, gathered.2.1.summary, joined, gathered.2.1.observed_packets, gathered.2.1.departures, gathered.2.1.arrivals, none, ⟨lit waiting⟩, none⟩
calls result₂ := result.run_result parts₃ using [parts₃, gathered, hosts₂, ports₂, joined, shuffled_nil, ↓begun, ↓ended]
/-- **The multicore engine returns its result.** -/
theorem assembles : cpu.end.assemble_result heap timers compiled took₂.2.1.lps .Summary = ok (.Ok result₂) := by
  unfold cpu.end.assemble_result
  simp only [gathers_all, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, parts₂, hosts₂_eq, ports₂_eq, joined_eq]
  exact run_bind result₂_eq rfl

end DispatchProof.Accept.Reno.Whole
