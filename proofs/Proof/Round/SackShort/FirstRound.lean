import Proof.Round.SackShort.Turns

/-! # A complete multicore run with TCP SACK

The source starts its transmission before the first horizon. The switch
port merges that message. The next event at 1000 ns is past the 499 ns
stop. The sender keeps its outstanding bytes in its SACK scoreboard. -/

open DispatchProof.Accept.Reno.Whole (arrival first_horizon no_horizon enters port3 message)
open Aeneas Aeneas.Std Result RustTime DaysExecutor
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open RoundProof
open RoundProof.Opening (seated)

namespace DispatchProof.Accept.SackShort

variable (m : FelProof.Live.Mark)

open Classical in
/-- **The workers make one round**, and then no horizon is left. -/
theorem one_round : ∃ w, Rounds m false false compiled.nodes.val none' (some 1#u64) 500#u128
    (seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals) w := by
  generalize start' : seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals = x
  have pending : ∀ n, (x n).events = if n.id.val = 0 then [FelProof.Live.project m one.event] else [] := fun n => by rw [← start']; exact before_round m n
  have states : ∀ n, (x n).state = locals n := fun n => by rw [← start']; rfl
  have host : x one.node = ⟨local0, [FelProof.Live.project m one.event]⟩ := by
    have a := states one.node; have b := pending one.node
    generalize x one.node = s at a b
    cases s; simp only at a b; subst a; subst b; rfl
  obtain ⟨l', puts⟩ := enters (l := local3) rfl message.packet
  let y : image.NodeDescriptor → Seat := fun n => if n.id.val = 0 then sender m else x n
  let z : image.NodeDescriptor → Seat := Function.update y port3 ⟨l', [FelProof.Live.project m arrival]⟩
  let fs : image.NodeDescriptor → List Mail := fun n => if n.id.val = 0 then [message] else []
  have mail : compiled.nodes.val.flatMap fs = [message] := by rw [all_nodes]; rfl
  have selected (n) (_ : n ∈ compiled.nodes.val) : workerPorts (x n).state.image = ok true := by
    rw [states, show (locals n).image = compiled by unfold locals; split <;> rfl]
    exact worker_ports accepts
  refine ⟨z, .round (y := y) (z := z) (fs := fs) (minima := lit [some 0#u64]) ⟨?_, ?_⟩ first_horizon selected (fun n mem => ?_) (mail ▸ ?_)
    (.over (minima := lit [some 1000#u64]) ⟨?_, ?_⟩ no_horizon)⟩
  · intro t mem
    rw [lit_val _ rfl] at mem
    cases Option.some.inj (List.mem_singleton.mp mem)
    exact ⟨_, List.mem_flatMap.mpr ⟨one.node, by rw [all_nodes]; exact List.mem_cons_self, by rw [host]; exact List.mem_singleton.mpr rfl⟩, rfl⟩
  · intro e _
    exact ⟨0#u64, by rw [lit_val _ rfl]; exact List.mem_singleton.mpr rfl, Nat.zero_le _⟩
  · by_cases zero : n.id.val = 0
    · have : n = one.node := by
        rw [all_nodes] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exact absurd zero (by decide))
      subst this
      rw [host]; exact host_turns m
    · have quiet := quiet_turns m zero
      rw [start'] at quiet
      simp only [y, fs, ite_eq_right zero]
      have flag' : RoundProof.flag false (x n).state = false := by
        rw [states]
        rw [all_nodes] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [flag']; exact quiet
  · refine .more (n := port3) (fs := [message]) (rest := []) (y := ⟨l', [FelProof.Live.project m arrival]⟩) (.refl _) (by rw [all_nodes]; simp) (fun f mem => by rw [List.mem_singleton.mp mem]; rfl) ?_ .done
    have at3 : y port3 = ⟨local3, []⟩ := by
      have a := states port3; have b := pending port3
      change x port3 = _
      generalize x port3 = s at a b
      cases s; simp only at a b; subst a; subst b; rfl
    rw [at3]
    exact ⟨[], local3, [], local3, .refl _, .nil _, .refl _, .nil _,
      [], local3, .refl _, .nil _, .cons puts (.nil _)⟩
  · intro t mem
    rw [lit_val _ rfl] at mem
    cases Option.some.inj (List.mem_singleton.mp mem)
    exact ⟨FelProof.Live.project m arrival, List.mem_flatMap.mpr ⟨port3, by rw [all_nodes]; simp, by simp [z]⟩, rfl⟩
  · intro e mem
    refine ⟨1000#u64, by rw [lit_val _ rfl]; exact List.mem_singleton.mpr rfl, ?_⟩
    obtain ⟨n, inside, mem⟩ := List.mem_flatMap.mp mem
    by_cases three : n = port3
    · subst three
      simp only [z, Function.update_self, List.mem_singleton] at mem
      rw [mem]; exact Nat.le_refl _
    · simp only [z, Function.update_of_ne three, y] at mem
      split at mem
      · simp only [sender, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp [FelProof.Live.project, EventProof.wire, EventProof.key, Reno.Whole.ending, Reno.Whole.timer]
      · next zero => rw [pending, ite_eq_right zero] at mem; cases mem

end DispatchProof.Accept.SackShort
