import Proof.Tcp.HostWitness

/-! Apply the planner, ledger and runtime bound to the actual reservation.
The public checker also compares every field and both orderings. -/

namespace TcpHostWitness

open Aeneas Aeneas.Std Result RustTime TcpProof Host Ledger Bank Runtime

set_option maxHeartbeats 900000

def firstSend (cc : Bool) := advance (sender cc) 1460#u64 1460#u64 packet.id

def firstState (cc : Bool) : Gen :=
  stored (blocked (gen cc) 1#u64 1460#u64) (firstSend cc)

def start : Request := ⟨none,true,false⟩

theorem first_valid (cc : Bool) : Valid (firstSend cc) :=
  advanced_valid (initial_valid cc) 1460#u64 _ _ _ (by cases cc <;> decide) rfl rfl

set_option maxRecDepth 3500 in
theorem extra_packets (cc : Bool) :
    chosen true (firstSend cc) = if cc then [] else [1460] := by
  cases cc
  · change TcpHost.lengths false false 1460 2040 1460 = [1460]
    rw [TcpHost.lengths]
    change 1460 :: TcpHost.lengths false false 1460 580 0 = [1460]
    rw [Window.zero_room]
  · change TcpHost.lengths true false 1460 98540 0 = []
    rw [Window.zero_room]

theorem plan_applies (cc : Bool) :
    ∃ choice t tm c a src ps l,
      scalar.tcp.select Model.ops ledger source.flow start.retry = ok (.Ok choice) ∧
      scalar.tcp.prepare source (firstState cc) 1#u64 1#u64 choice true false =
        ok (.Ok ⟨ps,tm⟩,planned (firstState cc) (armed t tm) a false,c,src) ∧
      scalar.tcp.record_attempts Model.ops ledger ps.slice = ok (.Ok (),l) ∧
      Timed (armed t tm) ∧ ps.val.length + 1 = (sample cc).launch.data.length := by
  have count : (chosen true (firstSend cc)).length ≤ 1 := by rw [extra_packets]; split <;> decide
  have cost : packets (firstSend cc) start.fill start.retry ≤ 1 := by simpa [packets,start] using count
  have ids : Space source.node source.nodes 1#u64 1 := by
    refine ⟨by decide,fun i hi => ?_⟩
    rw [show i = 0 by omega]; decide
  have live : Timed (firstSend cc) := ⟨by exact (by decide : 0 < 1000000000),by
    intro tm h; cases h⟩
  obtain ⟨choice,t,tm,c,a,src,ps,l,sel,prep,record,_,_,_,_,_,_,timed,_,_,_,_,_,_,_,len⟩ :=
    prepare_and_record Model.contract ledger source (firstState cc) (firstSend cc) 1#u64 1#u64
      start rfl rfl (first_valid cc) live none (sent_tiles true) (by simp [start])
      (by simp) (ids.mono cost) (cost.trans (by scalar_tac))
      (Nat.add_le_add_left count 1 |>.trans (by decide : 1+1 ≤ word))
      (Nat.add_le_add_left cost 1 |>.trans (by decide : 1+1 ≤ word))
      (fun _ => by exact (by decide : 0 < word))
      (fun _ => by exact (by decide : 0 + 1000000000 ≤ word))
  refine ⟨_,_,_,_,_,_,_,_,sel,prep,record,timed,?_⟩
  rw [len]
  simp only [packets,start,Option.toList_none,List.length_nil,Nat.zero_add,extra_packets]
  cases cc <;> rfl

def stop := 3000000000#u64

theorem first_span (cc : Bool) :
    Span (traffic stop.val 1000 [] []) (earliest (gen cc).next_emission)
      0 1 (point (sender cc) true) (finish 0 (firstSend cc) true false)
      (sample cc).launch.data.length 1 := by
  have time : Timed (sender cc) :=
    ⟨by exact (by decide : 0 < 1000000000),by intro tm h; cases h⟩
  have move := reserved_move (initial_valid cc) time rfl 1460#u64 1460#u64 packet.id
    (first_valid cc) (by cases cc <;> rfl) (by cases cc <;> decide) 0
  have need : (wants (firstSend cc) true false).toNat = 1 := by
    have enabled : Needs (firstSend cc) true false :=
      ⟨rfl,rfl,lt_of_lt_of_le (by exact (by decide : 0 < 1460)) (Nat.le_add_right _ _)⟩
    rw [(wants_iff _ _ _).mpr enabled]; rfl
  have size : (sample cc).launch.data.length = 1 + (chosen true (firstSend cc)).length := by
    rw [extra_packets]
    cases cc <;> rfl
  rw [← need,size]
  nth_rw 1 [need]
  exact .cons (.cons move (.nil _) (by simp)) (Nat.zero_le _) (fun _ => Nat.zero_le _) (.nil _ _)

theorem one_tick (cc : Bool) :
    Run stop (gen cc).next_emission [] (point (sender cc) true) (some 0#u64)
      (finish 0 (firstSend cc) true false) (sample cc).launch.data.length 1 := by
  have channel : Channel 0 1000 [] [] (fun _ => none) := by
    constructor <;> simp
  exact .active channel (by exact (by decide : 1 ≤ 3000000000 - 0 + 1)) (first_span cc)

end TcpHostWitness
