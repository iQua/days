import Proof.Tcp.HostCapture

/-! Nonvacuity on both actual launches and their first ACKs. These
applications use the same constructors as the equality check against
the Scalar cuts. -/

namespace TcpHostWitness

open Aeneas Aeneas.Std Result RustTime TcpProof Host Ledger Bank
open Aeneas.Std.alloc.vec (Vec)

set_option maxHeartbeats 900000

def ledger : Model.Table :=
  [(0#u64, ⟨[(0#u64,packet)],by simp [MapModel.Sorted]⟩)]

def second := segment source 96#u64 1460#u64 1460#u64 false

def sent (cc : Bool) : Model.Table :=
  if cc then ledger else
    [(0#u64, ⟨[(0#u64,packet),(1460#u64,second)],by
      simp only [MapModel.Sorted,List.pairwise_cons,List.mem_singleton, forall_eq]
      decide⟩)]

def book (l : Model.Table) := content MapModel.view Model.read l 0#u64

theorem initial_valid (cc : Bool) : Valid (sender cc) := by
  refine ⟨le_rfl, Nat.zero_le _, rfl, ?_, ?_⟩
  · exact (by decide : 0 < 1460)
  have h := TcpProof.initial_valid 1460 0 (by decide)
  cases cc
  · exact h.1
  · exact h.2

theorem running_valid (cc : Bool) : Valid (running cc) := by
  refine ⟨Nat.zero_le _, ?_, ?_, (initial_valid cc).mss, ?_⟩
  · cases cc <;> decide
  · cases cc <;> rfl
  · exact Control.valid_mono (initial_valid cc).control (Nat.zero_le _)

theorem running_timed (cc : Bool) : Timed (running cc) := by
  refine ⟨by exact (by decide : 0 < 1000000000),?_⟩
  intro tm h
  cases cc <;> cases (Option.some.inj h) <;>
    exact ⟨by decide,rfl,rfl,by decide⟩

theorem initial_tiles : Tiled 0 0 (some 1460) (book ledger) := by
  change Tiled 0 0 (some 1460) [(0,packet)]
  refine ⟨⟨⟨fun _ _ => Nat.zero_le _,rfl⟩,?_,?_⟩,?_⟩
  · intro x h; rw [List.mem_singleton] at h; subst x; exact ⟨header,rfl,rfl⟩
  · intro x h; rw [List.mem_singleton] at h; subst x; decide
  · intro x h _; rw [List.mem_singleton] at h; subst x; exact ⟨rfl,rfl⟩

theorem sent_tiles (cc : Bool) :
    Tiled (running cc).highest_ack.val (running cc).next_sequence.val none (book (sent cc)) := by
  cases cc
  · change Tiled 0 2920 none [(0,packet),(1460,second)]
    refine ⟨⟨⟨fun _ _ => Nat.zero_le _, rfl, by decide, rfl, by decide, rfl⟩,?_,?_⟩,?_⟩
    · intro x h
      simp at h
      rcases h with rfl | rfl <;> exact ⟨_,rfl,rfl⟩
    · intro x h
      simp at h
      rcases h with rfl | rfl <;> decide
    · simp [Edge]
  · change Tiled 0 1460 none [(0,packet)]
    refine ⟨⟨⟨fun _ _ => Nat.zero_le _, rfl, by decide,rfl⟩,
      initial_tiles.adm.data,initial_tiles.adm.pos⟩,?_⟩
    simp [Edge]

theorem initial_applies (cc : Bool) :
    ∃ a b n f l, scalar.tcp.initial owner 0#u64 packet header (gen cc) 0#u64 =
      ok (.Ok (), stored (blocked (gen cc) a n) (advance (sender cc) n f packet.id),b) ∧
      tcp_ledger.seed_segment Model.ops ledger packet = ok (.Ok (),l) ∧
      Tiled 0 n.val none (book l) ∧ n.val = 1460 := by
  obtain ⟨a,b,n,f,l,call,record,_,_,q,_,_,nv,_⟩ :=
    initial_record Model.contract ledger owner (gen cc) (sender cc) packet header 0#u64 0#u64
      rfl (initial_valid cc) rfl (by exact (by decide : 0 < word)) (by decide) (by cases cc <;> rfl)
      (by cases cc <;> exact initial_tiles) rfl (by decide) rfl
      (by cases cc <;> exact ⟨by decide,Or.inr ⟨rfl,rfl,rfl⟩⟩)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,_,_,_,_,call,record,q,nv⟩

theorem ack_applies (cc : Bool) :
    ∃ a t n l cs rs, let note := report owner (arrival cc).key 0#u64 (running cc) t a false false
      scalar.tcp.feedback false owner (arrival cc).key 0#u64 acknowledgement false (active cc) =
        ok (.Ok note, stored (arrived (active cc) n) t) ∧
      scalar.tcp.commit Model.ops (sent cc) (Vec.new _) (Vec.new _) owner 0#u64 true note =
        ok (.Ok (), l, cs, rs) ∧
      Timed t ∧ Tiled t.highest_ack.val t.next_sequence.val none (book l) := by
  obtain ⟨a,t,n,l,cs,rs,call,commit,_,_,timed,_,_,q,_⟩ :=
    ack_arrival Model.contract (sent cc) (Vec.new _) (Vec.new _) owner (arrival cc).key
      acknowledgement false true (active cc) (running cc) rfl (running_valid cc) (running_timed cc)
      (sent_tiles cc) (by exact (by decide : 0 < word)) (by simp; scalar_tac) (by simp; scalar_tac)
  rw [ordinary_mode] at call
  exact ⟨_,_,_,_,_,_,call,commit,timed,q⟩

end TcpHostWitness
