import Proof.Collective.AdmissionComplete

/-! Schedules without a declared ring or a separate sink list all use
the same endpoint, byte-termination and participant checks. -/

namespace CollectiveProof.Sources
open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof

variable {T : Type} {TI : scenario.compile.admission.Tools T} {t : T} {H : List Nat}

/-- With a nonempty domain the only legal list is an ordered set of exactly n
configured hosts. Omitting it selects the configured order. -/
def Legal (H : List Nat) (n : Nat) (src snk : Option (List Nat)) : Prop :=
  snk = none ∧ (src.getD H).length = n ∧ (src.getD H).Nodup ∧ src.getD H ⊆ H

variable {algorithm : days_executor.image.CollectiveAlgorithm}

theorem endpoints_iff (other : (algOf algorithm).standard = false)
    (n : U64) (lo : 1 ≤ n.val) (hi : n.val ≤ 2^31) (src snk : Option (Slice U64)) :
    scenario.compile.admission.endpoints algorithm n src snk false = ok (.Ok ()) ↔
      listOf snk = none ∧ ∀ xs, listOf src = some xs → xs.length = n.val := by
  have noRing : (algOf algorithm).ring = false := by
    cases eq : algOf algorithm <;>
      simp [eq, CollectiveSpec.Algorithm.standard, CollectiveSpec.Algorithm.ring,
        CollectiveSpec.Algorithm.phases] at other ⊢
  have noPair : algOf algorithm ≠ .sendRecv := by intro h; rw [h] at other; contradiction
  have noReduce : algOf algorithm ≠ .allReduce := by intro h; rw [h] at other; contradiction
  constructor
  · intro h
    have x := (endpoints_inv _ _ _ _ _ hi h).other noRing
    exact ⟨x.1,x.2.2⟩
  · rintro ⟨hs, hl⟩
    apply endpoints_ok _ _ _ _ _ hi
    refine ⟨⟨lo, by simp [noReduce], by simp [noPair]⟩, ⟨?_, by simp [hs]⟩,
      fun _ => ⟨hs, by simp [noPair], hl⟩, by simp [noRing], by simp [noRing]⟩
    intro h
    have := hl [] h
    simp at this; omega

theorem key_iff (other : (algOf algorithm).standard = false)
    (n : U64) (xs ys : alloc.vec.Vec U64) (pr : U8)
    (t : scenario.compile.TrafficKey) (k : Key) :
    scenario.compile.admission.key (algorithm,n) (xs,ys) pr t = ok (.Ok k) ↔
    ∃ S, t.termination = .Bytes S ∧
      k = ⟨0#u32,algorithm,n,xs,ys,pr,t,none,none,none,.EqualRemainderLast⟩ := by
  constructor
  · intro h
    obtain ⟨s,hs,_,eq⟩ := key_inv _ _ _ _ _ _ _ h
    exact ⟨s,hs,eq⟩
  · rintro ⟨s,hs,rfl⟩
    exact key_ok _ _ _ _ _ _ s hs (by intro h; rw [h] at other; contradiction)

theorem participants_iff (sound : ToolsOk TI t H) (complete : ToolsAnswer TI t H)
    (k : Key) (other : (algOf algorithm).standard = false)
    (lo : 1 ≤ k.flow_count.val) (hi : k.flow_count.val ≤ 2^31)
    (src snk : Option (Slice U64))
    (sources : ulist k.sources.val = (listOf src).getD [])
    (sinks : ulist k.sinks.val = (listOf snk).getD []) :
    (scenario.compile.admission.endpoints algorithm k.flow_count src snk false = ok (.Ok ()) ∧
      ∃ x, scenario.compile.admission.participants TI k t = ok (.Ok (), x) ∧
        ulist x.sources.val = (listOf src).getD H) ↔
      Legal H k.flow_count.val (listOf src) (listOf snk) := by
  rw [endpoints_iff other _ lo hi]
  generalize listOf src = xs at *
  generalize listOf snk = ys at *
  cases xs with
  | none =>
    have h0 : k.sources.val = [] := (ulist_eq_nil _).mp sources
    simp only [Legal, Option.getD_none]
    constructor
    · rintro ⟨⟨hn,_⟩,x,run,_⟩
      exact ⟨hn, ((participants_inv TI t H sound k x (by omega) run).1 h0).1,
        sound.nodup, List.Subset.refl _⟩
    · rintro ⟨rfl, nh, _⟩
      obtain ⟨x,run⟩ := participants_ok TI t H complete k (fun _ =>
        ⟨nh, List.ne_nil_of_length_pos (by omega)⟩) (fun h => False.elim (h h0))
      obtain ⟨_,v,w,eq,hosts,_⟩ := (participants_inv TI t H sound k x (by omega) run).1 h0
      exact ⟨⟨rfl,by simp⟩,x,run,by rw [eq]; exact hosts⟩
  | some xs =>
    simp only [Option.getD_some] at sources
    have ne (n : xs.length = k.flow_count.val) : k.sources.val ≠ [] := by
      intro h; rw [h] at sources
      have : xs = [] := sources.symm
      simp [this] at n; omega
    simp only [Legal, Option.getD_some]
    constructor
    · rintro ⟨⟨hn,hl⟩,x,run,_⟩
      have len := hl xs rfl
      obtain ⟨_,sub,_,nd⟩ := (participants_inv TI t H sound k x (by omega) run).2 (ne len)
      rw [sources] at sub nd
      exact ⟨hn, len, nd, fun _ h => sub _ h⟩
    · rintro ⟨rfl,hlen,nd,sub⟩
      have empty := (ulist_eq_nil _).mp sinks
      obtain ⟨x,run⟩ := participants_ok TI t H complete k (fun h => False.elim (ne hlen h)) (by
        intro _
        refine ⟨fun h mem => sub ?_, by simp [empty], by rw [sources]; exact nd⟩
        rw [← sources]
        exact List.mem_map_of_mem mem)
      have eq := ((participants_inv TI t H sound k x (by omega) run).2 (ne hlen)).1
      exact ⟨⟨rfl,by simpa⟩,x,run,by rw [eq]; exact sources⟩

end CollectiveProof.Sources
