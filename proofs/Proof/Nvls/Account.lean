import Proof.Nvls.Keys

/-! Distinct raw stage keys survive resolution to flow IDs. The full
receipt run at a reduction consists of the declared entry receipts
followed by disjoint, non-self inputs. Each contributes its own bytes. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (Group Plan nvlsPosition)
open TreeProof (Accounted)

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {a : Rail} {key : Key} {stamp : Stamp} {ent : Entries} {e : Action}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}

theorem position_fits (h : Shape p a key) (he : e ∈ p.actions) :
    Fits (.stage "" (nvlsPosition p a.width e)) := by
  have bound := rank_bound h.valid
  rw [mem_actions h.valid] at he
  cases e with
  | send j r =>
    exact ⟨h.bound j he.1,he.2.1.trans bound,
      (step_bounds (head_lt h.valid j) he.2.1 he.2.2).2.trans bound⟩
  | reduce j => exact ⟨h.bound j he,(head_lt h.valid j).trans bound,by change 1 < 2^32; decide⟩
  | deliver j r =>
    exact ⟨h.bound j he.1,(head_lt h.valid j).trans bound,
      (step_bounds (head_lt h.valid j) he.2.1 he.2.2).2.trans bound⟩

theorem position_injective {x y : Action} (h : p.valid = true) (hx : x ∈ p.actions)
    (hy : y ∈ p.actions) (eq : nvlsPosition p a.width x = nvlsPosition p a.width y) : x = y := by
  cases x <;> cases y <;>
    simp [mem_actions h,Action.Valid,nvlsPosition] at hx hy eq ⊢
  · exact ⟨eq.1,eq.2.1⟩
  · obtain ⟨rfl,rank,_⟩ := eq
    exact False.elim (hx.2.2 rank)
  · obtain ⟨rfl,rank,_⟩ := eq
    exact False.elim (hy.2.2 rank.symm)
  · exact eq.1
  · obtain ⟨rfl,_,same⟩ := eq
    exact ⟨rfl,(peer_step hx.2.2).symm.trans
      ((congrArg (peer _) same).trans (peer_step hy.2.2))⟩

theorem stageKey_injective {x y : Action} (h : Shape p a key) (hx : x ∈ p.actions)
    (hy : y ∈ p.actions) (eq : stageKey p a stamp x = stageKey p a stamp y) : x = y := by
  unfold stageKey at eq
  injection eq with _ _ pos
  have same := toR_inj (fun _ => stamp.collective) _ _ (position_fits h hx)
    (position_fits h hy) (fun _ => rfl) (congrArg (scenario.compile.StageKey.Collective stamp.collective 0#u64) pos)
  exact position_injective (a := a) h.valid hx hy (DependencySpec.Key.stage.inj same).2

theorem keys_nodup (h : Shape p a key) (stamp : Stamp) :
    (p.actions.map (stageKey p a stamp)).Nodup :=
  List.Nodup.map_on (fun _ x _ y => stageKey_injective h x y) (actions_nodup h.valid)

theorem inbound_nodup (p : Profile) (e : Action) : (e.inbound p).Nodup := by
  cases e with
  | send | deliver => exact List.nodup_nil
  | reduce =>
    apply (List.nodup_range.filter _).map
    intro i k eq
    exact (Action.send.inj eq).2

theorem accounted {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hw : Exact P depth ord q p ent) (cover : Covers P depth ord q p a stamp known limit)
    (unique : ∀ a b, known a → known b → idf a = idf b → a = b)
    (sizes : Sizes P depth ord q p a stamp idf total) (h : Shape p a key) (he : e ∈ p.actions) :
    Accounted idf total (required P depth ord q p a stamp e).2 (demand P depth q p e) := by
  have hr := (action_bounds h.valid he).1
  let host := q.hosts[e.source p]!
  let st := entryModel P depth q host
  let external := (st.2.map Prod.fst).map (toR ord)
  let stripe := (e.inbound p).map (stageKey p a stamp)
  have ok : StOk P st := mFollow_ok hG hP _ [] q.after false q host ([],[]) (by simp [StOk])
  have waits := (hw.model _ hr).2.waits q rfl
  have registered : ∀ k ∈ external, known k :=
    fun k hk => (cover.entry _ hr).2 k (List.mem_append_right _ hk)
  have earlier : ∀ x ∈ e.inbound p, x ∈ p.actions :=
    fun x hx => (wait_decreases h.valid he (List.mem_append_right _ hx)).1
  have ex : Accounted idf total external (isum st.2) := by
    constructor
    · apply List.Nodup.map_on (fun a ha b hb => unique a b (registered a ha) (registered b hb))
      exact List.Nodup.map_on (fun a ha b hb =>
        keyOk_inj hG.ordInj hP.unique a b (ok.2 a ha) (ok.2 b hb)) waits.inbound_nodup
    · simp only [external,List.map_map,Function.comp_def,isum]
      exact congrArg List.sum (List.map_congr_left (sizes.entry _ hr))
  have core : Accounted idf total stripe (payload p (e.inbound p)) := by
    constructor
    · unfold stripe
      rw [List.map_map]
      apply List.Nodup.map_on _ (inbound_nodup p e)
      intro x hx y hy eq
      exact stageKey_injective h (earlier x hx) (earlier y hy)
        (unique _ _ (cover.current _ (earlier x hx)) (cover.current _ (earlier y hy)) eq)
    · simp only [stripe,List.map_map,Function.comp_def,payload]
      exact congrArg List.sum (List.map_congr_left fun x hx => sizes.current x (earlier x hx))
  unfold required demand
  split
  · change Accounted idf total (external ++ stripe) (isum st.2 + payload p (e.inbound p))
    simp only [Accounted,List.map_append,List.sum_append]
    refine ⟨List.pairwise_append.mpr ⟨ex.1,core.1,?_⟩,congrArg₂ (· + ·) ex.2 core.2⟩
    intro i hi k hk eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
    exact cover.external _ hr a ha g (earlier g hg)
      (unique _ _ (registered a ha) (cover.current _ (earlier g hg)) eq)
  · simpa [stripe] using core

end NvlsCompiler
