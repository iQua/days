import Proof.Adaptive.Walk
import Proof.Adaptive.Candidates
import Proof.Spray.Channels

/-! # Coverage of adaptive walks by the extracted channel collector -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result RustTime SprayProof

/-- For any ordered host pair, the collector used in lowering contains every
physical (link, next link) of every adaptive walk. Exchange the two slots for
feedback. There is no premise tying either walk to the other. -/
theorem covered (f : spray.SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node)
    (shape : Shape f) (wired : FabricWired f ep) (src dst : Usize)
    (hs : src.val < f.host_switch.length) (hd : dst.val < f.host_switch.length)
    (out : alloc.vec.Vec (event.LinkId × Option event.LinkId))
    (room : out.length + 3 * f.param_b.val * f.param_b.val + 2 * f.param_b.val + 3 ≤ Usize.max) :
    let s := (f.host_switch.val[src.val]'hs).val
    let d := (f.host_switch.val[dst.val]'hd).val
    ∃ table, spray.collect_pair_forward_hops f src dst out = ok (true, table) ∧
      ∀ xs, Walk (model f) d s xs → ∃ path,
        path.map ep = RailSpec.links src.val dst.val (s :: xs) ∧
        ∀ hop ∈ pathHops path, hop ∈ table.val := by
  obtain ⟨table, run, _, all⟩ := collect_pair_forward_hops_covers_all_ranks f ep wired
    src dst hs hd out room
  let s := f.host_switch.val[src.val]'hs
  let d := f.host_switch.val[dst.val]'hd
  obtain ⟨m, _, vm⟩ := candidate_count_refines f.kind f.param_a f.param_b s d wired.params_match
  have fromLeaf : s.val < leaves (model f) := by
    rw [leaves_model shape]
    exact wired.host_leaves _ hs
  have toLeaf : d.val < leaves (model f) := by
    rw [leaves_model shape]
    exact wired.host_leaves _ hd
  refine ⟨table, run, ?_⟩
  intro xs walk
  obtain ⟨r, small, path⟩ := walk_rank (model f) s.val d.val xs fromLeaf toLeaf walk
  have fits : r < 2 ^ 32 := Nat.lt_trans small (by unfold model; rw [← vm]; scalar_tac)
  let rank := U32.ofNatCore r fits
  obtain ⟨res, decoded, value⟩ := decode_path_links_refines f ep wired src dst rank hs hd
  change res.map _ = ((model f).switchPath s.val d.val rank.val).map
    (RailSpec.links src.val dst.val) at value
  rw [show rank.val = r by simp [rank], path, Option.map_some] at value
  cases res with
  | none => contradiction
  | some dp =>
    exact ⟨decodedLinks dp, Option.some.inj value, all rank dp decoded⟩

end AdaptiveProof
