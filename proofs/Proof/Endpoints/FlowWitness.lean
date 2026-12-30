import Proof.Endpoints.Canonical
import Proof.Endpoints.RankModel
import Proof.Endpoints.GridModel
import Proof.Endpoints.TableModel
import Proof.Endpoints.Witness

/-! The captured k=4 TCP CUBIC run from `tests/endpoint_witness.rs`.
The captured host and switch columns and the single declaration here are the
inputs to the extracted assembly function. -/

namespace FlowWitness

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.scenario.compile
  RustEndpoints.scenario.compile.flow_sets RustEndpoints.topos.build
  FlowProof EndpointWitness KeyProof
open EndpointProof (names members)

private def entry (id : Usize) : HostAttachment :=
  ⟨id, Usize.ofNat (id.val % 8)
    (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8)))
      (by decide : 8 ≤ UScalar.cMax .Usize))⟩

def attachments : HostAttachments :=
  ⟨Vec.from (ids.val.map entry) (by rw [List.length_map]; exact ids.length_ineq),
    ⟨ids⟩, true⟩

theorem captured_entries : EndpointProof.attachments attachments.entries.val =
    captured.switches.zip captured.hosts := by
  simp only [attachments, Vec.from_val, EndpointProof.attachments, List.map_map]
  rw [show captured.hosts = names ids.val from ids_values.symm,
    show captured.switches = (names ids.val).map (· % 8) by rw [ids_values]; decide]
  rw [names, List.map_map, List.zip_map']
  rfl

theorem valid : Admitted attachments := by
  constructor
  · rw [captured_entries]
    change names ids.val = _
    rw [ids_values]
    decide
  · change (names ids.val).Nodup
    rw [ids_values]
    exact List.nodup_range

def explicit : Slice ExplicitFlowKey := Slice.from [] (Nat.zero_le _)
def collectives : Slice CollectiveKey := Slice.from [] (Nat.zero_le _)
def rs := Vec.new RoceTrafficKey

private def declaration : FlowSetKey :=
  ⟨16#u64, 0#u8, ⟨0#u64, 0#u64, 1460#u64, .Bytes 23360#u64, .Tcp .Cubic false⟩, .Random⟩

def sets : Slice FlowSetKey := Slice.from [declaration] (by simp; scalar_tac)

def key : FlowSpec.SetKey := ⟨16, 0, ⟨0, 0, 1460, .bytes 23360, .tcpCubic⟩, .random⟩

theorem decoded : Decoded (setKey rs.val) sets.val [key] := by
  rw [Decoded, sets, Slice.from_val]
  rfl

private theorem host_order : TableModel.ops.sort_hosts () ids = ok ids := by
  obtain ⟨ys, run, perm, sorted⟩ := TableModel.valid.hosts ids
  have ordered : (names ids.val).Pairwise (· ≤ ·) := by
    rw [ids_values]
    exact List.pairwise_le_range
  have same : ys = ids := by
    apply Slice.ext
    exact (List.map_inj_right (fun a b => (UScalar.eq_equiv a b).mpr)).mp
      (perm.eq_of_pairwise' sorted ordered)
  exact same ▸ run

private theorem one_set : sets.val = [declaration] := Slice.from_val _ _

private theorem set_length : sets.length = 1 := by rw [Slice.length, one_set]; rfl

private theorem host_slice : (Vec.mk ids).deref = ids := by
  rw [Slice.eq_iff, Vec.deref, Slice.from_val]; rfl

private theorem empty_prefix (capacity : Usize) :
    explicit_flows TableModel.ops () ids explicit capacity = ok (.Ok (Vec.new FlowInput)) := by
  have reserve := TableModel.reserve_ok (Vec.new FlowInput) capacity
    (by change 0 + capacity.val ≤ Usize.max; scalar_tac)
  simp only [explicit_flows, reserve, bind_ok, uncurry]
  rw [explicit_flows_loop.eq_def]
  have stop : (Vec.new FlowInput).len = explicit.len := by
    rw [UScalar.eq_equiv, Slice.len_val, Slice.length, explicit, Slice.from_val]
    rfl
  simp only [stop, ↓reduceIte]

private theorem expand : ∃ out,
    assemble_loop TableModel.ops EndpointProof.Model.sort draws () ()
      attachments sets false ⟨ids⟩ (Vec.new FlowInput) 0#u64 0#usize =
        ok (.Ok out, true) ∧ out.length = 16 ∧
    List.Forall₂ (Represents rs.val) out.val
      (FlowSpec.memberRows key 0 (captured.order.zip captured.targets)) := by
  obtain ⟨_, _, _, _, _, pairs, sample, batch, observed⟩ := EndpointWitness.applies
  have call : endpoints_for EndpointProof.Model.sort draws () attachments (Vec.mk ids).deref
      declaration.pairing count false = ok (.Ok pairs, true) := by
    simp only [host_slice, show declaration.pairing = .Random from rfl, endpoints_for,
      HostAttachments.distinct_sources, show attachments.distinct_source_sampling = true from rfl,
      sample, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  have cnt : pairs.length = 16 := by
    simpa only [members, List.length_map, captured] using batch.count
  have room : (Vec.new FlowInput).length + count.val ≤ Usize.max := by
    change 0 + 16 ≤ Usize.max
    scalar_tac
  have reserve := TableModel.reserve_ok _ _ room
  obtain ⟨out, push, added, same, rows⟩ :=
    append_refines declaration key (rs := rs.val) rfl 0#u64 pairs (Vec.new FlowInput)
      (by rw [cnt]; exact room)
  refine ⟨out, ?_, ?_, ?_⟩
  · have get : Slice.index_usize sets 0#usize = ok declaration := by
      simp only [read_at sets 0#usize (by rw [set_length]; decide), one_set]
      rfl
    have stop : 1#usize = sets.len := by
      rw [UScalar.eq_equiv, Slice.len_val, set_length]; rfl
    have start : 0#usize ≠ sets.len := by rw [← stop]; decide
    have fits : declaration.flow_count.val ≤ Usize.max := by
      change 16 ≤ Usize.max
      scalar_tac
    have cast : UScalar.cast .Usize declaration.flow_count = count :=
      (UScalar.eq_equiv _ _).mpr (cast_count _ fits)
    obtain ⟨i, inc, hi⟩ := Protocols.success
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have next : i = sets.len := (UScalar.eq_equiv _ (1#usize)).mpr hi |>.trans stop
    rw [assemble_loop.eq_def]
    simp only [start, ↓reduceIte, get, bind_ok, duplicate_ordinal, lt_self_iff_false,
      lift, UScalar.lt_equiv, cast_host, show core.num.Usize.MAX.val = Usize.max by rfl,
      Nat.not_lt.mpr fits, cast, reserve, uncurry, call,
      core.result.Result.Insts.CoreOpsTry.branch, push, inc, next]
    rw [assemble_loop.eq_def]
    simp only [↓reduceIte]
  · rw [Vec.length, same, List.length_append, rows.length_eq, FlowSpec.memberRows,
      List.length_mapIdx, members, List.length_map]
    exact (Nat.zero_add _).trans cnt
  · rw [same, Vec.new, Vec.from_val, List.nil_append, ← observed]
    exact rows

theorem succeeds : ∃ out es ss,
    assemble TableModel.ops EndpointProof.Model.sort draws () () attachments explicit sets false =
      ok (.Ok out, es, ss, true) ∧ out.length = 16 ∧
    List.Forall₂ (Represents rs.val) out.val
      (FlowSpec.memberRows key 0 (captured.order.zip captured.targets)) := by
  obtain ⟨es, sortE, permE, _⟩ := TableModel.valid.explicit explicit
  obtain ⟨ss, sortS, permS, _⟩ := TableModel.valid.sets sets
  have empty : explicit.val = [] := Slice.from_val _ _
  have eqE : es = explicit := by
    rw [Slice.eq_iff, empty]
    exact (permE.trans (by rw [empty])).eq_nil
  have eqS : ss = sets := by
    rw [Slice.eq_iff, one_set]
    exact List.perm_singleton.mp (permS.trans (by rw [one_set]))
  subst es ss
  have source : attachments.host_ids.deref = ids := host_slice
  obtain ⟨copy, copied, same⟩ := Protocols.success
    (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize ids (by intros; rfl))
  obtain ⟨cap, capacity, _⟩ := initial_capacity_refines explicit.len sets
  have size : (Vec.mk ids).length = 16 := by
    change ids.val.length = 16
    have len := congrArg List.length ids_values
    simpa only [names, List.length_map, hosts, List.length_range] using len
  have enough : ¬ (Vec.mk ids).len < 2#usize := by
    rw [UScalar.lt_equiv, Vec.len_val, size]
    decide
  obtain ⟨out, run, length⟩ := expand
  refine ⟨out, explicit, sets, ?_, length⟩
  simp only [assemble, sortE, sortS, HostAttachments.impl.host_ids, source, copied, bind_ok,
    Vec.deref_mut, lift, uncurry, ← same, host_order, capacity, host_slice, empty_prefix,
    core.result.Result.Insts.CoreOpsTry.branch, core.slice.Slice.is_empty,
    set_length, decide_eq_true_eq, Nat.one_ne_zero, ↓reduceIte, enough, run]

/-- The live CUBIC input meets every hypothesis of the composed theorem.
The extracted call succeeds and publishes exactly its captured member rows. -/
def Realized (c : Capture) : Prop :=
    EndpointWitness.Realized c ∧
    ∃ out es ss hosts rows,
      roce_keys.canonical RankProof.Model.ops () rs explicit sets collectives =
        ok (rs, explicit, sets, collectives) ∧
      assemble TableModel.ops EndpointProof.Model.sort draws () () attachments explicit sets false =
        ok (.Ok out, es, ss, true) ∧
      FlowSpec.Assembly (calls draws) (population attachments hosts) [] [key] false rows true ∧
      List.Forall₂ (Represents rs.val) out.val rows ∧
      List.Forall₂ (Represents rs.val) out.val
        (FlowSpec.memberRows key 0 (c.order.zip c.targets))

theorem applies : Realized captured := by
  refine ⟨EndpointWitness.applies, ?_⟩
  have vendor : DrawContract draws := ⟨pair, shuffle⟩
  have noEx : Decoded (explicitKey rs.val) explicit.val [] := by
    rw [Decoded, explicit, Slice.from_val]
    rfl
  have noGroups : ∀ g ∈ collectives.val, (traffic rs.val g.traffic).isSome := by
    simp only [collectives, Slice.from_val, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  obtain ⟨table, e, k, cs, _, result, ex, ss, t, host, canon, _, _, _, _, run, _, verdict⟩ :=
    flow_sets_refine RankProof.Model.valid TableModel.valid EndpointProof.Model.valid
      vendor attachments valid rs explicit sets collectives [] [key] noEx decoded noGroups false
  have nil : roce_keys.canonical RankProof.Model.ops () rs explicit sets collectives =
      ok (rs, explicit, sets, collectives) := by
    simp only [roce_keys.canonical, Vec.is_empty, rs, Vec.new, Vec.length, Vec.from_val,
      List.length_nil, decide_true, bind_ok, ↓reduceIte]
  rw [nil] at canon
  simp only [ok.injEq, Prod.mk.injEq] at canon
  obtain ⟨rfl, rfl, rfl, rfl⟩ := canon
  obtain ⟨out, es', ss', actual, _, fields⟩ := succeeds
  rw [actual] at run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl, rfl⟩ := run
  obtain ⟨rows, assembled, linked⟩ := verdict
  exact ⟨out, _, _, host, rows, nil, actual, assembled, linked, fields⟩

end FlowWitness
