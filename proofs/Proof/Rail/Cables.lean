import Proof.Rail.Fabric

/-! The switch graph's cables and the GPU attachments of an admitted fabric. -/

namespace RailProof

open Aeneas Aeneas.Std Result Protocols RustRail RailSpec

def pairVal (x : U32 × U32) : Nat × Nat := (x.1.val, x.2.val)

private theorem usize_big : 4294967295 ≤ Usize.max := by scalar_tac

private theorem inner {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f)
    (cables : alloc.vec.Vec (U32 × U32)) (asw psw : U32) (hj : psw.val ≤ f.psws)
    (room : cables.val.length + (f.psws - psw.val) < 4294967296) :
    ∃ v, topos.rail.RailProfile.cables_loop0_loop0 p.gpus p.gpus_per_server p.nics_per_asw p.asws
        p.psws p.nic_rate_bps p.uplink_rate_bps p.nvlink_rate_bps p.link_delay_ns p.nvlink_delay_ns
        p.nvlink_delay_model cables asw psw = ok v ∧
      v.val.map pairVal = cables.val.map pairVal ++
        (List.range' psw.val (f.psws - psw.val)).map fun j => (asw.val, f.asws + j) := by
  rw [topos.rail.RailProfile.cables_loop0_loop0.eq_def]
  by_cases lt : psw.val < f.psws
  · have lt' : psw < p.psws := by have := h.psws; scalar_tac
    obtain ⟨i, hi, iv⟩ := psw_index_refines h psw lt
    obtain ⟨c1, hc1, c1v⟩ := success (alloc.vec.Vec.push_spec cables (asw, i) (by
      have := usize_big; omega))
    obtain ⟨j1, hj1, j1v⟩ := success (U32.add_spec (x := psw) (y := 1#u32) (by
      have := h.nodes; rw [word_eq] at this; simp [U32.max_eq]; omega))
    simp at j1v
    have dec : f.psws - j1.val < f.psws - psw.val := by omega
    obtain ⟨v, run, vv⟩ := inner h c1 asw j1 (by omega) (by rw [c1v]; simp; omega)
    refine ⟨v, ?_, ?_⟩
    · simp only [topos.rail.RailProfile.psw_index] at hi ⊢
      simp only [lt', ↓reduceIte, bind_ok, hi, hc1, hj1, run]
    · rw [vv, c1v, show f.psws - psw.val = (f.psws - j1.val) + 1 by omega, List.range'_succ]
      simp [pairVal, iv, j1v]
  · have ge : ¬ psw < p.psws := by have := h.psws; scalar_tac
    refine ⟨cables, by simp only [ge, ↓reduceIte], ?_⟩
    rw [show f.psws - psw.val = 0 by omega]
    simp
termination_by f.psws - psw.val
decreasing_by exact dec

private theorem outer {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f)
    (cables : alloc.vec.Vec (U32 × U32)) (asw : U32) (ha : asw.val ≤ f.asws)
    (room : cables.val.length + (f.asws - asw.val) * f.psws < 4294967296) :
    ∃ v, topos.rail.RailProfile.cables_loop0 p.gpus p.gpus_per_server p.nics_per_asw p.asws
        p.psws p.nic_rate_bps p.uplink_rate_bps p.nvlink_rate_bps p.link_delay_ns p.nvlink_delay_ns
        p.nvlink_delay_model cables asw = ok v ∧
      v.val.map pairVal = cables.val.map pairVal ++
        (List.range' asw.val (f.asws - asw.val)).flatMap fun a =>
          (List.range f.psws).map fun j => (a, f.asws + j) := by
  rw [topos.rail.RailProfile.cables_loop0.eq_def]
  by_cases lt : asw.val < f.asws
  · have lt' : asw < p.asws := by have := h.asws; scalar_tac
    have split : (f.asws - asw.val) * f.psws = f.psws + (f.asws - (asw.val + 1)) * f.psws := by
      rw [show f.asws - asw.val = (f.asws - (asw.val + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul,
        Nat.add_comm]
    obtain ⟨c1, hc1, c1v⟩ := inner h cables asw 0#u32 (by simp) (by simp; rw [split] at room; omega)
    have len : c1.val.length = cables.val.length + f.psws := by
      have := congrArg List.length c1v
      simp at this; omega
    obtain ⟨a1, ha1, a1v⟩ := success (U32.add_spec (x := asw) (y := 1#u32) (by
      have := h.nodes; rw [word_eq] at this; simp [U32.max_eq]; omega))
    simp at a1v
    have dec : f.asws - a1.val < f.asws - asw.val := by omega
    obtain ⟨v, run, vv⟩ := outer h c1 a1 (by omega) (by rw [len, a1v]; rw [split] at room; omega)
    refine ⟨v, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, bind_ok, hc1, ha1, run]
    · rw [vv, c1v, show f.asws - asw.val = (f.asws - a1.val) + 1 by omega, List.range'_succ]
      simp [a1v, List.range_eq_range']
  · have ge : ¬ asw < p.asws := by have := h.asws; scalar_tac
    refine ⟨cables, by simp only [ge, ↓reduceIte], ?_⟩
    rw [show f.asws - asw.val = 0 by omega]
    simp
termination_by f.asws - asw.val
decreasing_by exact dec

/-- The switch graph's edge list: every ASW to every PSW, in SimAI's file order. -/
theorem cables_refines {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f) :
    ∃ v, topos.rail.RailProfile.cables p = ok v ∧ v.val.map pairVal = f.cables := by
  have cw := h.cables
  rw [word_eq] at cw
  obtain ⟨n, hn, _⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize p.asws)
    (y := UScalar.cast .Usize p.psws) (by
      rw [U32.cast_Usize_val_eq, U32.cast_Usize_val_eq, h.asws, h.psws]
      have := usize_big; omega))
  obtain ⟨v, run, vv⟩ := outer h (alloc.vec.Vec.with_capacity (U32 × U32) n) 0#u32 (by simp)
    (by simp [alloc.vec.Vec.with_capacity]; omega)
  refine ⟨v, ?_, ?_⟩
  · simp only [topos.rail.RailProfile.cables, lift, bind_ok, hn, run]
  · rw [vv]
    simp [alloc.vec.Vec.with_capacity, Fabric.cables, List.range_eq_range']

def attachVal (a : topos.build.HostAttachment) : Nat × Nat := (a.host_id.val, a.switch_id.val)

private theorem attach_loop {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f)
    (entries : alloc.vec.Vec topos.build.HostAttachment) (gpu : U32) (hg : gpu.val ≤ f.gpus)
    (room : entries.val.length + (f.gpus - gpu.val) < 4294967296) :
    ∃ v, topos.rail.RailProfile.attachments_loop p.gpus p.gpus_per_server p.nics_per_asw p.asws
        p.psws p.nic_rate_bps p.uplink_rate_bps p.nvlink_rate_bps p.link_delay_ns p.nvlink_delay_ns
        p.nvlink_delay_model entries gpu = ok v ∧
      v.val.map attachVal = entries.val.map attachVal ++
        (List.range' gpu.val (f.gpus - gpu.val)).map fun i => (i, f.aswOf i) := by
  rw [topos.rail.RailProfile.attachments_loop.eq_def]
  by_cases lt : gpu.val < f.gpus
  · have lt' : gpu < p.gpus := by have := h.gpus; scalar_tac
    obtain ⟨a, ha, av, _⟩ := asw_of_refines h gpu lt
    have ha' : topos.rail.RailProfile.asw_of (topos.rail.RailProfile.mk p.gpus p.gpus_per_server
        p.nics_per_asw p.asws p.psws p.nic_rate_bps p.uplink_rate_bps p.nvlink_rate_bps
        p.link_delay_ns p.nvlink_delay_ns p.nvlink_delay_model) gpu = ok a := ha
    let e : topos.build.HostAttachment :=
      { host_id := UScalar.cast .Usize gpu, switch_id := UScalar.cast .Usize a }
    obtain ⟨c1, hc1, c1v⟩ := success (alloc.vec.Vec.push_spec entries e (by
      have := usize_big; omega))
    obtain ⟨g1, hg1, g1v⟩ := success (U32.add_spec (x := gpu) (y := 1#u32) (by
      have := h.nodes; rw [word_eq] at this; simp [U32.max_eq]; omega))
    simp at g1v
    have dec : f.gpus - g1.val < f.gpus - gpu.val := by omega
    obtain ⟨v, run, vv⟩ := attach_loop h c1 g1 (by omega) (by rw [c1v]; simp; omega)
    refine ⟨v, ?_, ?_⟩
    · dsimp only [e] at hc1
      simp only [lt', ↓reduceIte, lift, bind_ok, ha', hc1, hg1, run]
    · rw [vv, c1v, show f.gpus - gpu.val = (f.gpus - g1.val) + 1 by omega, List.range'_succ]
      simp [attachVal, e, av, g1v, U32.cast_Usize_val_eq]
  · have ge : ¬ gpu < p.gpus := by have := h.gpus; scalar_tac
    refine ⟨entries, by simp only [ge, ↓reduceIte], ?_⟩
    rw [show f.gpus - gpu.val = 0 by omega]
    simp
termination_by f.gpus - gpu.val
decreasing_by exact dec

/-- Each GPU host is attached to its ASW, in GPU order. -/
theorem attachments_refines {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f) :
    ∃ v, topos.rail.RailProfile.attachments p = ok v ∧ v.val.map attachVal = f.attachments := by
  have gw := h.nodes
  rw [word_eq] at gw
  obtain ⟨v, run, vv⟩ := attach_loop h (alloc.vec.Vec.with_capacity _ (UScalar.cast .Usize p.gpus))
    0#u32 (by simp) (by simp [alloc.vec.Vec.with_capacity]; omega)
  refine ⟨v, ?_, ?_⟩
  · simp only [topos.rail.RailProfile.attachments, lift, bind_ok, run]
  · rw [vv]
    simp [alloc.vec.Vec.with_capacity, Fabric.attachments, List.range_eq_range']

end RailProof
