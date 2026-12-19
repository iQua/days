import Proof.Rail.Hash

/-! The admitted rail fabric: its arithmetic, switch numbering, cables and attachments. -/

namespace RailProof

open Aeneas Aeneas.Std Result Protocols RustRail RailSpec

theorem word_eq : word = 4294967296 := rfl

/-- What admission establishes about a profile, in the specification's terms. -/
structure Admitted (p : topos.rail.RailProfile) (f : Fabric) : Prop where
  gpus : p.gpus.val = f.gpus
  perServer : p.gpus_per_server.val = f.perServer
  nics : p.nics_per_asw.val = f.nicsPerAsw
  asws : p.asws.val = f.asws
  psws : p.psws.val = f.psws
  gpus_pos : 0 < f.gpus
  per_pos : 0 < f.perServer
  nics_pos : 0 < f.nicsPerAsw
  psws_pos : 0 < f.psws
  segment : f.segment < word
  nodes : f.gpus + f.servers + f.asws + f.psws < word
  cables : f.asws * f.psws < word

/-! ## The generator's counters -/

private theorem succ_mod (i m : Nat) (hm : 0 < m) :
    (i + 1) % m = if i % m + 1 = m then 0 else i % m + 1 := by
  have e : i + 1 = (i % m + 1) + m * (i / m) := by have := Nat.div_add_mod i m; omega
  rw [e, Nat.add_mul_mod_self_left]
  have lt := Nat.mod_lt i hm
  split
  · rename_i h; rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem succ_div (i m : Nat) (hm : 0 < m) :
    (i + 1) / m = if i % m + 1 = m then i / m + 1 else i / m := by
  have e := Nat.div_add_mod (i + 1) m
  have e' := Nat.div_add_mod i m
  have s := succ_mod i m hm
  split
  · rename_i h
    simp only [h, ↓reduceIte] at s
    rw [s] at e
    have : m * ((i + 1) / m) = m * (i / m + 1) := by rw [Nat.mul_add]; omega
    exact Nat.eq_of_mul_eq_mul_left hm this
  · rename_i h
    simp only [h, ↓reduceIte] at s
    rw [s] at e
    have : m * ((i + 1) / m) = m * (i / m) := by omega
    exact Nat.eq_of_mul_eq_mul_left hm this

/-- The running counters are the remainders and the quotient by the segment. -/
theorem counters_eq (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw) (i : Nat) :
    f.counters i = (i % f.perServer, i / f.segment, i % f.segment) := by
  have hs : 0 < f.segment := Nat.mul_pos hp hn
  induction i with
  | zero => simp [Fabric.counters]
  | succ i ih =>
    simp only [Fabric.counters, ih]
    rw [succ_mod i f.perServer hp, succ_div i f.segment hs, succ_mod i f.segment hs]
    simp only [Fabric.segment]
    by_cases h1 : i % f.perServer + 1 = f.perServer <;>
      by_cases h2 : i % (f.perServer * f.nicsPerAsw) + 1 = f.perServer * f.nicsPerAsw <;>
      simp [h1, h2]

theorem aswOf_eq (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw) (i : Nat) :
    f.aswOf i = i / f.segment * f.perServer + i % f.perServer := by
  simp only [Fabric.aswOf, counters_eq f hp hn]

/-- Every GPU's ASW is an ASW. -/
theorem aswOf_lt (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw) (i : Nat)
    (hi : i < f.gpus) : f.aswOf i < f.asws := by
  have hs : 0 < f.segment := Nat.mul_pos hp hn
  rw [aswOf_eq f hp hn]
  have q : i / f.segment + 1 ≤ f.segments := by
    simp only [Fabric.segments]
    rw [Nat.le_div_iff_mul_le hs, Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self i f.segment
    omega
  have r := Nat.mod_lt i hp
  simp only [Fabric.asws]
  have : (i / f.segment + 1) * f.perServer ≤ f.segments * f.perServer :=
    Nat.mul_le_mul_right _ q
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-! ## The profile's methods -/

theorem asw_of_refines {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f) (gpu : U32)
    (hg : gpu.val < f.gpus) :
    ∃ a, topos.rail.RailProfile.asw_of p gpu = ok a ∧ a.val = f.aswOf gpu.val ∧
      a.val < f.asws := by
  have hs : 0 < f.segment := Nat.mul_pos h.per_pos h.nics_pos
  have lt := aswOf_lt f h.per_pos h.nics_pos gpu.val hg
  rw [aswOf_eq f h.per_pos h.nics_pos] at lt ⊢
  have aw : f.asws < 4294967296 := by have := h.nodes; rw [word_eq] at this; omega
  have sw : f.segment < 4294967296 := by have := h.segment; rwa [word_eq] at this
  obtain ⟨s, hs', sv⟩ := success (U32.mul_spec (x := p.gpus_per_server) (y := p.nics_per_asw)
    (by rw [h.perServer, h.nics, U32.max_eq]; simp only [Fabric.segment] at sw; omega))
  have sv' : s.val = f.segment := by rw [sv, h.perServer, h.nics]; rfl
  obtain ⟨q, hq, qv⟩ := success (U32.div_spec gpu (y := s) (by omega))
  have qv' : q.val = gpu.val / f.segment := by rw [qv, sv']
  have r := Nat.mod_lt gpu.val h.per_pos
  obtain ⟨m, hm, mv⟩ := success (U32.mul_spec (x := q) (y := p.gpus_per_server) (by
    rw [qv', h.perServer, U32.max_eq]
    omega))
  obtain ⟨r, hr, rv⟩ := success (U32.rem_spec gpu (y := p.gpus_per_server) (by rw [h.perServer]; omega))
  obtain ⟨a, ha, av⟩ := success (U32.add_spec (x := m) (y := r) (by
    rw [mv, rv, qv', h.perServer, U32.max_eq]
    omega))
  have av' : a.val = gpu.val / f.segment * f.perServer + gpu.val % f.perServer := by
    rw [av, mv, rv, qv', h.perServer]
  refine ⟨a, ?_, av', by rw [av']; exact lt⟩
  simp only [topos.rail.RailProfile.asw_of, topos.rail.RailProfile.segment_gpus, hs', bind_ok,
    hq, hm, hr, ha]

theorem psw_index_refines {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f) (j : U32)
    (hj : j.val < f.psws) :
    ∃ x, topos.rail.RailProfile.psw_index p j = ok x ∧ x.val = f.asws + j.val := by
  obtain ⟨x, hx, xv⟩ := success (U32.add_spec (x := p.asws) (y := j) (by
    rw [h.asws, U32.max_eq]
    have := h.nodes
    rw [word_eq] at this
    omega))
  exact ⟨x, hx, by rw [xv, h.asws]⟩

theorem switch_id_refines {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f) (s : U32)
    (hs : s.val < f.asws + f.psws) :
    ∃ x, topos.rail.RailProfile.simai_switch_id p s = ok x ∧ x.val = f.simaiId s.val := by
  obtain ⟨v, hv, vv⟩ := success (U32.div_spec p.gpus (y := p.gpus_per_server)
    (by rw [h.perServer]; exact Nat.pos_iff_ne_zero.mp h.per_pos))
  have vv' : v.val = f.servers := by rw [vv, h.gpus, h.perServer]; rfl
  have bound := h.nodes
  rw [word_eq] at bound
  obtain ⟨a, ha, av⟩ := success (U32.add_spec (x := p.gpus) (y := v) (by
    rw [h.gpus, vv', U32.max_eq]; omega))
  obtain ⟨b, hb, bv⟩ := success (U32.add_spec (x := a) (y := s) (by
    rw [av, h.gpus, vv', U32.max_eq]; omega))
  refine ⟨b, ?_, ?_⟩
  · simp only [topos.rail.RailProfile.simai_switch_id, topos.rail.RailProfile.servers, hv,
      bind_ok, ha, hb]
  · rw [bv, av, h.gpus, vv']
    rfl

end RailProof
