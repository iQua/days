import Proof.Nvlink.Plan
import Proof.Nvlink.Fold

/-! The plan's lanes feed the notify timers: every flow `plan` marks has a lane on its pair of at
least 1 ns and below its delay, so `notify::timer` refines the specification for that lane and
for any lower one (serving lowers lanes to its declared floors). -/

namespace NvlinkProof

open Aeneas Aeneas.Std Result Protocols RustRail NvlinkSpec

theorem plan_delays {R : Rail} {fs : List (Option Message)} {ds : List (Option Nat)}
    (h : R.plan fs = .ok ds) : ds = delays R fs := by
  rw [plan_eq] at h
  split at h
  · cases h
  · rw [steps_ok R fs 0 ds h, delays, List.range_eq_range']
    simp

theorem delays_ge (R : Rail) (hr : 0 < R.rate) (fs : List (Option Message)) (d : Nat)
    (h : some d ∈ delays R fs) : 2 ≤ d := by
  simp only [delays, List.mem_map, List.mem_range] at h
  obtain ⟨i, -, hi⟩ := h
  simp only [dAt] at hi
  split at hi
  · cases hi
  · exact delayOf_ge R hr _ _ _ hi

/-- Every lane is at least 1 ns when every delay is at least 2 ns. -/
theorem lane_ge_one (fs : List (Option Message)) (ds : List (Option Nat)) (pair : Nat × Nat)
    (l : Nat) (h : lane fs ds pair = some l) (hd : ∀ d, some d ∈ ds → 2 ≤ d) : 1 ≤ l := by
  rw [lane_eq] at h
  have mem := (List.min?_eq_some_iff.mp h).1
  rw [List.mem_filterMap] at mem
  obtain ⟨⟨f, d⟩, hmem, he⟩ := mem
  have dm := (List.of_mem_zip hmem).2
  rcases f with _ | m <;> rcases d with _ | d <;> simp only [laneEntry] at he
  · cases he
  · cases he
  · cases he
  · split at he
    · cases he
      have := hd d dm
      omega
    · cases he

/-- On the rail fabric, with empty tables and no notify yet, every flow the shipped plan marks
with delay `d` has a lane `l` on its pair with `1 ≤ l < d`, and the shipped timer refines the
specification for `d` and any lane up to `l`. -/
theorem plan_timers {F P L N : Type} (MI : scenario.compile.notify.Messages F)
    (TP : scenario.compile.notify.Table P (U64 × U32) U64)
    (TL : scenario.compile.notify.Table L (U64 × U64) U128)
    (TN : scenario.compile.notify.Table N (U64 × U64) U64)
    (p : topos.rail.RailProfile) (hp : Positive p)
    (good : F → Prop) (n : Usize) (ms : List (Option RMsg)) (mark : F → Nat → Option Nat)
    (hv : Reads MI good n ms mark) (flows : F) (hg : good flows) (hm0 : ∀ j, mark flows j = none)
    (readP : P → U64 × U32 → Option U64) (htp : Tbl TP readP) (peers : P)
    (hp0 : ∀ k, readP peers k = none)
    (readL : L → U64 × U64 → Option U128) (htl : Tbl TL readL)
    (loads : scenario.compile.notify.Loads L)
    (hl0 : ∀ k, readL loads.outgoing k = none ∧ readL loads.incoming k = none)
    (readN : N → U64 × U64 → Option U64) (htn : Tbl TN readN) (lanes : N)
    (hn0 : ∀ k, readN lanes k = none) (f' : F) (p' : P) (l' : scenario.compile.notify.Loads L)
    (n' : N) (run : scenario.compile.notify.plan MI TP TL TN (.Rail p) flows peers loads lanes =
      ok (.Ok (), f', p', l', n')) (j : Nat) (m : RMsg) (d : Nat)
    (hm : ms[j]? = some (some m)) (hd : mark f' j = some d) :
    ∃ l : U64, readN n' (m.source, m.target) = some l ∧ 1 ≤ l.val ∧ l.val < d ∧
      ∀ (dU lU off stop : U64) (root : Bool), dU.val = d → lU.val ≤ l.val →
        ∃ o, scenario.compile.notify.timer dU lU off root stop = ok o ∧
          o.map (fun x => startOf x.2) = NvlinkSpec.timer d lU.val off.val root stop.val ∧
          ∀ x, o = some x → x.1.val = lead d lU.val ∧ 0 < x.1.val := by
  have hr := hp.rate
  have pr := plan_rail MI TP TL TN p hp good n ms mark hv flows hg hm0 readP htp peers hp0 readL
    htl loads hl0 readN htn lanes hn0
  split at pr
  · obtain ⟨r, f'', p'', l'', n'', h, -⟩ := pr
    rw [run] at h
    simp at h
  · rename_i ds hds
    obtain ⟨f'', p'', l'', n'', h, -, marks, lanesEq⟩ := pr
    rw [run] at h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h
    have dse := plan_delays hds
    have hlen : j < ms.length := (List.getElem?_eq_some_iff.mp hm).1
    have fsj : (specOf ms)[j]! = some (toSpec m) := by
      rw [specOf_get ms j hlen, getElem!_pos ms j hlen]
      rw [List.getElem?_eq_getElem hlen] at hm
      simp at hm; rw [hm]; rfl
    rw [marks j, dse, delays_getD] at hd
    have car : (railOf p).carried (specOf ms)[j]! = some (toSpec m) := by
      unfold dAt at hd
      split at hd
      · cases hd
      · rename_i m' hm'
        rw [fsj, carried_toSpec] at hm' ⊢
        split at hm'
        · rename_i ht; simp [ht]
        · cases hm'
    have dsj : ds[j]! = some d := by
      rw [dse, getElem!_pos _ j (by rw [delays_length, specOf_length]; exact hlen)]
      simp [delays, hd]
    have dge : 2 ≤ d := by
      unfold dAt at hd; rw [car] at hd; exact delayOf_ge _ hr _ _ _ hd
    obtain ⟨l, hl, lt⟩ := lane_below (specOf ms) ds j (by rw [specOf_length]; exact hlen)
      (by rw [dse, delays_length]) (toSpec m) d fsj dsj (by omega)
    have one := lane_ge_one (specOf ms) ds _ l hl (fun x hx => by rw [dse] at hx; exact delays_ge _ hr _ x hx)
    have rv := lanesEq m.source m.target
    simp only [toSpec] at hl
    rw [hl] at rv
    cases e : readN n' (m.source, m.target) with
    | none => rw [e] at rv; simp at rv
    | some lU =>
      rw [e] at rv
      simp at rv
      refine ⟨lU, rfl, by omega, by omega, fun dU lU' off stop root hdU hle => ?_⟩
      have := timer_refines dU lU' off root stop (by omega)
      rw [hdU] at this
      exact this

end NvlinkProof
