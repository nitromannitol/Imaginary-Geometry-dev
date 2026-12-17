import IGBlueprint.Lib.N21_3Cmp
import IGBlueprint.Lib.N21_3Ray
import IGBlueprint.Lib.N21_3Had

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal Real

/-! # Node 21.3: the comparison map along a generated ray is the radial map

For a plane ray `a`, base time `s` and `t ≥ 0` with `a.atTip s`, `a.atTip (s+t)` and
`a.step s t`, the comparison map `g_{s+t}⁻¹ ∘ g_s` of the two reciprocal charts agrees on the
radial domain with the radial map of the inward driver (`cmpMap_eq_radialMap`). With
`hasDerivWithinAt_log_norm_radialMap` this gives the time derivative of the comparison kernel
`log |Φ_t(w)/w|` (`hasDerivWithinAt_log_norm_cmpMap`), IG.tex `∂_t log(g_t/z) = Q(g_t(z) W_t)`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

/-- On the radial domain, the later chart at the radial image is the earlier chart. -/
theorem recipChart_radialMap {a : PlaneRay} {s : ℝ} {t : ℝ≥0} (hstep : a.step s t) {w : ℂ}
    (hw : w ∈ radialDomain (a.inward s).W t) :
    w ∈ ball (0 : ℂ) 1 ∧ radialMap (a.inward s).W t w ∈ D ∧
      recipChart (a.inv (s + t)) (radialMap (a.inward s).W t w) = recipChart (a.inv s) w := by
  obtain ⟨hgen, -, hcomp⟩ := hstep
  obtain ⟨-, -, hbij, hinv, -, hU⟩ := hgen
  set W := (a.inward s).W with hWdef
  obtain ⟨z', hz'D, hz'eq⟩ := hbij.surjOn hw
  have hgw : radialMap W t w = z' := by rw [← hz'eq]; exact hinv.1 hz'D
  have hzD : radialMap W t w ∈ D := by rw [hgw]; exact hz'D
  have hfz : radialInv W t (radialMap W t w) = w := hinv.2 hw
  have hwD : w ∈ ball (0 : ℂ) 1 := by
    have : w ∈ connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := by
      rw [← hU]; exact hw
    exact (connectedComponentIn_subset _ _ this).1
  have hc := hcomp _ (subset_closure hzD)
  have hinvr : (a.inward s).inv t = radialInv W t := rfl
  rw [hinvr, hfz] at hc
  refine ⟨hwD, hzD, ?_⟩
  simp only [recipChart, localCoord, Function.comp_apply]
  rw [hc]

/-- **The comparison map is the radial map.** -/
theorem cmpMap_eq_radialMap {a : PlaneRay} {s : ℝ} {t : ℝ≥0} (ht : a.atTip (s + t))
    (hstep : a.step s t) {w : ℂ} (hw : w ∈ radialDomain (a.inward s).W t) :
    cmpMap (a.inv s) (a.inv (s + t)) w = radialMap (a.inward s).W t w := by
  obtain ⟨-, hzD, heq⟩ := recipChart_radialMap hstep hw
  have hex : recipChart (a.inv s) w ∈ recipChart (a.inv (s + t)) '' ball 0 1 :=
    ⟨_, hzD, heq⟩
  exact injOn_recipChart ht.1 (zero_mem_trace a _) (invFunOn_mem hex) hzD
    ((invFunOn_eq hex).trans heq.symm)

/-- **The comparison domain is the radial domain.** -/
theorem cmpDom_eq_radialDomain {a : PlaneRay} {s : ℝ} {t : ℝ≥0} (hs : a.atTip s)
    (hstep : a.step s t) : cmpDom (a.inv s) (a.inv (s + t)) = radialDomain (a.inward s).W t := by
  ext w
  constructor
  · rintro ⟨hwD, z, hz, hzeq⟩
    have hstep' := hstep
    obtain ⟨hgen, -, hcomp⟩ := hstep'
    obtain ⟨-, -, hbij, -, -, hU⟩ := hgen
    have hc := hcomp z (subset_closure hz)
    have hfzU : (a.inward s).inv t z ∈ radialDomain (a.inward s).W t := hbij.mapsTo hz
    have hfzD : (a.inward s).inv t z ∈ ball (0 : ℂ) 1 := (recipChart_radialMap hstep hfzU).1
    have heq : recipChart (a.inv (s + t)) z = recipChart (a.inv s) ((a.inward s).inv t z) := by
      simp only [recipChart, localCoord, Function.comp_apply]
      rw [hc]
    have := injOn_recipChart hs.1 (zero_mem_trace a _) hwD hfzD (hzeq.symm.trans heq)
    rw [this]; exact hfzU
  · intro hw
    obtain ⟨hwD, hzD, heq⟩ := recipChart_radialMap hstep hw
    exact ⟨hwD, _, hzD, heq⟩

/-- **The time derivative of the comparison kernel.** -/
theorem hasDerivWithinAt_log_norm_cmpMap {a : PlaneRay} {s : ℝ} {T : ℝ≥0}
    (hgen : ∀ u : ℝ≥0, u ≤ T → a.atTip (s + u) ∧ a.step s u) {w : ℂ} {y : ℝ → ℂ}
    (hy : DiskSol (a.inward s).W T w y) (hw : w ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun t : ℝ => Real.log ‖cmpMap (a.inv s) (a.inv (s + t.toNNReal)) w / w‖)
      (radQ (y u * cis (-(a.inward s).W u.toNNReal))).re (Icc 0 T) u := by
  refine (hasDerivWithinAt_log_norm_radialMap hy hw hu).congr_of_mem (fun t ht => ?_) hu
  have htT : t.toNNReal ≤ T := by
    rw [Real.toNNReal_le_iff_le_coe]; exact ht.2
  have hdom : w ∈ radialDomain (a.inward s).W t.toNNReal := ⟨y, diskSol_restrict hy htT⟩
  obtain ⟨h1, h2⟩ := hgen _ htT
  rw [cmpMap_eq_radialMap h1 h2 hdom]

end IGBlueprint.Lib.N21_3
