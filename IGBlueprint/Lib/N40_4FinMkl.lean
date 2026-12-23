import IGBlueprint.Lib.N40_3FinPerMrk
import IGBlueprint.Lib.N29_7FinLoc

/-!
# Node 40.4: the marks and the fresh bank

`mark_left`, `mark_right`: a point of the bank drawn last at the time `c` is on the near side of every mark which follows the
equation of the forces since the time `c`, or it is the place of the mark.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N40_3Fin (forceEq_const)

variable {e : PlaneRay} {a b c t : ℝ} {Z : Angle}

/-- The equation of a force from a later time on. -/
theorem force_later (hZ : ForceEq (e.inward a).W Z) (r : ℝ≥0) : ForceEq (e.inward (a + r)).W (shiftW Z r) := by
  obtain ⟨k, hk⟩ := shift_inward e a r
  exact forceEq_const (N28_2P4.forceEq_shift hZ r) (c := -(2 * π * k)) fun s => by rw [hk]; ring

/-- The equation of a force for the driver without normalization. -/
theorem force_drv (hZ : ForceEq (e.inward a).W Z) : ForceEq (drv e a) Z :=
  forceEq_const hZ (c := -e.w a - e.U a) fun s => by simp only [drv, PlaneRay.inward]; ring

section
variable (h : Fine e) {θ : ℝ} (hv : Vis e t (θ : ℂ)) (hc : Last e t c) (hcz : e.η c = Complex.exp (Psi e t (θ : ℂ)))
    (hZ : ForceEq (e.inward c).W Z)
include h hv hc hcz hZ

/-- **A mark is not before a point of the bank after the tip.** -/
theorem mark_left (hθ : θ + e.U t ∈ Ioo 0 (2 * π - e.X t)) : θ + e.U t ≤ Z (t - c).toNNReal := by
  by_contra hcon
  have hz := inv_cpt h.gen hv
  rw [← hcz] at hz
  have hX := X_mem h.gen t
  have hXc := X_mem h.gen c
  have h1 := side_upper (drv_allGen h.gen c) (force_drv hZ) (win_im h.good hc.1 hz (mem_trace e le_rfl))
    (win_ne h.good hc.1 hz (mem_trace e le_rfl) hc.2) (y := θ)
    (by rw [drv_end hc.1, sub_neg_eq_add]; exact ⟨not_le.1 hcon, by linarith [hθ.2, hX.1]⟩)
  have h2 := hit_lower h.good hc.1 hz (mem_trace e le_rfl) hc.2 hθ
  obtain ⟨k, hk⟩ := gap_int h hv hc hcz
  rw [hk] at h1 h2
  have h7 := hZ.mem 0
  have hpi := Real.pi_pos
  have a1 : (0 : ℝ) < k := by by_contra hn; nlinarith [h1.1, h7.1, not_lt.1 hn]
  have a2 : (k : ℝ) < 1 := by by_contra hn; nlinarith [h2.2, hXc.1, not_lt.1 hn]
  have a3 : 0 < k := by exact_mod_cast a1
  have a4 : k < 1 := by exact_mod_cast a2
  omega

/-- **A mark is not beyond a point of the bank before the tip.** -/
theorem mark_right (hθ : θ + e.U t ∈ Ioo (2 * π - e.X t) (2 * π)) : Z (t - c).toNNReal ≤ θ + e.U t := by
  by_contra hcon
  have hz := inv_cpt h.gen hv
  rw [← hcz] at hz
  have hX := X_mem h.gen t
  have hXc := X_mem h.gen c
  have h1 := side_lower (drv_allGen h.gen c) (force_drv hZ) (win_im h.good hc.1 hz (mem_trace e le_rfl))
    (win_ne h.good hc.1 hz (mem_trace e le_rfl) hc.2) (y := θ)
    (by rw [drv_end hc.1, sub_neg_eq_add]; exact ⟨by linarith [hθ.1, hX.2], not_le.1 hcon⟩)
  have h2 := hit_upper h.good hc.1 hz (mem_trace e le_rfl) hc.2 hθ
  obtain ⟨k, hk⟩ := gap_int h hv hc hcz
  rw [hk] at h1 h2
  have h7 := hZ.mem 0
  have hpi := Real.pi_pos
  have a1 : (0 : ℝ) < k := by by_contra hn; nlinarith [h2.1, hXc.2, not_lt.1 hn]
  have a2 : (k : ℝ) < 1 := by by_contra hn; nlinarith [h1.2, h7.2, not_lt.1 hn]
  have a3 : 0 < k := by exact_mod_cast a1
  have a4 : k < 1 := by exact_mod_cast a2
  omega

end

end IGBlueprint.Lib.N40_4Fin
