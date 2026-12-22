import IGBlueprint.Lib.N8_3FarAgree

/-!
# Node 8.3, piece D: the far mark does not change the walk inside radius `3 b L`
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Up

theorem laterCouple (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hm : Moving w v) (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ b0 : ℝ, 0 < b0 ∧ b0 < 1 / 100 ∧ ∀ b : ℝ, 0 < b → b ≤ b0 → ∀ᶠ n in atTop,
      ∃ J : Measure (Stage × Stage),
        Coupling J (stageLaw k (v n)) (stageLaw k ((v n).lastLeft (L n))) ∧
        J {p | ¬ AgreeWithin (v n) (3 * b * L n) p.1 p.2} ≤ ε := by
  set c : ℝ := -2 - w.total .left with hc
  have htot : ∀ n, (v n).total .left = w.total .left := fun n => by
    have h : ∀ u : Word, u.total .left = ((u.atSide .left).map Prod.snd).sum := fun u => by
      unfold Word.total
      simp only [List.get_eq_getElem]
      rw [Fin.sum_univ_fun_getElem]
    rw [h, h, hm.2.2.1 n .left]
  have hfar : ∀ n, (v n).lastLeft (L n) = farLeft (v n) (-(L n)) c := fun n => by
    rw [hc, ← htot n]; rfl
  have hready : ∀ n, (farLeft (v n) (-(L n)) c).ready := fun n =>
    hfar n ▸ farWord_ready w v L hm hb n
  have hk0 : 0 < k := hk.1
  have hcont : Tendsto (fun x : ℝ => ENNReal.ofReal (√(Real.exp x - 1))) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun x : ℝ => ENNReal.ofReal (√(Real.exp x - 1)) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (Real.continuous_exp.sub continuous_const))
    simpa using h.tendsto 0
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1
    (ENNReal.tendsto_nhds_zero.1 hcont ε hε)
  set b0 : ℝ := min (1 / 101) (δ * k / (40 * (c ^ 2 + 1))) with hb0
  have hb00 : 0 < b0 := lt_min (by norm_num) (by positivity)
  refine ⟨b0, hb00, lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun b hbp hble => ?_⟩
  have hb1 : b ≤ 1 / 101 := hble.trans (min_le_left _ _)
  have hb2 : b * (40 * (c ^ 2 + 1)) ≤ δ * k := by
    have := hble.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have htail : Tendsto (fun n => 8 * c ^ 2 / k * ((L n)⁻¹) ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
    simpa using (hinv.pow 2).const_mul (8 * c ^ 2 / k)
  filter_upwards [hL.eventually_ge_atTop 7, htail.eventually_lt_const (half_pos hδ)]
    with n hn hn2
  have hsetup : N8_2FarTilt.FarSetup k (v n) (farLeft (v n) (-(L n)) c) (3 * b * L n)
      (((3 * b * L n) ^ 2 / 2 + 2) * (c / (L n / 2)) ^ 2 / k) := by
    refine N8_2FarSetup.farSetup hk.1 (hm.2.1 n) (hready n) (by linarith)
      (d := L n / 2) (by linarith) ?_ ?_
    · have : 0 < L n := by linarith
      positivity
    · have : b * L n ≤ 1 / 101 * L n := mul_le_mul_of_nonneg_right hb1 (by linarith)
      linarith
  obtain ⟨J, hJ, hbad⟩ :=
    N8_2AgreeMeas.exists_coupling_of_tiltData (N8_2FarTilt.tiltData_of_setup hsetup)
  refine ⟨J, by rw [hfar n]; exact hJ, hbad.trans (hsmall ?_)⟩
  have hL0 : L n ≠ 0 := by
    have : 0 < L n := by linarith
    exact this.ne'
  have he : ((3 * b * L n) ^ 2 / 2 + 2) * (c / (L n / 2)) ^ 2 / k =
      18 * b ^ 2 * c ^ 2 / k + 8 * c ^ 2 / k * ((L n)⁻¹) ^ 2 := by
    field_simp
    ring
  have h1 : 18 * b ^ 2 * c ^ 2 / k < δ / 2 := by
    rw [div_lt_iff₀ hk0]
    have hbb : b ^ 2 ≤ b := by nlinarith
    have h2 : 18 * b ^ 2 * c ^ 2 ≤ 18 * b * c ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ b * c ^ 2 := mul_nonneg hbp.le (sq_nonneg _)
    nlinarith
  rw [Real.dist_eq, sub_zero, he, abs_of_nonneg (by positivity)]
  linarith

end IGBlueprint.Lib.N8_3
