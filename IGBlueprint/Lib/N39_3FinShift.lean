import IGBlueprint.Lib.N39_3FinGau
import IGBlueprint.Lib.N31_1FinN2Mo

/-!
# Node 39.3: shifted fields and dual vectors

`law_shift`: `gffLaw D f` is the law of `h + f`. `dual_vec`: the vector of the pairings of `f` with tests of Gram matrix at most one
has norm at most `L`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib

variable {D : Window}

theorem adm_bdd (hD : Bornology.IsBounded (points D)) : LQGMetric.ZBAdmissible D :=
  LQGMetric.zbAdmissible_of_isBounded hD

theorem law_shift (hD : LQGMetric.ZBAdmissible D) {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points D)) :
    (gffLaw D 0).map (fun T => T + regular D f) = gffLaw D f := by
  have hZ := N25_2.isZeroBoundaryGFF_gffLaw_zero hD
  have := N25_2.isProbabilityMeasure_gffLaw hD (m := fun _ => 0) locallyIntegrableOn_zero
  refine N9_5Fin.gff_eq hD hf ((N25_2.gff_iff hf).2 ⟨inferInstance, N25_2.measurable_add_fld _, ?_⟩)
  have e : (fun T : Fld D => T + regular D f - regular D f) = id := funext fun T => add_sub_cancel_right _ _
  rw [e]; exact hZ

theorem prob_zero (hD : LQGMetric.ZBAdmissible D) : IsProbabilityMeasure (gffLaw D 0) :=
  N25_2.isProbabilityMeasure_gffLaw hD (m := 0) locallyIntegrableOn_zero

theorem restrict_shift {U : Window} (hU : U ≤ D) {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points D)) (h : Fld D) :
    restrictField U (h + regular D f) = restrictField U h + regular U f := by
  refine N25_2.fld_ext fun φ => ?_
  change _ = restrictField U h φ + regular U f φ
  rw [N2_3R.restrictField_apply hU, N2_3R.restrictField_apply hU, N25_2.regular_apply (hf.mono_set hU)]
  change h (asTest D φ) + regular D f (asTest D φ) = _
  rw [N25_2.regular_apply hf]
  congr 2
  funext z
  rw [N2_3R.asTest_eq hU]
  simp [N2_3R.incl, TestFunction.monoCLM_apply, show U ≤ D from hU]

theorem cmb_apply {m : ℕ} (ψ : Fin m → Test D) (u : Fin m → ℝ) (h : Fld D) : h (cmb ψ u) = ∑ i, u i * h (ψ i) := by
  simp [cmb, map_sum]

/-- The pairings of `f`. -/
def pr (f : ℂ → ℝ) {m : ℕ} (ψ : Fin m → Test D) : EuclideanSpace ℝ (Fin m) := ev ψ (regular D f)

theorem ev_add {m : ℕ} (ψ : Fin m → Test D) (h k : Fld D) : ev ψ (h + k) = ev ψ h + ev ψ k := rfl

theorem dual_vec {f : ℂ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : Dual D f L) {m : ℕ} (ψ : Fin m → Test D)
    (hψ : ∀ u, greenCov (points D) (cmb ψ u) (cmb ψ u) ≤ ∑ i, u i ^ 2) : ‖pr f ψ‖ ≤ L := by
  have h1 := hf.2 (cmb ψ (pr f ψ))
  rw [← N25_2.regular_apply hf.1, cmb_apply] at h1
  have h2 : ∑ i, pr f ψ i * regular D f (ψ i) = ‖pr f ψ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have h3 := hψ (pr f ψ)
  rw [← EuclideanSpace.real_norm_sq_eq] at h3
  rw [h2] at h1
  have h4 : (‖pr f ψ‖ ^ 2) ^ 2 ≤ L ^ 2 * ‖pr f ψ‖ ^ 2 := h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg L))
  by_contra h5
  push Not at h5
  have h6 : 0 < ‖pr f ψ‖ := hL.trans_lt h5
  have h7 : L ^ 2 < ‖pr f ψ‖ ^ 2 := by gcongr
  nlinarith [pow_pos h6 2]

/-- The pairings with a Cauchy sequence of tests converge. -/
theorem pr_tendsto {f : ℂ → ℝ} {L : ℝ} (hf : Dual D f L) {m : ℕ} (ψ : ℕ → Fin m → Test D)
    (hψ : ∀ i, Tendsto (fun p : ℕ × ℕ => greenCov (points D) (ψ p.1 i - ψ p.2 i) (ψ p.1 i - ψ p.2 i)) atTop (𝓝 0)) :
    ∃ x, Tendsto (fun j => pr f (ψ j)) atTop (𝓝 x) := by
  have h1 : ∀ i, ∃ y, Tendsto (fun j => regular D f (ψ j i)) atTop (𝓝 y) := by
    intro i
    refine cauchySeq_tendsto_of_complete ?_
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h2 : Tendsto (fun p : ℕ × ℕ => √(L ^ 2 * greenCov (points D) (ψ p.1 i - ψ p.2 i) (ψ p.1 i - ψ p.2 i))) atTop (𝓝 0) := by
      have := ((hψ i).const_mul (L ^ 2)).sqrt
      simpa using this
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h2
    refine Real.le_sqrt_of_sq_le ?_
    have h3 := hf.2 (ψ p.1 i - ψ p.2 i)
    rwa [← N25_2.regular_apply hf.1, map_sub, ← sq_abs, ← Real.dist_eq] at h3
  choose y hy using h1
  refine ⟨WithLp.toLp 2 y, ?_⟩
  exact ((PiLp.continuous_toLp 2 _).tendsto y).comp (tendsto_pi_nhds.2 hy)

end IGBlueprint.Lib.N39_3Fin
