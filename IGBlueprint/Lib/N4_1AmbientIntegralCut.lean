import IGBlueprint.Lib.N4_1AmbientMeanClock

/-! Stopping the coefficient outside the original stopping time leaves
the actual moving-average stochastic integral unchanged in the limit.
This includes partially stopped final grid cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}

theorem ambient_isIntegrand_sub {p q : Ω → ℝ → ℝ} {K L : ℝ}
    (hp : IsIntegrand F p K) (hq : IsIntegrand F q L) :
    IsIntegrand F (fun ω u => p ω u-q ω u) (2*K+2*L) := by
  refine ⟨fun ω => (hp.memLp ω).sub (hq.memLp ω),fun ω => ?_,fun n i => ?_⟩
  · calc
      (∫ u in Ioi 0,(p ω u-q ω u)^2) ≤ ∫ u in Ioi 0,2*(p ω u)^2+2*(q ω u)^2 := by
        refine setIntegral_mono ((hp.memLp ω).sub (hq.memLp ω)).integrable_sq
          (((hp.memLp ω).integrable_sq.const_mul 2).add ((hq.memLp ω).integrable_sq.const_mul 2)) fun u => ?_
        nlinarith [sq_nonneg (p ω u+q ω u)]
      _ = 2*(∫ u in Ioi 0,p ω u^2)+2*(∫ u in Ioi 0,q ω u^2) :=
        integral_two_add (hp.memLp ω).integrable_sq (hq.memLp ω).integrable_sq
      _ ≤ 2*K+2*L := add_le_add (mul_le_mul_of_nonneg_left (hp.bound ω) (by norm_num))
        (mul_le_mul_of_nonneg_left (hq.bound ω) (by norm_num))
  · have he : (fun ω => avgB n (fun u => p ω u-q ω u) i) =
        (fun ω => avgB n (p ω) i - avgB n (q ω) i) := by
      funext ω
      unfold avgB
      have hle := grid_mono n (Nat.sub_le i 1)
      rw [intervalIntegral.integral_sub (intervalIntegrable_of_memLp (hp.memLp ω) (grid_nonneg n _) hle)
        (intervalIntegrable_of_memLp (hq.memLp ω) (grid_nonneg n _) hle),sub_div]
    rw [he]
    exact (hp.adapted n i).sub (hq.adapted n i)

theorem ambient_integral_congr_below (hX : IsSqMart F P X (clockA τ)) (hτ : Measurable τ)
    {p q : Ω → ℝ → ℝ} {K L : ℝ} (hp : IsIntegrand F p K) (hq : IsIntegrand F q L)
    {I J : Ω → ℝ}
    (hI : TendstoInMeasure P (predSum X p) atTop I)
    (hJ : TendstoInMeasure P (predSum X q) atTop J)
    (heq : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below τ ω ∩ Ioi 0)),p ω u = q ω u) :
    I =ᵐ[P] J := by
  have hsub := ambient_isIntegrand_sub hp hq
  obtain ⟨D,hD,hDL,hlim⟩ := hX.exists_limit_predSum hτ hsub
  have hdiff := N21_1Pair.restart_tendstoInMeasure_sub
    (fun n => (hX.memLp_elemSum (hp.adapted n) (hp.abs_coef_le n)).aestronglyMeasurable)
    (fun n => (hX.memLp_elemSum (hq.adapted n) (hq.abs_coef_le n)).aestronglyMeasurable) hI hJ
  have hdiff' : TendstoInMeasure P (predSum X (fun ω u => p ω u-q ω u)) atTop (I-J) := by
    refine hdiff.congr_left fun n => ae_of_all _ fun ω => ?_
    exact (ambient_predSum_coefficient_sub p q hp.memLp hq.memLp n ω).symm
  have hd := tendstoInMeasure_ae_unique hdiff' hlim
  have henergy := integral_sq_ilim hX hτ hsub hDL hD
  have h0 : (∫ ω,D ω^2 ∂P) = 0 := by
    rw [henergy]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [heq] with ω hω
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hω] with u hu
    simp [hu]
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (D ω)) hD.integrable_sq).1 h0
  filter_upwards [hd,hz] with ω h1 h2
  change I ω-J ω = D ω at h1
  exact sub_eq_zero.1 (h1.trans (by simpa using h2))

end IGBlueprint.Lib.N4_1
