import IGBlueprint.Lib.N30_2PlateProjection
import IGBlueprint.Lib.N30_2AnnulusSequence

/-! The proper-domain plateau increment tends to one under the
shrinking unit-mass annular tests of a fixed positive stub. This uses
the actual frozen plate projection and ambient Green covariance. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open IGBlueprint LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2PlateAnnulusLimit

open N30_2PlateProjection N30_2AnnulusSequence

/-- The genuine plateau increment has annular readings tending to one
when the test supports shrink to a point of the plateau and their
surviving Green variances tend to zero. -/
theorem tendsto_plateU_annulus {U : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {K : Set ℂ} (hK : IsClosed K) {z : ℂ} (hz : z ∈ K) (g : zsSub U)
    (hg : plateau K U g.1 1) {R : ℝ} {φ : ℕ → Test U}
    (hφS : ∀ n, tsupport (φ n) ⊆ ball z (R/(n+1))) (hφM : ∀ n, ∫ w, φ n w = 1)
    (hvar : ∀ n, greenCov (points U \ K) (φ n) (φ n) ≤ annulusVarianceBound n) :
    Tendsto (fun n => plateU U K g.1 (φ n)) atTop (𝓝 1) := by
  obtain ⟨V,hVo,hKV,hVg⟩ := hg.2.2.2
  obtain ⟨δ,hδ,hδV⟩ := Metric.isOpen_iff.1 hVo z (hKV hz)
  have hRlim : Tendsto (fun n : ℕ => R/((n:ℝ)+1)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 1)
    apply h.congr
    intro n
    change R/((n+1:ℕ):ℝ) = R/((n:ℝ)+1)
    push_cast
    rfl
  have hnear : ∀ᶠ n in atTop, tsupport (φ n) ⊆ V := by
    filter_upwards [hRlim.eventually (gt_mem_nhds hδ)] with n hn
    exact (hφS n).trans ((ball_subset_ball hn.le).trans hδV)
  let C := ‖N30_2MultiplierRiesz.testVector (LQGMetric.MarkovHarm.cmTestOn g)‖
  have hb (n : ℕ) (hn : tsupport (φ n) ⊆ V) :
      |plateU U K g.1 (φ n)-1| ≤ Real.sqrt (annulusVarianceBound n)*C :=
    (abs_plateU_eval_sub_one_le hUne hU hK g (φ n) (hφM n) (hVg.mono hn)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hvar n)) (norm_nonneg _))
  have hlim : Tendsto (fun n => Real.sqrt (annulusVarianceBound n)*C) atTop (𝓝 0) := by
    have ht := ((Real.continuous_sqrt.tendsto (0:ℝ)).comp tendsto_annulusVarianceBound).mul_const C
    rw [Real.sqrt_zero,zero_mul] at ht
    exact ht.congr (fun _ => rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hnear,hlim.eventually (gt_mem_nhds hε)] with n hn he
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hb n hn) he

end IGBlueprint.Lib.N30_2PlateAnnulusLimit
