import IGBlueprint.Lib.N23_1PoissonBump

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- The analytic Herglotz integral of a small positive boundary bump
is a harmonic barrier with arbitrarily small value at a prescribed
interior point and uniformly positive real part near the compact
angular-null boundary set. -/
theorem exists_poisson_barrier {B : Set ℂ} (hB : IsCompact B) (hBn : B.Nonempty)
    (hnull : volume {θ ∈ Icc (0 : ℝ) fullTurn | cis θ ∈ B} = 0)
    {w : ℂ} (hw : w ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H D ∧ (∀ z ∈ D, 0 ≤ (H z).re) ∧
      (H w).re < ε ∧ ∃ δ > (0 : ℝ), ∀ z ∈ D, infDist z B < δ →
        1-δ < ‖z‖ → 1/2 ≤ (H z).re := by
  have hw1 := mem_ball_zero_iff.1 hw
  let c := (1-‖w‖)^2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨b,hb,hbI,havg,δ,hδ,hb1⟩ := exists_boundary_bump hB hBn hnull (ε*c) (mul_pos hε hc)
  let H (z : ℂ) := Real.circleAverage (fun ζ => herglotzRieszKernel 0 z ζ • (b ζ : ℂ)) 0 1
  have hbint : CircleIntegrable b 0 1 := hb.continuousOn.circleIntegrable (by norm_num)
  have hbcint : CircleIntegrable (fun ζ => (b ζ : ℂ)) 0 1 :=
    (Complex.continuous_ofReal.comp hb).continuousOn.circleIntegrable (by norm_num)
  have hns (z : ℂ) (hz : z ∈ D) : z ∉ sphere 0 |(1 : ℝ)| := by
    rw [abs_one,mem_sphere_zero_iff_norm]
    exact (mem_ball_zero_iff.1 hz).ne
  have hHd : DifferentiableOn ℂ H D :=
    (differentiableOn_circleAverage_herglotzRieszKernel_smul hbcint).mono hns
  have hRe (z : ℂ) (hz : z ∈ D) : (H z).re =
      Real.circleAverage (fun ζ => poissonKernel 0 z ζ * b ζ) 0 1 := by
    dsimp only [H]
    rw [re_circleAverage_herglotzRieszKernel_smul hbint (hns z hz),
      ← poissonKernel_eq_re_herglotzRieszKernel]
    rfl
  have hKcont (z : ℂ) (hz : z ∈ D) : ContinuousOn (poissonKernel 0 z) (sphere 0 1) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn
      (by simpa using continuousOn_herglotzRieszKernel_sphere (hns z hz))
  have hK (z : ℂ) (hz : z ∈ D) (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
      poissonKernel 0 z ζ = (1-‖z‖^2)/‖ζ-z‖^2 := by
    simp [poissonKernel_def,mem_sphere_zero_iff_norm.1 hζ]
  have hKpos (z : ℂ) (hz : z ∈ D) (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
      0 ≤ poissonKernel 0 z ζ := by
    rw [hK z hz ζ hζ]
    have hn := mem_ball_zero_iff.1 hz
    exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
  have hnonneg (z : ℂ) (hz : z ∈ D) : 0 ≤ (H z).re := by
    rw [hRe z hz]
    apply Real.circleAverage_nonneg_of_nonneg
    intro ζ hζ
    exact mul_nonneg (hKpos z hz ζ (by simpa using hζ)) (hbI ζ).1
  have hbound (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
      poissonKernel 0 w ζ ≤ 1/c := by
    rw [hK w hw ζ hζ]
    have hdist : 1-‖w‖ ≤ ‖ζ-w‖ := by
      have h := norm_sub_norm_le ζ w
      rwa [mem_sphere_zero_iff_norm.1 hζ] at h
    have hd : c ≤ ‖ζ-w‖^2 := by
      dsimp [c]
      exact (sq_le_sq₀ (sub_nonneg.2 hw1.le) (norm_nonneg _)).2 hdist
    exact (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one hc hd)
  have hHp : (H w).re < ε := by
    rw [hRe w hw]
    calc
      _ ≤ Real.circleAverage (fun ζ => (1/c)*b ζ) 0 1 := by
        apply Real.circleAverage_mono
        · exact ((hKcont w hw).mul hb.continuousOn).circleIntegrable (by norm_num)
        · exact (continuous_const.mul hb).continuousOn.circleIntegrable (by norm_num)
        · intro ζ hζ
          exact mul_le_mul_of_nonneg_right (hbound ζ (by simpa using hζ)) (hbI ζ).1
      _ = (1/c)*Real.circleAverage b 0 1 := by
        change Real.circleAverage ((1/c : ℝ) • b) 0 1 = _
        rw [Real.circleAverage_smul,smul_eq_mul]
      _ < ε := by
        have h := mul_lt_mul_of_pos_left havg (one_div_pos.2 hc)
        simpa [one_div,mul_assoc,mul_comm,mul_left_comm,hc.ne'] using h
  let d := min (δ/2) (δ^2/16)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  refine ⟨H,hHd,hnonneg,hHp,d,hd,fun z hz hzB hzN => ?_⟩
  have hKmean : Real.circleAverage (poissonKernel 0 z) 0 1 = 1 := by
    have he := (InnerProductSpace.harmonicOnNhd_const (s := closedBall (0 : ℂ) 1) (1 : ℝ)).circleAverage_poissonKernel_smul hz
    change Real.circleAverage (fun ζ => poissonKernel 0 z ζ * 1) 0 1 = 1 at he
    simpa only [mul_one] using he
  have hsmall (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
      poissonKernel 0 z ζ * (1-b ζ) ≤ 1/2 := by
    by_cases he : b ζ = 1
    · rw [he,sub_self,mul_zero]; norm_num
    · have hδζ : δ ≤ infDist ζ B := le_of_not_gt fun h => he (hb1 ζ h)
      have hdist : δ/2 ≤ ‖ζ-z‖ := by
        have hl : infDist ζ B ≤ infDist z B + dist ζ z := infDist_le_infDist_add_dist
        rw [dist_eq_norm] at hl
        have hdz := hzB.trans_le (min_le_left (δ/2) (δ^2/16))
        linarith
      have hnorm := mem_ball_zero_iff.1 hz
      have hnum : 1-‖z‖^2 ≤ δ^2/8 := by
        have hh : 1-‖z‖ < δ^2/16 := (sub_lt_comm.1 hzN).trans_le (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_left (show 1+‖z‖ ≤ 2 by linarith)
          (sub_nonneg.2 hnorm.le)
        nlinarith
      have hden : δ^2/4 ≤ ‖ζ-z‖^2 := by
        have hh := (sq_le_sq₀ (show 0 ≤ δ/2 by positivity) (norm_nonneg _)).2 hdist
        nlinarith
      have hKle : poissonKernel 0 z ζ ≤ 1/2 := by
        rw [hK z hz ζ hζ,div_le_iff₀ (by nlinarith : 0 < ‖ζ-z‖^2)]
        linarith
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hbI ζ).1) (hKpos z hz ζ hζ)).trans (by simpa using hKle)
  have hDef := Real.circleAverage_mono_on_of_le_circle
    (((hKcont z hz).mul (continuous_const.sub hb).continuousOn).circleIntegrable (by norm_num))
    (fun ζ hζ => hsmall ζ (by simpa using hζ))
  have hsub := Real.circleAverage_sub ((hKcont z hz).circleIntegrable (by norm_num))
    (((hKcont z hz).mul hb.continuousOn).circleIntegrable (by norm_num))
  have heq : (fun ζ => poissonKernel 0 z ζ * (1-b ζ)) =
      poissonKernel 0 z - poissonKernel 0 z * b := by
    funext ζ
    simp only [Pi.sub_apply,Pi.mul_apply]
    ring
  change Real.circleAverage (fun ζ => poissonKernel 0 z ζ * (1-b ζ)) 0 1 ≤ 1/2 at hDef
  rw [heq,hsub,hKmean] at hDef
  have hR := hRe z hz
  change (H z).re = Real.circleAverage (poissonKernel 0 z * b) 0 1 at hR
  rw [← hR] at hDef
  linarith

end IGBlueprint.Lib.N23_1
