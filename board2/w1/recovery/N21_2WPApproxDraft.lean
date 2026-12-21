import IGBlueprint.Lib.N21_2PlaneApprox
import IGBlueprint.Lib.N21_2LogIntegrable
import IGBlueprint.Lib.N4_5P

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N4_5P N21_3 QuantumZipper.K3 LQGMetric

theorem entranceDelta_support (φ : PlaneTest) (n : ℕ) :
    tsupport (entranceDelta φ n)⊆tsupport φ ∪ tsupport entrancePlaneAnchor := by
  apply closure_minimal _ ((isClosed_tsupport φ).union (isClosed_tsupport entrancePlaneAnchor))
  intro z hz
  by_contra h
  have h1 := image_eq_zero_of_notMem_tsupport (f:=φ) (fun h' =>h (Or.inl h'))
  have h2 := image_eq_zero_of_notMem_tsupport (f:=entrancePlaneAnchor) (fun h' =>h (Or.inr h'))
  apply hz
  change φ z-logCutoff 0 (entranceRadius n/4) (entranceRadius n) z*φ z-mass (entranceNear φ n)*entrancePlaneAnchor z=0
  rw [h1,h2,mul_zero,mul_zero,sub_zero,sub_zero]

theorem entranceNear_mass_bound (φ : PlaneTest) (n : ℕ) :
    |mass (entranceNear φ n)|≤∫ z,|φ z| := by
  rw [← Real.norm_eq_abs]
  unfold mass
  refine (norm_integral_le_integral_norm (fun z : ℂ=>(entranceNear φ n) z)).trans ?_ 
  apply integral_mono
  · exact (entranceNear φ n).continuous.abs.integrable_of_hasCompactSupport (entranceNear φ n).hasCompactSupport.abs
  · exact φ.continuous.abs.integrable_of_hasCompactSupport φ.hasCompactSupport.abs
  · intro z
    simpa [Real.norm_eq_abs] using entranceNear_abs_le φ n z

theorem entranceDelta_uniform_bound (φ : PlaneTest) : ∃ B : ℝ,0≤B ∧ ∀ n z,|entranceDelta φ n z|≤B := by
  obtain ⟨B,hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨C,hC⟩ := entrancePlaneAnchor.hasCompactSupport.exists_bound_of_continuous entrancePlaneAnchor.continuous
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hC0 := (norm_nonneg _).trans (hC 0)
  let A := ∫ z,|φ z|
  have hA : 0≤A := integral_nonneg fun _=>abs_nonneg _
  refine ⟨B+A*C,by positivity,fun n z=>?_⟩
  change |entranceNear φ n z-mass (entranceNear φ n)*entrancePlaneAnchor z|≤_
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact add_le_add ((entranceNear_abs_le φ n z).trans (by simpa [Real.norm_eq_abs] using hB z))
    (mul_le_mul (entranceNear_mass_bound φ n) (by simpa [Real.norm_eq_abs] using hC z) (abs_nonneg _) hA)

theorem planeCov_self_prod (φ : PlaneTest) :
    planeCov φ φ=∫ p : ℂ × ℂ, -(φ p.1*φ p.2*Real.log ‖p.1-p.2‖)∂((volume:Measure ℂ).prod (volume:Measure ℂ)) := by
  change planeCov φ φ=∫ p,(-fun q : ℂ × ℂ=>φ q.1*φ q.2*Real.log ‖q.1-q.2‖) p∂((volume:Measure ℂ).prod (volume:Measure ℂ))
  rw [integral_prod _ (integrable_test_log_prod φ).neg]
  unfold planeCov
  apply integral_congr_ae
  exact ae_of_all _ fun z=>integral_congr_ae (ae_of_all _ fun w=>by simp only [Pi.neg_apply];ring)

theorem entranceDelta_planeCov_tendsto (φ : PlaneTest) :
    Tendsto (fun n=>planeCov (entranceDelta φ n) (entranceDelta φ n)) atTop (𝓝 0) := by
  let K := tsupport φ ∪ tsupport entrancePlaneAnchor
  have hK : IsCompact K := φ.hasCompactSupport.isCompact.union entrancePlaneAnchor.hasCompactSupport.isCompact
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall 0
  let R := 2*(max 0 r+1)
  have hR : 0<R := by dsimp [R];positivity
  have hS : HasCompactSupport (bump 0 R) := by
    apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra h
    exact hz (bump_of_ge hR (by rw [← dist_eq_norm];exact (not_le.1 h).le))
  let χ : PlaneTest := ⟨bump 0 R,contDiff_bump _ _,hS,by simp [points]⟩
  have hχ (z : ℂ) : 0≤χ z := bump_nonneg _ _ _
  have hχ1 (z : ℂ) (hz : z∈K) : χ z=1 := by
    apply bump_of_le hR
    rw [sub_zero]
    have h := mem_closedBall_zero_iff.1 (hr hz)
    dsimp [R]
    linarith [le_max_right 0 r]
  obtain ⟨B,hB,hBd⟩ := entranceDelta_uniform_bound φ
  have hDom (n : ℕ) (z : ℂ) : |entranceDelta φ n z|≤B*χ z := by
    by_cases hz : z∈K
    · rw [hχ1 z hz,mul_one]
      exact hBd n z
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (entranceDelta_support φ n h)),abs_zero]
      exact mul_nonneg hB (hχ _)
  let μ := (volume:Measure ℂ).prod (volume:Measure ℂ)
  simp_rw [planeCov_self_prod]
  rw [← integral_zero (α:=ℂ × ℂ) (μ:=μ) (G:=ℝ)]
  refine tendsto_integral_of_dominated_convergence
    (fun p : ℂ × ℂ=>B^2*|χ p.1*χ p.2*Real.log ‖p.1-p.2‖|)
    (fun n=>(integrable_test_log_prod (entranceDelta φ n)).neg.aestronglyMeasurable)
    ((integrable_test_log_prod χ).abs.const_mul _) (fun n=>ae_of_all _ fun p=>?_) ?_
  · simp only [norm_neg,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hχ _)]
    calc
      |entranceDelta φ n p.1| * |entranceDelta φ n p.2| * |Real.log ‖p.1-p.2‖|
        ≤ (B*χ p.1)*(B*χ p.2)*|Real.log ‖p.1-p.2‖| :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hDom n _) (hDom n _) (abs_nonneg _) (mul_nonneg hB (hχ _))) (abs_nonneg _)
      _ = _ := by ring
  · have hAE : ∀ᵐ p∂μ,p.1≠0 ∧ p.2≠0 := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter (measurableSet_eq_fun measurable_snd measurable_const).compl)).2
      have h : ∀ᵐ z∂(volume:Measure ℂ),z≠0 := ae_iff.2 (by simp)
      filter_upwards [h] with z hz
      exact h.mono fun w hw=>⟨hz,hw⟩
    filter_upwards [hAE] with p hp
    have h := ((entranceDelta_tendsto φ hp.1).mul (entranceDelta_tendsto φ hp.2)).mul_const (Real.log ‖p.1-p.2‖) |>.neg
    simpa using h

end IGBlueprint.Lib.N21_2
