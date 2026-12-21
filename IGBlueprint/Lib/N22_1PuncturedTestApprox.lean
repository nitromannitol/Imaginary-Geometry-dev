import IGBlueprint.Lib.N22_1PinnedPlaneSplit
import LQGMetric.Field.MarkovGermVer2S
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib LQGMetric N21_2 LQGMetric.MarkovGermVer

/-- Removing a shrinking neighborhood of the origin and restoring the
mass against an exterior unit test gives mean-zero errors whose
logarithmic variance tends to zero. -/
theorem punctured_test_approx {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) {α : PlaneTest} (hα : mass α=1)
    (hα₀ : 0∉tsupport α) (φ : PlaneTest) :
    ∃ ψ : ℕ→PlaneTest,(∀ n,0∉tsupport (ψ n) ∧ mass (ψ n)=mass φ) ∧
      Tendsto (fun n=>logCov (φ-ψ n) (φ-ψ n)) atTop (𝓝 0) := by
  let r (n : ℕ) := (1:ℝ)/(n+1)
  have hr (n : ℕ) : 0<r n := by dsimp [r]; positivity
  let b (n : ℕ) : ContDiffBump (0:ℂ) := ⟨r n/2,r n,by positivity,by linarith [hr n]⟩
  let d (n : ℕ) : PlaneTest :=
    ⟨fun z=>φ z*b n z,φ.contDiff.mul (b n).contDiff,
      φ.hasCompactSupport.mul_right,subset_univ _⟩
  let e (n : ℕ) : PlaneTest := (pinZeroTest α hα (d n)).1
  let ψ (n : ℕ) := φ-e n
  have he (n : ℕ) : e n=d n-mass (d n) • α := rfl
  have hzero (n : ℕ) : mass (e n)=0 := (pinZeroTest α hα (d n)).2
  have hdlim : Tendsto r atTop (𝓝 0) := by
    simpa [r,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hdpt : ∀ᵐ z∂(volume : Measure ℂ),Tendsto (fun n=>d n z) atTop (𝓝 0) := by
    have hz0 : ∀ᵐ z∂(volume : Measure ℂ),z≠0 := by
      rw [ae_iff]; simpa using (measure_singleton (0:ℂ) : volume {0} = 0)
    filter_upwards [hz0] with z hz
    have hz' : 0<‖z‖ := norm_pos_iff.2 hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hdlim.eventually (Iio_mem_nhds hz')] with n hn
    have hb : b n z=0 := Function.notMem_support.mp (by
      rw [(b n).support_eq,mem_ball,dist_zero_right]; exact not_lt.2 hn.le)
    simp [d,hb]
  have hdb (n : ℕ) (z : ℂ) : |d n z|≤|φ z| := by
    change |φ z*b n z|≤|φ z|
    rw [abs_mul,abs_of_nonneg (b n).nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) ((b n).le_one)
  have hmasslim : Tendsto (fun n=>mass (d n)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun z=>|φ z|)
      (fun n=>(d n).continuous.aestronglyMeasurable)
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs
      (fun n=>ae_of_all _ fun z=>by simpa [Real.norm_eq_abs] using hdb n z) hdpt
    simpa [mass] using h
  have hmassbound (n : ℕ) : |mass (d n)|≤∫ z,|φ z| := by
    unfold mass
    exact (abs_integral_le_integral_abs (f:=fun z=>d n z)).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _=>abs_nonneg _)
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs
        (ae_of_all _ fun z=>hdb n z))
  let C := ∫ z,|φ z|
  have hC : 0≤C := integral_nonneg fun _=>abs_nonneg _
  have hept : ∀ᵐ z∂(volume : Measure ℂ),Tendsto (fun n=>e n z) atTop (𝓝 0) := by
    filter_upwards [hdpt] with z hz
    have h := hz.sub (hmasslim.mul_const (α z))
    simpa [he] using h
  have hsq : Tendsto (fun n=>∫ z,(e n z)^2) atTop (𝓝 0) := by
    let D (z : ℂ) := (|φ z|+C*|α z|)^2
    have hDc : Continuous D := by unfold D; fun_prop
    have hDs : HasCompactSupport D := by
      have hF : HasCompactSupport (fun z : ℂ=>|φ z|+C*|α z|) :=
        (φ.hasCompactSupport.abs).add ((α.hasCompactSupport.abs).mul_left (f:=fun _=>C))
      have heD : D=(fun z : ℂ=>|φ z|+C*|α z|)*(fun z : ℂ=>|φ z|+C*|α z|) := by
        funext z
        exact pow_two _
      rw [heD]
      exact hF.mul_right
    have hbound (n : ℕ) (z : ℂ) : |e n z|≤|φ z|+C*|α z| := by
      rw [he]
      change |d n z-mass (d n)*α z|≤_
      exact (abs_sub _ _).trans (by rw [abs_mul]; exact add_le_add (hdb n z) (mul_le_mul_of_nonneg_right (hmassbound n) (abs_nonneg _)))
    have h := tendsto_integral_of_dominated_convergence D
      (fun n=>((e n).continuous.pow 2).aestronglyMeasurable)
      (hDc.integrable_of_hasCompactSupport hDs)
      (fun n=>ae_of_all _ fun z=>by
        change |(e n z)^2|≤D z
        rw [abs_of_nonneg (sq_nonneg _),←sq_abs (e n z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound n z) 2)
      (hept.mono fun z hz=>by simpa using hz.pow 2)
    simpa using h
  have hsupport (n : ℕ) : tsupport (e n)⊆tsupport φ∪tsupport α := by
    rw [he]
    exact (tsupport_sub _ _).trans (union_subset_union tsupport_mul_subset_left
      (tsupport_smul_subset_right (fun _ : ℂ=>mass (d n)) (⇑α)))
  obtain ⟨R,hR⟩ := (φ.hasCompactSupport.isCompact.union α.hasCompactSupport.isCompact).isBounded.subset_closedBall (0:ℂ)
  let R₀ := max 0 R
  have hR₀ : 0≤R₀ := le_max_left _ _
  have hRsup : tsupport φ∪tsupport α⊆closedBall 0 R₀ :=
    hR.trans (closedBall_subset_closedBall (le_max_right _ _))
  have hv (n : ℕ) : logCov (e n) (e n)≤
      (2*(2*R₀*(Real.pi*(2*R₀)^2)+logBallConst))*(∫ z,(e n z)^2) :=
    logCov_self_le_schur hR₀ (e n).continuous fun z hz=>
      image_eq_zero_of_notMem_tsupport (fun hm=>not_le.2 hz (by
        simpa using hRsup (hsupport n hm)))
  have hnon (n : ℕ) : 0≤logCov (e n) (e n) := by
    rw [←(CircleAvg.integral_sq_pair hh (pinZeroTest α hα (d n))).2]
    exact integral_nonneg fun _=>sq_nonneg _
  refine ⟨ψ,?_,?_⟩
  · intro n
    have hmassψ : mass (ψ n)=mass φ := by
      change mass (φ-e n)=_
      rw [show φ-e n=φ-(1:ℝ) • e n by simp,mass_sub_smul,hzero,mul_zero,sub_zero]
    refine ⟨?_,hmassψ⟩
    have hnb : ∀ᶠ z in 𝓝 (0:ℂ), b n z=1 :=
      Filter.Eventually.mono (ball_mem_nhds _ (by positivity : 0<r n/2)) fun z hz=>
        (b n).one_of_mem_closedBall (ball_subset_closedBall hz)
    have hαz : ∀ᶠ z in 𝓝 (0:ℂ),α z=0 :=
      Filter.Eventually.mono ((isClosed_tsupport α).isOpen_compl.mem_nhds hα₀) fun z hz=>image_eq_zero_of_notMem_tsupport hz
    have hψz : ∀ᶠ z in 𝓝 (0:ℂ),ψ n z=0 := by
      filter_upwards [hnb,hαz] with z hz hαz
      simp [ψ,he,d,hz,hαz]
    exact notMem_tsupport_iff_eventuallyEq.2 hψz
  · have h := squeeze_zero (fun n=>hnon n) hv (by simpa using hsq.const_mul (2*(2*R₀*(Real.pi*(2*R₀)^2)+logBallConst)))
    simpa [ψ] using h

end IGBlueprint.Lib.N22_1
