import IGBlueprint.Lib.N76_1PotentialLimit
import IGBlueprint.Lib.N76_1CenteredCircles

/-! The exact smooth-test logarithmic covariance converges to the
ordinary signed concentric potential paired against the other ordinary
circle increment. Compact potentials control the error uniformly even
when the two circles overlap. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory QuantumZipper LQGMetric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N76_1CovarianceLimit

open N76_1PotentialSmoothing N76_1PotentialLimit N76_1FreeTransferArea
  N76_1CircleRead N76_1MollifierMass N76_1CenteredCircles N76_1TargetDensity

/-- The total variation bound of a difference of two nonnegative
probability densities gives an absolute tested-error bound. -/
theorem difference_error_bound (p q : TestC) (hp : ∀ z,0≤p z) (hq : ∀ z,0≤q z)
    (hp1 : ∫ z,p z=1) (hq1 : ∫ z,q z=1) {f : ℂ→ℝ} (hf : Measurable f)
    {ε : ℝ} (hε : 0≤ε) (hb : ∀ z,|f z|≤ε) :
    Integrable (fun z=>(p-q:TestC) z*f z) ∧ |∫ z,(p-q:TestC) z*f z|≤2*ε := by
  have hI : Integrable (fun z=>(p z+q z)*ε) :=
    ((p.continuous.integrable_of_hasCompactSupport p.hasCompactSupport).add
      (q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport)).mul_const _
  have hbd (z : ℂ) : ‖(p-q:TestC) z*f z‖≤(p z+q z)*ε := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,TestFunction.coe_sub,Pi.sub_apply]
    exact mul_le_mul ((abs_sub _ _).trans (by rw [abs_of_nonneg (hp z),abs_of_nonneg (hq z)]))
      (hb z) (abs_nonneg _) (add_nonneg (hp _) (hq _))
  refine ⟨hI.mono' ((p-q:TestC).continuous.measurable.mul hf).aestronglyMeasurable (ae_of_all _ hbd),?_⟩
  have hle := norm_integral_le_of_norm_le hI (ae_of_all _ hbd)
  rw [integral_mul_const,integral_add (p.continuous.integrable_of_hasCompactSupport p.hasCompactSupport)
      (q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport),hp1,hq1] at hle
  simpa [Real.norm_eq_abs] using hle

/-- The actual whole-plane covariance of two literal smoothed circle
increments, one of them concentric, tends to the ordinary potential
integrals. -/
theorem literal_covariance_limit {t : ℕ→ℝ} (ht : ∀ n,0<t n) (ht0 : Tendsto t atTop (𝓝 0))
    (x y : ℂ) {r R s S : ℝ} (hr : 0<r) (hrR : r≤R) (hs : 0 < s) (hS : 0<S) :
    Tendsto (fun n=>logCov (literalTest (ht n) y s-literalTest (ht n) y S:TestC)
      (literalTest (ht n) x r-literalTest (ht n) x R:TestC)) atTop
      (𝓝 ((∫ z,concPot x r R z∂circleUnif y s)-(∫ z,concPot x r R z∂circleUnif y S))) := by
  let H := concPot x r R
  have hH : Continuous H := continuous_concPot x hr (hr.trans_le hrR)
  have hHc : HasCompactSupport H := hasCompactSupport_concPot hrR x
  obtain ⟨B,hB⟩ := hH.bounded_above_of_compact_support hHc
  have hB0 : 0≤B := (norm_nonneg (H 0)).trans (hB 0)
  let P (n : ℕ) := literalTest (ht n) y s
  let Q (n : ℕ) := literalTest (ht n) y S
  let D (n : ℕ) := literalTest (ht n) x r-literalTest (ht n) x R
  let E (n : ℕ) (z : ℂ) := CircleAvg.logPot (D n) z-H z
  let μ := weight volume (scaledBump 1)
  letI : IsProbabilityMeasure μ := bump_probability one_pos
  have hm (n : ℕ) : Measurable (E n) := (CircleAvg.measurable_logPot (D n)).sub hH.measurable
  have hbound (n : ℕ) (z : ℂ) : |E n z|≤2*B := by
    have he : E n z=(∫ u,H (z-t n • u)∂μ)-H z := by
      unfold E D H μ
      rw [logPot_increment (ht n) hr hrR]
    rw [he]
    have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun u=>H (z-t n • u)) (C:=B) (ae_of_all _ fun _=>hB _)
    exact (abs_sub _ _).trans (by rw [←Real.norm_eq_abs,←Real.norm_eq_abs];linarith [show ‖∫ u,H (z-t n • u)∂μ‖≤B by simpa using h,hB z])
  have hmassP (n : ℕ) : ∫ z,P n z=1 := circleKernel_integral (ht n) (y,s)
  have hmassQ (n : ℕ) : ∫ z,Q n z=1 := circleKernel_integral (ht n) (y,S)
  have hIp (n : ℕ) : Integrable (fun z=>P n z*H z) :=
    ((P n).continuous.mul hH).integrable_of_hasCompactSupport (P n).hasCompactSupport.mul_right
  have hIq (n : ℕ) : Integrable (fun z=>Q n z*H z) :=
    ((Q n).continuous.mul hH).integrable_of_hasCompactSupport (Q n).hasCompactSupport.mul_right
  have hIe (n : ℕ) : Integrable (fun z=>(P n-Q n:TestC) z*E n z) :=
    (difference_error_bound (P n) (Q n) (literal_nonneg (ht n) y s) (literal_nonneg (ht n) y S)
      (hmassP n) (hmassQ n) (hm n) (by positivity) (hbound n)).1
  have hdec (n : ℕ) : logCov (P n-Q n:TestC) (D n)=
      ((∫ z,P n z*H z)-(∫ z,Q n z*H z))+(∫ z,(P n-Q n:TestC) z*E n z) := by
    rw [CircleAvg.logCov_eq_integral_logPot]
    have he : (fun z=>(P n-Q n:TestC) z*CircleAvg.logPot (D n) z)=
        fun z=>(P n z*H z-Q n z*H z)+(P n-Q n:TestC) z*E n z := by
      funext z
      simp only [TestFunction.coe_sub,Pi.sub_apply,E]
      ring
    rw [he,integral_add ((hIp n).sub (hIq n)) (hIe n),integral_sub (hIp n) (hIq n)]
  have hp := tendsto_literal_integral hH hHc ht ht0 y s
  have hq := tendsto_literal_integral hH hHc ht ht0 y S
  have hlim : Tendsto (fun n=>(∫ z,P n z*H z)-(∫ z,Q n z*H z)) atTop
      (𝓝 ((∫ z,H z∂circleUnif y s)-(∫ z,H z∂circleUnif y S))) := by
    apply (hp.sub hq).congr
    intro n
    dsimp [P,Q]
    congr 1 <;> (apply integral_congr;intro z;ring)
  have herr : Tendsto (fun n=>∫ z,(P n-Q n:TestC) z*E n z) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [uniform_mollify hH hHc ht ht0 (ε/4) (by positivity)] with n hn
    have hpt (z : ℂ) : |E n z|≤ε/4 := by
      unfold E D H
      rw [logPot_increment (ht n) hr hrR]
      exact hn z
    have hb := (difference_error_bound (P n) (Q n) (literal_nonneg (ht n) y s) (literal_nonneg (ht n) y S)
      (hmassP n) (hmassQ n) (hm n) (by positivity) hpt).2
    rw [Real.dist_eq,sub_zero]
    exact hb.trans_lt (by linarith)
  have h := hlim.add herr
  simp only [add_zero] at h
  exact h.congr fun n=>(hdec n).symm

end IGBlueprint.Lib.N76_1CovarianceLimit

#print axioms IGBlueprint.Lib.N76_1CovarianceLimit.difference_error_bound
#print axioms IGBlueprint.Lib.N76_1CovarianceLimit.literal_covariance_limit
