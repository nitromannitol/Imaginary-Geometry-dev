import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1SourceMixture
import IGBlueprint.Lib.N76_1FreeWindowPotential
import IGBlueprint.Lib.N76_1CircleCovariance
import IGBlueprint.Lib.N76_1CirclePatch
import QuantumZipper.Proofs.GFF.CircleMeanValue
import LQGMetric.Field.CircleAvgVar

/-!
# Node 76.1: covariance of concentric circle increments of the Dirichlet field

`tendsto_cov`: the covariances of the mollified increments converge to
`∫ H_{w,s,S} dσ_{z,r} - ∫ H_{w,s,S} dσ_{z,R}`, `H` the concentric potential `concPot`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1TargetSmooth N76_1CircleRead N76_1CoupledProbe N76_1SourceMixture N76_1TargetDensity N76_1BumpScale
  N76_1FreeTransferArea N76_1CirclePatch

/-- The bump law. -/
def beta : Measure ℂ := weight volume (scaledBump 1)

instance : IsProbabilityMeasure beta := bump_probability one_pos

instance : IsProbabilityMeasure base := base_probability

theorem base_eq : base = beta.prod (circleUnif 0 1) := rfl

theorem circleKernel_nonneg {t : ℝ} (ht : 0 < t) (p : ℂ × ℝ) (w : ℂ) : 0 ≤ circleKernel t p w := by
  obtain ⟨z, r⟩ := p
  rw [← literal_kernel t z r]
  exact targetKernel_nonneg ht _ _

/-- The mollified circle test is the mollified circle, as soon as it fits into the window. -/
theorem circleTest_apply {U : Window} {z : ℂ} {r : ℝ} {n : ℕ} (hr : 0 < r)
    (h : closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U) (w : ℂ) :
    (circleTest (U := U) z r n) w = circleKernel ((n : ℝ) + 1)⁻¹ (z, r) w := by
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hs := circleKernel_support ht (z, r)
  rw [abs_of_pos hr] at hs
  exact Classical.epsilon_spec (show ∃ f : Test U, ∀ w, f w = circleKernel ((n : ℝ) + 1)⁻¹ (z, r) w from
    ⟨⟨circleKernel _ (z, r), circleKernel_smooth ht _, circleKernel_compact ht _, hs.trans h⟩,
      fun _ => rfl⟩) w

theorem integral_kernel_mul {t : ℝ} (ht : 0 < t) (z : ℂ) (r : ℝ) {g : ℂ → ℝ} (hg : Measurable g) :
    ∫ y, circleKernel t (z, r) y * g y = ∫ p, g (z + t • p.1 + r • p.2) ∂base := by
  have hT : Measurable fun p : ℂ × ℂ => z + t • p.1 + r • p.2 :=
    (measurable_const.add (measurable_fst.const_smul t)).add (measurable_snd.const_smul r)
  rw [← GoodSample.integral_withDensity_ofReal (circleKernel_smooth ht (z, r)).continuous.measurable
    (circleKernel_nonneg ht (z, r))]
  change ∫ y, g y ∂weight volume (circleKernel t (z, r)) = _
  rw [← literal_law ht z r, integral_map hT.aemeasurable hg.aestronglyMeasurable]

theorem integrable_kernel_log {t : ℝ} (ht : 0 < t) (z : ℂ) (r : ℝ) (x : ℂ) :
    Integrable fun y => circleKernel t (z, r) y * Real.log ‖x - y‖ := by
  have hK := (circleKernel_smooth ht (z, r)).continuous
  have hKc := circleKernel_compact ht (z, r)
  obtain ⟨M, hM⟩ := hK.bounded_above_of_compact_support hKc
  have h1 : Integrable fun y => circleKernel t (z, r) y * ‖x - y‖ :=
    (hK.mul (continuous_const.sub continuous_id).norm).integrable_of_hasCompactSupport hKc.mul_right
  have h2 : Integrable fun y => M * logBallFun (x - y) :=
    (integrable_logBallFun.comp_sub_left x).const_mul M
  refine (h1.add h2).mono' (hK.measurable.mul (Real.measurable_log.comp
    (measurable_const.sub measurable_id).norm)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have h3 := abs_log_norm_le (x - y)
  have h4 := circleKernel_nonneg ht (z, r) y
  have h5 : circleKernel t (z, r) y ≤ M := (le_abs_self _).trans (hM y)
  have h6 := logBallFun_nonneg (x - y)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h4, Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left h3 h4, mul_le_mul_of_nonneg_right h5 h6]

/-- The logarithmic potential of a mollified circle. -/
theorem integral_kernel_log {t : ℝ} (ht : 0 < t) (z : ℂ) {r : ℝ} (hr : 0 < r) (x : ℂ) :
    ∫ y, circleKernel t (z, r) y * Real.log ‖x - y‖ =
      ∫ u, Real.log (max r ‖z - (x - t • u)‖) ∂beta := by
  have hg : Measurable fun y : ℂ => Real.log ‖x - y‖ :=
    Real.measurable_log.comp (measurable_const.sub measurable_id).norm
  have hT : Measurable fun p : ℂ × ℂ => z + t • p.1 + r • p.2 :=
    (measurable_const.add (measurable_fst.const_smul t)).add (measurable_snd.const_smul r)
  have hint : Integrable (fun p : ℂ × ℂ => Real.log ‖x - (z + t • p.1 + r • p.2)‖) base := by
    have h1 : Integrable (fun y => Real.log ‖x - y‖) (weight volume (circleKernel t (z, r))) := by
      unfold weight
      rw [integrable_withDensity_iff_integrable_smul'
        (circleKernel_smooth ht (z, r)).continuous.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine (integrable_kernel_log ht z r x).congr (ae_of_all _ fun y => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (circleKernel_nonneg ht (z, r) y)]
    rw [← literal_law ht z r] at h1
    exact h1.comp_measurable hT
  rw [integral_kernel_mul ht z r hg]
  rw [base_eq] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hm : Measurable fun v : ℂ => z + t • u + r • v :=
    measurable_const.add (measurable_id.const_smul r)
  show ∫ v, Real.log ‖x - (z + t • u + r • v)‖ ∂circleUnif 0 1 = Real.log (max r ‖z - (x - t • u)‖)
  have hl : Measurable fun y : ℂ => Real.log ‖y - x‖ :=
    Real.measurable_log.comp (measurable_id.sub measurable_const).norm
  rw [show z - (x - t • u) = z + t • u - x by ring, ← integral_log_norm_sub_circleUnif _ _ hr,
    ← circle_map (z + t • u) r, integral_map hm.aemeasurable hl.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun v => by simp only [norm_sub_rev])

/-- The mollified concentric potential. -/
def pot (t : ℝ) (w : ℂ) (s S : ℝ) (x : ℂ) : ℝ := ∫ u, concPot w s S (x - t • u) ∂beta

theorem exists_bound_concPot (w : ℂ) {s S : ℝ} (hs : 0 < s) (hsS : s ≤ S) :
    ∃ M : ℝ, ∀ x, |concPot w s S x| ≤ M := by
  obtain ⟨M, hM⟩ := (continuous_concPot w hs (hs.trans_le hsS)).bounded_above_of_compact_support
    (hasCompactSupport_concPot hsS w)
  exact ⟨M, hM⟩

theorem integral_kernel_diff_log {t : ℝ} (ht : 0 < t) (w : ℂ) {s S : ℝ} (hs : 0 < s) (hsS : s ≤ S)
    (x : ℂ) : ∫ y, -Real.log ‖x - y‖ * (circleKernel t (w, s) y - circleKernel t (w, S) y) =
      pot t w s S x := by
  have hS := hs.trans_le hsS
  have h1 : ∀ {ρ : ℝ}, 0 < ρ → Integrable (fun u => Real.log (max ρ ‖w - (x - t • u)‖)) beta := by
    intro ρ hρ
    have hc : Continuous fun u : ℂ => Real.log (max ρ ‖w - (x - t • u)‖) :=
      (continuous_const.max (by fun_prop)).log fun u => (hρ.trans_le (le_max_left _ _)).ne'
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.of_bound hc.aestronglyMeasurable M ?_
    filter_upwards [unit_bump_ae] with u hu
    exact hM u (by simpa using hu)
  have e1 : (fun y => -Real.log ‖x - y‖ * (circleKernel t (w, s) y - circleKernel t (w, S) y)) =
      fun y => circleKernel t (w, S) y * Real.log ‖x - y‖ -
        circleKernel t (w, s) y * Real.log ‖x - y‖ := by funext y; ring
  rw [e1, integral_sub (integrable_kernel_log ht w S x) (integrable_kernel_log ht w s x),
    integral_kernel_log ht w hS x, integral_kernel_log ht w hs x, ← integral_sub (h1 hS) (h1 hs)]
  rfl

theorem measurable_pot (t : ℝ) (w : ℂ) {s S : ℝ} (hs : 0 < s) (hsS : s ≤ S) :
    Measurable (pot t w s S) := by
  have hc : Continuous fun p : ℂ × ℂ => concPot w s S (p.1 - t • p.2) :=
    (continuous_concPot w hs (hs.trans_le hsS)).comp (by fun_prop)
  exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := beta)).measurable

/-- The mollified potential against a mollified circle. -/
theorem tendsto_kernel_pot (z : ℂ) (r : ℝ) (w : ℂ) {s S : ℝ} (hs : 0 < s) (hsS : s ≤ S) :
    Tendsto (fun n : ℕ => ∫ x, circleKernel ((n : ℝ) + 1)⁻¹ (z, r) x * pot ((n : ℝ) + 1)⁻¹ w s S x)
      atTop (𝓝 (∫ v, concPot w s S v ∂circleUnif z r)) := by
  have hcc := continuous_concPot w hs (hs.trans_le hsS)
  obtain ⟨M, hM⟩ := exists_bound_concPot w hs hsS
  have hm : Measurable fun v : ℂ => z + r • v := measurable_const.add (measurable_id.const_smul r)
  have hlim : ∫ v, concPot w s S v ∂circleUnif z r = ∫ p, concPot w s S (z + r • p.2) ∂base := by
    rw [← circle_map z r, integral_map hm.aemeasurable hcc.aestronglyMeasurable]
    rw [base_eq, integral_fun_snd (μ := beta) (fun v : ℂ => concPot w s S (z + r • v))]
    simp
  rw [hlim]
  have hT : ∀ t : ℝ, Measurable fun p : ℂ × ℂ => z + t • p.1 + r • p.2 := fun t =>
    (measurable_const.add (measurable_fst.const_smul t)).add (measurable_snd.const_smul r)
  refine (tendsto_integral_of_dominated_convergence (μ := base)
    (F := fun (n : ℕ) p => pot ((n : ℝ) + 1)⁻¹ w s S (z + ((n : ℝ) + 1)⁻¹ • p.1 + r • p.2))
    (fun _ => M) (fun n => ((measurable_pot _ w hs hsS).comp (hT _)).aestronglyMeasurable)
    (integrable_const M) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)).congr
    fun n => (integral_kernel_mul (by positivity) z r (measurable_pot _ w hs hsS)).symm
  · refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun u => hM _)).trans ?_
    simp
  · have h1 : ∫ _ : ℂ, concPot w s S (z + r • p.2) ∂beta = concPot w s S (z + r • p.2) := by simp
    rw [← h1]
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hcc.comp (by fun_prop)).aestronglyMeasurable) (integrable_const M)
      (fun n => ae_of_all _ fun u => hM _) (ae_of_all _ fun u => ?_)
    refine (hcc.tendsto _).comp ?_
    have h2 := scales_limit
    have h3 : Tendsto (fun n : ℕ => z + ((n : ℝ) + 1)⁻¹ • p.1 + r • p.2 - ((n : ℝ) + 1)⁻¹ • u) atTop
        (𝓝 (z + (0 : ℝ) • p.1 + r • p.2 - (0 : ℝ) • u)) :=
      ((tendsto_const_nhds.add (h2.smul_const p.1)).add tendsto_const_nhds).sub (h2.smul_const u)
    simpa using h3

end IGBlueprint.Lib.N76_1Fin
