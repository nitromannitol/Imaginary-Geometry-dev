import IGBlueprint.Lib.N25_3FinTrunc
import QuantumZipper.Proofs.GFF.K3.BubbleHardy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Node 25.4: one step of the energy decay

`En a r f` is the Dirichlet integral of `f` over the disk of radius `r` about `a`. If `f` has a zero
on each circle about `a` with radius in `(r, 2r)`, removing `f` inside the disk with a cutoff costs
only the energy in the annulus (`cut_energy`, by Hardy's inequality). Hence, if `f` is close to a
vector which is orthogonal to the functions supported in the disk of radius `2r`, then the energy
in the smaller disk is at most a fixed fraction of the energy in the larger one (`hole_fill`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_4Fin

open LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3 N25_1Fin N25_3Fin

/-- The Dirichlet integral over a disk. -/
def En (a : ℂ) (r : ℝ) (f : ℂ → ℝ) : ℝ := ∫ x in {x | ‖x - a‖ < r}, ‖fderiv ℝ f x‖ ^ 2

/-- The open annulus. -/
def Ann (a : ℂ) (r R : ℝ) : Set ℂ := {x | r < ‖x - a‖ ∧ ‖x - a‖ < R}

theorem isOpen_disk (a : ℂ) (r : ℝ) : IsOpen {x : ℂ | ‖x - a‖ < r} :=
  isOpen_lt (by fun_prop) continuous_const

theorem isOpen_Ann (a : ℂ) (r R : ℝ) : IsOpen (Ann a r R) := by
  have h : Continuous fun x : ℂ => ‖x - a‖ := by fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- The unit cutoff. -/
def cut0 : ContDiffBump (0 : ℂ) := ⟨5 / 4, 3 / 2, by norm_num, by norm_num⟩

theorem exists_cut_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (cut0 : ℂ → ℝ) x‖ ≤ D := by
  obtain ⟨D, hD⟩ := (cut0.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((cut0.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  exact ⟨D, (norm_nonneg _).trans (hD 0), hD⟩

/-- The cutoff at scale `r` about `a`. -/
def cut (a : ℂ) (r : ℝ) (x : ℂ) : ℝ := cut0 (r⁻¹ • (x - a))

theorem contDiff_cut (a : ℂ) (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cut a r) :=
  cut0.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

theorem cut_nonneg (a : ℂ) (r : ℝ) (x : ℂ) : 0 ≤ cut a r x := cut0.nonneg

theorem cut_le_one (a : ℂ) (r : ℝ) (x : ℂ) : cut a r x ≤ 1 := cut0.le_one

theorem norm_scale {a : ℂ} {r : ℝ} (hr : 0 < r) (x : ℂ) : ‖r⁻¹ • (x - a)‖ = ‖x - a‖ / r := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]

theorem cut_eq_one {a : ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : ‖x - a‖ ≤ 5 / 4 * r) :
    cut a r x = 1 := by
  refine cut0.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_scale hr, div_le_iff₀ hr]
  exact hx

theorem cut_eq_zero {a : ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : 3 / 2 * r ≤ ‖x - a‖) :
    cut a r x = 0 := by
  refine cut0.zero_of_le_dist ?_
  rw [dist_zero_right, norm_scale hr, le_div_iff₀ hr]
  exact hx

theorem tsupport_cut {a : ℂ} {r : ℝ} (hr : 0 < r) :
    tsupport (cut a r) ⊆ {x : ℂ | ‖x - a‖ < 2 * r} := by
  have h1 : tsupport (cut a r) ⊆ {x : ℂ | ‖x - a‖ ≤ 3 / 2 * r} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le (by fun_prop) continuous_const)
    by_contra h
    exact hx (cut_eq_zero hr (not_le.1 h).le)
  refine h1.trans fun x hx => ?_
  have hx' : ‖x - a‖ ≤ 3 / 2 * r := hx
  show ‖x - a‖ < 2 * r
  linarith

theorem norm_fderiv_cut {D : ℝ} (hD : ∀ x, ‖fderiv ℝ (cut0 : ℂ → ℝ) x‖ ≤ D) {a : ℂ} {r : ℝ}
    (hr : 0 < r) (x : ℂ) : ‖fderiv ℝ (cut a r) x‖ ≤ D / r := by
  have h1 : HasFDerivAt (fun y : ℂ => r⁻¹ • (y - a)) (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) x :=
    ((hasFDerivAt_id x).sub_const a).const_smul r⁻¹
  have h2 : HasFDerivAt (cut0 : ℂ → ℝ) (fderiv ℝ (cut0 : ℂ → ℝ) (r⁻¹ • (x - a))) (r⁻¹ • (x - a)) :=
    ((cut0.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  have h3 := (h2.comp x h1).fderiv
  have h4 : fderiv ℝ (cut a r) x = (fderiv ℝ (cut0 : ℂ → ℝ) (r⁻¹ • (x - a))).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) := h3
  rw [h4]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), div_eq_mul_inv]
  have h5 : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h6 : r⁻¹ * ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ r⁻¹ :=
    mul_le_of_le_one_right (inv_nonneg.2 hr.le) h5
  exact mul_le_mul (hD _) h6 (by positivity) ((norm_nonneg _).trans (hD 0))

/-- The gradient of `(1 - χ) f`. -/
theorem cut_pointwise {D : ℝ} (hD : ∀ x, ‖fderiv ℝ (cut0 : ℂ → ℝ) x‖ ≤ D) {a : ℂ}
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : ℂ) :
    ‖fderiv ℝ (fun y => f y - cut a r y * f y) x‖ ^ 2 ≤
      {x | ‖x - a‖ < 2 * r}ᶜ.indicator (fun x => ‖fderiv ℝ f x‖ ^ 2) x +
      (Ann a r (2 * r)).indicator (fun x => 2 * ‖fderiv ℝ f x‖ ^ 2 +
        8 * D ^ 2 * (f x ^ 2 / ‖x - a‖ ^ 2)) x := by
  by_cases h1 : ‖x - a‖ < 2 * r
  swap
  · -- outside
    have e : (fun y => f y - cut a r y * f y) =ᶠ[𝓝 x] f := by
      have ho : {y : ℂ | 3 / 2 * r < ‖y - a‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
          show 3 / 2 * r < ‖x - a‖
          rw [not_lt] at h1; linarith)
      filter_upwards [ho] with y hy
      rw [cut_eq_zero hr (le_of_lt hy), zero_mul, sub_zero]
    rw [e.fderiv_eq, indicator_of_mem (show x ∈ {x | ‖x - a‖ < 2 * r}ᶜ from h1),
      indicator_of_notMem (fun h : x ∈ Ann a r (2 * r) => h1 h.2), add_zero]
  rw [indicator_of_notMem (fun h : x ∈ {x | ‖x - a‖ < 2 * r}ᶜ => h h1), zero_add]
  by_cases h2 : r < ‖x - a‖
  swap
  · -- inside
    have e : (fun y => f y - cut a r y * f y) =ᶠ[𝓝 x] fun _ => 0 := by
      have ho : {y : ℂ | ‖y - a‖ < 5 / 4 * r} ∈ 𝓝 x :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
          show ‖x - a‖ < 5 / 4 * r
          rw [not_lt] at h2; linarith)
      filter_upwards [ho] with y hy
      rw [cut_eq_one hr (le_of_lt hy), one_mul, sub_self]
    rw [e.fderiv_eq, indicator_of_notMem (fun h : x ∈ Ann a r (2 * r) => h2 h.1)]
    simp
  · rw [indicator_of_mem (show x ∈ Ann a r (2 * r) from ⟨h2, h1⟩)]
    have hfd := (hf.differentiable (by simp) x).hasFDerivAt
    have hcd := ((contDiff_cut a r).differentiable (by simp) x).hasFDerivAt
    have h3 : fderiv ℝ (fun y => f y - cut a r y * f y) x =
        (1 - cut a r x) • fderiv ℝ f x - f x • fderiv ℝ (cut a r) x := by
      have := (hfd.sub (hcd.mul hfd)).fderiv
      refine Eq.trans ?_ (this.trans ?_)
      · rfl
      · rw [sub_smul, one_smul]; abel
    have h4 : ‖fderiv ℝ (fun y => f y - cut a r y * f y) x‖ ≤
        ‖fderiv ℝ f x‖ + |f x| * (D / r) := by
      rw [h3]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (cut_le_one a r x))]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [cut_nonneg a r x])
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_fderiv_cut hD hr x) (abs_nonneg _)
    have h5 : (|f x| * (D / r)) ^ 2 ≤ 4 * D ^ 2 * (f x ^ 2 / ‖x - a‖ ^ 2) := by
      have hx0 : 0 < ‖x - a‖ := hr.trans h2
      have h6 : 1 / r ^ 2 ≤ 4 / ‖x - a‖ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := pow_le_pow_left₀ hx0.le h1.le 2
        linarith
      have e1 : (|f x| * (D / r)) ^ 2 = D ^ 2 * f x ^ 2 * (1 / r ^ 2) := by
        rw [mul_pow, sq_abs, div_pow]; ring
      rw [e1]
      calc D ^ 2 * f x ^ 2 * (1 / r ^ 2) ≤ D ^ 2 * f x ^ 2 * (4 / ‖x - a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h8 := sq_nonneg (‖fderiv ℝ f x‖ - |f x| * (D / r))
    show _ ≤ 2 * ‖fderiv ℝ f x‖ ^ 2 + 8 * D ^ 2 * (f x ^ 2 / ‖x - a‖ ^ 2)
    nlinarith

/-- **Removing the disk costs the energy of the annulus.** -/
theorem cut_energy {D : ℝ} (hD : ∀ x, ‖fderiv ℝ (cut0 : ℂ → ℝ) x‖ ≤ D) {a : ℂ}
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) (hz : ∀ s ∈ Ioo r (2 * r), ∃ z, ‖z - a‖ = s ∧ f z = 0) :
    ∫ x, ‖fderiv ℝ (fun y => f y - cut a r y * f y) x‖ ^ 2 ≤
      (∫ x, ‖fderiv ℝ f x‖ ^ 2) - En a (2 * r) f +
        (2 + 32 * π ^ 2 * D ^ 2) * (En a (2 * r) f - En a r f) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hI := integrable_grad_fun hf1 hfc
  have hdisk : ∀ s, MeasurableSet {x : ℂ | ‖x - a‖ < s} := fun s => (isOpen_disk a s).measurableSet
  have hAm : MeasurableSet (Ann a r (2 * r)) := (isOpen_Ann a r (2 * r)).measurableSet
  -- the weighted square on the annulus
  have hJ : IntegrableOn (fun x => f x ^ 2 / ‖x - a‖ ^ 2) (Ann a r (2 * r)) := by
    obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
    refine Measure.integrableOn_of_bounded (M := C ^ 2 / r ^ 2) ?_ ?_ ?_
    · refine ne_top_of_le_ne_top (measure_ball_lt_top (x := a) (r := 2 * r)).ne
        (measure_mono fun x hx => ?_)
      rw [mem_ball, dist_eq_norm]; exact hx.2
    · exact ((hf.continuous.pow 2).measurable.div
        (by fun_prop : Continuous fun x : ℂ => ‖x - a‖ ^ 2).measurable).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict hAm] with x hx
      have hx0 : r < ‖x - a‖ := hx.1
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : f x ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
      exact div_le_div₀ (by positivity) h1 (by positivity) (pow_le_pow_left₀ hr.le hx0.le 2)
  have hH := hardy_annulus hf1 hfc a hr (by linarith : r < 2 * r) hz
  -- integrate the pointwise bound
  have hR1 : Integrable ({x | ‖x - a‖ < 2 * r}ᶜ.indicator (fun x => ‖fderiv ℝ f x‖ ^ 2)) :=
    hI.indicator (hdisk _).compl
  have hR2 : Integrable ((Ann a r (2 * r)).indicator (fun x => 2 * ‖fderiv ℝ f x‖ ^ 2 +
      8 * D ^ 2 * (f x ^ 2 / ‖x - a‖ ^ 2))) :=
    (integrable_indicator_iff hAm).2 ((hI.integrableOn.const_mul 2).add (hJ.const_mul _))
  have h1 := integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (hR1.add hR2)
    (Eventually.of_forall fun x => cut_pointwise hD hr hf x)
  refine h1.trans ?_
  have e0 : ∫ x, (({x | ‖x - a‖ < 2 * r}ᶜ.indicator (fun x => ‖fderiv ℝ f x‖ ^ 2)) +
      ((Ann a r (2 * r)).indicator (fun x => 2 * ‖fderiv ℝ f x‖ ^ 2 +
        8 * D ^ 2 * (f x ^ 2 / ‖x - a‖ ^ 2))) : ℂ → ℝ) x =
      (∫ x in {x | ‖x - a‖ < 2 * r}ᶜ, ‖fderiv ℝ f x‖ ^ 2) +
        (2 * (∫ x in Ann a r (2 * r), ‖fderiv ℝ f x‖ ^ 2) +
          8 * D ^ 2 * ∫ x in Ann a r (2 * r), f x ^ 2 / ‖x - a‖ ^ 2) := by
    rw [integral_add' hR1 hR2, integral_indicator (hdisk _).compl, integral_indicator hAm,
      integral_add (hI.integrableOn.const_mul 2) (hJ.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [e0]
  have e1 : (∫ x in {x | ‖x - a‖ < 2 * r}ᶜ, ‖fderiv ℝ f x‖ ^ 2) =
      (∫ x, ‖fderiv ℝ f x‖ ^ 2) - En a (2 * r) f := by
    rw [← integral_add_compl (hdisk (2 * r)) hI]; unfold En; ring
  have e2 : ∫ x in Ann a r (2 * r), ‖fderiv ℝ f x‖ ^ 2 ≤ En a (2 * r) f - En a r f := by
    have h2 : Disjoint (Ann a r (2 * r)) {x : ℂ | ‖x - a‖ < r} :=
      disjoint_left.2 fun x hx hx' => absurd hx.1 (not_lt.2 (le_of_lt hx'))
    have h3 : (∫ x in Ann a r (2 * r), ‖fderiv ℝ f x‖ ^ 2) + En a r f =
        ∫ x in Ann a r (2 * r) ∪ {x : ℂ | ‖x - a‖ < r}, ‖fderiv ℝ f x‖ ^ 2 :=
      (setIntegral_union h2 (hdisk r) hI.integrableOn hI.integrableOn).symm
    have h4 : (∫ x in Ann a r (2 * r) ∪ {x : ℂ | ‖x - a‖ < r}, ‖fderiv ℝ f x‖ ^ 2) ≤
        En a (2 * r) f :=
      setIntegral_mono_set hI.integrableOn (ae_of_all _ fun x => sq_nonneg _)
        (union_subset (fun x hx => hx.2) fun x hx => lt_trans (show ‖x - a‖ < r from hx)
          (by linarith : r < 2 * r)).eventuallySubset
    linarith
  have h2 : ∫ x in Ann a r (2 * r), f x ^ 2 / ‖x - a‖ ^ 2 ≤
      4 * π ^ 2 * ∫ x in Ann a r (2 * r), ‖fderiv ℝ f x‖ ^ 2 := hH
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * D ^ 2)
  have h4 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 + 32 * π ^ 2 * D ^ 2)
  rw [e1]
  nlinarith

end IGBlueprint.Lib.N25_4Fin
