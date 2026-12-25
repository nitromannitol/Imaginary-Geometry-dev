import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N76_1FinRefl
import MoT.S03F1A

/-!
# F3, part A: integrals of Gaussian paths

`GPath μ c`: under `μ` the coordinates of a random continuous path form a centered Gaussian process with
covariance `c`. Then `∫ X(τ z) q(z) ν(dz)` is centered Gaussian of variance `∬ c(τ z, τ w) q(z) q(w)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F3
open S03F1

/-- The coordinates of the path are a centered Gaussian process with continuous covariance `c` which grows
at most like that of Brownian motion squared. -/
structure GPath (μ : Measure C(ℝ, ℝ)) (c : ℝ → ℝ → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  gauss : IsGaussianProcess (fun (t : ℝ) (X : C(ℝ, ℝ)) => X t) μ
  mean : ∀ t, ∫ X, X t ∂μ = 0
  cov : ∀ s t, cov[fun X => X s, fun X => X t; μ] = c s t
  cont : Continuous fun p : ℝ × ℝ => c p.1 p.2
  grow : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, c t t ≤ (C * (1 + |t|)) ^ 2

theorem measurable_coord (t : ℝ) : Measurable fun X : C(ℝ, ℝ) => X t :=
  ContinuousMap.measurable_eval t

theorem measurable_evalP : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 :=
  (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable

namespace GPath
variable {μ : Measure C(ℝ, ℝ)} {c : ℝ → ℝ → ℝ}

theorem memLp (H : GPath μ c) (t : ℝ) : MemLp (fun X : C(ℝ, ℝ) => X t) 2 μ :=
  (H.gauss.hasGaussianLaw_eval t).memLp_two

theorem symm (H : GPath μ c) (s t : ℝ) : c s t = c t s := by
  rw [← H.cov, ← H.cov, covariance_comm]

theorem mul (H : GPath μ c) (s t : ℝ) : ∫ X, X s * X t ∂μ = c s t := by
  have := H.prob
  rw [← H.cov, covariance_eq_sub (H.memLp s) (H.memLp t), H.mean, zero_mul, sub_zero]
  rfl

theorem diag_nonneg (H : GPath μ c) (t : ℝ) : 0 ≤ c t t := by
  rw [← H.mul]; exact integral_nonneg fun X => mul_self_nonneg _

/-- The incremental variance. -/
def dsq (c : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ := c s s - 2 * c s t + c t t

theorem sq_sub (H : GPath μ c) (s t : ℝ) : ∫ X, (X s - X t) ^ 2 ∂μ = dsq c s t := by
  have i1 : Integrable (fun X : C(ℝ, ℝ) => X s * X s) μ := (H.memLp s).integrable_mul (H.memLp s)
  have i2 : Integrable (fun X : C(ℝ, ℝ) => X s * X t) μ := (H.memLp s).integrable_mul (H.memLp t)
  have i3 : Integrable (fun X : C(ℝ, ℝ) => X t * X t) μ := (H.memLp t).integrable_mul (H.memLp t)
  have e : (fun X : C(ℝ, ℝ) => (X s - X t) ^ 2) =
      fun X => (X s * X s - 2 * (X s * X t)) + X t * X t := by funext X; ring
  have i4 : Integrable (fun X : C(ℝ, ℝ) => X s * X s - 2 * (X s * X t)) μ := i1.sub (i2.const_mul 2)
  rw [e, integral_add i4 i3, integral_sub i1 (i2.const_mul 2), integral_const_mul, H.mul, H.mul, H.mul]
  rfl

theorem abs_moment_le (H : GPath μ c) {f : C(ℝ, ℝ) → ℝ} (hf : MemLp f 2 μ) :
    ∫ X, |f X| ∂μ ≤ √(∫ X, f X ^ 2 ∂μ) := by
  have := H.prob
  refine Real.le_sqrt_of_sq_le ?_
  have hv := variance_nonneg (fun X => |f X|) μ
  have hm : MemLp (fun X => |f X|) 2 μ := hf.abs
  rw [variance_eq_sub hm] at hv
  have e : ∫ X, ((fun X => |f X|) ^ 2) X ∂μ = ∫ X, f X ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun X => by simp)
  rw [e] at hv
  linarith

theorem abs_sub_le (H : GPath μ c) (s t : ℝ) : ∫ X, |X s - X t| ∂μ ≤ √(dsq c s t) := by
  rw [← H.sq_sub]
  exact H.abs_moment_le ((H.memLp s).sub (H.memLp t))

theorem abs_coord_le (H : GPath μ c) (t : ℝ) : ∫ X, |X t| ∂μ ≤ √(c t t) := by
  refine (H.abs_moment_le (H.memLp t)).trans (le_of_eq ?_)
  rw [← H.mul]; simp only [pow_two]

/-! ## Finite sums -/

theorem char_sum (H : GPath μ c) (S : Finset ℝ) (l : ℝ → ℝ) :
    ∫ X, cis (∑ s ∈ S, l s * X s) ∂μ = charGaussian 0 (∑ s ∈ S, ∑ t ∈ S, c s t * l s * l t) := by
  have := H.prob
  have hg : HasGaussianLaw (fun X : C(ℝ, ℝ) => ∑ s ∈ S, l s * X s) μ :=
    (H.gauss.smul l).hasGaussianLaw_fun_sum
  have hm : ∫ X, ∑ s ∈ S, l s * X s ∂μ = 0 := by
    rw [integral_finsetSum _ fun s _ => ((H.memLp s).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun s _ => by rw [integral_const_mul, H.mean, mul_zero]
  have hv : Var[fun X : C(ℝ, ℝ) => ∑ s ∈ S, l s * X s; μ] = ∑ s ∈ S, ∑ t ∈ S, c s t * l s * l t := by
    rw [variance_fun_sum' fun s _ => (H.memLp s).const_mul _]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, H.cov]; ring
  have hl := hg.map_eq_gaussianReal
  have hae : AEMeasurable (fun X : C(ℝ, ℝ) => ∑ s ∈ S, l s * X s) μ :=
    (Finset.measurable_sum _ fun s _ => (measurable_coord s).const_mul _).aemeasurable
  rw [hm] at hl
  have h1 := congrArg (fun m => charFun m 1) hl
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hae (by fun_prop)] at h1
  rw [charGaussian_zero, ← hv]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun X => ?_)) (h1.trans ?_)
  · simp [cis_eq]
  · congr 1
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
    push_cast; ring

end GPath

/-! ## Integrals over simple functions -/

section Simple
variable {S : Type} [MeasurableSpace S] {ν : Measure S} {q : S → ℝ}

theorem integral_simple (f : SimpleFunc S ℝ) (hq : Integrable q ν) (g : ℝ → ℝ) :
    ∫ z, g (f z) * q z ∂ν = ∑ s ∈ f.range, g s * ∫ z in f ⁻¹' {s}, q z ∂ν := by
  have e : ∀ z, g (f z) * q z = ∑ s ∈ f.range, g s * (f ⁻¹' {s}).indicator q z := by
    intro z
    rw [Finset.sum_eq_single (f z)]
    · rw [indicator_of_mem (by simp)]
    · intro s _ hs
      rw [indicator_of_notMem (by simpa using fun h => hs h.symm), mul_zero]
    · intro h; exact absurd (f.mem_range_self z) h
  simp only [e]
  rw [integral_finsetSum _ fun s _ => (hq.indicator (f.measurableSet_fiber s)).const_mul _]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, integral_indicator (f.measurableSet_fiber s)]

theorem GPath.char_simple {μ : Measure C(ℝ, ℝ)} {c : ℝ → ℝ → ℝ} (H : GPath μ c) (f : SimpleFunc S ℝ)
    (hq : Integrable q ν) : ∫ X : C(ℝ, ℝ), cis (∫ z, X (f z) * q z ∂ν) ∂μ =
      charGaussian 0 (∫ z, (∫ w, c (f z) (f w) * q w ∂ν) * q z ∂ν) := by
  have h1 : ∀ X : C(ℝ, ℝ), ∫ z, X (f z) * q z ∂ν =
      ∑ s ∈ f.range, (∫ z in f ⁻¹' {s}, q z ∂ν) * X s := fun X => by
    rw [integral_simple f hq X]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  simp only [h1]
  rw [H.char_sum]
  congr 1
  rw [integral_simple f hq fun x => ∫ w, c x (f w) * q w ∂ν]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_simple f hq fun y => c s y, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

end Simple

/-! ## The general case -/

namespace GPath
section Int
variable {μ : Measure C(ℝ, ℝ)} {c : ℝ → ℝ → ℝ}
variable {S : Type} [MeasurableSpace S] {ν : Measure S} {q : S → ℝ} {τ : S → ℝ}

theorem cov_le (H : GPath μ c) {C : ℝ} (hC : ∀ t, c t t ≤ (C * (1 + |t|)) ^ 2) (s t : ℝ) :
    |c s t| ≤ C ^ 2 * ((1 + |s|) * (1 + |t|)) := by
  have h1 : 0 ≤ ∫ X, (X s - X t) ^ 2 ∂μ := integral_nonneg fun X => sq_nonneg _
  have key : c s t ^ 2 ≤ c s s * c t t := by
    have h : ∀ x : ℝ, 0 ≤ c s s * (x * x) + (2 * c s t) * x + c t t := by
      intro x
      have := H.prob
      have i1 : Integrable (fun X : C(ℝ, ℝ) => X s * X s) μ := (H.memLp s).integrable_mul (H.memLp s)
      have i2 : Integrable (fun X : C(ℝ, ℝ) => X s * X t) μ := (H.memLp s).integrable_mul (H.memLp t)
      have i3 : Integrable (fun X : C(ℝ, ℝ) => X t * X t) μ := (H.memLp t).integrable_mul (H.memLp t)
      have i4 : Integrable (fun X : C(ℝ, ℝ) => (x * x) * (X s * X s) + (2 * x) * (X s * X t)) μ :=
        (i1.const_mul _).add (i2.const_mul _)
      have h0 : 0 ≤ ∫ X, (x * X s + X t) ^ 2 ∂μ := integral_nonneg fun X => sq_nonneg _
      have e : (fun X : C(ℝ, ℝ) => (x * X s + X t) ^ 2) =
          fun X => ((x * x) * (X s * X s) + (2 * x) * (X s * X t)) + X t * X t := by funext X; ring
      rw [e, integral_add i4 i3, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
        integral_const_mul, H.mul, H.mul, H.mul] at h0
      linarith
    have := discrim_le_zero h
    unfold discrim at this
    nlinarith
  have h2 : c s s * c t t ≤ (C ^ 2 * ((1 + |s|) * (1 + |t|))) ^ 2 := by
    calc c s s * c t t ≤ (C * (1 + |s|)) ^ 2 * (C * (1 + |t|)) ^ 2 :=
          mul_le_mul (hC s) (hC t) (H.diag_nonneg t) (sq_nonneg _)
      _ = _ := by ring
  exact abs_le_of_sq_le_sq (key.trans h2) (by positivity)

theorem dsq_le (H : GPath μ c) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, c t t ≤ (C * (1 + |t|)) ^ 2) {s t : ℝ}
    (hst : |s| ≤ 2 * |t|) : √(dsq c s t) ≤ 4 * C * (1 + |t|) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := (abs_le.1 (H.cov_le hC s t)).1
  have h2 := hC s
  have h3 := hC t
  have h4 : C ^ 2 * (1 + |s|) ^ 2 ≤ C ^ 2 * (2 * (1 + |t|)) ^ 2 := by gcongr; linarith [abs_nonneg t]
  have h5 : C ^ 2 * ((1 + |s|) * (1 + |t|)) ≤ C ^ 2 * ((2 * (1 + |t|)) * (1 + |t|)) := by
    gcongr; linarith [abs_nonneg t]
  unfold dsq
  nlinarith [sq_nonneg (C * (1 + |t|))]

theorem meas_joint (hτ : Measurable τ) (hq : Measurable q) :
    Measurable fun p : C(ℝ, ℝ) × S => p.1 (τ p.2) * q p.2 :=
  (measurable_evalP.comp (measurable_fst.prodMk (hτ.comp measurable_snd))).mul (hq.comp measurable_snd)

theorem int_joint [SFinite ν] (H : GPath μ c) (hτ : Measurable τ) (hqm : Measurable q)
    (hq : Integrable (fun z => (1 + |τ z|) * |q z|) ν) :
    Integrable (fun p : C(ℝ, ℝ) × S => p.1 (τ p.2) * q p.2) (μ.prod ν) := by
  have := H.prob
  obtain ⟨C, hC0, hC⟩ := H.grow
  have hm := meas_joint hτ hqm
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun z =>
    ((H.memLp (τ z)).integrable one_le_two).mul_const (q z), ?_⟩
  refine (hq.const_mul C).mono' (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  simp only [norm_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (integral_nonneg fun X => by positivity), integral_mul_const]
  have h1 := (H.abs_coord_le (τ z)).trans (Real.sqrt_le_sqrt (hC (τ z)))
  rw [Real.sqrt_sq (by positivity)] at h1
  calc _ ≤ C * (1 + |τ z|) * |q z| := by gcongr
    _ = _ := by ring

theorem ae_int [SFinite ν] (H : GPath μ c) (hτ : Measurable τ) (hqm : Measurable q)
    (hq : Integrable (fun z => (1 + |τ z|) * |q z|) ν) :
    ∀ᵐ X ∂μ, Integrable (fun z => X (τ z) * q z) ν := by
  have := H.prob
  exact (H.int_joint hτ hqm hq).prod_right_ae

theorem meas_int [SFinite ν] (hτ : Measurable τ) (hqm : Measurable q) :
    Measurable fun X : C(ℝ, ℝ) => ∫ z, X (τ z) * q z ∂ν :=
  ((meas_joint hτ hqm).stronglyMeasurable.integral_prod_right').measurable

theorem int_int [SFinite ν] (H : GPath μ c) (hτ : Measurable τ) (hqm : Measurable q)
    (hq : Integrable (fun z => (1 + |τ z|) * |q z|) ν) :
    Integrable (fun X : C(ℝ, ℝ) => ∫ z, X (τ z) * q z ∂ν) μ := by
  have := H.prob
  exact (H.int_joint hτ hqm hq).integral_prod_left

/-- First moment of the integral. -/
theorem abs_int_le [SFinite ν] (H : GPath μ c) (hτ : Measurable τ) (hqm : Measurable q)
    (hq : Integrable (fun z => (1 + |τ z|) * |q z|) ν) :
    ∫ X, |∫ z, X (τ z) * q z ∂ν| ∂μ ≤ ∫ z, √(c (τ z) (τ z)) * |q z| ∂ν := by
  have := H.prob
  obtain ⟨C, hC0, hC⟩ := H.grow
  have hj := H.int_joint hτ hqm hq
  have h1 : ∫ X, |∫ z, X (τ z) * q z ∂ν| ∂μ ≤ ∫ X, ∫ z, |X (τ z) * q z| ∂ν ∂μ :=
    integral_mono_ae (H.int_int hτ hqm hq).abs hj.abs.integral_prod_left
      (Eventually.of_forall fun X => abs_integral_le_integral_abs)
  refine h1.trans ?_
  rw [integral_integral_swap (f := fun (X : C(ℝ, ℝ)) z => |X (τ z) * q z|) hj.abs]
  have hcm : Measurable fun z => √(c (τ z) (τ z)) * |q z| :=
    ((H.cont.measurable.comp (hτ.prodMk hτ)).sqrt).mul hqm.abs
  refine integral_mono_ae hj.abs.integral_prod_right ((hq.const_mul C).mono' hcm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)) (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 := Real.sqrt_le_sqrt (hC (τ z))
    rw [Real.sqrt_sq (by positivity)] at h2
    calc _ ≤ C * (1 + |τ z|) * |q z| := by gcongr
      _ = _ := by ring
  · simp only [abs_mul]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (H.abs_coord_le _) (abs_nonneg _)

/-- `L¹` distance of two integrals. -/
theorem abs_int_sub_le [SFinite ν] (H : GPath μ c) (hτ : Measurable τ) {τ' : S → ℝ} (hτ' : Measurable τ')
    (hqm : Measurable q) (hq : Integrable (fun z => (1 + |τ z|) * |q z|) ν)
    (hle : ∀ z, |τ' z| ≤ 2 * |τ z|) :
    ∫ X, |(∫ z, X (τ' z) * q z ∂ν) - ∫ z, X (τ z) * q z ∂ν| ∂μ ≤
      ∫ z, √(dsq c (τ' z) (τ z)) * |q z| ∂ν := by
  have := H.prob
  obtain ⟨C, hC0, hC⟩ := H.grow
  have hq' : Integrable (fun z => (1 + |τ' z|) * |q z|) ν := by
    refine (hq.const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
    gcongr; linarith [hle z]
  have hj := (H.int_joint hτ' hqm hq').sub (H.int_joint hτ hqm hq)
  have ej : ((fun p : C(ℝ, ℝ) × S => p.1 (τ' p.2) * q p.2) - fun p => p.1 (τ p.2) * q p.2) =
      fun p => (p.1 (τ' p.2) - p.1 (τ p.2)) * q p.2 := by funext p; simp only [Pi.sub_apply]; ring
  rw [ej] at hj
  have h1 : ∫ X, |(∫ z, X (τ' z) * q z ∂ν) - ∫ z, X (τ z) * q z ∂ν| ∂μ ≤
      ∫ X, ∫ z, |(X (τ' z) - X (τ z)) * q z| ∂ν ∂μ := by
    refine integral_mono_ae ((H.int_int hτ' hqm hq').sub (H.int_int hτ hqm hq)).abs
      hj.abs.integral_prod_left ?_
    filter_upwards [H.ae_int hτ' hqm hq', H.ae_int hτ hqm hq] with X i1 i2
    rw [← integral_sub i1 i2]
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [sub_mul])
  refine h1.trans ?_
  rw [integral_integral_swap (f := fun (X : C(ℝ, ℝ)) z => |(X (τ' z) - X (τ z)) * q z|) hj.abs]
  have hdm : Measurable fun z => √(dsq c (τ' z) (τ z)) * |q z| := by
    have h1 := H.cont.measurable.comp (hτ'.prodMk hτ')
    have h2 := H.cont.measurable.comp (hτ'.prodMk hτ)
    have h3 := H.cont.measurable.comp (hτ.prodMk hτ)
    exact (((h1.sub (h2.const_mul 2)).add h3).sqrt).mul hqm.abs
  refine integral_mono_ae hj.abs.integral_prod_right ((hq.const_mul (4 * C)).mono' hdm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)) (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ 4 * C * (1 + |τ z|) * |q z| := by gcongr; exact H.dsq_le hC0 hC (hle z)
      _ = _ := by ring
  · simp only [abs_mul]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (H.abs_sub_le _ _) (abs_nonneg _)

theorem int_cov [SFinite ν] (H : GPath μ c) (hτ : Measurable τ) (hqm : Measurable q)
    (hq : Integrable (fun z => (1 + |τ z|) * |q z|) ν) :
    Integrable (fun p : S × S => c (τ p.1) (τ p.2) * q p.1 * q p.2) (ν.prod ν) := by
  obtain ⟨C, hC0, hC⟩ := H.grow
  have hcm : Measurable fun p : S × S => c (τ p.1) (τ p.2) * q p.1 * q p.2 :=
    ((H.cont.measurable.comp ((hτ.comp measurable_fst).prodMk (hτ.comp measurable_snd))).mul
      (hqm.comp measurable_fst)).mul (hqm.comp measurable_snd)
  refine ((hq.mul_prod hq).const_mul (C ^ 2)).mono' hcm.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc _ ≤ C ^ 2 * ((1 + |τ p.1|) * (1 + |τ p.2|)) * |q p.1| * |q p.2| := by
        gcongr; exact H.cov_le hC _ _
    _ = _ := by ring

theorem norm_cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  have e : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [cis_eq, cis_eq, mul_sub, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · ring
  rw [e, norm_mul, norm_cis, one_mul]
  simpa using h

/-- **The integral of a Gaussian path is Gaussian.** -/
theorem char_int [SFinite ν] (H : GPath μ c) (hτ : Measurable τ) (hqm : Measurable q)
    (hq : Integrable (fun z => (1 + |τ z|) * |q z|) ν) :
    ∫ X : C(ℝ, ℝ), cis (∫ z, X (τ z) * q z ∂ν) ∂μ =
      charGaussian 0 (∫ z, ∫ w, c (τ z) (τ w) * q z * q w ∂ν ∂ν) := by
  have := H.prob
  obtain ⟨C, hC0, hC⟩ := H.grow
  have hq1 : Integrable q ν := by
    refine hq.mono' hqm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (τ z), abs_nonneg (q z)]
  let T : ℕ → SimpleFunc S ℝ := fun N =>
    (SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id univ 0 (mem_univ _) N).comp τ hτ
  have hT2 : ∀ N z, |T N z| ≤ 2 * |τ z| := fun N z => by
    have := SimpleFunc.norm_approxOn_zero_le (f := (id : ℝ → ℝ)) measurable_id (mem_univ (0 : ℝ)) (τ z) N
    simp only [id, Real.norm_eq_abs] at this
    show |SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id univ 0 (mem_univ _) N (τ z)| ≤ _
    linarith
  have hTl : ∀ z, Tendsto (fun N => T N z) atTop (𝓝 (τ z)) := fun z =>
    SimpleFunc.tendsto_approxOn (f := (id : ℝ → ℝ)) measurable_id (mem_univ (0 : ℝ)) (by simp)
  have hTm : ∀ N, Measurable (T N) := fun N => (T N).measurable
  -- the characters converge
  have hd : Tendsto (fun N => ∫ z, √(dsq c (T N z) (τ z)) * |q z| ∂ν) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ z, 0 ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun z => 4 * C * ((1 + |τ z|) * |q z|)) (fun N => ?_)
      (hq.const_mul _) (fun N => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · have h1 := H.cont.measurable.comp ((hTm N).prodMk (hTm N))
      have h2 := H.cont.measurable.comp ((hTm N).prodMk hτ)
      have h3 := H.cont.measurable.comp (hτ.prodMk hτ)
      exact ((((h1.sub (h2.const_mul 2)).add h3).sqrt).mul hqm.abs).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc _ ≤ 4 * C * (1 + |τ z|) * |q z| := by gcongr; exact H.dsq_le hC0 hC (hT2 N z)
        _ = _ := by ring
    · have h1 : Tendsto (fun s => √(dsq c s (τ z)) * |q z|) (𝓝 (τ z)) (𝓝 (√(dsq c (τ z) (τ z)) * |q z|)) := by
        have c1 : Continuous fun s => c s s := H.cont.comp (continuous_id.prodMk continuous_id)
        have c2 : Continuous fun s => c s (τ z) := H.cont.comp (continuous_id.prodMk continuous_const)
        have : Continuous fun s => √(dsq c s (τ z)) * |q z| :=
          (((c1.sub (c2.const_mul 2)).add continuous_const).sqrt).mul continuous_const
        exact this.tendsto _
      have h2 : dsq c (τ z) (τ z) = 0 := by unfold dsq; ring
      rw [h2, Real.sqrt_zero, zero_mul] at h1
      exact h1.comp (hTl z)
  have h1 : Tendsto (fun N => ∫ X : C(ℝ, ℝ), cis (∫ z, X (T N z) * q z ∂ν) ∂μ) atTop
      (𝓝 (∫ X : C(ℝ, ℝ), cis (∫ z, X (τ z) * q z ∂ν) ∂μ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hd)
    have hq' : Integrable (fun z => (1 + |T N z|) * |q z|) ν := by
      refine (hq.const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
      gcongr; linarith [hT2 N z]
    have ic : ∀ {f : C(ℝ, ℝ) → ℝ}, Measurable f → Integrable (fun X => cis (f X)) μ := fun hf =>
      Integrable.of_bound (continuous_cis.measurable.comp hf).aestronglyMeasurable 1
        (Eventually.of_forall fun X => (norm_cis _).le)
    rw [← integral_sub (ic (meas_int (hTm N) hqm)) (ic (meas_int hτ hqm))]
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (H.abs_int_sub_le hτ (hTm N) hqm hq (hT2 N)))
    exact integral_mono_ae ((ic (meas_int (hTm N) hqm)).sub (ic (meas_int hτ hqm))).norm
      ((H.int_int (hTm N) hqm hq').sub (H.int_int hτ hqm hq)).abs
      (Eventually.of_forall fun X => norm_cis_sub_le _ _)
  -- the variances converge
  have h2 : Tendsto (fun N => ∫ p : S × S, c (T N p.1) (T N p.2) * q p.1 * q p.2 ∂(ν.prod ν)) atTop
      (𝓝 (∫ p : S × S, c (τ p.1) (τ p.2) * q p.1 * q p.2 ∂(ν.prod ν))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => 4 * C ^ 2 * (((1 + |τ p.1|) * |q p.1|) * ((1 + |τ p.2|) * |q p.2|))) (fun N => ?_)
      ((hq.mul_prod hq).const_mul _) (fun N => Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => ?_)
    · exact (((H.cont.measurable.comp (((hTm N).comp measurable_fst).prodMk
        ((hTm N).comp measurable_snd))).mul (hqm.comp measurable_fst)).mul
          (hqm.comp measurable_snd)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc _ ≤ C ^ 2 * ((2 * (1 + |τ p.1|)) * (2 * (1 + |τ p.2|))) * |q p.1| * |q p.2| := by
            gcongr
            refine (H.cov_le hC _ _).trans ?_
            gcongr <;> linarith [hT2 N p.1, hT2 N p.2]
        _ = _ := by ring
    · exact ((((H.cont.tendsto (τ p.1, τ p.2)).comp ((hTl p.1).prodMk_nhds (hTl p.2)))).mul_const _).mul_const _
  have hq'' : ∀ N, Integrable (fun z => (1 + |T N z|) * |q z|) ν := fun N => by
    refine (hq.const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
    gcongr; linarith [hT2 N z]
  have h3 : ∀ N, ∫ X : C(ℝ, ℝ), cis (∫ z, X (T N z) * q z ∂ν) ∂μ =
      charGaussian 0 (∫ p : S × S, c (T N p.1) (T N p.2) * q p.1 * q p.2 ∂(ν.prod ν)) := fun N => by
    rw [H.char_simple (T N) hq1, integral_prod _ (H.int_cov (hTm N) hqm (hq'' N))]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  rw [← integral_prod (fun p : S × S => c (τ p.1) (τ p.2) * q p.1 * q p.2) (H.int_cov hτ hqm hq)]
  refine tendsto_nhds_unique h1 ?_
  simp only [h3]
  have hc : Continuous fun v : ℝ => charGaussian 0 v := by unfold charGaussian; fun_prop
  exact (hc.tendsto _).comp h2

end Int
end GPath

end MoT.S03F3
