import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ProductMeasure

/-!
# Q007 §1 (node 62.4 auxiliary law): Gaussian translations, one and finitely many coordinates

Advisor answer 007 §1 ("Through index `N` the output density [...] follows by successive
one-dimensional translations"). The route follows W2's board-only drafts `N62_4GaussianTilt` and
`N62_4FiniteGaussian` (handed off per lead PLAN 16:09 EST), rewritten and compiled here in a
separate namespace.

* `gaussianTilt b x`: inverse likelihood of the translation by `b` of a standard normal;
  `gaussian_withTilt`, `lintegral_gaussianTilt`, `lintegral_gaussianTilt_map`.
* `finiteGaussian n`, `shiftedPrefix b n`, `prefixTilt b n`: the first `n` coordinates, the
  triangular translation `y_m = x_m + b_m(x_{<m})` and its inverse likelihood;
  `lintegral_prefixTilt_map`: weighting by the inverse likelihood restores the Gaussian law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4ChartLaw

/-- Inverse likelihood of a one-dimensional Gaussian translation by `b`. -/
def gaussianTilt (b x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-b * x - b ^ 2 / 2))

theorem measurable_gaussianTilt (b : ℝ) : Measurable (gaussianTilt b) := by
  unfold gaussianTilt
  fun_prop

theorem measurable_gaussianTilt₂ : Measurable (fun p : ℝ × ℝ => gaussianTilt p.1 p.2) := by
  unfold gaussianTilt
  fun_prop

/-- Weighting a standard normal by the inverse likelihood moves its mean to `-b`. -/
theorem gaussian_withTilt (b : ℝ) :
    (gaussianReal 0 1).withDensity (gaussianTilt b) = gaussianReal (-b) 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (measurable_gaussianTilt b)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianTilt, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, sub_neg_eq_add]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The inverse likelihood integrates to one. -/
theorem lintegral_gaussianTilt (b : ℝ) : ∫⁻ x, gaussianTilt b x ∂gaussianReal 0 1 = 1 := by
  have h := withDensity_apply (μ := gaussianReal 0 1) (gaussianTilt b) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  rw [← h, gaussian_withTilt, measure_univ]

/-- A weighted one-coordinate integral in output coordinates is an ordinary Gaussian
integral. -/
theorem lintegral_gaussianTilt_map (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, gaussianTilt b x * f (x + b) ∂gaussianReal 0 1 = ∫⁻ x, f x ∂gaussianReal 0 1 := by
  have h := lintegral_withDensity_eq_lintegral_mul (gaussianReal 0 1) (measurable_gaussianTilt b)
    (hf.comp (measurable_add_const b))
  simp only [Pi.mul_apply, Function.comp_apply] at h
  rw [← h, gaussian_withTilt, ← lintegral_map hf (measurable_add_const b),
    gaussianReal_map_add_const, neg_add_cancel]

/-! ### Finitely many coordinates -/

/-- The first `n` coordinates. -/
abbrev GaussianPast (n : ℕ) := Fin n → ℝ

/-- A strictly triangular shift: the shift of coordinate `n` reads the first `n` inputs. -/
abbrev PredictableShift := (n : ℕ) → GaussianPast n → ℝ

/-- The product of `n` standard normals. -/
def finiteGaussian (n : ℕ) : Measure (GaussianPast n) := Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (finiteGaussian n) := by
  unfold finiteGaussian
  infer_instance

/-- Appending a last coordinate. -/
def snoc' {n : ℕ} (x : GaussianPast n) (y : ℝ) : GaussianPast (n + 1) :=
  Fin.snoc (α := fun _ => ℝ) x y

@[simp] theorem init_snoc' {n : ℕ} (x : GaussianPast n) (y : ℝ) :
    Fin.init (snoc' x y) = x := by simp [snoc']

@[simp] theorem snoc'_last {n : ℕ} (x : GaussianPast n) (y : ℝ) :
    snoc' x y (Fin.last n) = y := by simp [snoc']

theorem measurable_snoc' (n : ℕ) : Measurable (fun p : GaussianPast n × ℝ => snoc' p.1 p.2) := by
  apply measurable_pi_iff.2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [snoc', Fin.snoc_last]
    exact measurable_snd
  · simp only [snoc', Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_init (n : ℕ) : Measurable (Fin.init : GaussianPast (n + 1) → GaussianPast n) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply i.castSucc

/-- Fubini with the last coordinate integrated first. -/
theorem lintegral_finiteGaussian_succ (n : ℕ) {f : GaussianPast (n + 1) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂finiteGaussian (n + 1) =
      ∫⁻ x, ∫⁻ y, f (snoc' x y) ∂gaussianReal 0 1 ∂finiteGaussian n := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1)
    (Fin.last n)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) with he
  have hs : ∀ p : ℝ × GaussianPast n, e.symm p = snoc' p.2 p.1 := by
    intro p
    show Fin.insertNth (α := fun _ => ℝ) (Fin.last n) p.1 p.2 = _
    exact Fin.insertNth_last' p.1 p.2
  unfold finiteGaussian
  calc ∫⁻ z, f z ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)
      = ∫⁻ z, (fun p => f (e.symm p)) (e z) ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) := by
        simp only [MeasurableEquiv.symm_apply_apply]
    _ = ∫⁻ p, f (e.symm p) ∂((gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)) :=
        hmp.lintegral_comp (hf.comp e.symm.measurable)
    _ = _ := by
        refine (lintegral_prod_symm' (fun p => f (e.symm p)) (hf.comp e.symm.measurable)).trans ?_
        simp only [hs]

/-- Exact output prefix of a triangular translation. -/
def shiftedPrefix (b : PredictableShift) : (n : ℕ) → GaussianPast n → GaussianPast n
  | 0, x => x
  | n + 1, x => snoc' (shiftedPrefix b n (Fin.init x)) (x (Fin.last n) + b n (Fin.init x))

/-- Product inverse likelihood in the input coordinates. -/
def prefixTilt (b : PredictableShift) : (n : ℕ) → GaussianPast n → ℝ≥0∞
  | 0, _ => 1
  | n + 1, x => prefixTilt b n (Fin.init x) * gaussianTilt (b n (Fin.init x)) (x (Fin.last n))

theorem measurable_shiftedPrefix (b : PredictableShift) (hb : ∀ n, Measurable (b n)) (n : ℕ) :
    Measurable (shiftedPrefix b n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    exact (measurable_snoc' n).comp ((ih.comp (measurable_init n)).prodMk
      ((measurable_pi_apply (Fin.last n)).add ((hb n).comp (measurable_init n))))

theorem measurable_prefixTilt (b : PredictableShift) (hb : ∀ n, Measurable (b n)) (n : ℕ) :
    Measurable (prefixTilt b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.comp (measurable_init n)).mul (measurable_gaussianTilt₂.comp
      (((hb n).comp (measurable_init n)).prodMk (measurable_pi_apply (Fin.last n))))

/-- **Finite triangular translations restore the Gaussian law under their inverse
likelihood.** -/
theorem lintegral_prefixTilt_map (b : PredictableShift) (hb : ∀ n, Measurable (b n)) (n : ℕ)
    {f : GaussianPast n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, prefixTilt b n x * f (shiftedPrefix b n x) ∂finiteGaussian n =
      ∫⁻ x, f x ∂finiteGaussian n := by
  induction n with
  | zero => simp [prefixTilt, shiftedPrefix]
  | succ n ih =>
    have hleft : Measurable (fun x => prefixTilt b (n + 1) x * f (shiftedPrefix b (n + 1) x)) :=
      (measurable_prefixTilt b hb _).mul (hf.comp (measurable_shiftedPrefix b hb _))
    rw [lintegral_finiteGaussian_succ n hleft, lintegral_finiteGaussian_succ n hf]
    simp only [prefixTilt, shiftedPrefix, init_snoc', snoc'_last, mul_assoc]
    have he : ∀ x : GaussianPast n,
        (∫⁻ y, prefixTilt b n x * (gaussianTilt (b n x) y *
          f (snoc' (shiftedPrefix b n x) (y + b n x))) ∂gaussianReal 0 1) =
          prefixTilt b n x * ∫⁻ y, f (snoc' (shiftedPrefix b n x) y) ∂gaussianReal 0 1 := by
      intro x
      have hf' : Measurable (fun y : ℝ => f (snoc' (shiftedPrefix b n x) y)) :=
        hf.comp ((measurable_snoc' n).comp (measurable_const.prodMk measurable_id))
      have hm : Measurable (fun y : ℝ => gaussianTilt (b n x) y *
          f (snoc' (shiftedPrefix b n x) (y + b n x))) :=
        (measurable_gaussianTilt _).mul (hf'.comp (measurable_add_const _))
      have hmap := lintegral_gaussianTilt_map (b n x) hf'
      beta_reduce at hmap
      rw [lintegral_const_mul _ hm, hmap]
    simp_rw [he]
    have hF : Measurable (fun x : GaussianPast n => ∫⁻ y, f (snoc' x y) ∂gaussianReal 0 1) :=
      (hf.comp (measurable_snoc' n)).lintegral_prod_right'
    exact ih hF

end IGBlueprint.Lib.N62_4ChartLaw
