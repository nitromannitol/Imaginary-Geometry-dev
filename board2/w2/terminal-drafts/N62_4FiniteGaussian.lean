import IGBlueprint.Lib.N62_4GaussianTilt
import Mathlib.Probability.ProductMeasure

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4

abbrev GaussianPast (n : ℕ) := Fin n → ℝ
abbrev PredictableShift := (n : ℕ) → GaussianPast n → ℝ

def finiteGaussian (n : ℕ) : Measure (GaussianPast n) := Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (finiteGaussian n) := by unfold finiteGaussian; infer_instance

theorem measurable_snoc (n : ℕ) : Measurable (fun p : GaussianPast n×ℝ => Fin.snoc p.1 p.2) := by
  apply measurable_pi_iff.2
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simpa only [Fin.snoc_last] using measurable_snd
  · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply j).comp measurable_fst

/-- Fubini with the last coordinate integrated first. -/
theorem lintegral_finiteGaussian_succ (n : ℕ) {f : GaussianPast (n+1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z,f z ∂finiteGaussian (n+1) = ∫⁻ x,∫⁻ y,f (Fin.snoc x y) ∂gaussianReal 0 1 ∂finiteGaussian n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) (Fin.last n)
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>gaussianReal 0 1) (Fin.last n)).symm e
  have hs (x : ℝ×GaussianPast n) : e.symm x=Fin.snoc x.2 x.1 := by
    simp [e,MeasurableEquiv.piFinSuccAbove,Fin.insertNth_last]
  rw [he.lintegral_map_equiv f e.symm]
  simpa only [hs] using lintegral_prod_symm' (fun p : ℝ×GaussianPast n => f (e.symm p)) (hf.comp e.symm.measurable)

/-- Exact output prefix of a triangular translation. -/
def shiftedPrefix (b : PredictableShift) : (n : ℕ) → GaussianPast n → GaussianPast n
  | 0,x => x
  | n+1,x => Fin.snoc (shiftedPrefix b n (Fin.init x)) (x (Fin.last n)+b n (Fin.init x))

/-- Product inverse likelihood in the input coordinates. -/
def prefixTilt (b : PredictableShift) : (n : ℕ) → GaussianPast n → ℝ≥0∞
  | 0,_ => 1
  | n+1,x => prefixTilt b n (Fin.init x)*gaussianTilt (b n (Fin.init x)) (x (Fin.last n))

theorem measurable_shiftedPrefix (b : PredictableShift) (hb : ∀ n,Measurable (b n)) (n : ℕ) :
    Measurable (shiftedPrefix b n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    have hinit : Measurable (Fin.init : GaussianPast (n+1) → GaussianPast n) :=
      measurable_pi_iff.2 fun i=>measurable_pi_apply i.castSucc
    exact (measurable_snoc n).comp ((ih.comp hinit).prodMk
      ((measurable_pi_apply (Fin.last n)).add ((hb n).comp hinit)))

theorem measurable_prefixTilt (b : PredictableShift) (hb : ∀ n,Measurable (b n)) (n : ℕ) :
    Measurable (prefixTilt b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hinit : Measurable (Fin.init : GaussianPast (n+1) → GaussianPast n) :=
      measurable_pi_iff.2 fun i=>measurable_pi_apply i.castSucc
    exact (ih.comp hinit).mul (measurable_gaussianTilt.comp
      (((hb n).comp hinit).prodMk (measurable_pi_apply (Fin.last n))))

/-- Finite triangular translations restore the original independent
Gaussian law under their predictable inverse likelihood. No inverse
of the joint triangular transformation is required. -/
theorem lintegral_prefixTilt_map (b : PredictableShift) (hb : ∀ n,Measurable (b n)) (n : ℕ)
    {f : GaussianPast n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x,prefixTilt b n x * f (shiftedPrefix b n x) ∂finiteGaussian n = ∫⁻ x,f x ∂finiteGaussian n := by
  induction n with
  | zero => simp [prefixTilt,shiftedPrefix]
  | succ n ih =>
    have hleft : Measurable (fun x=>prefixTilt b (n+1) x * f (shiftedPrefix b (n+1) x)) :=
      (measurable_prefixTilt b hb _).mul (hf.comp (measurable_shiftedPrefix b hb _))
    rw [lintegral_finiteGaussian_succ n hleft,lintegral_finiteGaussian_succ n hf]
    simp only [prefixTilt,shiftedPrefix,Fin.init_snoc,Fin.snoc_last,mul_assoc]
    have he (x : GaussianPast n) :
        (∫⁻ y,prefixTilt b n x * (gaussianTilt (b n x) y * f (Fin.snoc (shiftedPrefix b n x) (y+b n x))) ∂gaussianReal 0 1) =
          prefixTilt b n x*(∫⁻ y,f (Fin.snoc (shiftedPrefix b n x) y) ∂gaussianReal 0 1) := by
      have hf' : Measurable (fun y : ℝ => f (Fin.snoc (shiftedPrefix b n x) y)) :=
        hf.comp ((measurable_snoc n).comp (measurable_const.prodMk measurable_id))
      rw [lintegral_const_mul _ ((measurable_gaussianTilt.comp (measurable_const.prodMk measurable_id)).mul
        (hf'.comp (measurable_id.add_const _))),lintegral_gaussianTilt_map _ hf']
    simp_rw [he]
    have hf' : Measurable (fun x : GaussianPast n => ∫⁻ y,f (Fin.snoc x y) ∂gaussianReal 0 1) :=
      (hf.comp (measurable_snoc n)).lintegral_prod_right'
    exact ih hf'

end IGBlueprint.Lib.N62_4
