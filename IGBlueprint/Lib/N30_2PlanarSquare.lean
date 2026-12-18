import IGBlueprint.Lib.N30_2SquarePoincare
import QuantumZipper.Proofs.GFF.K3.DualNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Transfer the row-and-column estimate to actual planar Lebesgue
measure on the half-open mesh squares. The half-open convention makes
neighboring cells disjoint while leaving integral values unchanged. -/

set_option autoImplicit false
noncomputable section

open Set Topology Filter MeasureTheory
open QuantumZipper.K3

namespace IGBlueprint.Lib.N30_2PlanarSquare

/-- The half-open square with lower coordinates `(a,c)` and side `l`. -/
def meshSquare (a c l : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Ioc a (a+l) ×ˢ Ioc c (c+l))

theorem measurableSet_meshSquare (a c l : ℝ) : MeasurableSet (meshSquare a c l) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ioc.prod measurableSet_Ioc)

/-- Integrals of continuous functions on a half-open mesh square agree
with the iterated interval integrals in real and imaginary coordinates. -/
theorem integral_meshSquare {f : ℂ → ℝ} (hf : Continuous f) (a c : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ z in meshSquare a c l, f z = ∫ y in c..c+l, ∫ x in a..a+l, f (x+y*Complex.I) := by
  let F (p : ℝ × ℝ) := f ((p.1 : ℂ)+p.2*Complex.I)
  have hFc : Continuous F := hf.comp (by fun_prop)
  have hInt : IntegrableOn F (Ioc a (a+l) ×ˢ Ioc c (c+l)) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding F (Ioc a (a+l) ×ˢ Ioc c (c+l))
  have hEq : ∫ z in meshSquare a c l, f z = ∫ p in Ioc a (a+l) ×ˢ Ioc c (c+l), F p := by
    simpa only [meshSquare,F,Complex.measurableEquivRealProd_apply,Complex.re_add_im] using h
  rw [hEq,Measure.volume_eq_prod,← Measure.prod_restrict] at ⊢
  change Integrable F (volume.restrict (Ioc a (a+l) ×ˢ Ioc c (c+l))) at hInt
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hInt
  rw [integral_prod_symm _ hInt,intervalIntegral.integral_of_le (by linarith : c ≤ c+l)]
  apply integral_congr_ae
  filter_upwards with y
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+l)]

/-- An actual smooth real function on a planar mesh square with zero
average has the square Poincaré bound for its Euclidean derivative. -/
theorem planar_square_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    {a c l : ℝ} (hl : 0 < l) (hzero : ∫ z in meshSquare a c l, f z = 0) :
    ∫ z in meshSquare a c l, (f z)^2 ≤ 2*l^2*∫ z in meshSquare a c l, ‖fderiv ℝ f z‖^2 := by
  let p (y x : ℝ) := (x : ℂ)+y*Complex.I
  let g (y x : ℝ) := f (p y x)
  let dx (y x : ℝ) := fderiv ℝ f (p y x) 1
  let dy (y x : ℝ) := fderiv ℝ f (p y x) Complex.I
  have hpC : Continuous (Function.uncurry p) := by unfold Function.uncurry p; fun_prop
  have hgC : Continuous (Function.uncurry g) := hf.continuous.comp hpC
  have hfdC : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hdx : Continuous (Function.uncurry dx) := (hfdC.comp hpC).clm_apply continuous_const
  have hdy : Continuous (Function.uncurry dy) := (hfdC.comp hpC).clm_apply continuous_const
  have hfx (y x : ℝ) : HasDerivAt (g y) (dx y x) x := by
    have hp : HasDerivAt (p y) 1 x := by
      have h : HasDerivAt (p y) ((1 : ℝ) : ℂ) x :=
        (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ)*Complex.I)
      simpa only [Complex.ofReal_one] using h
    exact ((hf.differentiable one_ne_zero (p y x)).hasFDerivAt.comp_hasDerivAt x hp)
  have hfy (y x : ℝ) : HasDerivAt (fun r => g r x) (dy y x) y := by
    have hp : HasDerivAt (fun r => p r x) Complex.I y := by
      have h : HasDerivAt (fun r => p r x) (((1 : ℝ) : ℂ)*Complex.I) y :=
        ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
      simpa only [Complex.ofReal_one,one_mul] using h
    exact ((hf.differentiable one_ne_zero (p y x)).hasFDerivAt.comp_hasDerivAt y hp)
  rw [integral_meshSquare hf.continuous a c hl.le] at hzero
  have h := N30_2SquarePoincare.square_poincare hgC hdx hdy hfx hfy
    (show a < a+l by linarith) (show c < c+l by linarith) (by ring) hzero
  have h1 : ∫ z in meshSquare a c l, (f z)^2 = ∫ y in c..c+l, ∫ x in a..a+l, (g y x)^2 :=
    integral_meshSquare (hf.continuous.pow 2) a c hl.le
  have h2 : ∫ z in meshSquare a c l, (fderiv ℝ f z 1)^2 = ∫ y in c..c+l, ∫ x in a..a+l, (dx y x)^2 :=
    integral_meshSquare ((hfdC.clm_apply continuous_const).pow 2) a c hl.le
  have h3 : ∫ z in meshSquare a c l, (fderiv ℝ f z Complex.I)^2 = ∫ y in c..c+l, ∫ x in a..a+l, (dy y x)^2 :=
    integral_meshSquare ((hfdC.clm_apply continuous_const).pow 2) a c hl.le
  rw [← h1,← h2,← h3,show a+l-a = l by ring] at h
  have hsum : (∫ z in meshSquare a c l, (fderiv ℝ f z 1)^2) +
      (∫ z in meshSquare a c l, (fderiv ℝ f z Complex.I)^2) =
      ∫ z in meshSquare a c l, ‖fderiv ℝ f z‖^2 := by
    have hcompact : IsCompact (Complex.equivRealProdCLM.symm '' (Icc a (a+l) ×ˢ Icc c (c+l))) :=
      (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hsub : meshSquare a c l ⊆ Complex.equivRealProdCLM.symm '' (Icc a (a+l) ×ˢ Icc c (c+l)) := by
      intro z hz
      refine ⟨(z.re,z.im),?_ ,?_⟩
      · exact (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) hz
      · rw [Complex.equivRealProdCLM_symm_apply,Complex.re_add_im]
    have hi (w : ℂ) : IntegrableOn (fun z => (fderiv ℝ f z w)^2) (meshSquare a c l) :=
      (((hfdC.clm_apply continuous_const).pow 2).continuousOn.integrableOn_compact hcompact).mono_set hsub
    rw [← integral_add (hi 1) (hi Complex.I)]
    simp_rw [norm_sq_clm_complex]
  rw [hsum] at h
  exact h

end IGBlueprint.Lib.N30_2PlanarSquare
