import IGBlueprint.Lib.SemimartStop
import Mathlib.Analysis.Complex.OperatorNorm

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-! # Complex wrappers for the Itô family

For `F : (ι → ℝ) → ℂ` of class `C³` with `‖F‖, ‖DF‖, ‖D²F‖ ≤ C` and `D²F` `C`-Lipschitz, the
real and imaginary parts satisfy the same bounds (`bounds_comp` for any real-linear
`L : ℂ →L[ℝ] ℝ` of norm `≤ 1`). Hence the Itô processes of `Re F(X)` and `Im F(X)` are
martingales (`ItoData.martingale_itoProc_re`, `_im`), also when stopped
(`ItoData.martingale_itoProc_re_stop`, `_im_stop`). -/

namespace IGBlueprint.Lib.Semimart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bounds that the Itô theorems ask for. -/
structure ItoBounds (G : (ι → ℝ) → ℝ) (C : ℝ) : Prop where
  cd : ContDiff ℝ 3 G
  C_nonneg : 0 ≤ C
  b0 : ∀ x, |G x| ≤ C
  b1 : ∀ x, ‖fderiv ℝ G x‖ ≤ C
  b2 : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C
  lip : ∀ x y, ‖iteratedFDeriv ℝ 2 G x - iteratedFDeriv ℝ 2 G y‖ ≤ C * ‖x - y‖

/-- **Composition with a real-linear map of norm `≤ 1`.** -/
theorem bounds_comp {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ x, ‖F x‖ ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) : ItoBounds (fun x => L (F x)) C := by
  have hdF : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF2 : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hdF2 : Differentiable ℝ (fderiv ℝ F) := hF2.differentiable (by norm_num)
  have e1 : fderiv ℝ (fun x => L (F x)) = fun x => L.comp (fderiv ℝ F x) := by
    funext x
    exact (L.hasFDerivAt.comp x (hdF x).hasFDerivAt).fderiv
  set L2 := ContinuousLinearMap.compL ℝ (ι → ℝ) ℂ ℝ L with hL2
  have hL2n : ‖L2‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
    calc ‖L2 A‖ = ‖L.comp A‖ := rfl
      _ ≤ ‖L‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  have e2 : fderiv ℝ (fderiv ℝ (fun x => L (F x))) =
      fun x => L2.comp (fderiv ℝ (fderiv ℝ F) x) := by
    rw [e1]
    funext x
    exact (L2.hasFDerivAt.comp x (hdF2 x).hasFDerivAt).fderiv
  refine ⟨L.contDiff.comp hF, hC, fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · rw [← Real.norm_eq_abs]
    calc ‖L (F x)‖ ≤ ‖L‖ * ‖F x‖ := L.le_opNorm _
      _ ≤ 1 * C := mul_le_mul hL (hF0 x) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · rw [e1]
    calc ‖L.comp (fderiv ℝ F x)‖ ≤ ‖L‖ * ‖fderiv ℝ F x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * C := mul_le_mul hL (hD1 x) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · rw [e2]
    calc ‖L2.comp (fderiv ℝ (fderiv ℝ F) x)‖ ≤ ‖L2‖ * ‖fderiv ℝ (fderiv ℝ F) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * C := mul_le_mul hL2n (hD2 x) (by positivity) zero_le_one
      _ = C := one_mul C
  · have ex : ∀ z, iteratedFDeriv ℝ 2 (fun x => L (F x)) z =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 F z) := fun z =>
      L.iteratedFDeriv_comp_left hF.contDiffAt (by norm_num)
    rw [ex x, ex y]
    have hsub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 F x) -
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 F y) =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y) := by
      ext m; simp
    rw [hsub]
    calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * (C * ‖x - y‖) := mul_le_mul hL (hLip x y) (norm_nonneg _) zero_le_one
      _ = C * ‖x - y‖ := one_mul _

theorem bounds_re {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ x, ‖F x‖ ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖) :
    ItoBounds (fun x => (F x).re) C :=
  bounds_comp hF hC hF0 hD1 hD2 hLip Complex.reCLM Complex.reCLM_norm.le

theorem bounds_im {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ x, ‖F x‖ ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖) :
    ItoBounds (fun x => (F x).im) C :=
  bounds_comp hF hC hF0 hD1 hD2 hLip Complex.imCLM Complex.imCLM_norm.le

namespace ItoData

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

/-- Itô's formula for a function with `ItoBounds`. -/
theorem martingale_itoProc_of_bounds {G : (ι → ℝ) → ℝ} {C : ℝ} (hG : ItoBounds G C) :
    Martingale (itoProc G X b a) 𝓕 P :=
  h.martingale_itoProc hG.cd hG.C_nonneg hG.b0 hG.b1 hG.b2 hG.lip

/-- The same, stopped. -/
theorem martingale_itoProc_stop_of_bounds {G : (ι → ℝ) → ℝ} {C : ℝ} (hG : ItoBounds G C)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    Martingale (fun t ω => itoProc G X b a (min t (τ ω)) ω) 𝓕 P :=
  h.martingale_itoProc_stop hG.cd hG.C_nonneg hG.b0 hG.b1 hG.b2 hG.lip hτ

/-- **Complex Itô, real part.** -/
theorem martingale_itoProc_re {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ x, ‖F x‖ ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖) :
    Martingale (itoProc (fun x => (F x).re) X b a) 𝓕 P :=
  h.martingale_itoProc_of_bounds (bounds_re hF hC hF0 hD1 hD2 hLip)

/-- **Complex Itô, imaginary part.** -/
theorem martingale_itoProc_im {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ x, ‖F x‖ ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖) :
    Martingale (itoProc (fun x => (F x).im) X b a) 𝓕 P :=
  h.martingale_itoProc_of_bounds (bounds_im hF hC hF0 hD1 hD2 hLip)

theorem martingale_itoProc_re_stop {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ 3 F) {C : ℝ}
    (hC : 0 ≤ C) (hF0 : ∀ x, ‖F x‖ ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    Martingale (fun t ω => itoProc (fun x => (F x).re) X b a (min t (τ ω)) ω) 𝓕 P :=
  h.martingale_itoProc_stop_of_bounds (bounds_re hF hC hF0 hD1 hD2 hLip) hτ

theorem martingale_itoProc_im_stop {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ 3 F) {C : ℝ}
    (hC : 0 ≤ C) (hF0 : ∀ x, ‖F x‖ ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    Martingale (fun t ω => itoProc (fun x => (F x).im) X b a (min t (τ ω)) ω) 𝓕 P :=
  h.martingale_itoProc_stop_of_bounds (bounds_im hF hC hF0 hD1 hD2 hLip) hτ

end ItoData

end IGBlueprint.Lib.Semimart
