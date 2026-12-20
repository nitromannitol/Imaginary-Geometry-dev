import IGBlueprint.Lib.ChartAC
import Mathlib.Analysis.Calculus.DSlope

/-! Composition with a moving chart on a compact real rectangle.
The spatial divided difference is evaluated across the two positions
at the later time. Its continuity suffices even if the positions coincide. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem ac_time_path {v : ℝ → ℝ} {a b : ℝ} (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => (t,v t)) a b := by
  have h₁ : AbsolutelyContinuousOnInterval (fun t : ℝ => (t,(0 : ℝ))) a b :=
    (LipschitzWith.prodMk_right (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have h₂ : AbsolutelyContinuousOnInterval (fun t : ℝ => ((0 : ℝ),v t)) a b :=
    (LipschitzWith.prodMk_left (0 : ℝ)).comp_absolutelyContinuousOnInterval hv
  have he : (fun t : ℝ => (t,v t)) =
      (fun t : ℝ => (t,(0 : ℝ))) + (fun t : ℝ => ((0 : ℝ),v t)) := by
    funext t
    change (t,v t) = (t+0,0+v t)
    simp
  rw [he]
  exact h₁.add h₂

theorem moving_real_deriv {f : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {t b d l : ℝ} (ht : HasDerivAt (fun u => f u (v t)) b t)
    (hv : HasDerivAt v d t) (A : ℝ → ℝ)
    (hA : Tendsto A (𝓝 t) (𝓝 l))
    (he : ∀ u, f u (v u) - f u (v t) = (v u - v t) * A u) :
    HasDerivAt (fun u => f u (v u)) (b + l * d) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (ht.tendsto_slope.add ((hA.mono_left nhdsWithin_le_nhds).mul
    hv.tendsto_slope)).congr' (Eventually.of_forall fun u => ?_)
  simp only [slope_def_field]
  rw [show f u (v u) = (v u - v t) * A u + f u (v t) from sub_eq_iff_eq_add.mp (he u)]
  ring

theorem integrate_real_velocity {T : ℝ} (hT : 0 ≤ T) {x g : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → HasDerivAt x (g t) t) :
    IntervalIntegrable g volume 0 T ∧
      ∀ t ∈ Icc 0 T, x t = x 0 + ∫ u in (0 : ℝ)..t, g u := by
  have he : ∀ᵐ t : ℝ, t ∈ uIcc 0 T → deriv x t = g t :=
    ChartAC.ae_mem_Ioo hT (hd.mono fun t ht hi => (ht hi).deriv)
  constructor
  · refine hx.intervalIntegrable_deriv.congr_ae ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2
      (he.mono fun _ h ht => h (uIoc_subset_uIcc ht))
  · intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1,uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    have heq : (∫ u in (0 : ℝ)..t, deriv x u) = ∫ u in (0 : ℝ)..t, g u :=
      intervalIntegral.integral_congr_ae (he.mono fun _ h hu => h (hsub (uIoc_subset_uIcc hu)))
    rw [← heq,(hx.mono hsub).integral_deriv_eq_sub]
    ring

end IGBlueprint.Lib.N4_1
