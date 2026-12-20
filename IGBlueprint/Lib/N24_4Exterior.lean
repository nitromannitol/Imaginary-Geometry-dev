import IGBlueprint.Lib.N24_4Lift
import IGBlueprint.Lib.N29_1ExteriorScale

/-! Comparing the regular representatives before a point leaves the exterior. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_4
open N21_3

variable {e : PlaneRay} (he : e.generated) (d : ℝ)
include he

theorem scale_chart (s : ℝ) (w : ℂ) :
    (Real.exp d : ℂ) * chart ((e.viewedAt d).inv s) w =
      chart (e.inv (s+d)) w := by
  unfold chart
  rw [N24_5Scale.inv_viewedAt d he, Function.comp_apply, N24_5Scale.value_dilation,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

theorem exterior_view (s : ℝ) (z : ℂ) :
    z ∈ (e.viewedAt d).exterior s ↔ (Real.exp d : ℂ)*z ∈ e.exterior (s+d) := by
  rw [← exterior_eq (N24_5Scale.atTip_viewedAt d he s).1,
    ← exterior_eq (N24_5Ray.atTip_of_generated he (s+d)).1]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,(scale_chart he d s w).symm⟩
  · rintro ⟨w,hw,hwz⟩
    refine ⟨w,hw,mul_left_cancel₀ (show (Real.exp d : ℂ) ≠ 0 by simp) ?_⟩
    rw [scale_chart he d,hwz]

theorem exterior_mean (p : Seed) :
    ∃ n : ℤ, ∀ s, ∀ z ∈ (e.viewedAt d).exterior s,
      (e.viewedAt d).extMean p s z =
        e.extMean p (s+d) ((Real.exp d : ℂ)*z) - p.b*d + n*p.r := by
  obtain ⟨n,hn⟩ := lifted_period p e d
  refine ⟨n,fun s z hz => ?_⟩
  have h₁ := (N24_5Scale.atTip_viewedAt d he s).1
  have h₂ := (N24_5Ray.atTip_of_generated he (s+d)).1
  rw [← exterior_eq h₁] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  have ht : (e.viewedAt d).chartTerm p s (chart ((e.viewedAt d).inv s) w) =
      e.chartTerm p (s+d) (chart (e.inv (s+d)) w) - p.b*d :=
    N29_1.chartTerm_viewedAt he p s d hw
  unfold PlaneRay.extMean
  rw [scale_chart he d, jCoord_chart h₁ hw, jCoord_chart h₂ hw, ht, hn]
  ring

end IGBlueprint.Lib.N24_4
