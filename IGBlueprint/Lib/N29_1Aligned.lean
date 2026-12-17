import IGBlueprint.Lib.BankTest
import IGBlueprint.RayFamilies

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- One aligned lift cannot have the same bank reading under two distinct additive constants.
The hypothesis records constant-shift covariance for the two chart changes in `aligned`. -/
theorem eq_zero_of_aligned_shift {e : PlaneRay} {p : Seed} {H : PlaneField} {d : ℝ}
    (hchart : ∀ o : Opening, o.a = e.lifted p.ρ 0 → o.valid →
      pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b)
          (pullAdd punctured (localCoord (e.inv 0)) (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z))
            (shift H d)) =
        shift (pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b)
          (pullAdd punctured (localCoord (e.inv 0)) (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z)) H)) d)
    (h₀ : e.aligned p H) (h₁ : e.aligned p (shift H d)) : d = 0 := by
  obtain ⟨⟨o, ho, hv, hu⟩, hread⟩ := h₀
  have hread₀ := hread o ho hv hu
  have hread₁ := h₁.2 o ho hv hu
  rw [hchart o ho hv] at hread₁
  exact BankTest.reads_shift hv hread₀ hread₁

end IGBlueprint.Lib.N29_1
