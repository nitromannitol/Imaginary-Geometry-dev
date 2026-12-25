import MoT.S03S2AA
import MoT.S03S2AB

/-!
# 3.S2a (cells in cells) and 3.S2d (charts in the interior, marked fields under similarities)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2A
open MoT.Anc MoT.S03S2 MoT.Sk03

/-- **3.S2a, cells in cells.** A law dominated by zero boundary field plus continuous function on a disk is so on every smaller disk; a law
dominated by the mixed field plus continuous function on a half-disk is so on every smaller half-disk and on every disk inside it. -/
theorem n3_S2a : (∀ (z : ℂ) (r : ℝ) (μ : Measure (Fld (ballW z r))), DomGFF (ballW z r) μ → ∀ (z' : ℂ) (r' : ℝ), 0 < r' →
      Metric.closedBall z' r' ⊆ Metric.ball z r → DomGFF (ballW z' r') (μ.map (restrictField (ballW z' r')))) ∧
    (∀ (x r : ℝ) (μ : Measure (Fld (halfBallW x r))), DomMixed x r μ → ∀ x' r' : ℝ, 0 < r' →
      Metric.closedBall (x' : ℂ) r' ⊆ Metric.ball (x : ℂ) r →
        DomMixed x' r' (μ.map (restrictField (halfBallW x' r')))) ∧
    ∀ (x r : ℝ) (μ : Measure (Fld (halfBallW x r))), DomMixed x r μ → ∀ (z' : ℂ) (r' : ℝ), 0 < r' →
      Metric.closedBall z' r' ⊆ points (halfBallW x r) → DomGFF (ballW z' r') (μ.map (restrictField (ballW z' r'))) :=
  ⟨fun _ _ _ H _ _ _ h => dom_ball H (Metric.ball_subset_closedBall.trans h),
    fun _ _ _ H _ _ _ h => mixed_half H (Metric.ball_subset_closedBall.trans h),
    fun _ _ _ H _ _ _ h => mixed_inner H (Metric.ball_subset_closedBall.trans h)⟩

/-- **3.S2d, charts in the interior.** The class `LocGFF` is stable under conformal charts, and the class `MarkedGFF` of fields on the plane
with marked points under `z ↦ a z + b`. -/
theorem n3_S2d : ∀ (γ : ℝ),
    (∀ (U V : Window) (μ : Measure (Fld U)) (ψ : ℂ → ℂ), Conf ψ V U → LocGFF U μ → LocGFF V (μ.map (chg γ V ψ))) ∧
    ∀ (n : ℕ) (p : Fin n → ℂ) (μ : Measure PlaneField) (a b : ℂ), a ≠ 0 → MarkedGFF p μ →
      MarkedGFF (backMarks a b p) (μ.map (chg γ ⊤ (simil a b))) :=
  fun γ => ⟨fun _ _ _ _ hψ H => locGFF_chg γ hψ H, fun _ _ _ _ b ha H => marked_simil γ b ha H⟩

end MoT.S03S2A
