import IGBlueprint.Lib.N11_4TrimGateStmt

/-!
# Node 11.4: what the near stretch of the alternative chord needs of the gates
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The gates stay within the levels `14L` of the first end, and they meet each flank only before its first visit of the level `20L`.  A hypothesis
beside `TrimGateAt`, on the same gates: the near stretch of the alternative chord needs it. -/
structure GateNear (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Prop where
  low : ∀ i, phys (x.key J₀ J₁ κ) i '' withRails ⊆ J₀.e.near (x.D₀ - 14 * J₀.L)
  early : ∀ i t, phys (x.key J₀ J₁ κ) i '' withRails ∩ (x.c t).trace ⊆
    dilation (Real.exp (J₀.e.sign * J₀.deep x.D₀)) '' (J₀.nearArc (J₀.deep x.D₀) (x.c t)).trace

/-- Each gate joins the moved crossing of the first box to a trimmed flank, and the two gates belong to the two sides. -/
def GateFoot (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Prop :=
  ∃ s : Fin 2 → Side, Function.Injective s ∧ ∀ i, ∃ y ∈ ({0, 1} : Set ℝ),
    phys (x.key J₀ J₁ κ) i ⟨0, y⟩ ∈ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace ∧
    phys (x.key J₀ J₁ κ) i ⟨0, 1 - y⟩ ∈ ((trim J₀ J₁ κ x).2.1 (s i)).trace

/-- The form used for the far side. -/
theorem GateFoot.foot {J₀ J₁ : Junction} {κ : Shape} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {x : MidChord}
    (h : GateFoot J₀ J₁ κ phys x) (i : Fin 2) : ∃ y ∈ ({0, 1} : Set ℝ),
    phys (x.key J₀ J₁ κ) i ⟨0, y⟩ ∈ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨y, hy, h, _⟩ := h i
  exact ⟨y, hy, h⟩

end IGBlueprint.Lib.N11_4
