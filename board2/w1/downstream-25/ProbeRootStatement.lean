import IGBlueprint.S25Interior

set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint IGBlueprint.Lib.N25_6

-- Run only after the advisor-approved Q012 source has actually been
-- merged and the root proof has been installed at safe idle.
theorem local_aimed_exact (k : ℝ) (z : ℂ) (γ : Ray) (x s : ℝ)
    (F : SphereMap) (α : ℂ → ℝ) :
    RayAimedData k z γ x s F α ↔ Aimed k z γ x s F α := Iff.rfl

theorem local_fresh_exact (z : ℂ) (s : ℝ) (γ : Ray) :
    terminalFresh z s γ ↔ Ray.fresh hWin z γ s := Iff.rfl

theorem local_lands_exact (z : ℂ) (x : ℝ) (γ : Ray) :
    terminalLands z x γ ↔ Ray.lands hWin z γ (realPt x) := Iff.rfl

#print axioms local_aimed_exact
#print axioms local_fresh_exact
#print axioms local_lands_exact
#print axioms n25_6
