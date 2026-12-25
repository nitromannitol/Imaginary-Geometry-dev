import IGBlueprint.Lib.PrintedP4CleanPair
import IGBlueprint.Lib.PrintedP4CleanRays
import IGBlueprint.Lib.PrintedP4NoRetrace

/-!
Theorem 1.9 of Imaginary Geometry IV for two lines of an ordinary field, both started inside the
domain: they stay together for as long as both go on, and neither runs back along itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.PrintedIV.Domain

namespace IGBlueprint.PrintedIV

theorem theorem_1_9_ordinary_stretches (k : ℝ)
    (b : Background) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray)
    (hf : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P, CleanPair (Passage.ray b.U (z 0) (γ x 0) k (θ 0))
      (Passage.ray b.U (z 1) (γ x 1) k (θ 1)) := by
  have hl := ordinary_noLeaving b z θ h γ hf
  obtain ⟨hk, hfits, -, -, hs⟩ := hf
  have hp : (Seed.flow k 0 0).good := IGBlueprint.Lib.PlaneTurn.flow_good hk
  have hr : ∀ i, ∀ᵐ x ∂P, NoRetrace (Passage.ray b.U (z i) (γ x i) k (θ i)) := fun i =>
    noRetrace_ray hp hk.2 hfits P (z i) (θ i) 0 h (fun x => γ x i) (hs i)
  filter_upwards [hl, hr 0, hr 1] with x l r0 r1
  exact ⟨l.1, l.2, r0, r1⟩

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.theorem_1_9_ordinary_stretches
