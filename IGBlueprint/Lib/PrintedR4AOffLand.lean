import IGBlueprint.Lib.PrintedR4AOffSample
import IGBlueprint.Lib.N43_3FinVerB
/-! # The ray from the singularity lands, from the end of the lines of the maximal law -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.PrintedIV.R4A

namespace IGBlueprint.R4AOff

/-- Almost every line of the canonical maximal law from an interior point of the half plane lands at one point of the
sphere other than its start. -/
def RayEndsAll : Prop :=
  ∀ (k α β : ℝ) (z : ℂ) (st : Steps), flowing k → -chi k < α → 0 < z.im → st.valid →
    ∀ᵐ y ∂maximal (Seed.flow k α β) (around hWin z)
        (fun w => st.mean (w + z) + (-α * ((w + z) - conj z).arg + β * Real.log ‖(w + z) - conj z‖)),
      ∃ w : Sph, w ≠ pt z ∧ Ray.lands hWin z y.1 w

/-- The ray from the singularity lands in every sample, for every boundary data and every angle. The constant which the
angle adds to the field goes into the boundary data. -/
theorem raysLand_of_ends (hE : RayEndsAll) (k α : ℝ) (hk : flowing k) (hα : -chi k < α) :
    ∀ (β θ : ℝ) (z : ℂ) (b : Steps), 0 < z.im → b.valid →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField) (γ : Ω → Ray),
        HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
        RaySample (.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ h γ →
        ∀ᵐ ω ∂P, ∃ w : Sph, w ≠ pt z ∧ Ray.lands hWin z (γ ω) w := by
  intro β θ z b hz hb Ω _ P _ h γ _ hs
  obtain ⟨-, -, hs'⟩ := hs
  set p : Seed := .flow k α β with hp
  have ht : (hWin : Window) ≠ ⊤ := IGBlueprint.Lib.N25_6Fin.hWin_ne_top
  have hl : HasLawOn P (fun x => (γ x, moveField (around hWin z) z (θ * p.σ) (h x)))
      (maximal p (around hWin z) (fun w => mirrorMean b α β z (w + z) + θ * p.σ)) := (ite_eq_right ht ▸ hs' :)
  have hb' := IGBlueprint.Lib.N43_3Fin.valid_height hb (θ * chi k)
  have e : maximal p (around hWin z)
        (fun w => (b.withHeight (θ * chi k)).mean (w + z) + mirrorPart α β z (w + z)) =
      maximal p (around hWin z) (fun w => mirrorMean b α β z (w + z) + θ * p.σ) := by
    refine IGBlueprint.Lib.N43_3Fin.maximal_congr fun w hw => ?_
    rw [IGBlueprint.Lib.N43_3Fin.mean_height hb (θ * chi k) (IGBlueprint.Lib.N25_1Fin.mem_around.1 hw)]
    change b.mean (w + z) + θ * chi k + mirrorPart α β z (w + z) =
      b.mean (w + z) + mirrorPart α β z (w + z) + θ * chi k
    ring
  have h1 := hE k α β z (b.withHeight (θ * chi k)) hk hα hz hb'
  change ∀ᵐ y ∂maximal p (around hWin z)
    (fun w => (b.withHeight (θ * chi k)).mean (w + z) + mirrorPart α β z (w + z)), _ at h1
  rw [e, ← hl.2] at h1
  exact ae_of_ae_map hl.1 h1

end IGBlueprint.R4AOff

#print axioms IGBlueprint.R4AOff.raysLand_of_ends
