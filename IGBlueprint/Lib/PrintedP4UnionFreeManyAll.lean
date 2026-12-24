import IGBlueprint.Lib.PrintedP4UnionFreeMany
import IGBlueprint.Lib.PrintedP4UnionLine
import IGBlueprint.Lib.PrintedP4UnionRay

/-!
# The interior line at its free tip, among several flow lines: the theorem

`union_free_tip_germ_many_of_reads` with its two inputs discharged by `line_read` and `ray_read`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-- **An interior line leaves a free tip as the flow line of the field**, among several flow lines:
at the tip of the last stop of the line `i`, off the traces of all the other lines. -/
theorem union_free_tip_germ_many (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hord : AdaptedStops P η ζ z γ k θ ξ σ ρ)
    (hmono : ∀ j l : Fin N, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, ρ j ω ≤ ρ l ω)
    (j : Fin N) (i : Fin q) (hj : ξ j = .inr i) (hlast : ∀ l : Fin N, j < l → ξ l ≠ .inr i) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ otherSeen η z γ k θ ξ σ ρ i ω →
        tipGerm (z i) (γ i ω) k (θ i) (h ω) (otherSeen η z γ k θ ξ σ ρ i ω)
          (manyRest η z γ k θ ξ σ ρ ω) (ρ j ω) := by
  have hz : ∀ i, z i ∈ QuantumZipper.H := fun i => (hγ i).1
  exact union_free_tip_germ_many_of_reads P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ
    hord hmono j i hj hlast
    (fun i u₀ hu₀ U hUH G hGm hd =>
      line_read P k (x i) (φ i) hk b hb h hh (η i) (ζ i) (hη i) u₀ hu₀ U hUH G hGm hd)
    (fun i u₀ W hW G hd =>
      ray_read P k (θ i) hk b hb h hlaw u₀ (z i) (γ i) (hγ i) W (hz i) hW G hd)

end IGBlueprint.PrintedIV
