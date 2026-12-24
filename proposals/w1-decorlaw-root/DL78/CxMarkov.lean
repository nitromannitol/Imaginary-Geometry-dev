import IGBlueprint.Lib.N78_1FinWrdB

/-! Part (c) of `cx_cond` (open): the Markov property of the field at a local set, read in one chamber. By w1.

Nothing of the experiment. `h` is a field on the half plane and `Z` the datum of a local set: given `Z`, `h` has the
harmonic part `g (Z ω)` and the Dirichlet variance of the open set `A (Z ω)`. In one component of `A`, with a conformal
map `ψ` from the half plane, the pulled field `h ∘ ψ - χ arg ψ'` has, given `Z`, the law of the field of the word `v`
whose heights are the boundary values of `g ∘ ψ - χ arg ψ'`. The word may have force points (a chamber which is not
complete). `Γ` is a jointly measurable form of the pull, equal to it for every field at almost every datum (with the
equality only along `h` the statement is false: igx-s1).

Supplier: `GreenGiven` for the tests `φ ∘ ψ⁻¹ |(ψ⁻¹)'|²` (a freezing argument, the test depends on `Z`), the Green
function of a component, `QuantumZipper.zeroGFFTestCov_conformal`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint

/-- The chamber `ψ '' H` of `A` in the chart `ψ`, with the harmonic function `g` of the field off the local set: its
boundary values, pulled back with the turning of the chart, are those of the word `v`. -/
def ChamberChart (q : ℝ) (A : Set ℂ) (g : ℂ → ℝ) (ψ : ℂ → ℂ) (α : ℂ → ℝ) (v : Word) : Prop :=
  IsOpen A ∧ A ⊆ H ∧ (∃ u ∈ A, ψ '' H = connectedComponentIn A u) ∧ DifferentiableOn ℂ ψ H ∧ InjOn ψ H ∧
    Lift H ψ α ∧ v.ordered ∧ (∀ φ : HTest, regular hWin g φ = ∫ u, g u * φ u) ∧
    ∀ u ∈ H, g (ψ u) - chi q * α u = v.mean q u

theorem chamber_markov {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (Q : Measure Ω) [IsFiniteMeasure Q]
    (q : ℝ) (hq : 0 < q) (Z : Ω → X) (hZ : Measurable Z) (h : Ω → HField) (hh : AEMeasurable h Q)
    (g : X → ℂ → ℝ) (A : X → Set ℂ)
    (hM : GreenGiven Q (MeasurableSpace.comap Z inferInstance) h (fun ω => regular hWin (g (Z ω)))
      (fun ω => A (Z ω)))
    (ψ : X → ℂ → ℂ) (α : X → ℂ → ℝ) (v : X → Word) (Γ : X × HField → HField) (hΓ : Measurable Γ)
    (hK : AEMeasurable (fun z => (v z).field q) (Q.map Z))
    (hc : ∀ᵐ ω ∂Q, ChamberChart q (A (Z ω)) (g (Z ω)) (ψ (Z ω)) (α (Z ω)) (v (Z ω)))
    (hΓe : ∀ᵐ z ∂Q.map Z, ∀ k : HField, Γ (z, k) = coordField hWin (ψ z) (α z) (chi q) k) :
    Given Q Z (fun ω => Γ (Z ω, h ω)) (fun z => (v z).field q) := by
  sorry

end IGBlueprint.E3
