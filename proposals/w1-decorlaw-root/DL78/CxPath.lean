import DL78.CxMarkov

/-! Same path in a chamber (open): the closed statement under `cx_same`. By w1. No experiment in it.

A field `h` with the word `w`, independent of `κ` (the held path and any other noise), its flow line `Y`. A local set of
`h` with datum `ζ (κ, h)`, which fixes `κ`; one component of its complement is `ψ '' H`, with flow line boundary values:
in the chart, those of the word `v`. `χf` is the chart on the sphere: `χf (pt 0)` is where `Y` enters the chamber and
`χf pole` where it leaves. Suppose that `Y` avoids the chamber before the entry, and that from the entry to the exit it
stays in the closed chamber and is in the open chamber at a dense set of times. Then that part of `Y` is the flow line of
the pulled field, drawn in the chart. All this on an event `M` of the datum. The decoder `dec` is one measurable map of
(word, field) (`exists_measurable_fieldGraph`): a choice per word would not give an a.e. statement. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib
attribute [-instance] IGBlueprint.curveTopology

theorem chamber_path {Ω X K : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (q : ℝ) (hq : 0 < q) (hq4 : q < 4) (w : Word) (hw : w.ready)
    (κ : Ω → K) (h : Ω → HField) (hκ : Measurable κ) (hh : Measurable h)
    (hlaw : Q.map (fun ω => (κ ω, h ω)) = (Q.map κ).prod (w.field q))
    (ζ : K × HField → X) (hζ : Measurable ζ) (ρ : X → K) (hρm : Measurable ρ) (hρ : ∀ ω, ρ (ζ (κ ω, h ω)) = κ ω)
    (g : X → ℂ → ℝ) (A : X → Set ℂ)
    (hM : GreenGiven Q (MeasurableSpace.comap (fun ω => ζ (κ ω, h ω)) inferInstance) h
      (fun ω => regular hWin (g (ζ (κ ω, h ω)))) (fun ω => A (ζ (κ ω, h ω))))
    (ψ : X → ℂ → ℂ) (α : X → ℂ → ℝ) (v : X → Word) (χf : X → SphereMap) (Γ : X × HField → HField)
    (hΓ : Measurable Γ) (hv : Measurable v) (hχ : Measurable fun x : X × Sph => χf x.1 x.2)
    (dec : Word × HField → Curve) (hdec : Measurable dec)
    (hgr : ∀ u : Word, u.ordered → FieldGraph q u (fun f => dec (u, f)))
    (M : Set X) (hMm : MeasurableSet M)
    (hΓe : ∀ᵐ z ∂Q.map (fun ω => ζ (κ ω, h ω)), z ∈ M →
      ∀ k : HField, Γ (z, k) = coordField hWin (ψ z) (α z) (chi q) k)
    (hc : ∀ᵐ ω ∂Q, let z := ζ (κ ω, h ω)
      z ∈ M → ChamberChart q (A z) (g z) (ψ z) (α z) (v z) ∧ (v z).ready ∧ ContinuousOn (χf z) (closure half) ∧
        ∀ u ∈ H, χf z (pt u) = pt (ψ z u))
    (hr : ∀ᵐ ω ∂Q, let z := ζ (κ ω, h ω)
      let Y := graphPath q w (h ω)
      let R := Y.after (Y.through {χf z (pt 0)})
      let C := R.through {χf z pole}
      z ∈ M → χf z (pt 0) ∈ Y.trace ∧ χf z pole ∈ R.trace ∧
        Disjoint (Y.through {χf z (pt 0)}).trace (pt '' (ψ z '' H)) ∧ C.trace ⊆ χf z '' closure half ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, C.run t ∈ pt '' (ψ z '' H)) :
    ∀ᵐ ω ∂Q, let z := ζ (κ ω, h ω)
      let Y := graphPath q w (h ω)
      z ∈ M → (Y.after (Y.through {χf z (pt 0)})).through {χf z pole} = (dec (v z, Γ (z, h ω))).map (χf z) := by
  sorry

end IGBlueprint.E3
