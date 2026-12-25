import MoT.S11ZAE
import MoT.S11ZA2

/-!
# Pieces 11.Za1 and 11.Za3: the zoom at real roots

`zoom_borel` and all of
`S11ZAA` to `S11ZAE` use nothing open. With the three clauses of 11.Za2 as hypotheses the same theorem is
`roots_of_model` in `S11ZAE.lean`, and this uses nothing open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA

open Anc

/-- **11.Za1: the zooms are Borel functions** of the gauge radius, the height and the field together, and so is the field seen from a real
point. Text `13-roots.tex` 10 to 28. -/
theorem zoom_borel {γ : ℝ} (_ : γ ∈ Ioo 0 2) (s : Side) :
    (Measurable fun q : ℝ × ℝ × HField => zoomScale γ (.len s) q.1 q.2.1 q.2.2) ∧
    (Measurable fun q : ℝ × ℝ × HField => zoom γ (.len s) q.1 q.2.1 q.2.2) ∧
    Measurable fun q : ℝ × HField => atRoot γ q.1 q.2 :=
  ⟨measurable_zoomScale s, measurable_zoom s, measurable_atRoot⟩

/-- **11.Za3: the zoom at finitely many roots.** The joint law near the roots is absolutely continuous with respect to the product of the
models; the zooms at a fixed height `b → ∞` tend in total variation to independent wedges. Text `13-roots.tex` 30 to 102. -/
theorem zoom_roots {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : ι → Ω → HField} (hm : ∀ i, AEMeasurable (h i) P) {θ : ι → ℝ} (hθ : ∀ i, θ i < Q γ)
    (s : ι → Side) {r : ℝ} (hr : 0 < r)
    (hac : P.map (fun ω i => near r (h i ω)) ≪ Measure.pi fun i => (modelH (θ i)).map (near r)) :
    ∀ R > 0,
      Tendsto (fun b => tvDist (P.map fun ω i => near R (zoom γ (.len (s i)) r b (h i ω)))
        (Measure.pi fun i => (unitWedge γ (γ ^ 2 + 2 - γ * θ i) (.len (s i))).map (near R))) atTop (𝓝 0) :=
  roots_of_model hm hr (fun i => (S11ZA2.zoom_model hγ (hθ i) (s i) hr).1) (fun i => (S11ZA2.zoom_model hγ (hθ i) (s i) hr).2.1)
    (fun i => (S11ZA2.zoom_model hγ (hθ i) (s i) hr).2.2) hac

end MoT.S11ZA
