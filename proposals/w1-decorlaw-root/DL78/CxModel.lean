import DL78.CxSameDef
import IGBlueprint.Lib.N78_MvtTxt

/-! The one-field model of the success law (open): what is left of `cx_same` beside the closed `chamber_path`. By w1.

There is an experiment `P0` with a field `h` of the moving word, independent of `κ` (the held path and other noise), and
a local set of `h` with datum `Z`, which on an event `M` has a terminal chamber of the data and the held crossing as a
component, with that chamber's flow line values; `cr` reads the crossing from the flow line of `h`; and the success law of
(data, held, prefix, rest) is that of the data, the prefix and `cr` of the part of the flow line in the chamber.

Supplier: `OneField` (proved, group L: lines drawn from the lens fields given the two paths = lines of one field), with
`Source.auxiliaries` and the true marks (`ht`). No clause of `TrueData` speaks of a field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (j : Bool)

def CxModel (σ : Measure OuterTrial) : Prop :=
  ∃ (Ω X K : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace X) (_ : MeasurableSpace K)
    (P0 : Measure Ω) (_ : IsProbabilityMeasure P0) (κ : Ω → K) (h : Ω → HField) (ζ : K × HField → X) (ρ : X → K)
    (g : X → ℂ → ℝ) (A : X → Set ℂ) (ψ : X → ℂ → ℂ) (α : X → ℂ → ℝ) (v : X → Word) (χf : X → SphereMap)
    (Γ : X × HField → HField) (D : X → Chamber) (φ : X → ℂ → ℂ) (U : X → Set ℂ) (W : X → AnnularCut × Curve)
    (Pr : X → Curve) (T : X × HField → Curve) (cr : X × Curve → Curve) (Λ : Set (X × Curve)) (M : Set X)
    (dec : Word × HField → Curve),
    -- the field of the moving path and the local set
    (Measurable κ ∧ Measurable h ∧ Measurable ζ ∧ Measurable ρ ∧ (∀ ω, ρ (ζ (κ ω, h ω)) = κ ω) ∧
      P0.map (fun ω => (κ ω, h ω)) = (P0.map κ).prod ((movingWord p j).field p.q) ∧
      GreenGiven P0 (MeasurableSpace.comap (fun ω => ζ (κ ω, h ω)) inferInstance) h
        (fun ω => regular hWin (g (ζ (κ ω, h ω)))) (fun ω => A (ζ (κ ω, h ω)))) ∧
    -- measurable data
    (Measurable v ∧ Measurable Γ ∧ (Measurable fun x : X × Sph => χf x.1 x.2) ∧ Measurable W ∧ Measurable Pr ∧
      Measurable T ∧ MeasurableSet Λ ∧ MeasurableSet M ∧ Measurable dec ∧
      ∀ u : Word, u.ordered → FieldGraph p.q u (fun f => dec (u, f))) ∧
    -- the chart of the chamber
    ((∀ᵐ z ∂P0.map (fun ω => ζ (κ ω, h ω)), z ∈ M → (v z).ready ∧
        (∀ k : HField, Γ (z, k) = coordField hWin (ψ z) (α z) (chi p.q) k) ∧
        (∀ k : HField, T (z, k) = ((dec (v z, k)).map (D z).chart).through (W z).1.oneEdge) ∧
        AEMeasurable (fun c : Curve => c.map (D z).chart) (chordal p.q (v z)) ∧
        AEMeasurable (fun c : Curve => c.through (W z).1.oneEdge)
          ((chordal p.q (v z)).map (fun c => c.map (D z).chart))) ∧
      ∀ᵐ ω ∂P0, let z := ζ (κ ω, h ω)
        z ∈ M → ChamberChart p.q (A z) (g z) (ψ z) (α z) (v z) ∧ ContinuousOn (χf z) (closure half) ∧
          ∀ u ∈ H, χf z (pt u) = pt (ψ z u)) ∧
    -- the chamber is a terminal chamber of the data and the held crossing
    (∀ᵐ ω ∂P0, let z := ζ (κ ω, h ω)
      let w := W z
      z ∈ M → D z ∈ w.1.disks w.2 (!j) ∧ (closure (D z).U ∩ w.1.oneEdge).Nonempty ∧
        w.1.terminalWord p (!j) w.2 (D z) (v z) ∧ ChamberIn w.1 (D z) (φ z) (U z) (ψ z)) ∧
    -- the flow line in the chamber, and the crossing read from it
    (∀ᵐ ω ∂P0, let z := ζ (κ ω, h ω)
      let Y := graphPath p.q (movingWord p j) (h ω)
      let R := Y.after (Y.through {χf z (pt 0)})
      let C := R.through {χf z pole}
      let G := (dec (v z, Γ (z, h ω))).map (χf z)
      z ∈ M → χf z (pt 0) ∈ Y.trace ∧ χf z pole ∈ R.trace ∧
        Disjoint (Y.through {χf z (pt 0)}).trace (pt '' (ψ z '' H)) ∧ C.trace ⊆ χf z '' closure half ∧
        (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, C.run t ∈ pt '' (ψ z '' H)) ∧
        cr (z, G) = T (z, Γ (z, h ω))) ∧
    -- landing
    (∀ᵐ z ∂P0.map (fun ω => ζ (κ ω, h ω)), z ∈ M → {c | (z, c) ∈ Λ} =ᵐ[(inChart (D z).chart
      (chordal p.q (v z))).map (fun B => B.through (W z).1.oneEdge)] cxLands j (W z)) ∧
    -- the law
    (P0.restrict {ω | ζ (κ ω, h ω) ∈ M}).map (fun ω => W (ζ (κ ω, h ω))) ≪ σ.map (cxW j) ∧
    ∀ (E : Set ((AnnularCut × Curve) × Curve)) (B : Set Curve), MeasurableSet E → MeasurableSet B →
      σ {x | (cxW j x, cxPref p j x) ∈ E ∧ cxRest p j x ∈ B} =
        P0 {ω | let z := ζ (κ ω, h ω)
          let Y := graphPath p.q (movingWord p j) (h ω)
          let C := cr (z, (Y.after (Y.through {χf z (pt 0)})).through {χf z pole})
          z ∈ M ∧ (W z, Pr z) ∈ E ∧ C ∈ B ∧ (z, C) ∈ Λ}

variable (P : Measure DirectedPair)

theorem cx_model (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (δ : Decor) (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D)))
    (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    CxModel p j (onSuccess (S.R δ u D)) := by
  sorry

end IGBlueprint.E3
