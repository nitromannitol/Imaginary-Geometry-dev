import DL78.CxWords
import DL78.CxMarkov
import IGBlueprint.Lib.N78_MvtTxt

/-! Part (b) of `cx_cond` (open): the same path. By w1.

There is a local set of a field, with datum `Z`, which fixes the data, the held crossing and the prefix (`W`, `Pr`) and
the chart and word `v` of the terminal chamber, and there is a curve `T` read from the field of that chamber, such that: the chamber, its chart `ψ`, its word `v` and `T`
are those of the terminal chamber of `cxTerm` (`T` the flow line of the pulled field, decoded by one measurable `dec`);
the law of `T` is the terminal law `F` of `cxTerm`; and on success the rest of the moving crossing is `T`, success being
the landing `Λ` of `T` once the data are those of the law `Q`. Meant: `Q` is the experiment before the tests which
concern the rest of the moving crossing; `h` the field of the lens of the held path (lines: `LinesValuedOnce`); `T` the
flow line of the pulled field, in the chart of the chamber, up to the far edge. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (j : Bool)

def CxSamePath (σ : Measure OuterTrial) : Prop :=
  ∃ (Ω X : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace X) (Q : Measure Ω) (_ : IsFiniteMeasure Q)
    (Z : Ω → X) (h : Ω → HField) (g : X → ℂ → ℝ) (A : X → Set ℂ) (ψ : X → ℂ → ℂ) (α : X → ℂ → ℝ) (v : X → Word)
    (Γ : X × HField → HField) (T : X × HField → Curve) (Λ : Set (X × Curve)) (W : X → AnnularCut × Curve)
    (Pr : X → Curve) (Fl : Kernel (AnnularCut × Curve) Curve)
    (D : X → Chamber) (dec : Word × HField → Curve),
    -- the local set
    (Measurable Z ∧ AEMeasurable h Q ∧
      GreenGiven Q (MeasurableSpace.comap Z inferInstance) h (fun ω => regular hWin (g (Z ω)))
        (fun ω => A (Z ω))) ∧
    -- the chamber
    (Measurable Γ ∧ AEMeasurable (fun z => (v z).field p.q) (Q.map Z) ∧
      (∀ᵐ ω ∂Q, ChamberChart p.q (A (Z ω)) (g (Z ω)) (ψ (Z ω)) (α (Z ω)) (v (Z ω))) ∧
      ∀ᵐ z ∂Q.map Z, ∀ k : HField, Γ (z, k) = coordField hWin (ψ z) (α z) (chi p.q) k) ∧
    -- the path in the chamber
    (Measurable T ∧ MeasurableSet Λ ∧ Measurable W ∧ Measurable Pr ∧ IsFiniteKernel Fl ∧
      (∀ᵐ ω ∂Q, ((v (Z ω)).field p.q).map (fun G => T (Z ω, G)) = (cxTerm p j (W (Z ω))).2 ∧
        {c | (Z ω, c) ∈ Λ} =ᵐ[(cxTerm p j (W (Z ω))).2] cxLands j (W (Z ω))) ∧
      ∀ᵐ w ∂Q.map (fun ω => W (Z ω)), Fl w = ((cxTerm p j w).2).restrict (cxLands j w)) ∧
    -- the chamber, chart, word and curve are those of the terminal chamber of the data and the held crossing
    (Measurable dec ∧ (∀ u : Word, u.ordered → FieldGraph p.q u (fun f => dec (u, f))) ∧
      (∀ᵐ ω ∂Q, let w := W (Z ω)
        D (Z ω) ∈ w.1.disks w.2 (!j) ∧ (closure (D (Z ω)).U ∩ w.1.oneEdge).Nonempty ∧
        (cxTerm p j w).1 = (D (Z ω)).enter ∧ w.1.terminalWord p (!j) w.2 (D (Z ω)) (v (Z ω)) ∧
        (cxTerm p j w).2 = (inChart (D (Z ω)).chart (chordal p.q (v (Z ω)))).map (fun B => B.through w.1.oneEdge) ∧
        ∀ u ∈ H, pt (ψ (Z ω) u) = w.1.logPoint (value ((D (Z ω)).chart (pt u)))) ∧
      ∀ᵐ z ∂Q.map Z, ∀ k : HField, T (z, k) = ((dec (v z, k)).map (D z).chart).through (W z).1.oneEdge) ∧
    -- same path
    ∀ (E : Set ((AnnularCut × Curve) × Curve)) (B : Set Curve), MeasurableSet E → MeasurableSet B →
      σ {x | (cxW j x, cxPref p j x) ∈ E ∧ cxRest p j x ∈ B} =
        Q {ω | (W (Z ω), Pr (Z ω)) ∈ E ∧ T (Z ω, Γ (Z ω, h ω)) ∈ B ∧ (Z ω, T (Z ω, Γ (Z ω, h ω))) ∈ Λ}

variable (P : Measure DirectedPair)

theorem cx_same (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    CxSamePath p j (onSuccess (S.R δ u D)) := by
  sorry

end IGBlueprint.E3
