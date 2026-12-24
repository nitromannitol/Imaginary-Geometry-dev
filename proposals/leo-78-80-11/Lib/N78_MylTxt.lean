import IGBlueprint.Lib.N78_MufWrd
import IGBlueprint.Lib.N78_MxfTgt
import IGBlueprint.Lib.N78_MvtTxt
import IGBlueprint.Lib.N78_MtoFin
import IGBlueprint.Lib.N78_MxrDet

/-!
# Node 78.1, root of `cross_exists`: the texts which stay hypotheses

`CxSamePath` is the definition of the other group (`proposals/w1-decorlaw-root/DL78/CxSameDef.lean`, commit 2a13ed71, by w1), word for word; `CxHeld`, `CxSame`, `CxMass` are the texts of
`cx_held`, `cx_same`, `cx_mass` with all arguments bound. `targetChange`: the change of the target, from `terminal_law`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

section
variable (p : PairParameters) (j : Bool)

/-- `ψ` is the chart of the chamber `D`, seen in the chart `φ` (from `U` onto `H`) of the domain in which the field is
written. -/
def ChamberIn (I : AnnularCut) (D : Chamber) (φ : ℂ → ℂ) (U : Set ℂ) (ψ : ℂ → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ φ U ∧ InjOn φ U ∧ φ '' U = H ∧
    ∀ u ∈ H, ∃ z ∈ U, I.logPoint (value (D.chart (pt u))) = pt z ∧ ψ u = φ z

/-- **The same path**: a local set of a field with datum `Z` fixes the data, the held crossing, the prefix and the terminal chamber with its chart and word;
`T` is the flow line of the field of that chamber, and on success the rest of the moving crossing is `T`. -/
def CxSamePath (σ : Measure OuterTrial) : Prop :=
  ∃ (Ω X : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace X) (Q : Measure Ω) (_ : IsFiniteMeasure Q)
    (Z : Ω → X) (h : Ω → HField) (g : X → ℂ → ℝ) (A : X → Set ℂ) (ψ : X → ℂ → ℂ) (α : X → ℂ → ℝ) (v : X → Word)
    (Γ : X × HField → HField) (T : X × HField → Curve) (Λ : Set (X × Curve)) (W : X → AnnularCut × Curve)
    (Pr : X → Curve) (Fl : Kernel (AnnularCut × Curve) Curve)
    (D : X → Chamber) (dec : Word × HField → Curve)
    (φ : X → ℂ → ℂ) (U : X → Set ℂ),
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
        ChamberIn w.1 (D (Z ω)) (φ (Z ω)) (U (Z ω)) (ψ (Z ω))) ∧
      ∀ᵐ z ∂Q.map Z, ∀ k : HField, T (z, k) = ((dec (v z, k)).map (D z).chart).through (W z).1.oneEdge) ∧
    -- same path
    ∀ (E : Set ((AnnularCut × Curve) × Curve)) (B : Set Curve), MeasurableSet E → MeasurableSet B →
      σ {x | (cxW j x, cxPref p j x) ∈ E ∧ cxRest p j x ∈ B} =
        Q {ω | (W (Z ω), Pr (Z ω)) ∈ E ∧ T (Z ω, Γ (Z ω, h ω)) ∈ B ∧ (Z ω, T (Z ω, Γ (Z ω, h ω))) ∈ Λ}

end

/-- The text of `cx_held` (proved: `cxHeld` in `N78_MylHld`). -/
def CxHeld : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ J : Measure DirectedPair, J = P → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
      CxHeldOK p j (onSuccess (S.R δ u D))

/-- **Open.** The text of `cx_same`; from two smaller statements by `cxSame_of` in `N78_MylSam`. -/
def CxSame : Prop := LinesValuedOnce → ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ J : Measure DirectedPair, J = P → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
      TargetChange → CxHeldOK p j (onSuccess (S.R δ u D)) → CxTermOK p j (onSuccess (S.R δ u D)) → CxSplitOK p j (onSuccess (S.R δ u D)) →
    CxSamePath p j (onSuccess (S.R δ u D))

/-- The text of `cx_mass`. -/
def CxMass : Prop := LinesValuedOnce → ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ J : Measure DirectedPair, J = P → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
      TargetChange → CxHeldOK p j (onSuccess (S.R δ u D)) → CxTermOK p j (onSuccess (S.R δ u D)) → CxSplitOK p j (onSuccess (S.R δ u D)) →
    let ρs := (onSuccess (S.R δ u D)).map (cxW j)
    ∫⁻ w, ((cxTerm p j w).2 (cxLands j w))⁻¹ ∂ρs ≠ ⊤

theorem targetChange_of_terminalLaw
    (h : ∀ (p : PairParameters), p.good → ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool),
      (∃ A' : Curve, I.ordered (if second then (A, A') else (A', A))) →
      ∀ (D D' : Chamber), D ∈ I.disks A second → D' ∈ I.disks A second →
      (closure D.U ∩ I.oneEdge).Nonempty → (closure D'.U ∩ I.oneEdge).Nonempty → ∀ (w w' : Word),
      I.terminalWord p second A D w → I.terminalWord p second A D' w' →
      (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)
        = (inChart D'.chart (chordal p.q w')).map (fun B => B.through I.oneEdge)) :
    TargetChange := by
  intro p hp I hI A second hA D hD D' hD' hU _ e w w' hw hw'
  exact h p hp I hI A second hA D D' hD hD' e (hU ▸ e) w w' hw hw'

/-- **The change of the target.** -/
theorem targetChange : TargetChange := targetChange_of_terminalLaw terminal_law

end IGBlueprint.E3
