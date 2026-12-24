import IGBlueprint.Lib.N78_MxfTxt

/-!
# Node 78.1, `ChordStep`: the corrected texts

**`ChordStep` of `N78_MxfTxt` is false for `2 < κ`.** `TipChart` asks for ANY argument `a` of the derivative of the chart. With `a` also `a + 2π` is one.
This moves all heights of the word by `-2π χ`, and `2π χ = (4 - κ) λ`: the weight at `0-` falls by `4 - κ`, the weight at `0+` grows by `4 - κ`. `Word.ready` asks
only that the weights at `0` are above `-2`, so for `κ > 2` and a tip in the half plane both words are allowed, with the same chart. Their flow lines
have different laws, and `Λ (R h)` cannot be both.

**Correction.** `Opens w tip v`: at a tip in the half plane the word `v` has no weight at `0`, and at the start `pt 0` it has the weights of `w` at `0`. This fixes the branch.
`ChordStepB` has it as a hypothesis, `ReadStepB` gives it (from `terminalWord`: `w.cum s 0 = v.cum s 0`). All other words are unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxw
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- The word `v` of the rest at `tip` begins as the line does: without weights at an inner tip, with the weights of `w` at the start of the line. -/
def Opens (w : Word) (tip : Sph) (v : Word) : Prop := ∀ s, v.cum s 0 = if tip = pt 0 then w.cum s 0 else 0

/-- **Open** (law). `ChordStep` with the hypothesis `Opens`. -/
def ChordStepB : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g → ∀ E : Three → Set Sph, EdgeMeas E →
    let ν := (movingWord p j).field p.q
    let X := graphPath p.q (movingWord p j)
    let K := three p j σ zm zh Cn
    let R := record p j σ zm zh Cn S
    let A := {h | S.alive (E (K h)) (X h)}
    NullMeasurableSet A ν ∧ ∃ Λ : Kernel (Three × Curve) Curve, IsMarkovKernel Λ ∧
      Given (ν.restrict A) R (fun h => (S.rest (X h)).through (E (K h))) Λ ∧
      ∀ᵐ h ∂ν, h ∈ A → GoesOn zm (K h) → EdgeOK zm zh (K h) (E (K h)) → ∀ (F : SphereMap) (v : Word),
        TipChart p.q (recSet zm zh (R h)) (E (K h)) (g (R h)) (R h).2.finish F v → Opens (movingWord p j) (R h).2.finish v →
          Λ (R h) = flowTo p.q (E (K h)) F v

/-- **Open** (geometry). `ReadStep` with `Opens` for the word `v`. -/
def ReadStepB : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (D : ℝ) (j : Bool),
    ∃ G : Set (DirectedPair × (Ray × Ray)), Conull p P e G ∧ ∀ᵐ x ∂P, SameLens e j (pr x j) →
      let zm := pointAtSeed (pr x j) (e.seed (!j))
      let zh := pointAtSeed (pr x j) (e.seed j)
      let σ := e.side j
      let ν := (movingWord p j).field p.q
      let X := graphPath p.q (movingWord p j)
      ∀ Cn : HField → Curve, Continued' p j σ zm zh Cn →
        ∃ (κ : Three → ℕ) (E : Three → Set Sph) (St : ℕ → Stop), Measurable κ ∧ EdgeMeas E ∧ (∀ k, (St k).good) ∧
          ∀ g : ℕ → Three × Curve → ℂ → ℝ, (∀ k, RecValued p j σ zm zh Cn (St k) (g k)) →
            ∃ Ln : ℕ → Set ((Three × Curve) × Curve), (∀ k, MeasurableSet (Ln k)) ∧
              ∀ᵐ h ∂ν, ∀ x' γ, Witness p e δ u D j G x h x' γ → TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)) →
                let k := three p j σ zm zh Cn h
                let S := St (κ k)
                let r := record p j σ zm zh Cn S h
                S.alive (E k) (X h) ∧ GoesOn zm k ∧ EdgeOK zm zh k (E k) ∧ (r, (S.rest (X h)).through (E k)) ∈ Ln (κ k) ∧
                  ∃ (F : SphereMap) (v : Word), TipChart p.q (recSet zm zh r) (E k) (g (κ k) r) r.2.finish F v ∧
                    Opens (movingWord p j) r.2.finish v ∧
                    flowTo p.q (E k) F v (Prod.mk r ⁻¹' Ln (κ k)) ≤
                      (cxTerm p j (wOf e δ u D j x' γ)).2 (cxLands j (wOf e δ u D j x' γ))

end IGBlueprint.Lib.N78_Mxw
