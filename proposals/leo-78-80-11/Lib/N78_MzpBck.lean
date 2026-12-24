import IGBlueprint.Lib.N78_MziWld

/-!
# Node 78.1, `cx_cond`: the law of the fields is at most the law of the trials

`Back F L₁ L₂`: a condition `F` on one field which puts the seeds on their sides and the two rays of the pockets into the Borel sets `L₁`, `L₂` (a set of pairs seed, ray).
`TrisL`: the trials whose two rays are in these sets. **`LawGe`**: for one pair of logarithms the law of (record, four curves) of the experiment on the fields with `F` is AT
MOST the law of `N78_Mxv.val` of these trials. It is the converse of `N78_Mzi.piece_lawB`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mof (Cnd)
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Msm (AeGiven)
open IGBlueprint.Lib.N78_Mzi (FCond FSet wallRay)

attribute [-instance] IGBlueprint.curveTopology

/-- **What the inequality asks of a condition on the field.** The sets depend on the near side `n`. -/
structure Back (F : FCond) (L₁ L₂ : Bool → Set (ℂ × Ray)) : Prop where
  meas : ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z₁ z₂ : ℂ), z₁ ∈ H → z₂ ∈ H → NullMeasurableSet {h | F p j n z₁ z₂ h} ((movingWord p j).field p.q)
  sides : ∀ (p : PairParameters) (j n : Bool) (z₁ z₂ : ℂ) (h : HField), F p j n z₁ z₂ h →
    (onRight (graphPath p.q (movingWord p j) h) z₁ ↔ n = true) ∧ (onRight (graphPath p.q (movingWord p j) h) z₂ ↔ n = false)
  holds : ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z₁ z₂ : ℂ), z₁ ∈ H → z₂ ∈ H → AeGiven p j fun X h =>
    ∀ (c₁ : (pocketOf X z₁).ofChord X) (c₂ : (pocketOf X z₂).ofChord X), Cnd n X z₁ → Cnd (!n) X z₂ → F p j n z₁ z₂ h →
      (pocketSeed X z₁, wallRay p.q 0 (movingWord p j) X z₁ c₁ h) ∈ L₁ n ∧ (pocketSeed X z₂, wallRay p.q (turn p j (flag j (!n))) (movingWord p j) X z₂ c₂ h) ∈ L₂ n

/-- The trials whose seeds have the logarithms `sm`, `sh` in one lens, and whose rays are in the two sets. -/
def TrisL (e : Exp) (j : Bool) (sm sh : ℂ) (L₁ L₂ : Bool → Set (ℂ × Ray)) : Set (DirectedPair × (Ray × Ray)) :=
  {z | z.1 ∈ Dom e j sm sh ∧ (chartSeed e z.1 (!j), rayOf z.2 (!j)) ∈ L₁ (near e j (!j)) ∧ (chartSeed e z.1 j, rayOf z.2 j) ∈ L₂ (near e j (!j))}

/-- **The law of the fields with `F` is at most the law of the trials with the two sets.** -/
def LawGe : Prop := ∀ (F : FCond) (L₁ L₂ : Bool → Set (ℂ × Ray)), (∀ n, MeasurableSet (L₁ n)) → (∀ n, MeasurableSet (L₂ n)) → Back F L₁ L₂ →
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ (e : Exp) (κ : Kernel DirectedPair (Ray × Ray)), IsMarkovKernel κ → (∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) →
  ∀ (j : Bool) (sm sh : ℂ), e.side false ≠ e.side true → (∀ i, e.seed i ≠ 0) → Complex.exp sm = e.seed (!j) → Complex.exp sh = e.seed j →
    NullMeasurableSet (TrisL e j sm sh L₁ L₂) (P ⊗ₘ κ) ∧
    ∀ Φ : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞, Measurable Φ →
      ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ h in FSet F p j (near e j (!j)) sm sh (pr x j), Φ (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∂(movingWord p j).field p.q ∂P ≤
        ∫⁻ z in TrisL e j sm sh L₁ L₂, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ)

end IGBlueprint.Lib.N78_Mzp
