import IGBlueprint.Lib.N78_MkvTxt
import IGBlueprint.Lib.N5_2FinK
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Node 78.1: the words of `success_merged` and the one-field step

`LandsGapZero`, `expMerged`, `fieldMerged`: the words of the other group (`QScratch/E4Cross.lean`, section 2), text and names unchanged. `SuccessMerged`: the text of
`success_merged` as a proposition. `MergeStep`: the same for one field, a point `z` and its pocket: when the ray of the pocket field from the point over `z` lands on the
bank of the boundary line with gap zero, the seed line from `z` merges with the boundary line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The ray from `u` lands on the positive (`pos`) or negative half line with gap zero (`Base`, `GapZero`). -/
def LandsGapZero (u : ℂ) (pos : Bool) (γ : Ray) : Prop :=
  ∃ y : ℝ, (if pos then 0 < y else y < 0) ∧ Ray.lands hWin u γ (realPt y) ∧
    (Passage.ray hWin u γ 1 0).terminalIndex y (if 0 < y then 0 else 1)

/-- `expLines` on the event that the auxiliary of the moving colour lands on the moving path with gap zero. -/
def expMerged (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (x : DirectedPair) : ℝ≥0∞ :=
  let a := heldLift (pr x j)
  let b := relativeLift a (pr x (!j))
  let Lm := sidePair a b n
  let Lh := sidePair a b (!n)
  let um := sideSeed Lm.1 Lm.2 sm
  let uh := sideSeed Lh.1 Lh.2 sh
  if (∃ l, sideLensProp Lm.1 Lm.2 sm l) ∧ (∃ l, sideLensProp Lh.1 Lh.2 sh l) then
    ((sideRayLaw p (flag j n) (!j) um).prod (sideRayLaw p (flag j (!n)) j uh))
      {γ | LandsGapZero um (!n) γ.1 ∧ ((gapLens a sm).traversal b.packedLine,
        (Ray.limitPath hWin um γ.1).map (atInfinity (sideLens Lm.1 Lm.2 sm).project),
        (Ray.limitPath hWin uh γ.2).map (atInfinity (sideLens Lh.1 Lh.2 sh).project),
        (gapLens a sh).traversal b.packedLine) ∈ B}
  else 0

/-- `fieldLines` on the event that the seed line of the field merges with the moving path. -/
def fieldMerged (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (q : Curve) : ℝ≥0∞ :=
  let a := heldLift q
  let w := movingWord p j
  let lm := gapLens a sm
  let lh := gapLens a sh
  let um := gapSeed a sm
  let uh := gapSeed a sh
  let μ : Measure (HField × HField) :=
    if lm.dom = lh.dom then (w.field p.q).map (fun h => (h, h)) else (w.field p.q).prod (w.field p.q)
  μ {h | let Xm := graphPath p.q w h.1
         let Xh := graphPath p.q w h.2
         Merged Xm (seedCurve p.q w um 0 h.1) ∧ (onRight Xm um ↔ n = true) ∧ (onRight Xh uh ↔ n = false) ∧
         (Xm, ((seedCurve p.q w um 0 h.1).through Xm.trace).map (atInfinity lm.project),
           ((seedCurve p.q w uh (turn p j (flag j (!n))) h.2).through Xh.trace).map (atInfinity lh.project), Xh) ∈ B}

/-- `success_merged` of the other group. -/
def SuccessMerged : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ (j n : Bool) (sm sh : ℂ) (A : Set Curve),
    MeasurableSet A → ∀ B : Set (Curve × Curve × Curve × Curve), MeasurableSet B →
    let S := {x : DirectedPair | pr x j ∈ A ∧ (∃ l, gapLensProp (heldLift (pr x j)) sm l) ∧
      (∃ l, gapLensProp (heldLift (pr x j)) sh l)}
    ∫⁻ x in S, expMerged p j n sm sh B x ∂P ≤ ∫⁻ x in S, fieldMerged p j n sm sh B (pr x j) ∂P

end IGBlueprint.E3

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N5_2Fin (pst)

/-- The ray of the field of the pocket of `z` from the point over `z`, a function of the field `h`. -/
def pocketRay (k : ℝ) (w : Word) (X : Curve) (z : ℂ) (hc : (pocketOf X z).ofChord X) (h : HField) : Ray :=
  halfRay k 0 (pst hc w k) (pocketSeed X z) ((pocketOf X z).inPocket k h)

/-- `S X h` holds almost surely, for the chord `X` and then for the field `h` under its law given that the boundary line is `X`: for every kernel `κ` which gives these
laws (`N78_MofKer.exists_ker`). -/
def AeGiven (p : PairParameters) (j : Bool) (S : Curve → HField → Prop) : Prop :=
  ∀ κ : Kernel Curve HField, IsMarkovKernel κ → (movingWord p j).field p.q = κ ∘ₘ chordal p.q (movingWord p j) →
    (∀ᵐ c ∂chordal p.q (movingWord p j), (∀ᵐ h ∂κ c, graphPath p.q (movingWord p j) h = c) ∧ PocketFields p.q (movingWord p j) c (κ c)) →
      ∀ᵐ c ∂chordal p.q (movingWord p j), ∀ᵐ h ∂κ c, S c h

/-- **One field.** A gap zero landing of the ray of the pocket on the bank of the boundary line `X` (the side `n` of `X`, so the bank is the half line of sign `!n`) gives a
merge of the seed line with `X`. -/
def MergeStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z : ℂ), z ∈ H → AeGiven p j fun X h =>
    ∀ hc : (pocketOf X z).ofChord X, (∃ 𝔭, pocketAt X z 𝔭) → (onRight X z ↔ n = true) →
      LandsGapZero (pocketSeed X z) (!n) (pocketRay p.q (movingWord p j) X z hc h) → Merged X (seedCurve p.q (movingWord p j) z 0 h)

end IGBlueprint.Lib.N78_Msm
