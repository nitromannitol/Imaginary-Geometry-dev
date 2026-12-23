import IGBlueprint.Lib.N78_MsmTxt
import IGBlueprint.Lib.N43_2FinDefs
import IGBlueprint.Lib.N28_2FinCo

/-!
# Node 78.1, `success_merged`: the parts of the one-field step

`InnerStep`: the ray of the pocket does not land at a point of the bank which is a real point of the plane. `ArcStep`: at a landing with gap zero, at an inner point of the
half plane, the seed line and the boundary line have a common outgoing arc. `FollowStep`: a seed line which has a common outgoing arc with the boundary line stays on it to
its end. `mergeStep_of`: the three give `MergeStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_2Fin (Co)

/-- A landing on the bank is at an inner point of the half plane. -/
def InnerStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z : ℂ), z ∈ H → AeGiven p j fun X h =>
    ∀ hc : (pocketOf X z).ofChord X, (∃ 𝔭, pocketAt X z 𝔭) → (onRight X z ↔ n = true) → ∀ y : ℝ, (if (!n) = true then 0 < y else y < 0) →
      Ray.lands hWin (pocketSeed X z) (pocketRay p.q (movingWord p j) X z hc h) (realPt y) → (pocketOf X z).chart (realPt y) ∈ half

/-- At a landing with gap zero, at an inner point of the half plane, the seed line and the boundary line have a common outgoing arc. -/
def ArcStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z : ℂ), z ∈ H → AeGiven p j fun X h =>
    let w := movingWord p j
    ∀ hc : (pocketOf X z).ofChord X, (∃ 𝔭, pocketAt X z 𝔭) → (onRight X z ↔ n = true) → ∀ y : ℝ, (if (!n) = true then 0 < y else y < 0) →
      Ray.lands hWin (pocketSeed X z) (pocketRay p.q w X z hc h) (realPt y) →
      (Passage.ray hWin (pocketSeed X z) (pocketRay p.q w X z hc h) 1 0).terminalIndex y (if 0 < y then 0 else 1) →
      (pocketOf X z).chart (realPt y) ∈ half →
      ∃ s ∈ Lv p.q 0 (N7_1H.stepsOf p.q w) z h, ∃ t ∈ Ioo (0:ℝ) 1,
        Co (Xr p.q 0 (N7_1H.stepsOf p.q w) z h) (fun r => value (X.run r)) s t

/-- A seed line which goes along the boundary line stays on it to its end. -/
def FollowStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (z : ℂ), z ∈ H → ∀ᵐ h ∂(movingWord p j).field p.q,
    let w := movingWord p j
    let X := graphPath p.q w h
    ∀ s ∈ Lv p.q 0 (N7_1H.stepsOf p.q w) z h, ∀ t ∈ Ioo (0:ℝ) 1,
      Co (Xr p.q 0 (N7_1H.stepsOf p.q w) z h) (fun r => value (X.run r)) s t → Merged X (seedCurve p.q w z 0 h)

theorem mergeStep_of (h1 : InnerStep) (h2 : ArcStep) (h3 : FollowStep) : MergeStep := by
  intro p hp j n z hz κ hκ hν hc
  have h4 := h3 p hp j z hz
  rw [hν] at h4
  filter_upwards [h1 p hp j n z hz κ hκ hν hc, h2 p hp j n z hz κ hκ hν hc, Measure.ae_ae_of_ae_comp h4, hc] with X a1 a2 a3 a4
  filter_upwards [a1, a2, a3, a4.1] with h b1 b2 b3 b4 hof hat hs ⟨y, c1, c2, c3⟩
  obtain ⟨s, hs', t, ht, hco⟩ := b2 hof hat hs y c1 c2 c3 (b1 hof hat hs y c1 c2)
  subst b4
  exact b3 s hs' t ht hco

end IGBlueprint.Lib.N78_Msm
