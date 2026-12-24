import IGBlueprint.Lib.N79_1FollowedTransfer
import IGBlueprint.Lib.N79_1ForceWord
import IGBlueprint.Lib.N21_1PartsDefs
import IGBlueprint.S77OrderedData

/-!
# Node 79.1, `fore_followed`: the open parts

The word of the second line is `forceWord w v α β`: it starts at `v`, with the weights `α`, `β` next to it and the weight 2 at the tip `w` of the stub.

* `ForeGapStep`: the line follows the rays for almost every gap `w - v`. In the plane these are the lines of the angles `0` and `d` from infinity, the first one stopped.
* `ForeMoveStep`: the mark `w` is moved to a near place `w'`. As long as the path stays away from `w`, the path and the field away from `w` have a law which is absolutely
  continuous with respect to the one for `w'`.

`N79_1FofTop` proves `fore_followed` from them. No restart is used: a path which touches its own past around the target is not in the
cap of any restart at the time of the contact, but it stays away from the mark `w` all the time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fof

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1FollowedTransfer

/-- The driver up to the time `T` and the field off the closed set `K`. -/
def cutRead (T : ℝ≥0) (K : Set ℂ) (y : DiskPair) : (ℚ → ℝ) × Fld (win (D \ K)) :=
  (fun r => y.1.W (min (r : ℝ).toNNReal T), restrictField (win (D \ K)) y.2)

/-- **Open part: the mark of weight 2 is moved.** -/
def ForeMoveStep : Prop :=
  ∀ (q C α β : ℝ), flowing q → -2 < α → -2 < β → ∀ L : CircleWord → Measure DiskPair, N21_1Parts.DiskKernelsBody q 0 C L →
    ∀ (w w' v ε : ℝ) (T : ℝ≥0), w - v ∈ Ioo 0 (2 * π) → w' - v ∈ Ioo 0 (2 * π) → |w' - w| < ε →
      ∀ S : Set ((ℚ → ℝ) × Fld (win (D \ closedBall (cis w) ε))), MeasurableSet S →
        (∀ᵐ y ∂L (forceWord w' v α β), cutRead T (closedBall (cis w) ε) y ∉ S) →
        ∀ᵐ y ∂L (forceWord w v α β), (∀ t ≤ T, radialTip y.1.W t ∉ closedBall (cis w) ε) → cutRead T (closedBall (cis w) ε) y ∉ S

/-- **Open part: a typical gap.** The constant is `refC p + p.d`. -/
def ForeGapStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ L : CircleWord → Measure DiskPair,
    N21_1Parts.DiskKernelsBody p.q 0 (π * chi p.q / 2 - p.ρ * lam p.q / 2 + p.d) L →
    ∀ (v : ℝ) (Ω : Set ℂ), IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
      ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ᵐ y ∂L (forceWord (v + x) v p.right p.left), ∀ t : ℝ≥0, 0 < t → radialTip y.1.W t ∈ Ω →
        Clause p.q ((forceWord (v + x) v p.right p.left).strength p.q) Ω Z y.1.W y.2 t

end IGBlueprint.Lib.N79_1Fof
