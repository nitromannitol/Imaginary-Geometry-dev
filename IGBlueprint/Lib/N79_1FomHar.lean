import IGBlueprint.Lib.N79_1FomTxt

/-!
# Node 79.1, `ForeMoveStep`: the difference of the two means

`harmonic_sub`: in the disc the mean of the word with the mark `w` less the mean of the word with the mark `w'` is `markDiff q w w'`. So the clause `mean` of `Layer`
speaks about the right function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fom

open IGBlueprint IGBlueprint.Lib.N79_1F

theorem harmonic_sub (q C w w' v α β : ℝ) (z : ℂ) :
    (forceWord w v α β).harmonic q C z - (forceWord w' v α β).harmonic q C z = markDiff q w w' z := by
  have h3 : ∀ (x : ℝ) (f : Fin 3 → ℝ), (∑ i : (forceWord x v α β).Idx, f i) = f 0 + f 1 + f 2 := fun x f => Fin.sum_univ_three f
  unfold CircleWord.harmonic markDiff
  rw [h3 w (fun i => (forceWord w v α β).ρ i * (forceWord w v α β).v i), h3 w' (fun i => (forceWord w' v α β).ρ i * (forceWord w' v α β).v i),
    h3 w (fun i => (forceWord w v α β).ρ i / Real.sqrt q * (1 - z * cis (-(forceWord w v α β).v i)).arg),
    h3 w' (fun i => (forceWord w' v α β).ρ i / Real.sqrt q * (1 - z * cis (-(forceWord w' v α β).v i)).arg)]
  show C - (v + (α * v + 2 * w + β * v) / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-v)).arg -
      (α / Real.sqrt q * (1 - z * cis (-v)).arg + 2 / Real.sqrt q * (1 - z * cis (-w)).arg + β / Real.sqrt q * (1 - z * cis (-v)).arg) -
    (C - (v + (α * v + 2 * w' + β * v) / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-v)).arg -
      (α / Real.sqrt q * (1 - z * cis (-v)).arg + 2 / Real.sqrt q * (1 - z * cis (-w')).arg + β / Real.sqrt q * (1 - z * cis (-v)).arg)) = _
  ring

end IGBlueprint.Lib.N79_1Fom
