import IGBlueprint.Updates
import IGBlueprint.S03
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N7_1Core
import IGBlueprint.Lib.N7_2Root
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_4Root

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 7.1. Level-line endpoint, including vanishing powers. -/
theorem n7_1 :
    (∀ a b : ℝ, -2 < a → -2 < b → AdjacentReversal 4 a b) ∧
    (∀ w : Word, w.legal → w.atMostOne →
      ReversalByPowers 4 w ∧ reverseLaw (chordal 4 w) = chordal 4 w.check) ∧
    ∀ b, reversalExponent 4 b = 0 := by
  exact IGBlueprint.Lib.N7_1.n7_1_of IGBlueprint.Lib.N7_1R.core_reversal_four

/-- 7.2. TΠ is specified by Profile.factor, including every separated
increment and every ordered pair on its shore. This also allows one
required shore, as in the proof. No general finiteness input. -/
theorem n7_2 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) :
    IsProbabilityMeasure (p.reference k) ∧
    (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
    0 < p.weighted k univ ∧ proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
    (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
      proportional (p.weighted k) (p.restricted k)) := by
  exact Lib.N7_2.n7_2_of_reversal k p hk hp
    (Lib.N7_2Root.reversal_of_four k hk (fun w hw h => (n7_1.2.1 w hw h).1))

/-- 7.3. The field here is already written in the normalized side strip.
Return to the physical chart in the last clause. -/
theorem n7_3 (k : ℝ) (s : Side) (u : Wall) (hk : ordinary k) (hu : u.valid) :
    let P := (passWord k s u).field k
    let A := upPass k s u
    Sampler sampleStage ∧ IsProbabilityMeasure P ∧
    (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
      (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
    Pass.fresh P k (fun _ => ()) A ∧
    Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
    ∀ M, Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧
      (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W) := by
  exact Lib.N7_3.n7_3_strict k s u hk hu

/-- 7.4. Arbitrary interior signs with nonnegative end displacements.
Both conditionals, even for the full records, and hence invariance. -/
theorem n7_4 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (he : p.endsOK) :
    0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k) := by
  exact Lib.N7_4.n7_4_root k p hk hp he (fun q hq => n7_2 k q hk hq)
    (fun s u hu => n7_3 k s u hk hu)

end IGBlueprint
