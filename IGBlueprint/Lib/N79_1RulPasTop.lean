import IGBlueprint.Lib.N79_1RulPasWlk
import IGBlueprint.Lib.N79_1RulNulTop
import IGBlueprint.Lib.N79_1RulMrkSec

/-!
# Step 1b of 79.1: `PassStep`

`pass_of_tame`: the statement for one held line which lies below its next copy and misses the forbidden part of the inner edge (`Tame`).
`passStep_of`: `PassStep` from `CopyStep` and `SkipStep`, the two properties of the held line which `HoldStep` and `NeatStep` need too.
`passStep_of_meet`: `CopyMeetStep` alone is left of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1RulPas

open IGBlueprint N79_1Rul N79_1RulHld N79_1RulMov

variable {I : AnnularCut} {A : Curve} {second : Bool}

/-- All data of a tame line. -/
theorem exists_stage {Y₀ : ℝ} (hs : I.separated) (P : Arm A (if !second then I.force else I.driver) I.modulus Y₀) (h : N79_1RulHld.Tame I A second) :
    ∃ f g e e' s₀ s₀' H Y Y' ρ σ, Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ := by
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', F, h1, h2, h3, h4, h5, h6, h7⟩ := exists_full hs P h
  obtain ⟨ρ, σ, T, c1, c2⟩ := two_of_duo F.X
  exact ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, F, h1, h2, h3, h4, h5, h6, h7, T, c1, c2⟩

/-- **`PassStep` for one held line.** -/
theorem pass_of_tame (hm : 0 < I.modulus) (hs : I.separated) (h1 : A.Simple) (h2 : A.start = I.start (!second))
    (h3 : A.finish ∈ I.oneEdge) (h4 : A.firstTime I.oneEdge = 1) (h5 : A.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) (h : N79_1RulHld.Tame I A second)
    {D₀ : Chamber} (hD₀ : IsLast I A second D₀) : pole ∉ closure D₀.U ∧ D₀.enter ∉ I.oneEdge ∧
    (∃ ρ < I.modulus, ∀ L, Walk I A second L → (∃ z : ℂ, L.finish = pt z ∧ ρ < z.re) →
      D₀.enter ∈ L.trace ∧
      (∀ D ∈ complete I A second, D.enter ∈ L.trace ∧ D.leave ∈ L.trace ∧ D.first L < D.last L ∧ D.last L ≤ D₀.first L) ∧
      ∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C L ∨ C.prior D L) ∧
    ∀ L M, Walk I A second L → Walk I A second M → L.finish = D₀.enter → M.finish = D₀.enter →
      (∀ D ∈ complete I A second, D.piece L = D.piece M) → L = M := by
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_stage hs (arm_of hm h1 h2 h3 h4 h5) h
  obtain ⟨e0, e1, e2⟩ := S.last_spec hD₀
  refine ⟨e1, e2, ⟨ρ, S.two.ρM, fun L hL ⟨z, hz, hz'⟩ => S.passes hL (Or.inl ?_) hD₀⟩, fun L M hL hM eL eM h => ?_⟩
  · rw [show L.run 1 = _ from hz]; exact hz'
  · exact S.determined hL hM (eL.trans e0) (eM.trans e0) h

/-- **`PassStep` from the two properties of the held line.** -/
theorem passStep_of (hC : CopyStep) (hS : SkipStep) : PassStep := by
  intro p hp hL I hI hs hm second
  filter_upwards [held_graph hI (hL I hI hs) (receiveStep I hI _), hC p hp hL I hI hs hm second, hS p hp hL I hI hs hm second]
    with h h1 h2 h3
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h1
  exact fun D₀ hD₀ => pass_of_tame hI.2.2.2.1 hs a1 a2 a3 a4 a5 ⟨h2, h3⟩ hD₀

/-- **`PassStep` from the contacts of the held line with its next copy in the open strip.** The other three inputs are proved. -/
theorem passStep_of_meet (hMeet : CopyMeetStep) : PassStep :=
  passStep_of (N79_1RulNul.copyStep_of_meet hMeet) (skipStep_of N79_1RulMrk.markStep N79_1RulMrk.skipSecondStep)

end IGBlueprint.Lib.N79_1RulPas
