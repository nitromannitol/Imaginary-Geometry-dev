import IGBlueprint.Lib.N30_2KnownMean
import LQGMetric.Field.StandardBorelRange

/-! A recorded distribution has a single measurable version for the
observation sigma algebra. The countable determining compact tests
avoid any intersection over an uncountable test family. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N30_2RecordedMean

/-- The complete recorded distribution, not just each scalar reading,
has a version measurable for the original observation sigma algebra. -/
theorem exists_measurable_of_recorded {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {G : MeasurableSpace Ω} {U : Window} {M : Ω → Fld U}
    (h : letI := mΩ; Recorded P G M) :
    ∃ M' : Ω → Fld U, Measurable[G] M' ∧ M =ᵐ[P] M' := by
  letI := mΩ
  let code (T : Fld U) (j : ℕ × ℕ) := T (distGen U j)
  have hc : Measurable code := measurable_pi_iff.2 fun j => measurable_distOn_apply _
  let e := hc.measurableEmbedding (injective_distOn_pairings U)
  have hknown (j : ℕ × ℕ) (q : ℚ) : Known P G {ω | M ω (distGen U j) < (q : ℝ)} := by
    have he : MeasurableSet {T : Fld U | T (distGen U j) < (q : ℝ)} := measurableSet_lt (measurable_distOn_apply _) measurable_const
    exact h.2 _ he
  have h' (j : ℕ × ℕ) : ∃ g : Ω → ℝ, Measurable[G] g ∧ (fun ω => M ω (distGen U j)) =ᵐ[P] g :=
    N30_2KnownMean.exists_measurable_of_known_cuts (hknown j)
  choose g hgm hge using h'
  let a (ω : Ω) (j : ℕ × ℕ) := g j ω
  have ha : Measurable[G] a := by
    letI := G
    exact measurable_pi_iff.2 hgm
  refine ⟨e.invFun ∘ a,e.measurable_invFun.comp ha,?_⟩
  have he := ae_all_iff.2 hge
  filter_upwards [he] with ω hω
  have heq : a ω = code (M ω) := funext fun j => (hω j).symm
  change M ω = e.invFun (a ω)
  rw [heq,e.leftInverse_invFun]

end IGBlueprint.Lib.N30_2RecordedMean
