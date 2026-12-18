import IGBlueprint.Gauges
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A scalar whose rational lower-level events are known modulo the
ambient probability has a measurable version in the actual observed
sub-sigma algebra. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open IGBlueprint

namespace IGBlueprint.Lib.N30_2KnownMean

/-- Reconstruct a real variable from its countable rational cuts,
using a Borel inverse of the injective cut code. -/
theorem exists_measurable_of_known_cuts {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {G : MeasurableSpace Ω} {M : Ω → ℝ}
    (h : letI := mΩ; ∀ q : ℚ, Known P G {ω | M ω < (q : ℝ)}) :
    letI := mΩ; ∃ g : Ω → ℝ, Measurable[G] g ∧ M =ᵐ[P] g := by
  letI := mΩ
  classical
  let code (r : ℝ) (q : ℚ) : ℝ := if r < (q : ℝ) then 1 else 0
  have hcode : Measurable code := measurable_pi_iff.2 (fun q => measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)
  have hi : Function.Injective code := by
    intro r s he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hlt
      have h := congrFun he q
      simp [code,hq₁,not_lt_of_ge hq₂.le] at h
    · obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hlt
      have h := congrFun he q
      simp [code,hq₁,not_lt_of_ge hq₂.le] at h
  let e := hcode.measurableEmbedding hi
  have h' : ∀ q : ℚ, ∃ E : Set Ω, MeasurableSet[G] E ∧ (∀ᵐ ω ∂P, M ω < (q : ℝ) ↔ ω ∈ E) := h
  choose E hEm hE using h'
  let I (ω : Ω) (q : ℚ) : ℝ := if ω ∈ E q then 1 else 0
  have hIm : Measurable[G] I := by
    letI := G
    exact measurable_pi_iff.2 fun q => measurable_const.ite (hEm q) measurable_const
  refine ⟨e.invFun ∘ I,e.measurable_invFun.comp hIm,?_⟩
  have hE' : ∀ᵐ ω ∂P, ∀ q : ℚ, M ω < (q : ℝ) ↔ ω ∈ E q := ae_all_iff.2 hE
  filter_upwards [hE'] with ω hω
  have he : I ω = code (M ω) := by
    funext q
    simp only [I,code,hω q]
  change M ω = e.invFun (I ω)
  rw [he,e.leftInverse_invFun]

end IGBlueprint.Lib.N30_2KnownMean
