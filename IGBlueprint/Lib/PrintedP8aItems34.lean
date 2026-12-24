import IGBlueprint.Lib.PrintedP8aItem4
import IGBlueprint.Lib.N4_5M
import InteractingSLE.GFF.LocalSets.Unions

/-!
# The union mean of two boundary flow lines is a measurable function of the two lines
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.LocalSets
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The union mean of two boundary flow lines is, pairing by pairing, a measurable function of the two
lines. The boundary data is split off: `h = h₀ + F` with `h₀` a zero-boundary field. The two local sets are
measurable versions of the parts of the traces in the half plane. -/
theorem union_mean_of_lines (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (g : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g)
    (ψ : HTest) :
    ∃ Ψ : Curve × Curve → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, g ω ψ = Ψ (X ω, Y ω) := by
  have hA : Measurable[mΩ, hittingSigma] fun ω => AX ω ∪ AY ω := measurable_union_hitting hAX hAY
  -- the union of the two traces, as a function of the two lines
  have hAZ : Measurable[_, hittingSigma] fun c : Curve × Curve =>
      (c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H := by
    have h1 : Measurable[_, hittingSigma] fun c : Curve × Curve => c.1.finiteTrace ∪ c.2.finiteTrace := by
      exact measurable_union_hitting (IGBlueprint.Lib.N4_5M.measurable_finiteTrace.comp measurable_fst)
        (IGBlueprint.Lib.N4_5M.measurable_finiteTrace.comp measurable_snd)
    have h2 : Measurable[hittingSigma, hittingSigma] fun S : Set ℂ => S ∩ QuantumZipper.H := by
      refine @measurable_generateFrom (Set ℂ) (Set ℂ) hittingSigma _ _ ?_
      rintro _ ⟨U, hU, hUH, rfl⟩
      have e : (fun S : Set ℂ => S ∩ QuantumZipper.H) ⁻¹' {A | (A ∩ U).Nonempty}
          = {A | (A ∩ U).Nonempty} := by
        ext S
        show ((S ∩ QuantumZipper.H) ∩ U).Nonempty ↔ (S ∩ U).Nonempty
        rw [inter_assoc, inter_eq_right.2 hUH]
      rw [e]
      exact MeasurableSpace.measurableSet_generateFrom ⟨U, hU, hUH, rfl⟩
    exact h2.comp h1
  have hAAZ : ∀ᵐ ω ∂P, AX ω ∪ AY ω
      = ((X ω).finiteTrace ∪ (Y ω).finiteTrace) ∩ QuantumZipper.H := by
    filter_upwards [hAXX, hAYY] with ω h1 h2
    rw [h1, h2, union_inter_distrib_right]
  have hthin : ∀ᵐ ω ∂P, ∀ K : Set ℂ, IsCompact K → K ⊆ QuantumZipper.H →
      IGBlueprint.Lib.N78_1Small.ThinSet ((AX ω ∪ AY ω) ∩ K) := by
    filter_upwards [hAXX, hAYY, line_thin P k x θ hk b hb h hh X hX,
      line_thin P k y φ hk b hb h hh Y hY] with ω h1 h2 h3 h4 K hK hKH
    rw [union_inter_distrib_right]
    refine IGBlueprint.Lib.N78_1Small.small_union ?_ ?_
    · rw [h1]
      exact IGBlueprint.Lib.N78_1Small.small_mono (inter_subset_inter_left _ inter_subset_left) (h3 K hK hKH)
    · rw [h2]
      exact IGBlueprint.Lib.N78_1Small.small_mono (inter_subset_inter_left _ inter_subset_left) (h4 K hK hKH)
  exact readable_of_off P h₀ hh₀ _ hA g hg (fun ω => (X ω, Y ω)) (hX.1.prodMk hY.1)
    (fun c => (c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H) hAZ hAAZ hthin
    (fun ψ' => union_off_readable P k x y θ φ hk b hb h hh X Y hX hY F hF h₀ hh₀ hsplit AX AY hAX hAY
      hAXX hAYY g hg ψ') ψ

end IGBlueprint.PrintedIV
