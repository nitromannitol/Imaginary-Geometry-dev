import IGBlueprint.Lib.PrintedP8aRec
import IGBlueprint.Lib.ChartChoice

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
measurable versions of the parts of the traces in the half plane.  The lines are ordered, or cross with an angle
gap below `π`; lines in the wrong order with an angle gap of `π` or more are not covered.

The conditional law of one line given the other (`PairCondLaw`) does not use this statement; the law of the
field given the two lines comes there from `UnionMeanFull`.  The proof below rests, through
`union_off_readable_narrow` and `ends_between_lines`, on the open statement `lines_miss_end_point`. -/
theorem union_mean_of_lines (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (hgap : (y < x → θ < φ + Real.pi) ∧ (x < y → φ < θ + Real.pi))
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
  have hAAZ : ∀ᵐ ω ∂P, AX ω ∪ AY ω
      = ((X ω).finiteTrace ∪ (Y ω).finiteTrace) ∩ QuantumZipper.H := by
    filter_upwards [hAXX, hAYY] with ω h1 h2
    rw [h1, h2, union_inter_distrib_right]
  have hdim : ∀ᵐ ω ∂P, dimH (closure (AX ω ∪ AY ω) ∩ QuantumZipper.H) ≤ ENNReal.ofReal (1 + k / 8) := by
    filter_upwards [hAXX, hAYY, line_dim P k x θ hk b hb h hh X hX,
      line_dim P k y φ hk b hb h hh Y hY] with ω h1 h2 h3 h4
    have key : ∀ (c : Curve) (S : Set ℂ), S = c.finiteTrace ∩ QuantumZipper.H →
        dimH (c.finiteTrace ∩ QuantumZipper.H) ≤ ENNReal.ofReal (1 + k / 8) →
        dimH (closure S ∩ QuantumZipper.H) ≤ ENNReal.ofReal (1 + k / 8) := by
      intro c S hS hc
      refine (dimH_mono ?_).trans hc
      rw [hS]
      exact inter_subset_inter_left _
        ((IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c).closure_subset_iff.2 inter_subset_left)
    rw [closure_union, union_inter_distrib_right, dimH_union]
    exact max_le (key _ _ h1 h3) (key _ _ h2 h4)
  exact readable_of_dim P h₀ hh₀ _ hA g hg (fun ω => (X ω, Y ω)) (hX.1.prodMk hY.1)
    (fun c => (c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H) measurable_two_traces hAAZ (1 + k / 8)
    (by linarith [hk.2]) hdim
    (fun ψ' => union_off_readable_narrow P k x y θ φ hk b hb h hh X Y hX hY hgap F hF h₀ hh₀ hsplit AX AY hAX hAY
      hAXX hAYY g hg ψ') ψ

end IGBlueprint.PrintedIV
