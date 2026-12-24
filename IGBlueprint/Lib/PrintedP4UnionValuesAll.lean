import IGBlueprint.Lib.PrintedP4UnionValues

/-!
# The mean of the field given two stopped flow lines: its values on every side chart

Statement only. It is `union_values` without the conditions that the point of one line be off the other line and off
the real line. A side chart whose half disk lies in the complement of the two lines is enough.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

/-- **Values of the mean, on every side chart.** At every point of either stopped line, the mean has that line's flow
line values on each side where a half disk fits into the complement of the two lines. The point may lie on the other
line too (an arc shared after a merge, or a point which the other line touches from the far side), and it may lie on
the real line (a line touching it, seen from the side away from it). On the real line off both lines the mean has the
boundary data of `h`. -/
theorem union_values_all {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hGm : G ≤ mΩ)
    (k x φ θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (X : Ω → Curve) (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, X ω = completedTrace (η ω) (ζ ω))
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (hσ : AEMeasurable σ P) (hτ : AEMeasurable τ P)
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ ζ ω)
    (hrec : AEMeasurable (unionRec η ζ z γ k θ σ τ) P)
    (hG : readSigma P (unionRec η ζ z γ k θ σ τ) ≤ G)
    (M : Ω → HField)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (unionRest η z γ k θ σ τ ω))
    (hmean : GreenGiven P G h M (unionRest η z γ k θ σ τ)) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (X ω)
      let V := unionRest η z γ k θ σ τ ω
      let E := closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ ω})
      let F := closure (A.pos '' (A.I ∩ Iic (τ ω)))
      (∀ r ∈ A.I, r < τ ω → BankedIn k (M ω) A V r) ∧
      (∀ r ∈ B.I, B.pos r ∈ η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ ω} →
        BankedIn k (M ω) B V r) ∧
      (∀ y : ℝ, (y : ℂ) ∉ E → (y : ℂ) ∉ F → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[V] (y : ℂ)) (𝓝 (b.value y))) := by
  sorry

end IGBlueprint.PrintedIV
