import IGBlueprint.Lib.PrintedP4UnionLaw
import IGBlueprint.S43Landing
import IGBlueprint.S27Arrival
import IGBlueprint.GateLines
import IGBlueprint.Arrivals
import IGBlueprint.Lib.N62_8FinDefs

/-!
# The mean of the field given two stopped flow lines: its values away from their contacts

Statement only. The record and the complement of the two stopped lines are those of the law of the union. The mean
`M` is any field which is harmonic off the two traces and is the mean of `h`, with zero boundary noise off the
traces, given a sigma-algebra `G` which contains the record. So `G` may be the record alone, or the record together
with `M`. No stopping property of `σ` and `τ` is asked here.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

/-- `Banked`, asked only of the side charts whose half disk lies in `V`. -/
def BankedIn (k : ℝ) {U : Window} (h : Fld U) (c : Passage) (V : Set ℂ) (τ : ℝ) : Prop :=
  ∀ σ r Φ L α ρ, SideChart c σ τ r Φ L α ρ → MapsTo Φ (halfDisk r) V →
    ∃ r' ∈ Ioc 0 r, ∀ x ∈ Ioo (-r') r', ∀ y ∈ Ioo (-r') r', x < y →
      boundaryValue (coordField (hCap r') Φ α (chi k) h) (Ioo (-r') r') (bankHeight k c σ L ρ x y)

/-- **Values of the mean.** At every point of one stopped line in the half plane which is off the other, the mean
has the flow line values on both sides; on the real line off both stopped lines it has the boundary data of `h`. -/
theorem union_values {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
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
      (∀ r ∈ A.I, r < τ ω → A.pos r ∈ H → A.pos r ∉ E → BankedIn k (M ω) A V r) ∧
      (∀ r ∈ B.I, B.pos r ∈ η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ ω} → B.pos r ∈ H → B.pos r ∉ F →
        BankedIn k (M ω) B V r) ∧
      (∀ y : ℝ, (y : ℂ) ∉ E → (y : ℂ) ∉ F → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[V] (y : ℂ)) (𝓝 (b.value y))) := by
  sorry

end IGBlueprint.PrintedIV
