import IGBlueprint.Lib.N2_2PTest3
import IGBlueprint.Lib.N2_2

/-!
# Node 2.2, clause 3: the field at a chord stop

For a stop `τ < ζ` of the driving filtration, with `G` the stopped σ-algebra, the master field `M`
(`exists_master`) gives every part of `AtChordStop` (`atChordStop_of`):

* the trace and the hull are local sets (`hLocal_trace`, `hLocal_hull`);
* `GreenGiven` and `FieldMartAt` for `M` (`greenGiven_of`, `fieldMartAt_of`);
* the projection test (`projectionTest_of`), from the Gaussian conditional law with mean `M`, harmonic off the
  trace (`ae_isHarmonicDistOn_master`), and the Green form off the trace (`vcov_eq_greenCov`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint QuantumZipper InteractingSLE InteractingSLE.Coupling LQGMetric

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem isHarmonicDistOn_regular_mean (w : Word) (q : ℝ) :
    IsHarmonicDistOn (regular hWin (w.mean q)) QuantumZipper.H := by
  rw [regular_eq (T := meanD w q) (meanD_apply w q)]
  exact isHarmonicDistOn_smoothDist_of (mean_ext w q)

/-- **Clause 3 of node 2.2** at one stop. -/
theorem atChordStop_of (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) :
    AtChordStop P hτ.measurableSpace q w X h B τ := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨M, hM, hmean, hcf⟩ := exists_master hC hq hw r hτ hτζ
  have hharm := ae_isHarmonicDistOn_master hC hq hw r hτ hτζ hmean
  have hcf' : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M ω φ)
        (greenCov (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal)) φ φ) := fun φ => by
    filter_upwards [hcf φ, vcov_eq_greenCov hC hτζ φ φ] with ω h1 h2
    rw [h1, h2]
  have hgood : ∀ᵐ ω ∂P, IsOpen (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal)) ∧
      IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal) ⊆ QuantumZipper.H ∧
      IsHarmonicDistOn (M ω) (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal)) := by
    filter_upwards [hharm, hC.2.2, hτζ] with ω h1 hgen hlt
    have hne : τ ω ≠ ⊤ := ne_top_of_lt hlt
    have hcpt : IsCompact ((X ω).track (τ ω).toNNReal) := by
      refine isCompact_Icc.image_of_continuousOn (hgen.2.1.mono fun u hu => ?_)
      exact le_trans (ENNReal.coe_le_coe.2 hu.2) (by rw [ENNReal.coe_toNNReal hne]; exact hlt.le)
    refine ⟨?_, sdiff_subset, h1⟩
    rw [sdiff_self_inter]
    exact isOpen_H.sdiff hcpt.isClosed
  dsimp only [AtChordStop]
  exact ⟨hLocal_trace hC r hτ hτζ hq hM hcf hharm, hLocal_hull hC r hτ hτζ hq,
    projectionTest_of (stop_le hτ) hC.2.1.2.1 (isHarmonicDistOn_regular_mean w q) hgood hcf',
    M, greenGiven_of hC r hτ hτζ hM hcf, fieldMartAt_of hC r hτ hτζ hmean⟩

end IGBlueprint.Lib.N2_2Integrand
