import IGBlueprint.Lib.N4_1AmbientEvolutionMeanRead
import IGBlueprint.Lib.N4_1ProtectedRestartMean

/-! The field-free evolution mean is the same deterministic restarted
word mean as the original signed-coupling extension. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand
variable {Ω : Type} [MeasurableSpace Ω] {q : ℝ} {w : Word} {X : Ω → Stage}

theorem ambient_evolution_restart_mean (ω : Ω) (t : ℝ≥0)
    (hw : ((X ω).reword w t).ordered)
    (hL : ∀ i, drvL w X i t ω≤drvW X t ω)
    (hR : ∀ i, drvW X t ω≤drvR w X i t ω)
    {z : ℂ} (hz : fwdMap (fun s : ℝ => drvW X s.toNNReal ω) t z∈H) :
    couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) t
      (ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω t) z =
      ((X ω).reword w t).mean q (fwdMap (fun s : ℝ => drvW X s.toNNReal ω) t z)-
        chi q*(logDerivFwd (fun s : ℝ => drvW X s.toNNReal ω) t z).im := by
  let l := fun i => drvL w X i t ω-drvW X t ω
  let r := fun i => drvR w X i t ω-drvW X t ω
  obtain ⟨u,-,hu⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData q w.ρL w.ρR l r
  have h := (hu _ (ambientEvolutionMean_spec q w (drvW X) (drvL w X) (drvR w X) ω t) hz).trans
    (hu _ (uExt_spec q w X ω t) hz).symm
  unfold couplingMean
  rw [h,protected_restart_uExt ω t hw hL hR hz]

end IGBlueprint.Lib.N4_1
