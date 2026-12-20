import IGBlueprint.Lib.N4_1ProtectedIntegrand
import IGBlueprint.Lib.N2_2Ref
import InteractingSLE.Spec.Coupling.MartMeans2Lemma71
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData

/-! The deterministic initial value of the actual protected point
mean is the original force-word harmonic mean. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Complex QuantumZipper InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem protected_initial_mean (hC : SignedCoupling q w P F X B h) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂P, couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) 0 (uExt q w X ω 0) z =
      w.mean q z := by
  filter_upwards [(evol hC).2.2.2.2] with ω hω
  have hW0 : drvW X 0 ω = 0 := hω.1
  have hL : (fun i => drvL w X i 0 ω-drvW X 0 ω) = w.xL := by
    funext i
    rw [hW0,sub_zero]
    exact hω.2.1 i
  have hR : (fun i => drvR w X i 0 ω-drvW X 0 ω) = w.xR := by
    funext i
    rw [hW0,sub_zero]
    exact hω.2.2.1 i
  have hu := uExt_spec q w X ω 0
  rw [hL,hR] at hu
  obtain ⟨u,hu0,huniq⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData q w.ρL w.ρR w.xL w.xR
  have hz0 : z ≠ 0 := fun he => by
    change 0 < z.im at hz
    rw [he,Complex.zero_im] at hz
    exact (lt_irrefl _ hz)
  rw [Coupling.MartMeans2.couplingMean_zero q (by simpa using hW0) _ hz0]
  exact (huniq _ hu hz).trans (huniq _ (mean_ext w q) hz).symm

end IGBlueprint.Lib.N4_1
