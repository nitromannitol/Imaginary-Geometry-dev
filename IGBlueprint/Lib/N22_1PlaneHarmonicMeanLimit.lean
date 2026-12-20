import IGBlueprint.Lib.N22_1HarmonicPredictor
import IGBlueprint.Lib.N22_1AmbientTestCongr

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2CompletedMultiplier

/-- Translate the proper harmonic-mean predictor estimate into the
actual plane and collar test spaces used by the common projection. -/
theorem plane_harmonic_mean_limit {D O Y : Window} (hD : ZBAdmissible D)
    (hDne : (points D).Nonempty) (hOD : insideCompactly O D) (hYO : Y≤O)
    {m : ℂ→ℝ} (hm : Harmonic (points D) m) {B : Set ℂ} (hBO : B⊆points O)
    (φ : PlaneTest) (hφ : tsupport φ⊆points O) (χ : ℕ→Test Y)
    {w : gradClosure D (zeroSpace D)} (hw : w∈supportedEnergy D B)
    (hχ : Tendsto (fun n=>ambientVector D (testIncl Y ⊤ (χ n))) atTop (𝓝 (ambientVector D φ-w))) :
    Tendsto (fun n=>against m (χ n)) atTop (𝓝 (against m φ)) := by
  have hOD' : O≤D := fun _ hz=>hOD.2 (subset_closure hz)
  have hYD := hYO.trans hOD'
  let φD : Test D := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ.trans hOD'⟩
  let χD (n : ℕ) : Test D := testIncl Y D (χ n)
  have hχD (n : ℕ) : tsupport (χD n)⊆points O := by
    change tsupport (testIncl Y D (χ n))⊆_
    rw [coe_testIncl hYD]
    exact (χ n).tsupport_subset.trans hYO
  have hφD : ambientVector D φD=ambientVector D φ :=
    ambientVector_congr_test φD φ rfl
  have he (n : ℕ) : ambientVector D (χD n)=ambientVector D (testIncl Y ⊤ (χ n)) := by
    apply ambientVector_congr_test
    exact (coe_testIncl hYD _).trans (coe_testIncl le_top _).symm
  have hfun : (fun n=>ambientVector D (χD n))=fun n=>ambientVector D (testIncl Y ⊤ (χ n)) :=
    funext he
  have h' : Tendsto (fun n=>ambientVector D (χD n)) atTop (𝓝 (ambientVector D φD-w)) := by
    rw [hfun,hφD]
    exact hχ
  have hLim := harmonic_predictor_limit hD hDne hOD hm hBO φD hφ χD hχD hw h'
  have hmean (n : ℕ) : against m (χD n)=against m (χ n) := by
    unfold against
    rw [show (χD n:ℂ→ℝ)=χ n from coe_testIncl hYD _]
  exact hLim.congr hmean

end IGBlueprint.Lib.N22_1
