import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_FieldLaw
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N25_6ProjectionMeasure
import IGBlueprint.Lib.N24_2_FrameRead
import IGBlueprint.Lib.N24_2_FrameDense
import IGBlueprint.Lib.N24_2_FrameChart

/-! The split of the phase holds for every frame of the stopped branch history, and the
conformal chart carries it to the continuation disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem proj_at {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)] :
    ∀ᵐ c ∂(J.map pack).map (hist s),
      projOn (fieldAt (J.map pack) s c) ((decodeRadial c).dom s) := by
  refine dense_frame (M := fun c => fieldAt (J.map pack) s c)
    (U := fun c => (decodeRadial c).dom s) (ae_of_all _ fun c => ?_)
    (fun n v hv u φ => frame_read_at hq ha hJ s v hv u φ)
  refine ⟨?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  · exact RadGen.isOpen_radialDomain
      (((decodeRadial_continuous c).1.comp continuous_real_toNNReal).continuousOn)
  · intro z hz
    rw [points_diskWin]
    exact RadSew.radialDomain_subset_D hz

theorem fresh_frame {M : Measure DiskField} [IsProbabilityMeasure M] {r : Radial}
    (hc : Continuous r.W) (a : CircleWord) (q b : ℝ) (s t : ℝ≥0)
    (hp : projOn M (r.dom (s+t))) :
    projOn (M.map (r.rechart (a.strength q) (chi q) b s)) ((r.rest s).dom t) := by
  intro n v hv hs u φ
  obtain ⟨w, hw, hwS, hco, hφ⟩ := frame_chart hc a q b s t v hv hs
  obtain ⟨ψ, d, hd⟩ := hφ φ
  have hT := measurable_diskRechart_field hc a q b s
  have hcis : Measurable cis := by
    unfold cis
    fun_prop
  have hadd : ∀ x y : ℝ, cis (x+y) = cis x * cis y := fun x y => by
    unfold cis
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have hosc : ∀ h : DiskField,
      osc v u (r.rechart (a.strength q) (chi q) b s h) = osc w u h := fun h =>
    Finset.sum_congr rfl fun i _ => by rw [hco h i]
  have h1 : Measurable fun h => cis (remEval v φ h) := hcis.comp (measurable_remEval v φ)
  have h2 : Measurable fun h => cis (osc v u h) * cis (remEval v φ h) :=
    (hcis.comp (measurable_osc v u)).mul h1
  unfold splitPhase
  rw [integral_map hT.aemeasurable h2.aestronglyMeasurable,
    integral_map hT.aemeasurable h1.aestronglyMeasurable]
  simp only [hosc, hd, hadd, ← mul_assoc]
  rw [integral_mul_const, integral_mul_const, ← mul_assoc]
  exact congrArg (· * cis d) (hp n w hw hwS u ψ)

end IGBlueprint.Lib.N24_2
