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
import IGBlueprint.Lib.N24_2_FieldRead

/-! For coefficients along tests the harmonic calibration of a circular word drops out. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open LQGMetric (measurable_distOn_apply measurable_distOn_iff)

def osc {n : ℕ} (v : Fin n → DiskTest) (u : Fin n → ℝ) (h : DiskField) :=
  ∑ i, u i * h (dirTest (v i))

def remEval {n : ℕ} (v : Fin n → DiskTest) (φ : DiskTest) (h : DiskField) :=
  h φ - ∑ i, h (dirTest (v i)) * regular dWin (v i) φ

def splitPhase {n : ℕ} (M : Measure DiskField) (v : Fin n → DiskTest)
    (u : Fin n → ℝ) (φ : DiskTest) : Prop :=
  (∫ h, cis (osc v u h) * cis (remEval v φ h) ∂M) =
    charGaussian 0 (∑ i, (u i)^2) * (∫ h, cis (remEval v φ h) ∂M)

def projOn (M : Measure DiskField) (A : Set ℂ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → DiskTest), OrthonormalTests v →
    (∀ i, tsupport (⇑(v i)) ⊆ A) → ∀ u φ, splitPhase M v u φ

theorem measurable_osc {n : ℕ} (v : Fin n → DiskTest) (u : Fin n → ℝ) :
    Measurable (osc v u) :=
  Finset.measurable_sum _ fun _ _ => (measurable_distOn_apply _).const_mul _

theorem measurable_remEval {n : ℕ} (v : Fin n → DiskTest) (φ : DiskTest) :
    Measurable (remEval v φ) :=
  (measurable_distOn_apply _).sub
    (Finset.measurable_sum _ fun _ _ => (measurable_distOn_apply _).mul_const _)

theorem frame_read {n : ℕ} (v : Fin n → DiskTest) (u : Fin n → ℝ) (φ : DiskTest)
    (a : CircleWord) (q C : ℝ) :
    Measurable (osc v u) ∧ Measurable (remainder v (a.harmonic q C)) ∧
      (∀ h : DiskField, (∑ i, u i * coefficients v (a.harmonic q C) h i) = osc v u h) ∧
      ∀ h : DiskField, remainder v (a.harmonic q C) h φ = remEval v φ h := by
  have hco : ∀ (h : DiskField) (i : Fin n),
      coefficients v (a.harmonic q C) h i = h (dirTest (v i)) := fun h i => by
    unfold coefficients
    rw [sub_apply, disk_regular_dirTest_zero a q C (v i), sub_zero]
  have hrem : ∀ (h : DiskField) (ψ : DiskTest),
      remainder v (a.harmonic q C) h ψ = remEval v ψ h := fun h ψ => by
    unfold remainder remEval
    rw [sub_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hco h i]
    rfl
  refine ⟨measurable_osc v u, measurable_distOn_iff.2 fun ψ => ?_,
    fun h => Finset.sum_congr rfl fun i _ => by rw [hco], fun h => hrem h φ⟩
  simp only [hrem]
  exact measurable_remEval v ψ

end IGBlueprint.Lib.N24_2
