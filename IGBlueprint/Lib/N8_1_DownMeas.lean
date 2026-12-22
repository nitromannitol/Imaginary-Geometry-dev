import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_RemRead
import IGBlueprint.Lib.N8_1_DownChart
import IGBlueprint.Lib.N8_1_PassValueMeas
/-! 8.1/113: the downward continuation test is measurable and bounded. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
def downPay8 (k : ℝ) (s : Side) (φ : Curve → ℝ) (q : (Curve × Wall) × HField) : ℝ :=
  φ ((N8_2From73.arcCode k ((s,q.1.2),q.2)).map (foldChart (downCode8 s q.1.1)))

def downMean8 (k : ℝ) (s : Side) (φ : Curve → ℝ) (C : Curve) (w : Wall) : ℝ :=
  ∫ g, downPay8 k s φ ((C,w),g) ∂(passWord k s w).field k

def downTest8 (k : ℝ) (s : Side) (u : Wall) (φ : Curve → ℝ) (p : CodedCursor) : ℝ :=
  downMean8 k s φ p.2.2.2 (rem8 s u p.2.2.2)

theorem measurable_downPay8 {k : ℝ} (hk : ordinary k) (s : Side) {φ : Curve → ℝ} (hc : Continuous φ) :
    Measurable (downPay8 k s φ) := by
  have harc : Measurable fun q : (Curve × Wall) × HField =>
      N8_2From73.arcCode k ((s,q.1.2),q.2) :=
    (N8_2From73.measurable_arcCode hk).comp
      (((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have hchart : Measurable fun q : (Curve × Wall) × HField => downCode8 s q.1.1 :=
    (DownChart s).1.comp (measurable_fst.comp measurable_fst)
  have h := N8_2FoldRead.continuous_foldRead.measurable.comp (hchart.prodMk harc)
  unfold downPay8
  exact hc.measurable.comp h

theorem abs_downPay8_le {k : ℝ} {s : Side} {φ : Curve → ℝ} {M : ℝ} (hb : ∀ C, |φ C| ≤ M)
    (q : (Curve × Wall) × HField) : |downPay8 k s φ q| ≤ M := hb _

theorem measurable_downMean8 {k : ℝ} (hk : ordinary k) (s : Side) {φ : Curve → ℝ}
    (hc : Continuous φ) : Measurable fun x : Curve × Wall => downMean8 k s φ x.1 x.2 := by
  let κ : Kernel (Curve × Wall) HField := ⟨fun x => (passWord k s x.2).field k,
    (measurable_word_field k hk.1).comp ((measurable_passWord k s).comp measurable_snd)⟩
  haveI : IsMarkovKernel κ := ⟨fun x => isProbabilityMeasure_word_field hk.1 (passWord k s x.2)⟩
  exact ((measurable_downPay8 hk s hc).stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ)).measurable

theorem abs_downMean8_le {k : ℝ} (hk : ordinary k) {s : Side} {φ : Curve → ℝ} {M : ℝ}
    (hb : ∀ C, |φ C| ≤ M) (C : Curve) (w : Wall) : |downMean8 k s φ C w| ≤ M := by
  haveI := isProbabilityMeasure_word_field hk.1 (passWord k s w)
  have h := norm_integral_le_of_norm_le_const (μ := (passWord k s w).field k) (C := M)
    (f := fun g => downPay8 k s φ ((C,w),g))
    (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact abs_downPay8_le hb _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

attribute [local irreducible] downMean8 rem8 in
theorem DownMeas {k : ℝ} (hk : ordinary k) (s : Side) (u : Wall) {φ : Curve → ℝ} (hc : Continuous φ) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ C, |φ C| ≤ M) :
    Measurable (downPay8 k s φ) ∧ (∀ q, |downPay8 k s φ q| ≤ M) ∧
    Measurable (downTest8 k s u φ) ∧ ∀ p, |downTest8 k s u φ p| ≤ M := by
  refine ⟨measurable_downPay8 hk s hc, fun q => abs_downPay8_le hb q, ?_,
    fun p => abs_downMean8_le hk hb _ _⟩
  have hpast : Measurable fun p : CodedCursor => p.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h := (measurable_downMean8 hk s hc).comp (hpast.prodMk ((RemRead s u).1.comp hpast))
  exact h

end IGBlueprint.Lib.N8_1StageAlign
