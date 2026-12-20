import IGBlueprint.Lib.N21_1RestartProbability
import IGBlueprint.Couplings

/-! Compare the two actual field martingales on a common stopped path
space. Girsanov changes the measure of that path space, and hence the
predictable-sum limits must first be transferred to a common measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- Absolute continuity of finite path laws preserves convergence of the
actual predictable sums in probability. -/
theorem ambient_tendstoInMeasure_of_ac (hPQ : P ≪ Q) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (f n) Q) (h : TendstoInMeasure Q f atTop g) :
    TendstoInMeasure P f atTop g := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).mono_ac hPQ)).2
  intro ns hns
  obtain ⟨a,ha,hlim⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨a,ha,hPQ.ae_le hlim⟩

/-- Subtract the actual two stopped conditional means after changing
measure on the common path record. The right side is the difference of
the two tested innovations, with the initial means restored. -/
theorem stopped_mean_difference {U V : Window}
    {B B' : ℝ≥0 → Ω → ℝ} {τ τ' : Ω → ℝ≥0∞}
    {p p' : Ω → ℝ≥0 → ℂ → ℝ} {m m' : ℂ → ℝ} {D E : Ω → Set ℂ}
    {M : Ω → Fld U} {M' : Ω → Fld V}
    (hPQ : P ≪ Q) (hM : FieldMartAt P B τ p m D M)
    (hM' : FieldMartAt Q B' τ' p' m' E M')
    (φ : Test U) (ψ : Test V)
    (hf : ∀ n, AEStronglyMeasurable
      (predictableSum (fun ω t => against (p ω t) φ) B τ n) P)
    (hg : ∀ n, AEStronglyMeasurable
      (predictableSum (fun ω t => against (p' ω t) ψ) B' τ' n) Q) :
    TendstoInMeasure P (fun n ω =>
      predictableSum (fun ω t => against (p ω t) φ) B τ n ω -
      predictableSum (fun ω t => against (p' ω t) ψ) B' τ' n ω) atTop
      (fun ω => (M' ω ψ - M ω φ) - (against m' ψ - against m φ)) := by
  have h := N21_1Pair.restart_tendstoInMeasure_sub hf (fun n => (hg n).mono_ac hPQ)
    (hM.1 φ) (ambient_tendstoInMeasure_of_ac hPQ hg (hM'.1 ψ))
  refine h.congr_right (Eventually.of_forall fun ω => ?_)
  change (against m φ - M ω φ) - (against m' ψ - M' ω ψ) = _
  ring

end IGBlueprint.Lib.N4_1
