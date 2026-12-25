import LQGMetric.Dimension.GMCMomentPos2
import MoT.S03A9BB
import MoT.S03A5D
import MoT.S03A2C

/-!
# A9b, part C: the approximants on small balls, a homothety, and the closed half of the portmanteau theorem
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A9B

open MoT.S03A1A MoT.S03A2 MoT.S03A5

section Mass
variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Sch X} {U : Window} {h : Ω → Fld U} {Y : ℝ × X → Ω → ℝ} {K A : Set X}
  {s₀ b C : ℝ} {ν : Measure X} [SFinite ν]

/-- The averaged density as an integral over the scales. -/
theorem Wck.den_eq (H : Wck S P h Y K s₀ b C) {j : ℕ} (hj : s₀ ≤ 2 ^ j) {t : X} (ht : t ∈ K) (ω : Ω) :
    ENNReal.ofReal (S.den (h ω) (2 ^ j) t) = ∫⁻ s, ENNReal.ofReal (S.D (h ω) s t) ∂kap j := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hle : (2 : ℝ) ^ j ≤ 2 * 2 ^ j := by linarith
  have hi := S.int_D (h ω) (a := (2 : ℝ) ^ j) (b := 2 * 2 ^ j) (t := t) fun s hs => by
    rw [uIcc_of_le hle] at hs; exact H.ok s (hj.trans hs.1) t ht
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hi
  unfold Sch.den kap
  rw [lintegral_smul_measure, smul_eq_mul]
  push_cast
  rw [intervalIntegral.integral_of_le hle, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun s => S.D_nonneg _ _ _)]

/-- The integral of the Wick exponentials over the scales of number `j` and the points of `B`. -/
def Wm (Y : ℝ × X → Ω → ℝ) (P : Measure Ω) (ν : Measure X) (j : ℕ) (B : Set X) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in B, ∫⁻ s, wk Y P (s, t) ω ∂kap j ∂ν

/-- **The mass of the approximants**, up to constants. -/
theorem Wck.mass (H : Wck S P h Y K s₀ b C) (hK : IsCompact K) (hKA : K ⊆ A) {j : ℕ} (hj : s₀ ≤ 2 ^ j) {ω : Ω} {m : ℕ → Measure X}
    (hm : Rep S ν (h ω) A m) {B : Set X} (hB : MeasurableSet B) (hBK : B ⊆ K) :
    ex (-C) * Wm Y P ν j B ω ≤ m j B ∧ m j B ≤ ex C * Wm Y P ν j B ω := by
  have e1 : m j B = ∫⁻ t in B, ∫⁻ s, ENNReal.ofReal (S.D (h ω) s t) ∂kap j ∂ν := by
    have h1 := congrArg (fun μ : Measure X => μ B) (hm K hK hKA j)
    simp only [Measure.restrict_apply hB, inter_eq_left.2 hBK, withDensity_apply _ hB, Measure.restrict_restrict hB] at h1
    rw [h1]
    exact setLIntegral_congr_fun hB fun t ht => H.den_eq hj (hBK ht) ω
  rw [e1]
  unfold Wm
  have hs : ∀ᵐ s ∂kap j, s₀ ≤ s := (kap_ae j).mono fun s hs => hj.trans hs
  constructor
  · rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
    refine setLIntegral_mono' hB fun t ht => ?_
    rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
    exact lintegral_mono_ae (hs.mono fun s hs => H.lo s hs t (hBK ht) ω)
  · rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
    refine setLIntegral_mono' hB fun t ht => ?_
    rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
    exact lintegral_mono_ae (hs.mono fun s hs => H.up s hs t (hBK ht) ω)

omit [ProperSpace X] [SecondCountableTopology X] in
/-- Portmanteau for a compact set inside an open set. -/
theorem vg_closed [ProperSpace X] {m : ℕ → Measure X} {μ : Measure X} (h : Vg A m μ) (hf : LocFin A m) {z : X} {r : ℝ} (hr : 0 < r)
    (hA : Metric.ball z r ⊆ A) : limsup (fun j => m j (Metric.closedBall z (r / 2))) atTop ≤ μ (Metric.ball z r) := by
  set L := Metric.closedBall z (r / 2)
  have hL : IsCompact L := isCompact_closedBall _ _
  obtain ⟨f, hf1, hf0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hL (Metric.isOpen_ball (x := z) (ε := 3 / 4 * r)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (Metric.closedBall_subset_ball (by linarith)))
  have hs : tsupport f ⊆ Metric.closedBall z (3 / 4 * r) := closure_minimal (fun x hx => Metric.ball_subset_closedBall (by
    by_contra hn; exact hx (hf0 hn))) Metric.isClosed_closedBall
  have hs' : tsupport f ⊆ Metric.ball z r := hs.trans (Metric.closedBall_subset_ball (by linarith))
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (h.2.2 f f.continuous hfc (hs'.trans hA))
  have hup : ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ (Metric.ball z r) := by
    refine (ofReal_integral_le _).trans ?_
    calc _ ≤ ∫⁻ x, (Metric.ball z r).indicator 1 x ∂μ := lintegral_mono fun x => by
          by_cases hx : x ∈ Metric.ball z r
          · rw [indicator_of_mem hx]
            simpa using ENNReal.ofReal_le_ofReal (hf01 x).2
          · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs' h)]; simp
      _ = _ := lintegral_indicator_one Metric.isOpen_ball.measurableSet
  refine le_trans ?_ hup
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hf _ hfc.isCompact (hs'.trans hA)] with j hj
  have hi : Integrable f (m j) := integrable_cc f.continuous hfc subset_rfl hj
  show _ ≤ ENNReal.ofReal (∫ x, f x ∂(m j))
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hf01 x).1), ← lintegral_indicator_one hL.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ L
  · rw [indicator_of_mem hx, hf1 hx]; simp
  · rw [indicator_of_notMem hx]; exact zero_le

end Mass

section Scale
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure]

/-- A homothety. -/
theorem lint_homothety {f : X → ℝ≥0∞} (hf : Measurable f) (z : X) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    ∫⁻ w in Metric.ball z (r * ρ), f w ∂ν = ENNReal.ofReal (r ^ Module.finrank ℝ X) * ∫⁻ t in Metric.ball 0 ρ, f (z + r • t) ∂ν := by
  set F := (Metric.ball z (r * ρ)).indicator f with hF
  have mF : Measurable F := hf.indicator Metric.isOpen_ball.measurableSet
  have e1 : ∀ t, (Metric.ball (0 : X) ρ).indicator (fun t => f (z + r • t)) t = F (z + r • t) := fun t => by
    have : t ∈ Metric.ball (0 : X) ρ ↔ z + r • t ∈ Metric.ball z (r * ρ) := by
      rw [mem_ball_zero_iff, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_iff_right₀ hr).symm
    by_cases ht : t ∈ Metric.ball (0 : X) ρ
    · rw [indicator_of_mem ht, hF, indicator_of_mem (this.1 ht)]
    · rw [indicator_of_notMem ht, hF, indicator_of_notMem fun h => ht (this.2 h)]
  have e2 : ∫⁻ t, F (z + r • t) ∂ν = ENNReal.ofReal |(r ^ Module.finrank ℝ X)⁻¹| * ∫⁻ w, F w ∂ν := by
    have h1 := lintegral_map (μ := ν) (g := fun t : X => r • t) (f := fun w => F (z + w)) (mF.comp (measurable_const_add z))
      (measurable_const_smul r)
    rw [← h1, Measure.map_addHaar_smul ν hr.ne', lintegral_smul_measure, lintegral_add_left_eq_self, smul_eq_mul]
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
  simp only [e1]
  rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

end Scale

end MoT.S03A9B
