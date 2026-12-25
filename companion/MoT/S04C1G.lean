import MoT.S04C1I
import MoT.S04C1E
import MoT.S03A6B

/-!
# 4.C1b, part G: moments of the sizes at maximum zero, by unit bands
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

open MoT.S06O2 MoT.SRO3 MoT.Anc

variable {γ : ℝ}

/-- The unit band at `x`. -/
def bd (E : Type) [Norm E] (x : ℝ) : Set E := {z | ‖z‖ ∈ Icc (Real.exp x) (Real.exp (x + 1))}

/-- The weight is at most the sum of the suprema over the bands, off the origin. -/
theorem wt_le {E : Type} [NormedAddCommGroup E] (c lam : ℝ) (b : TwoSided) {x : E} (hx : x ≠ 0) :
    wt c lam b x ≤ ∑' n : ℕ, ∑ e : Bool, supE c lam n (half e b) * (bd E (unitBand e n)).indicator 1 x := by
  refine (exp_hat_le (c := c) (lam := lam) b (Real.log ‖x‖)).trans (ENNReal.tsum_le_tsum fun n => Finset.sum_le_sum fun e _ => ?_)
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  by_cases h : Real.log ‖x‖ ∈ Icc (unitBand e n) (unitBand e n + 1)
  · have h' : x ∈ bd E (unitBand e n) := ⟨(Real.le_log_iff_exp_le h0).1 h.1, (Real.log_le_iff_le_exp h0).1 h.2⟩
    rw [indicator_of_mem h, indicator_of_mem h', Pi.one_apply, mul_one]
  · rw [indicator_of_notMem h]; exact bot_le

theorem int_wt_le {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (c lam : ℝ) (b : TwoSided) {ν : Measure E} (h0 : ν {0} = 0) :
    ∫⁻ x, wt c lam b x ∂ν ≤ ∑' n : ℕ, ∑ e : Bool, supE c lam n (half e b) * ν (bd E (unitBand e n)) := by
  have hB : ∀ x, MeasurableSet (bd E x) := fun x => (isClosed_Icc.preimage continuous_norm).measurableSet
  have hm : ∀ (n : ℕ) (e : Bool), Measurable fun x : E => supE c lam n (half e b) * (bd E (unitBand e n)).indicator (1 : E → ℝ≥0∞) x :=
    fun n e => (measurable_one.indicator (hB _)).const_mul _
  have h1 : ∀ᵐ x ∂ν, x ≠ 0 := by rw [ae_iff]; simpa using h0
  refine (lintegral_mono_ae (h1.mono fun x hx => wt_le c lam b hx)).trans (le_of_eq ?_)
  rw [lintegral_tsum fun n => (Finset.measurable_fun_sum _ fun e _ => hm n e).aemeasurable]
  congr 1; funext n
  rw [lintegral_finsetSum _ fun e _ => hm n e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hB _)), lintegral_indicator_one (hB _)]

/-- One term: the two factors are independent. -/
theorem term_eq {A S : Type} [MeasurableSpace A] [MeasurableSpace S] {P : Measure A} {μ : Measure S} [SFinite μ] {f : A → ℝ≥0∞} {g : S → ℝ≥0∞}
    (hf : Measurable f) (hg : AEMeasurable g μ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ p, (f p.1 * g p.2) ^ q ∂P.prod μ = (∫⁻ x, f x ^ q ∂P) * ∫⁻ y, g y ^ q ∂μ := by
  rw [← lintegral_prod_mul (hf.pow_const q).aemeasurable (hg.pow_const q)]
  exact lintegral_congr fun p => ENNReal.mul_rpow_of_nonneg _ _ hq.le

theorem prod_moment {S : Type} [MeasurableSpace S] {μ : Measure S} [SFinite μ] {g : ℕ → Bool → S → ℝ≥0∞} (hg : ∀ n e, AEMeasurable (g n e) μ)
    {c lam q : ℝ} (hc : 0 < c) (hl : 0 < lam) (hq : 0 < q) {C : ℝ≥0∞} (hC : C < ⊤) (h : ∀ n e, ∫⁻ Y, g n e Y ^ q ∂μ ≤ C) :
    ∫⁻ p, (∑' n : ℕ, ∑ e : Bool, supE c lam n (half e p.1) * g n e p.2) ^ q ∂twoSided.prod μ < ⊤ := by
  obtain ⟨C', hC', d, hd, hs⟩ := supE_moment hc hl hq
  have m1 : ∀ (n : ℕ) (e : Bool), Measurable fun b : TwoSided => supE c lam n (half e b) := fun n e => (measurable_supE c lam n).comp (half_law e).measurable
  have m2 : ∀ (n : ℕ) (e : Bool), AEMeasurable (fun p : TwoSided × S => supE c lam n (half e p.1) * g n e p.2) (twoSided.prod μ) := fun n e =>
    ((m1 n e).comp measurable_fst).aemeasurable.mul (hg n e).comp_snd
  have hb : ∀ (n : ℕ) (e : Bool), ∫⁻ p : TwoSided × S, (supE c lam n (half e p.1) * g n e p.2) ^ q ∂twoSided.prod μ ≤
      C' * C * ENNReal.ofReal (Real.exp (-d * n)) := fun n e => by
    rw [term_eq (m1 n e) (hg n e) hq]
    calc _ ≤ C' * ENNReal.ofReal (Real.exp (-d * n)) * C := mul_le_mul' (hs e n) (h n e)
      _ = _ := by ring
  exact two_moment m2 hq hd (ENNReal.mul_lt_top hC' hC) hb

/-- **Moments by bands**: the path and the lateral masses `ν Y` are independent. -/
theorem band_moment {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {S : Type} [MeasurableSpace S] {μ : Measure S}
    [SFinite μ] {ν : S → Measure E} (h0 : ∀ᵐ Y ∂μ, ν Y {0} = 0) (hm : ∀ x, AEMeasurable (fun Y => ν Y (bd E x)) μ) {c lam q : ℝ} (hc : 0 < c)
    (hl : 0 < lam) (hq : 0 < q) {C : ℝ≥0∞} (hC : C < ⊤) (h : ∀ x, ∫⁻ Y, ν Y (bd E x) ^ q ∂μ ≤ C) :
    ∫⁻ p, (∫⁻ x, wt c lam p.1 x ∂ν p.2) ^ q ∂twoSided.prod μ < ⊤ := by
  have hz : ∀ᵐ p ∂twoSided.prod μ, ν p.2 {0} = 0 := Measure.quasiMeasurePreserving_snd.ae h0
  have h1 := prod_moment (g := fun n e Y => ν Y (bd E (unitBand e n))) (fun n e => hm _) hc hl hq hC fun n e => h _
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h1
  filter_upwards [hz] with p hp
  exact ENNReal.rpow_le_rpow (int_wt_le c lam p.1 hp) hq.le

/-! ## The two sizes -/

/-- Moments of the area at maximum zero, `0 < q < min(1, 2/k)`. -/
theorem area_moment (hγ : γ ∈ Ioo 0 2) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (hq' : q < min 1 (2 / γ ^ 2)) :
    ∫⁻ p, (∫⁻ z, wt c γ p.1 z ∂qArea γ (latField γ p.2)) ^ q ∂fieldSample hWin latH < ⊤ := by
  obtain ⟨C, hC, h⟩ := (S03A6B.band_moments hγ).1 q hq hq'
  have hB : ∀ x, MeasurableSet (bd ℂ x) := fun x => (isClosed_Icc.preimage continuous_norm).measurableSet
  refine band_moment (ν := fun Y => qArea γ (latField γ Y)) ?_ (fun x => ?_) hc hγ.1 hq hC h
  · filter_upwards [base_ae hγ] with Y hY
    refine measure_mono_null (fun z hz => ?_) hY.area.self.lim.1
    rw [mem_singleton_iff] at hz
    exact fun h => S03S2.half_nz h hz
  · exact ((Measure.measurable_coe (hB x)).comp (S03A2M.area_borel γ hWin).1).comp_aemeasurable (aem_lat γ)

theorem bank_bd (h : HField) (s : Side) (x : ℝ) :
    (qLen γ h).restrict s.ray (bd ℝ x) = bankLen γ h s (Icc (Real.exp x) (Real.exp (x + 1))) := by
  have hB : MeasurableSet (bd ℝ x) := (isClosed_Icc.preimage continuous_norm).measurableSet
  rw [Measure.restrict_apply hB, bankLen, Measure.restrict_apply measurableSet_Icc,
    Measure.map_apply (measurable_const_mul _) (measurableSet_Icc.inter measurableSet_Ioi)]
  congr 1; ext t
  have e : 0 < s.sign * t → ‖t‖ = s.sign * t := fun h => by
    have h1 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rw [Real.norm_eq_abs, ← abs_of_pos h, abs_mul, h1, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have h3 : ‖t‖ ∈ Icc _ _ := h1
    rw [e h2] at h3; exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    show ‖t‖ ∈ Icc _ _
    rw [e h2]; exact h1

/-- Moments of the length of a bank at maximum zero, `0 < q ≤ 1`. -/
theorem bank_moment (hγ : γ ∈ Ioo 0 2) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (hq' : q ≤ 1) (s : Side) :
    ∫⁻ p, (∫⁻ x, wt c (γ / 2) p.1 x ∂(qLen γ (latField γ p.2)).restrict s.ray) ^ q ∂fieldSample hWin latH < ⊤ := by
  obtain ⟨C, hC, h⟩ := (S03A6B.band_moments hγ).2.2
  have hB : ∀ x, MeasurableSet (bd ℝ x) := fun x => (isClosed_Icc.preimage continuous_norm).measurableSet
  have hm : ∀ x, AEMeasurable (fun Y => (qLen γ (latField γ Y)).restrict s.ray (bd ℝ x)) (gaussField hWin latH) := fun x => by
    simp only [Measure.restrict_apply (hB x), qLen_eq]
    exact ((Measure.measurable_coe ((hB x).inter (ray_open s).measurableSet)).comp (S03A2M.edge_borel γ flat0).1).comp_aemeasurable (aem_lat γ)
  refine band_moment (ν := fun Y => (qLen γ (latField γ Y)).restrict s.ray) (Eventually.of_forall fun Y => ?_) hm hc (half_pos hγ.1) hq
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC⟩) fun x => ?_
  · rw [Measure.restrict_apply (measurableSet_singleton _)]
    have : ({0} : Set ℝ) ∩ s.ray = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 => ray_ne s h2 h1
    rw [this, measure_empty]
  · refine (lintegral_mono fun Y => S03A6B.rpow_le_one_add hq hq' _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    simp only [bank_bd]
    exact add_le_add le_rfl (h s x)

end MoT.S04C1
