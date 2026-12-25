import MoTWeld.BeadReadings
import MoTWeld.CenteredReadings
import MoTWeld.DiskLaw

/-!
# The first clause of 76.3: the disk of weight `W` has all readings
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Readings

open MoT.Anc

/-- An almost sure property of `f x` is almost sure for the image law; the property need not be measurable, the law may be infinite. -/
theorem ae_map_of {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X}
    [SFinite μ] {f : X → Y} (hf : Measurable f) {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (f x)) : ∀ᵐ y ∂μ.map f, p y := by
  have h1 : ∀ᵐ x ∂μ.toFinite, p (f x) := (toFinite_absolutelyContinuous μ).ae_le h
  have h2 := MoT.S16C3B.ae_map_exists hf h1
  have h3 : μ.map f ≪ μ.toFinite.map f := (absolutelyContinuous_toFinite μ).map hf
  filter_upwards [h3.ae_le h2] with y ⟨x, hx, e⟩
  rwa [e] at hx

/-- A measure for which a positive function has finite tails is σ-finite. -/
theorem sigmaFinite_of_tail {X : Type} [MeasurableSpace X] {N : Measure X} {f : X → ℝ≥0∞} (h0 : N {x | f x = 0} = 0)
    (h : ∀ n : ℕ, N {x | ((n : ℝ≥0∞) + 1)⁻¹ < f x} < ⊤) : SigmaFinite N := by
  refine ⟨⟨⟨fun n => {x | f x = 0} ∪ {x | ((n : ℝ≥0∞) + 1)⁻¹ < f x}, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · refine (measure_union_le _ _).trans_lt ?_
    rw [h0, zero_add]; exact h n
  · refine eq_univ_of_forall fun x => ?_
    rw [mem_iUnion]
    by_cases hx : f x = 0
    · exact ⟨0, Or.inl hx⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
      refine ⟨n, Or.inr (lt_of_le_of_lt ?_ hn)⟩
      exact ENNReal.inv_le_inv.2 le_self_add

/-- **The first clause of 76.3.** -/
theorem disk_readings :
    ∀ γ W : ℝ, Rng γ W → DiskReadings γ W := by
  intro γ W hr
  obtain ⟨b1, b2, b3, b4⟩ := Disk.diskLaw γ W hr
  have hγ := hr.1
  have hc : 0 < dr γ W := diskDrift_pos hγ hr.2
  have R := beadReadings γ hγ _ hc
  have mk := measurable_chg γ conf_exp
  have mg : Measurable fun h => centerDiskAtMedian γ (chg γ quantumStrip Complex.exp h) := b2.comp mk
  refine ⟨b1, b2, fun X G hX hG => ?_, fun N hN => ?_⟩
  · refine ae_of_ae_map b1.aemeasurable ?_
    rw [b3 X G hX hG]
    refine Measure.ae_smul_measure (ae_map_of mk ?_) _
    filter_upwards [R] with h H using H.1
  · rw [(b4 N).1 hN]
    have hG : ∀ᵐ k ∂((beadMeasure γ (dr γ W)).map fun h => centerDiskAtMedian γ (chg γ quantumStrip Complex.exp h)),
        centeredStrip γ k ∧ StripReadings γ k := by
      refine ae_map_of mg ?_
      filter_upwards [R] with h H
      exact ⟨(readings_center H.1).1, (readings_center H.1).2.1⟩
    refine ⟨?_, Measure.ae_smul_measure hG _⟩
    have ma : Measurable fun k : Fld quantumStrip => areaLimit γ k univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp ((n76_1 γ hγ).1.2.1 quantumStrip).2.2.2.1
    refine sigmaFinite_of_tail (f := fun k : Fld quantumStrip => areaLimit γ k univ) ?_ fun n => ?_
    · have h0 := Measure.ae_smul_measure hG (ENNReal.ofReal (γ / (2 * dr γ W)))
      refine measure_mono_null (fun k hk => ?_) (ae_iff.1 h0)
      intro H
      exact H.1.2.1.1.ne' hk
    · obtain ⟨K, -, hK, -, ht⟩ := (anc_4_text_tails hγ).2.2.1 _ ⟨hc, diskDrift_lt hγ hr.2⟩
      have hz : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have ez : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [Measure.smul_apply, smul_eq_mul]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [Measure.map_apply mg (measurableSet_lt measurable_const ma)]
      refine lt_of_le_of_lt (measure_mono_ae ?_) ((ht _ hz).trans_lt (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top))
      filter_upwards [R] with h H hh
      have e1 : areaLimit γ (chg γ quantumStrip Complex.exp h) univ = qArea γ h univ := by
        rw [← H.2.2, Measure.map_apply Complex.measurable_exp MeasurableSet.univ, preimage_univ]
      have h3 : ((n : ℝ≥0∞) + 1)⁻¹ < areaLimit γ (centerDiskAtMedian γ (chg γ quantumStrip Complex.exp h)) univ := hh
      rw [(readings_center H.1).2.2, e1, ez] at h3
      exact h3

end MoT.Weld.Readings
