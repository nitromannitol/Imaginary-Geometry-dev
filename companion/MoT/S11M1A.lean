import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N76_1FinRefl
import LQGMetric.Papers.DFGPS.L2_1Cont
import Mathlib

/-!
# 11.M1, part A: weighting two measures with equal lengths

`side`, `weigh`: if `ν [a_r, 0] = ν [0, b_r]` for all `r ≤ t`, and a density has the same values at `a_r` and `b_r`, then the
weighted lengths of `[a_t, 0]` and `[0, b_t]` are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S11M1

/-- One side, read in the time `r`. -/
theorem side {b : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hb : StrictMonoOn b (Icc 0 t)) (hbc : ContinuousOn b (Icc 0 t)) (b0 : b 0 = 0)
    {ν : Measure ℝ} (h0 : ν {0} = 0) {g G : ℝ → ℝ≥0∞} (hG : Measurable G) (hg : ∀ r ∈ Ioc 0 t, g (b r) = G r) :
    ∃ μ : Measure ℝ, ∫⁻ x in Icc 0 (b t), g x ∂ν = ∫⁻ r, G r ∂μ ∧
      ∀ r, μ (Iic r) = if 0 ≤ r then ν (Icc 0 (b (min r t))) else 0 := by
  have h0m : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have htm : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have him : ∀ x ∈ Icc 0 (b t), x ∈ b '' Icc 0 t := fun x hx =>
    intermediate_value_Icc ht hbc (by rwa [b0])
  let q : ℝ → ℝ := Function.invFunOn b (Icc 0 t)
  have q1 : ∀ x ∈ Icc 0 (b t), q x ∈ Icc 0 t := fun x hx => Function.invFunOn_mem (him x hx)
  have q2 : ∀ x ∈ Icc 0 (b t), b (q x) = x := fun x hx => Function.invFunOn_eq (him x hx)
  have qm : MonotoneOn q (Icc 0 (b t)) := fun x hx y hy hxy => by
    rw [← hb.le_iff_le (q1 x hx) (q1 y hy), q2 x hx, q2 y hy]; exact hxy
  have hqa : AEMeasurable q (ν.restrict (Icc 0 (b t))) := aemeasurable_restrict_of_monotoneOn measurableSet_Icc qm
  refine ⟨(ν.restrict (Icc 0 (b t))).map q, ?_, fun r => ?_⟩
  · rw [lintegral_map' hG.aemeasurable hqa]
    refine lintegral_congr_ae ?_
    have h1 : ∀ᵐ x ∂ν, x ≠ 0 := by rw [ae_iff]; simpa using h0
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with x hx0 hx
    have : q x ≠ 0 := fun h => hx0 (by rw [← q2 x hx, h, b0])
    rw [← hg (q x) ⟨lt_of_le_of_ne (q1 x hx).1 this.symm, (q1 x hx).2⟩, q2 x hx]
  · rw [Measure.map_apply_of_aemeasurable hqa measurableSet_Iic, Measure.restrict_apply₀ (hqa.nullMeasurable measurableSet_Iic)]
    split_ifs with hr
    · congr 1
      have hm : min r t ∈ Icc 0 t := ⟨le_min hr ht, min_le_right _ _⟩
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2.1, ?_⟩
        rw [← q2 x h2]
        exact (hb.le_iff_le (q1 x h2) hm).2 (le_min h1 (q1 x h2).2)
      · intro h
        have hx : x ∈ Icc 0 (b t) := ⟨h.1, h.2.trans ((hb.le_iff_le hm htm).2 (min_le_right _ _))⟩
        refine ⟨?_, hx⟩
        have h2 := h.2
        rw [← q2 x hx, hb.le_iff_le (q1 x hx) hm] at h2
        exact h2.trans (min_le_left _ _)
    · have : q ⁻¹' Iic r ∩ Icc 0 (b t) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
        exact fun h1 h2 => hr ((q1 x h2).1.trans h1)
      rw [this, measure_empty]

/-- **Equal lengths stay equal** under a density which has the same value at `a_r` and `b_r`. -/
theorem weigh {a b : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : StrictAntiOn a (Icc 0 t)) (hac : ContinuousOn a (Icc 0 t)) (a0 : a 0 = 0)
    (hb : StrictMonoOn b (Icc 0 t)) (hbc : ContinuousOn b (Icc 0 t)) (b0 : b 0 = 0) {ν : Measure ℝ} (h0 : ν {0} = 0)
    (he : ∀ r ∈ Icc 0 t, ν (Icc (a r) 0) = ν (Icc 0 (b r))) (hf : ν (Icc 0 (b t)) < ⊤) {g G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hga : ∀ r ∈ Ioc 0 t, g (a r) = G r) (hgb : ∀ r ∈ Ioc 0 t, g (b r) = G r) :
    ∫⁻ x in Icc (a t) 0, g x ∂ν = ∫⁻ x in Icc 0 (b t), g x ∂ν := by
  have en : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have pre : ∀ y : ℝ, (Neg.neg : ℝ → ℝ) ⁻¹' Icc 0 (-y) = Icc y 0 := fun y => by
    ext x; simp only [mem_preimage, mem_Icc, neg_nonneg, neg_le_neg_iff]; tauto
  have mI : ∀ y : ℝ, (ν.map Neg.neg) (Icc 0 (-y)) = ν (Icc y 0) := fun y => by rw [en.map_apply, pre]
  obtain ⟨μ₁, h1, k1⟩ := side (b := fun r => -a r) (ν := ν.map Neg.neg) (g := fun x => g (-x)) ht
    (fun x hx y hy hxy => neg_lt_neg (ha hx hy hxy)) hac.neg (by simp [a0]) (by
      rw [en.map_apply]; simpa using h0) hG fun r hr => by simpa using hga r hr
  obtain ⟨μ₂, h2, k2⟩ := side ht hb hbc b0 h0 hG hgb
  have e1 : ∫⁻ x in Icc 0 (-a t), g (-x) ∂(ν.map Neg.neg) = ∫⁻ x in Icc (a t) 0, g x ∂ν := by
    rw [en.restrict_map, en.lintegral_map, pre]; simp only [neg_neg]
  have hm : ∀ r, 0 ≤ r → min r t ∈ Icc 0 t := fun r hr => ⟨le_min hr ht, min_le_right _ _⟩
  have hk : ∀ r, μ₁ (Iic r) = μ₂ (Iic r) := fun r => by
    rw [k1, k2]
    split_ifs with hr
    · rw [mI, he _ (hm r hr)]
    · rfl
  have hfin : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    have hl : Tendsto (fun n : ℕ => μ₂ (Iic (n : ℝ))) atTop (𝓝 (μ₂ univ)) := by
      have hu : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
        ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge x
      rw [← hu]
      exact tendsto_measure_iUnion_atTop fun m n hmn => Iic_subset_Iic.2 (Nat.cast_le.2 hmn)
    refine lt_of_le_of_lt (le_of_tendsto' hl fun n => ?_) hf
    rw [k2, ite_eq_left (Nat.cast_nonneg n)]
    exact measure_mono (Icc_subset_Icc le_rfl
      ((hb.le_iff_le (hm n (Nat.cast_nonneg n)) ⟨ht, le_rfl⟩).2 (min_le_right _ _)))
  have hfin1 : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    have hl : ∀ μ : Measure ℝ, Tendsto (fun n : ℕ => μ (Iic (n : ℝ))) atTop (𝓝 (μ univ)) := fun μ => by
      have hu : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
        ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge x
      rw [← hu]
      exact tendsto_measure_iUnion_atTop fun m n hmn => Iic_subset_Iic.2 (Nat.cast_le.2 hmn)
    rw [tendsto_nhds_unique (hl μ₁) ((hl μ₂).congr fun n => (hk n).symm)]
    exact measure_lt_top _ _
  have : μ₁ = μ₂ := Measure.ext_of_Iic μ₁ μ₂ hk
  rw [← e1, h1, h2, this]

end MoT.S11M1
