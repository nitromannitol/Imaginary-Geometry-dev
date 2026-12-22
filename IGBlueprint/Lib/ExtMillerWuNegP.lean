import IGBlueprint.Lib.ExtMillerWuNeg

/-!
# Miller–Wu, intersection dimension: small families are not hit, the probability
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ}

/-- One interval is hit soon after the restart with probability at most `C |J| ^ α`. -/
theorem Lf.hit_after (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (hn : 0 < ρ + 4 - κ / 2) {ε : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) {Q : Measure Ω} {β : Ω → CPath} [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hβ : Measurable β) (hβB : IsBrownianReal canonBM (Q.map β))
    (hind : ∀ (E : Set Ω) (D : Set CPath), MeasurableSet[(h.zt_st ε 1).measurableSpace] E →
      MeasurableSet D → Q (E ∩ β ⁻¹' D) = Q E * Q (β ⁻¹' D))
    (hfol : ∀ᵐ ω ∂P, V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω → Fol κ ρ W VL (zt W V ε 1 ω) 1 δ (β ω) ω)
    {l r : ℝ} (hlr : l < r) (hs : r - l ≤ δ / 4) :
    Q {ω | (Aj W V VL ε δ ω ∩ Icc l r).Nonempty} ≤
      ENNReal.ofReal ((2 / δ) ^ al κ ρ * (r - l) ^ al κ ρ) := by
  have hκ := h.hκ
  have hρ := h.hρ
  have hη : 0 < r - l := sub_pos.2 hlr
  set η := r - l with hηd
  set A₁ := {ω | V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω} ∩ RegM W V ε 1 δ r with hA₁
  have hA₁m : MeasurableSet[(h.zt_st ε 1).measurableSpace] A₁ :=
    (h.meas_zero ε 1).inter (h.meas_RegM ε 1 hδ r)
  set φ : Ω → ℝ := fun ω => regFlow (wr W ω) δ r (zt W V ε 1 ω) with hφ
  let code : Ω → ℤ := fun ω => ⌊φ ω / η⌋
  have hcode : Measurable[(h.zt_st ε 1).measurableSpace] code :=
    Int.measurable_floor.comp ((h.meas_pos ε 1 hδ r).div_const η)
  let F : ℤ → Set CPath := fun θ => HD κ ρ ((θ - 1) * η) ((θ + 1) * η)
  have hfl : ∀ ω, (code ω : ℝ) * η ≤ φ ω ∧ φ ω < (code ω + 1) * η := fun ω =>
    ⟨(le_div_iff₀ hη).1 (Int.floor_le _), (div_lt_iff₀ hη).1 (Int.lt_floor_add_one _)⟩
  have hup := indep_upper (p := ENNReal.ofReal ((2 / δ) ^ al κ ρ * η ^ al κ ρ)) (F := F)
    (h.zt_st ε 1).measurableSpace_le hβ hind hcode hA₁m (by
      filter_upwards [hQP.ae_le h.w0] with ω hw0 hω
      obtain ⟨h1, h2⟩ := hfl ω
      have h3 : δ ≤ φ ω := h.reg_of_mem hδ hw0 hω.2 _ ⟨NNReal.coe_nonneg _, le_rfl⟩
      have h4 : 0 < ((code ω : ℝ) - 1) * η := by nlinarith
      have h5 : ((code ω : ℝ) - 1) * η < (code ω + 1) * η := by nlinarith
      refine (HD_le hκ hρ hn hβB h4 h5).trans (ENNReal.ofReal_le_ofReal ?_)
      have h6 : ((code ω : ℝ) + 1) * η - (code ω - 1) * η = 2 * η := by ring
      have hα := (al_pos hκ hρ hn).le
      rw [h6, ← Real.mul_rpow (by positivity) hη.le, div_mul_eq_mul_div, Real.div_rpow (by positivity)
        hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hδ (h3.trans h2.le) (neg_nonpos.2 hα))
  refine le_trans (measure_mono_ae ?_) (hup.trans (mul_le_of_le_one_right zero_le prob_le_one))
  filter_upwards [hQP.ae_le h.w0, hQP.ae_le hfol, ae_of_ae_map hβ.aemeasurable (cDr_cont hκ hρ hβB)]
    with ω hw0 h1 h2
  rintro ⟨x, hx, hxl, hxr⟩
  have hreg := h.reg_of_mem hδ hw0 hx.2.1
  obtain ⟨h3, h4⟩ := hfl ω
  refine ⟨⟨hx.1, ?_⟩, h.transport' hw0 hδ h2.1 (h1 hx.1) hx hxr (η := η) (by linarith) ?_ h4⟩
  · -- the regularity set is monotone
    rcases hxr.eq_or_lt with rfl | hlt
    · exact hx.2.1
    refine h.mem_of_reg hδ hw0 fun s hs => ?_
    have h5 := hreg.fl_lt (h.wrc ω) hδ hlt hs
    rw [hreg.fl_eq hs, (hreg.up (h.wrc ω) hδ hxr).fl_eq hs] at h5
    exact (hreg s hs).trans_lt h5
  · show ((code ω : ℝ) - 1) * η ≤ φ ω - η
    linarith

/-- **Small families are hit with finite total weight.** -/
theorem Lf.neg_one (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (hn : 0 < ρ + 4 - κ / 2) (ε : ℝ≥0) {δ : ℝ}
    (hδ : 0 < δ) {ι : Type*} [Countable ι] {l r : ι → ℝ} (hlr : ∀ i, l i < r i) (d : ι → ℝ≥0∞)
    (hd : ∑' i, d i * ENNReal.ofReal ((r i - l i) ^ al κ ρ) ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' i, {ω | r i - l i ≤ δ / 4 ∧ (Aj W V VL ε δ ω ∩ Icc (l i) (r i)).Nonempty}.indicator
      (fun _ => d i) ω ≠ ∞ := by
  have hPp : IsProbabilityMeasure P := h.ev.1.isProbabilityMeasure'
  set A := {ω | V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω} with hA
  have hAm : MeasurableSet A := (h.zt_st ε 1).measurableSpace_le _ (h.meas_zero ε 1)
  -- off `A` nothing is hit
  have hoff : ∀ ω, ω ∉ A → ∑' i, {ω | r i - l i ≤ δ / 4 ∧
      (Aj W V VL ε δ ω ∩ Icc (l i) (r i)).Nonempty}.indicator (fun _ => d i) ω ≠ ∞ := fun ω hω => by
    have : ∀ i, {ω | r i - l i ≤ δ / 4 ∧ (Aj W V VL ε δ ω ∩ Icc (l i) (r i)).Nonempty}.indicator
        (fun _ => d i) ω = 0 := fun i => by
      rw [indicator_of_notMem]
      rintro ⟨_, x, hx, _⟩
      exact hω hx.1
    simp only [this, tsum_zero, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]
  suffices hs : ∀ᵐ ω ∂P, ω ∈ A → ∑' i, {ω | r i - l i ≤ δ / 4 ∧
      (Aj W V VL ε δ ω ∩ Icc (l i) (r i)).Nonempty}.indicator (fun _ => d i) ω ≠ ∞ by
    filter_upwards [hs] with ω h1
    by_cases hω : ω ∈ A
    · exact h1 hω
    · exact hoff ω hω
  by_cases hA0 : P A = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω h1 h2 using absurd h2 h1
  obtain ⟨Q, β, hQp, hQP, hPQ, hβ, hβB, hind, hfol⟩ := h.exists_pure ε 1 1 hδ hA0
  refine ae_of_ae_cond hAm (hPQ.ae_le ?_)
  set E : ι → Set Ω := fun i => {ω | r i - l i ≤ δ / 4 ∧
    (Aj W V VL ε δ ω ∩ Icc (l i) (r i)).Nonempty} with hE
  have hEi : ∀ i, Q (E i) ≤ ENNReal.ofReal ((2 / δ) ^ al κ ρ) * ENNReal.ofReal ((r i - l i) ^ al κ ρ) :=
    fun i => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      by_cases hs : r i - l i ≤ δ / 4
      · exact (measure_mono fun ω hω => hω.2).trans (h.hit_after hn hδ (hQP.trans cond_absolutelyContinuous)
          hβ hβB hind hfol (hlr i) hs)
      · have : E i = ∅ := eq_empty_of_forall_notMem fun ω hω => hs hω.1
        rw [this, measure_empty]; exact zero_le
  have hmeas : ∀ i, Measurable ((toMeasurable Q (E i)).indicator fun _ => d i) := fun i =>
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  have hint : ∫⁻ ω, ∑' i, (toMeasurable Q (E i)).indicator (fun _ => d i) ω ∂Q ≠ ∞ := by
    rw [lintegral_tsum fun i => (hmeas i).aemeasurable]
    simp only [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (2 / δ) ^ al κ ρ)) hd) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    calc d i * Q (E i) ≤ d i * (ENNReal.ofReal ((2 / δ) ^ al κ ρ) *
          ENNReal.ofReal ((r i - l i) ^ al κ ρ)) := mul_le_mul_right (hEi i) _
      _ = _ := by ring
  filter_upwards [ae_lt_top (Measurable.tsum hmeas) hint] with ω h1 _
  exact ne_top_of_le_ne_top h1.ne (ENNReal.tsum_le_tsum fun i =>
    indicator_le_indicator_of_subset (subset_toMeasurable _ _) (fun _ => zero_le) ω)

/-- **Small families are eventually not hit, off a countable set.** -/
theorem Lf.neg (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (hn : 0 < ρ + 4 - κ / 2) {ι : Type*} [Countable ι]
    {l r : ι → ℝ} (hlr : ∀ i, l i < r i) (d : ι → ℝ≥0∞)
    (hd : ∑' i, d i * ENNReal.ofReal ((r i - l i) ^ al κ ρ) ≠ ∞) :
    ∀ᵐ ω ∂P, ∃ (C : Set ℝ) (A : ℕ × ℕ → Set ℝ) (δ : ℕ × ℕ → ℝ), C.Countable ∧
      Hs (wr W ω) ⊆ C ∪ ⋃ j, A j ∧ ∀ j, 0 < δ j ∧
        ∑' i, {i | r i - l i ≤ δ j ∧ (A j ∩ Icc (l i) (r i)).Nonempty}.indicator d i ≠ ∞ := by
  have h1 : ∀ᵐ ω ∂P, ∀ j : ℕ × ℕ, _ := ae_all_iff.2 fun j => h.neg_one hn (denseSeq ℝ≥0 j.1)
    (δ := 1 / ((j.2 : ℝ) + 1)) (by positivity) hlr d hd
  filter_upwards [h1, h.ev.2.2.2.2, h.w0] with ω h2 hp hw0
  exact ⟨_, fun j => Aj W V VL (denseSeq ℝ≥0 j.1) (1 / ((j.2 : ℝ) + 1)) ω,
    fun j => 1 / ((j.2 : ℝ) + 1) / 4, countable_eat, h.cover hp hw0, fun j => ⟨by positivity, h2 j⟩⟩

end IGBlueprint.Lib.ExtMillerWu
