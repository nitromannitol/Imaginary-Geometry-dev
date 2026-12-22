import IGBlueprint.Couplings

/-!
# Node 21.1, Fact 4: predictable sums whose integrand vanishes on a time interval

Both statements are for one sample.

* `predictableSum_eq_zero`: if the integrand vanishes up to time `t`, the block-average sums stopped
  at `t` are zero.
* `predictableSum_eventually_eq`: if the integrand vanishes from a time `s < s'` on, the block-average
  sums stopped at `s'` and at a later time `t` agree once the mesh is small.
* `ae_eq_of_eventually_eq`: limits in measure of two sequences agree almost surely at the points where
  the sequences are eventually equal. This needs no measurability of the set of such points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Sealed

variable {Ω : Type}

theorem predictableSum_const (p : Ω → ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    predictableSum p B (fun _ => (t:ℝ≥0∞)) n ω = ∑ i ∈ Finset.range ((n+1)^2),
      ((∫ u in (((i-1:ℕ):ℝ) * ((n:ℝ)+1)⁻¹)..((i:ℝ) * ((n:ℝ)+1)⁻¹), p ω u.toNNReal) / ((n:ℝ)+1)⁻¹) *
        (B (min t (((i+1:ℕ):ℝ) * ((n:ℝ)+1)⁻¹).toNNReal) ω -
          B (min t ((i:ℝ) * ((n:ℝ)+1)⁻¹).toNNReal) ω) := by
  unfold predictableSum
  simp only [← ENNReal.coe_min, ENNReal.toNNReal_coe]

theorem integral_zero_block {f : ℝ≥0 → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ u : ℝ, x < u → u ≤ y → f u.toNNReal = 0) : ∫ u in x..y, f u.toNNReal = 0 := by
  refine intervalIntegral.integral_zero_ae (ae_of_all _ fun u hu => ?_)
  rw [uIoc_of_le hxy] at hu
  exact h u hu.1 hu.2

theorem block_le (n i : ℕ) : ((i-1:ℕ):ℝ) * ((n:ℝ)+1)⁻¹ ≤ (i:ℝ) * ((n:ℝ)+1)⁻¹ :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le i 1) (by positivity)

theorem predictableSum_eq_zero {p : Ω → ℝ≥0 → ℝ} (B : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (n : ℕ) {ω : Ω}
    (h : ∀ u ≤ t, p ω u = 0) : predictableSum p B (fun _ => (t:ℝ≥0∞)) n ω = 0 := by
  rw [predictableSum_const]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases le_total ((i:ℝ) * ((n:ℝ)+1)⁻¹).toNNReal t with hi | hi
  · rw [integral_zero_block (block_le n i) fun u _ hu => h _ ((Real.toNNReal_mono hu).trans hi),
      zero_div, zero_mul]
  · have hi' : t ≤ (((i+1:ℕ):ℝ) * ((n:ℝ)+1)⁻¹).toNNReal := hi.trans (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)))
    rw [min_eq_left hi, min_eq_left hi', sub_self, mul_zero]

theorem predictableSum_eventually_eq {p : Ω → ℝ≥0 → ℝ} (B : ℝ≥0 → Ω → ℝ) {s s' t : ℝ≥0}
    (hs : s < s') (ht : s' ≤ t) {ω : Ω} (h : ∀ u, s ≤ u → p ω u = 0) :
    ∀ᶠ n in atTop, predictableSum p B (fun _ => (s':ℝ≥0∞)) n ω =
      predictableSum p B (fun _ => (t:ℝ≥0∞)) n ω := by
  have hδ : Tendsto (fun n : ℕ => 2 * ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  filter_upwards [hδ.eventually (ge_mem_nhds (sub_pos.2 (NNReal.coe_lt_coe.2 hs)))] with n hn
  rw [predictableSum_const, predictableSum_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_or_gt (((i+1:ℕ):ℝ) * ((n:ℝ)+1)⁻¹).toNNReal s' with hi | hi
  · have hi' : ((i:ℝ) * ((n:ℝ)+1)⁻¹).toNNReal ≤ s' := (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity))).trans hi
    rw [min_eq_right hi, min_eq_right hi', min_eq_right (hi.trans ht), min_eq_right (hi'.trans ht)]
  · have hz : ∫ u in (((i-1:ℕ):ℝ) * ((n:ℝ)+1)⁻¹)..((i:ℝ) * ((n:ℝ)+1)⁻¹), p ω u.toNNReal = 0 := by
      refine integral_zero_block (block_le n i) fun u hu _ => h _ (NNReal.le_toNNReal_of_coe_le ?_)
      have h1 : (s':ℝ) < ((i+1:ℕ):ℝ) * ((n:ℝ)+1)⁻¹ := Real.lt_toNNReal_iff_coe_lt.1 hi
      have h2 : ((i+1:ℕ):ℝ) - 2 ≤ ((i-1:ℕ):ℝ) := by
        have : i ≤ (i-1) + 1 := by omega
        have : (i:ℝ) ≤ ((i-1:ℕ):ℝ) + 1 := by exact_mod_cast this
        push_cast
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹)
      rw [sub_mul] at h3
      linarith
    rw [hz, zero_div, zero_mul, zero_mul]

theorem ae_eq_of_eventually_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : TendstoInMeasure μ f atTop g)
    (h' : TendstoInMeasure μ f' atTop g') :
    ∀ᵐ x ∂μ, (∀ᶠ n in atTop, f n x = f' n x) → g x = g' x := by
  obtain ⟨u, hu, hu'⟩ := h.exists_seq_tendsto_ae
  have h1 : TendstoInMeasure μ (fun n => f' (u n)) atTop g' :=
    fun ε hε => (h' ε hε).comp hu.tendsto_atTop
  obtain ⟨v, hv, hv'⟩ := h1.exists_seq_tendsto_ae
  filter_upwards [hu', hv'] with x hx hx' he
  refine tendsto_nhds_unique (hx.comp hv.tendsto_atTop) (hx'.congr' ?_)
  exact ((hu.tendsto_atTop.comp hv.tendsto_atTop).eventually he).mono fun n hn => hn.symm

theorem tendstoInMeasure_restrict_mono {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}
    (hst : s ⊆ t) {f : ℕ → α → ℝ} {g : α → ℝ} (h : TendstoInMeasure (μ.restrict t) f atTop g) :
    TendstoInMeasure (μ.restrict s) f atTop g := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => bot_le)
    fun _ => Measure.restrict_mono hst le_rfl _

end IGBlueprint.Lib.N21_1Sealed
