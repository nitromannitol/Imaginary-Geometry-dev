import MoT.S12R1A

/-!
# 12-R1, part B: square sums over boxes by area; almost every line; uniform continuity at the base
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory Metric QuantumZipper.JS
open scoped ENNReal Classical

namespace MoT.S12R1

variable {R : ℝ}

/-- Diameter of the image of a top box by the area of the image of the enlarged box
(the library's `ediam_image_topBox_sq_le`, for a map which is conformal only on this box). -/
theorem ediam_topBox_sq_le (hR : 0 < R) {g : ℂ → ℂ} {m j : ℕ}
    (hd : DifferentiableOn ℂ g (bigBox R m j)) (hi : InjOn g (bigBox R m j)) :
    ediam (g '' topBox R m j) ^ 2 ≤
      ENNReal.ofReal (20 / Real.pi) * volume (g '' bigBox R m j) := by
  have hℓ := dyLen_pos hR m
  have hQ : Ioo (-R + j * dyLen R m - dyLen R m / 4)
      (-R + (j + 1) * dyLen R m + dyLen R m / 4) ×ℂ
      Ioo (dyLen R m / 2 - dyLen R m / 4) (dyLen R m + dyLen R m / 4) = bigBox R m j := by
    simp only [bigBox]
    ring_nf
  have hmain := ediam_image_rect_sq_le (a := -R + j * dyLen R m) (b := -R + (j + 1) * dyLen R m)
    (c := dyLen R m / 2) (d := dyLen R m) (ρ := dyLen R m / 4) (h := g) (by positivity)
    (by rw [hQ]; exact hd) (by rw [hQ]; exact hi)
  rw [hQ, show Icc (-R + j * dyLen R m) (-R + (j + 1) * dyLen R m) ×ℂ
      Icc (dyLen R m / 2) (dyLen R m) = topBox R m j from rfl,
    show (-R + (j + 1) * dyLen R m - (-R + j * dyLen R m)) ^ 2 +
      (dyLen R m - dyLen R m / 2) ^ 2 = 5 * (dyLen R m) ^ 2 / 4 by ring] at hmain
  have hposπ : 0 < Real.pi * (dyLen R m / 4) ^ 2 := by positivity
  have hπ : ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact hposπ
  calc ediam (g '' topBox R m j) ^ 2
      = (ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2))⁻¹ *
          (ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2) * ediam (g '' topBox R m j) ^ 2) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hπ ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2))⁻¹ *
          (ENNReal.ofReal (5 * (dyLen R m) ^ 2 / 4) * volume (g '' bigBox R m j)) :=
        mul_le_mul_right hmain _
    _ = ENNReal.ofReal (20 / Real.pi) * volume (g '' bigBox R m j) := by
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos hposπ,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hposπ.le)]
        congr 2
        have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have hℓ0 : dyLen R m ≠ 0 := hℓ.ne'
        field_simp
        ring

lemma sum_range_half (φ : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), φ (j / 2) = 2 * ∑ i ∈ Finset.range n, φ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, show (2 * n + 1) / 2 = n by omega,
      show 2 * n / 2 = n by omega]
    ring

/-- **Square sums of the image diameters of the segments by area**: `g` is conformal on `W`, with
image of finite area; only pieces whose enlarged parent box lies in `W` are counted. -/
theorem tsum_seg_sq_lt_top (hR : 0 < R) {g : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hg : DifferentiableOn ℂ g W) (hi : InjOn g W) (hv : volume (g '' W) < ⊤)
    (o : ℕ → ℕ → ℝ≥0∞) {k₀ : ℕ}
    (ho : ∀ k j, k₀ ≤ k → o (k + 1) j = 0 ∨
      bigBox R k (j / 2) ⊆ W ∧ o (k + 1) j ≤ ediam (g '' seg (-R) R (k + 1) j)) :
    ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (k₀ + 1 + m)), o (k₀ + 1 + m) j ^ 2 < ⊤ := by
  set f : ℂ → ℝ≥0∞ := fun z => ‖deriv g z‖ₑ ^ 2 with hf
  have hfm : Measurable f := (measurable_deriv g).enorm.pow_const 2
  set c := ENNReal.ofReal (20 / Real.pi) with hc
  set Φ : ℕ → ℕ → ℝ≥0∞ := fun k i => ∫⁻ z in W, (bigBox R k i).indicator f z with hΦ
  have hm : ∀ k i, Measurable ((bigBox R k i).indicator f) := fun k i =>
    hfm.indicator (isOpen_bigBox R k i).measurableSet
  have hterm : ∀ k j, k₀ ≤ k → o (k + 1) j ^ 2 ≤ c * Φ k (j / 2) := by
    intro k j hk
    rcases ho k j hk with h0 | ⟨hsub, hle⟩
    · rw [h0]; simp
    · have h1 := ediam_topBox_sq_le hR (hg.mono hsub) (hi.mono hsub)
      rw [volume_image_eq_lintegral_normSq_deriv (isOpen_bigBox R _ _) (hg.mono hsub)
        (hi.mono hsub)] at h1
      have h2 : Φ k (j / 2) = ∫⁻ z in bigBox R k (j / 2), f z := by
        rw [hΦ]; dsimp only
        rw [lintegral_indicator (isOpen_bigBox R _ _).measurableSet,
          Measure.restrict_restrict_of_subset hsub]
      rw [h2]
      exact (pow_le_pow_left₀ zero_le
        (hle.trans (ediam_mono (image_mono (seg_subset_topBox hR k j)))) 2).trans h1
  calc ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (k₀ + 1 + m)), o (k₀ + 1 + m) j ^ 2
      ≤ ∑' m : ℕ, c * (2 * ∑ i ∈ Finset.range (2 ^ (k₀ + m)), Φ (k₀ + m) i) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        rw [show k₀ + 1 + m = k₀ + m + 1 by ring, ← sum_range_half, ← pow_succ', Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hterm _ _ (by omega)
    _ ≤ ∑' k : ℕ, c * (2 * ∑ i ∈ Finset.range (2 ^ k), Φ k i) :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun m => k₀ + m) (add_right_injective k₀)
          (fun k => c * (2 * ∑ i ∈ Finset.range (2 ^ k), Φ k i))
    _ = c * (2 * ∫⁻ z in W, ∑' k : ℕ, ∑ i ∈ Finset.range (2 ^ k), (bigBox R k i).indicator f z) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          lintegral_tsum fun k => (Finset.measurable_sum _ fun i _ => hm k i).aemeasurable]
        congr 2
        refine tsum_congr fun k => ?_
        rw [lintegral_finsetSum' _ fun i _ => (hm k i).aemeasurable]
    _ ≤ c * (2 * ∫⁻ z in W, 6 * f z) := by
        refine mul_le_mul_right (mul_le_mul_right (lintegral_mono fun z => ?_) _) _
        calc ∑' k : ℕ, ∑ i ∈ Finset.range (2 ^ k), (bigBox R k i).indicator f z
            = (∑' k : ℕ, ∑ i ∈ Finset.range (2 ^ k),
                (bigBox R k i).indicator (1 : ℂ → ℝ≥0∞) z) * f z := by
              rw [← ENNReal.tsum_mul_right]
              refine tsum_congr fun k => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : z ∈ bigBox R k i <;> simp [h]
          _ ≤ 6 * f z := mul_le_mul_left (sum_indicator_bigBox_le_six hR z) _
    _ = c * (2 * (6 * volume (g '' W))) := by
        rw [lintegral_const_mul _ hfm, volume_image_eq_lintegral_normSq_deriv hW hg hi]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (by norm_num) hv))

/-- **Almost every line.** Weights `o` charged on sets `Y` of measure at most twice `d`, both with
finite square sums: for almost every `y` the tails of the charged weights tend to zero. -/
theorem ae_tendsto_tail (o d : ℕ → ℕ → ℝ≥0∞) (Y : ℕ → ℕ → Set ℝ) (k₀ : ℕ)
    (hY : ∀ k j, j < 2 ^ k → MeasurableSet (Y k j))
    (hd : ∀ k j, k₀ ≤ k → j < 2 ^ k → volume (Y k j) ≤ 2 * d k j)
    (ho2 : ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (k₀ + m)), o (k₀ + m) j ^ 2 < ⊤)
    (hd2 : ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (k₀ + m)), d (k₀ + m) j ^ 2 < ⊤) :
    ∀ᵐ y : ℝ, Tendsto (fun n => ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (n + m)),
      o (n + m) j * (Y (n + m) j).indicator (1 : ℝ → ℝ≥0∞) y) atTop (𝓝 0) := by
  set L : ℕ → ℝ → ℝ≥0∞ := fun k y =>
    ∑ j ∈ Finset.range (2 ^ k), o k j * (Y k j).indicator (1 : ℝ → ℝ≥0∞) y with hL
  have hmw : ∀ k, ∀ j ∈ Finset.range (2 ^ k),
      Measurable fun y => o k j * (Y k j).indicator (1 : ℝ → ℝ≥0∞) y := fun k j hj =>
    (measurable_one.indicator (hY k j (Finset.mem_range.1 hj))).const_mul _
  have hLm : ∀ k, Measurable (L k) := fun k => Finset.measurable_sum _ (hmw k)
  have hint : ∫⁻ y, ∑' m : ℕ, L (k₀ + m) y < ⊤ := by
    rw [lintegral_tsum fun m => (hLm _).aemeasurable]
    calc ∑' m : ℕ, ∫⁻ y, L (k₀ + m) y
        ≤ ∑' m : ℕ, ((∑ j ∈ Finset.range (2 ^ (k₀ + m)), o (k₀ + m) j ^ 2) +
            ∑ j ∈ Finset.range (2 ^ (k₀ + m)), d (k₀ + m) j ^ 2) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          rw [hL]; dsimp only
          rw [lintegral_finsetSum' _ fun j hj => (hmw _ j hj).aemeasurable,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          rw [lintegral_const_mul _ (measurable_one.indicator (hY _ j hj')),
            lintegral_indicator_one (hY _ j hj')]
          calc o (k₀ + m) j * volume (Y (k₀ + m) j)
              ≤ o (k₀ + m) j * (2 * d (k₀ + m) j) :=
                mul_le_mul_right (hd _ j (by omega) hj') _
            _ = 2 * (o (k₀ + m) j * d (k₀ + m) j) := by ring
            _ ≤ 1 * o (k₀ + m) j ^ 2 + 1⁻¹ * d (k₀ + m) j ^ 2 :=
                two_mul_mul_le_mul_sq_add_inv_mul_sq _ _ _
            _ = _ := by simp
      _ < ⊤ := by rw [ENNReal.tsum_add]; exact ENNReal.add_lt_top.2 ⟨ho2, hd2⟩
  filter_upwards [ae_lt_top (Measurable.tsum fun m => hLm _) hint.ne] with y hy
  have h := ENNReal.tendsto_sum_nat_add (fun m => L (k₀ + m) y) hy.ne
  rw [← tendsto_add_atTop_iff_nat k₀]
  refine h.congr fun n => tsum_congr fun m => ?_
  rw [show k₀ + (m + n) = n + k₀ + m by ring]

/-- A map continuous on `D` is uniformly continuous at the points of a compact subset of `D`. -/
lemma exists_unif {D K : Set ℂ} {F : ℂ → ℂ} (hK : IsCompact K) (hKD : K ⊆ D)
    (hF : ContinuousOn F D) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ K, ∀ z ∈ D, dist z x < η → dist (F z) (F x) < ε := by
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set D) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKD]
    exact hK
  have h := hK'.uniformContinuousAt_of_continuousAt (D.domRestrict F)
    (fun a _ => (continuousOn_iff_continuous_domRestrict.1 hF).continuousAt) (dist_mem_uniformity hε)
  obtain ⟨η, hη, h⟩ := Metric.mem_uniformity_dist.1 h
  refine ⟨η, hη, fun x hx z hz hzx => ?_⟩
  have := h (a := ⟨x, hKD hx⟩) (b := ⟨z, hz⟩) (by rw [dist_comm]; exact hzx) hx
  rw [dist_comm]
  exact this

/-- For deep levels the enlarged boxes lie in the domain of the chart, and they are mapped into `V`
if a point of their base is mapped into the compact set `K ⊆ V`. -/
theorem exists_level {N : Set ℂ} {F : ℂ → ℂ} (h : IsShadowChart (-R) R N F) (hR : 0 < R)
    {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ k₀ : ℕ, ∀ k j, k₀ ≤ k → j < 2 ^ k → bigBox R k j ⊆ N ∩ {z | 0 < z.im} ∧
      ∀ x ∈ dyI R k j, F x ∈ K → bigBox R k j ⊆ F ⁻¹' V := by
  have hb : IsCompact (base (-R) R) := isCompact_Icc.image continuous_ofReal
  obtain ⟨ε, hε, hεV⟩ := hK.exists_thickening_subset_open hV hKV
  obtain ⟨η₁, hη₁, h1⟩ := hb.exists_thickening_subset_open h.isOpen h.base_subset
  obtain ⟨η₂, hη₂, h2⟩ := exists_unif hb subset_union_right h.cont hε
  have hl : Tendsto (fun k => 3 * dyLen R k) atTop (𝓝 0) := by
    simpa using (tendsto_dyLen R).const_mul 3
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (lt_min hη₁ hη₂)))
  refine ⟨k₀, fun k j hk hj => ?_⟩
  have hsub : bigBox R k j ⊆ N ∩ {z | 0 < z.im} := by
    intro z hz
    obtain ⟨_, x, hx, rfl⟩ := pc_nonempty hR.le k j
    refine ⟨h1 (mem_thickening_iff.2 ⟨x, ⟨x, dyI_subset_Icc hR.le hj hx, rfl⟩, ?_⟩),
      bigBox_subset_upper hR.le k j hz⟩
    exact (dist_bigBox hR hx hz).trans_lt ((hk₀ k hk).trans_le (min_le_left _ _))
  refine ⟨hsub, fun x hx hxK z hz => hεV (mem_thickening_iff.2 ⟨F x, hxK, ?_⟩)⟩
  exact h2 x ⟨x, dyI_subset_Icc hR.le hj hx, rfl⟩ z (Or.inl (hsub hz))
    ((dist_bigBox hR hx hz).trans_lt ((hk₀ k hk).trans_le (min_le_right _ _)))

end MoT.S12R1
