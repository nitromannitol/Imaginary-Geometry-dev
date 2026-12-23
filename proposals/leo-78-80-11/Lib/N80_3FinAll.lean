import IGBlueprint.Lib.N80_3FinNet
import IGBlueprint.Lib.N80_3FinRst
import IGBlueprint.Lib.N80_3FinMeq

/-!
# Node 80.3: the assembly

`n80_3_of_gap`: 80.3 from 79.1, 80.1, 80.2 and the steps `EdgeStep`, `RibbonStep1`, `GapStep`. Every cut is grown to one good level in the last
two units of modulus: there the gap is away from both ends with probability bounded below, the slope has changed by at most a constant
(80.2), and the separated estimate applies to the grown cut. The restart clause of 79.1 gives the bound for the first cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-- One level in the last two units is outside a null set and has at least a third of the mean. -/
theorem exists_level {s : ℝ} (hs : 2 ≤ s) {T : ℝ → ℝ≥0∞} {r : ℝ} (hr : 0 < r) (hT : ENNReal.ofReal r ≤ ∫⁻ u in Ioo (s - 2) s, T u) {q : ℝ → Prop}
    (hq : ∀ᵐ u ∂volume.restrict (Ioo 0 s), q u) : ∃ u ∈ Ioo (s - 2) s, q u ∧ ENNReal.ofReal (r / 3) ≤ T u := by
  by_contra hn
  push Not at hn
  have h1 : ∀ᵐ u ∂volume.restrict (Ioo (s - 2) s), q u :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by linarith)) hq
  have h2 : ∫⁻ u in Ioo (s - 2) s, T u ≤ ∫⁻ _ in Ioo (s - 2) s, ENNReal.ofReal (r / 3) := by
    refine lintegral_mono_ae ?_
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with u h3 h4
    exact (hn u h4 h3).le
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)] at h2
  have h3 := hT.trans h2
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
  linarith

theorem exp_small {x : ℝ} (hx : 4 ≤ x) : 8 * Real.exp (-x) < 1 / 2 := by
  have h1 : Real.exp (-x) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
  have h2 : (16 : ℝ) < Real.exp 4 := by
    have h3 := Real.exp_one_gt_d9
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ < _ := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have h4 : Real.exp (-4) < 1 / 16 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  linarith

/-- **Node 80.3 from the steps** `EdgeStep`, `RibbonStep1`, `GapStep`. -/
theorem n80_3_of_gap (h79 : Open79_1) (h801 : Open80_1) (h802 : Open80_2) (hE : EdgeStep) (hR : RibbonStep1) (hG : GapStep) : Target := by
  intro p hp M hM hm
  obtain ⟨⟨c₁, s₁, -, h1⟩, -, h2⟩ := h801 p hp M hM hm
  obtain ⟨s₂, hs₂, h3⟩ := h802 p hp M hM hm (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨s₃, h4⟩ := hG p hp M hM hm
  set l := Real.log (1 / 2 : ℝ)⁻¹
  have hl : 0 < l := Real.log_pos (by norm_num)
  refine ⟨max (max s₁ s₂) (max s₃ 4) + 2, fun a b C ha hab hC => ?_⟩
  have m1 : s₁ + 2 ≤ a := by linarith [le_max_left s₁ s₂, le_max_left (max s₁ s₂) (max s₃ 4)]
  have m2 : s₂ + 2 ≤ a := by linarith [le_max_right s₁ s₂, le_max_left (max s₁ s₂) (max s₃ 4)]
  have m3 : s₃ + 2 ≤ a := by linarith [le_max_left s₃ 4, le_max_right (max s₁ s₂) (max s₃ 4)]
  have m4 : 6 ≤ a := by linarith [le_max_right s₃ 4, le_max_right (max s₁ s₂) (max s₃ 4)]
  obtain ⟨δ, hδ, c, hc, h5⟩ := h4 a b C (by linarith) hab hC
  obtain ⟨r, hr, hrc⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ c := by
    refine ⟨(min c 1).toReal, ENNReal.toReal_pos (lt_min hc one_pos).ne' (min_lt_of_right_lt ENNReal.one_lt_top).ne, ?_⟩
    rw [ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.one_lt_top).ne]
    exact min_le_left _ _
  -- the change of the slope
  set k := Real.sqrt (6 / r)
  have hk : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hk2 : 1 / k ^ 2 = r / 6 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨K, hK⟩ := driver_bound hp M b (C + k) (by linarith)
  obtain ⟨ε, hε, h6⟩ := separated_lower hE hR hp hM hm (a := a - 2) (b := b) (K := K) (by linarith) (by linarith) hδ
  refine ⟨ε * ENNReal.ofReal (r / 6), ENNReal.mul_pos hε.ne' (by simpa using hr), fun I i1 i2 i3 i4 i5 => ?_⟩
  have test : ∀ J : AnnularCut, J.marked → J.outer = M → s₁ ≤ J.modulus → 4 ≤ J.modulus → testCircle J (1 / 2) := fun J j1 j2 j3 j4 => by
    have h7 := (h1 J j1 j2 j3).2.1
    rw [← j2] at h7
    exact testCircle_of_diam j1 (h7.trans_lt (exp_small j4))
  set s := I.modulus
  have hs : a ≤ s := i4.1
  have hs0 : 0 < s := by linarith
  obtain ⟨h8, h9, -⟩ := h3 I i1 i2 i3 (by linarith) (test I i1 i3 (by linarith) (by linarith))
  have hP : IsProbabilityMeasure (I.gaussian p) := by
    refine (prob_of_normal h8 ?_).2
    have h10 : l ^ 2 / s < l := by rw [div_lt_iff₀ hs0, sq]; exact mul_lt_mul_of_pos_left (by linarith) hl
    linarith
  obtain ⟨u, hu, hq, hT⟩ := exists_level (by linarith) hr (hrc.trans (h5 I i1 i2 i3 i4 i5)) (h2 I i1 i2 i3)
  have hu0 : u ∈ Ioo 0 s := ⟨by linarith [hu.1], hu.2⟩
  obtain ⟨g1, g2, -⟩ := (h79 p I hp i1 i2 (i3 ▸ hm)).2.2.2.2.2.2.2 u hu0
  have hJ : ∀ᵐ h ∂I.gaussian p, let J := I.unselectedGrowth p u h
      J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = u := by
    filter_upwards [g1.2.1, hq] with h ⟨A, _, h10⟩ h11
    exact ⟨h10.2.1, h11.1, h10.1.trans i3, h10.2.2.1⟩
  have hm1 : u⁻¹ - s⁻¹ ≤ 1 := by
    have h10 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hu.1])
    linarith [inv_pos.2 hs0]
  have hm2 : 0 < u⁻¹ - s⁻¹ := sub_pos.2 (inv_strictAnti₀ hu0.1 hu.2)
  have std : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  have h10 := h9 u ⟨by linarith [hu.1], hu.2⟩ (ae_grown g1.1 (hJ.mono fun h h11 =>
    ⟨test _ h11.1 h11.2.2.1 (by rw [h11.2.2.2]; linarith [hu.1]) (by rw [h11.2.2.2]; linarith [hu.1]), h11.2.1⟩))
  have h11 := normal_tail h10 hm2 hm1 hk
  rw [hk2] at h11
  have h12 : I.gaussian p {h | k ≤ |(I.unselectedGrowth p u h).slope p - I.slope p|} ≤ ENNReal.ofReal (r / 6) :=
    (Measure.le_map_apply g1.1 _).trans h11
  -- the good fields
  refine restart_lower g1 g2 (S := {h | (I.unselectedGrowth p u h).force - (I.unselectedGrowth p u h).driver ∈ Icc δ (fullTurn - δ)} \
    {h | k ≤ |(I.unselectedGrowth p u h).slope p - I.slope p|}) ?_ ?_
  · filter_upwards [hJ] with h ⟨j1, j2, j3, j4⟩ ⟨j5, j6⟩
    refine ⟨j2, h6 _ j1 j2 j3 (by rw [j4]; exact ⟨by linarith [hu.1], by linarith [hu.2, i4.2]⟩)
      (hK _ j3 (by rw [j4]; exact hu0.1) (by rw [j4]; linarith [hu.2, i4.2]) ?_) j5⟩
    have j7 : |(I.unselectedGrowth p u h).slope p - I.slope p| < k := not_le.1 j6
    have e : (I.unselectedGrowth p u h).slope p = I.slope p + ((I.unselectedGrowth p u h).slope p - I.slope p) := by ring
    rw [e]
    linarith [abs_add_le (I.slope p) ((I.unselectedGrowth p u h).slope p - I.slope p)]
  · refine le_trans ?_ (le_measure_sdiff)
    refine le_trans ?_ (tsub_le_tsub hT h12)
    rw [← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end IGBlueprint.Lib.N80_3Fin
