import IGBlueprint.Lib.N72_7FinFcaCol
import IGBlueprint.Lib.N72_7FinFcaPhi
import IGBlueprint.Lib.N72_4FinRun
import IGBlueprint.Lib.N72_7FinGeo

/-!
# Node 72.7, `CarryStepH`: beside the right wall

`beside`: near the foot there is a connected set outside of the band from the root which has the end of the right wall and the line before the foot in its closure.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Fca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Root filled real_cl)
open IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open QuantumZipper (H)

variable {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}

theorem walls_low (h : Root K e r Y Z q V) (s : Side) {x : ℝ} (hx : realPt x ∈ (Z s).trace) : q ≤ x :=
  N72_4Fin.Run.low h x ((h.walls s).2.2.1 hx)

theorem closed_low (h : Root K e r Y Z q V) {x : ℝ} (hx : realPt x ∈ (filled Z q).closed) : q ≤ x := by
  rcases hx with h1 | h1
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    exact absurd (h.disks C hC h2) (N72_4Fin.Run.real_half x)
  · rw [N72_4Fin.Run.rim_eq h] at h1
    rcases h1 with (h1 | h1) | ⟨y, hy, e1⟩
    · exact walls_low h .left h1
    · exact walls_low h .right h1
    · rw [← realPt_inj e1]; exact hy.1

/-- The left wall does not reach the foot. -/
theorem foot_left (h : Root K e r Y Z q V) : realPt q ∉ (Z .left).trace := by
  rintro ⟨t, ht, e1⟩
  have hq := h.foot.2
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0] at e1; exact absurd (e1.symm.trans (h.walls .left).1) (OnePoint.coe_ne_infty _)
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1] at e1
    exact hq.ne (realPt_inj (e1.symm.trans h.endL))
  · rcases h.real .left t ⟨h0, h1⟩ (e1 ▸ ⟨q, rfl⟩) with ⟨j, hj, y, hy, e2⟩ | ⟨-, -, h2⟩
    · have h3 : y = q := realPt_inj (e2.trans e1)
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith [hy.1]
    · rw [e1] at h2
      have h3 : (value (realPt q)).re = q := by show (value (pt _)).re = _; rw [N59_2Fin.value_pt]; simp
      rw [h3] at h2; linarith [h2.1]

/-- At inner times the right wall meets the line only beyond `0`. -/
theorem wall_pos (h : Root K e r Y Z q V) {t y : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (e1 : (Z .right).run t = realPt y) : 0 < y := by
  rcases h.real .right t ht (e1 ▸ ⟨y, rfl⟩) with ⟨j, hj, y', hy, e2⟩ | ⟨-, h2, -⟩
  · have h3 : y' = y := realPt_inj (e2.trans e1)
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [hy.1]
  · cases h2

theorem wall_cl (h : Root K e r Y Z q V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (Z .right).run t ∈ closure half :=
  h.inside (Or.inr (by rw [N72_4Fin.Run.rim_eq h]; exact Or.inl (Or.inr ⟨t, ht, rfl⟩)))

/-- **Beside the right wall.** -/
theorem beside (h : Root K e r Y Z q V) {O : Set ℂ} (hO : IsOpen O) (hq : (q : ℂ) ∈ O) :
    ∃ c₀ ∈ Ioo (0 : ℝ) 1, ∃ L : Set ℂ, ∃ τ > 0, IsPreconnected L ∧ L ⊆ O ∧ L ⊆ H ∧ (∀ z ∈ L, pt z ∉ Y.trace) ∧
      (∀ t ∈ Icc c₀ 1, ∃ z ∈ closure L ∩ O, (Z .right).run t = pt z) ∧ (∀ t ∈ Ico c₀ 1, (Z .right).run t ∈ half) ∧ ∀ y ∈ Icc (q - τ) q, (y : ℂ) ∈ closure L := by
  have hq0 := h.foot.2
  set W := Z .right with hW
  have Wc : Continuous W.run := N17_2Window.continuous_run W
  have W1 : W.run 1 = pt (q : ℂ) := h.endR
  have Ws : W.Simple := (h.walls .right).2.1
  -- the end of the wall
  have n1 : ∀ᶠ t in 𝓝 (1 : ℝ), W.run t ∈ pt '' ball (q : ℂ) (-q) :=
    Wc.continuousAt.eventually_mem ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by rw [W1]; exact ⟨_, mem_ball_self (by linarith), rfl⟩))
  obtain ⟨η, hη, n2⟩ := Metric.eventually_nhds_iff.1 n1
  obtain ⟨s₁, hs, hsη⟩ : ∃ s₁ ∈ Ioo (0 : ℝ) 1, 1 - s₁ < η :=
    ⟨max (1 / 2) (1 - η / 2), ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩, by linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2)]⟩
  have fin : ∀ t ∈ Icc s₁ 1, ∃ z ∈ ball (q : ℂ) (-q), W.run t = pt z := fun t ht => by
    obtain ⟨z, hz, e1⟩ := n2 (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact ⟨z, hz, e1.symm⟩
  have up : ∀ t ∈ Ico s₁ 1, W.run t ∈ half := fun t ht => by
    obtain ⟨z, hz, e1⟩ := fin t ⟨ht.1, ht.2.le⟩
    have h1 := wall_cl h (t := t) ⟨hs.1.le.trans ht.1, ht.2.le⟩
    rcases half_cases h1 with h2 | h2 | ⟨y, h2⟩
    · exact h2
    · rw [← hW, e1] at h2; exact absurd h2 (OnePoint.coe_ne_infty _)
    · have h3 := wall_pos h ⟨hs.1.trans_le ht.1, ht.2⟩ h2
      rw [← hW, e1] at h2
      rw [OnePoint.coe_injective (h2 : pt z = pt (y : ℂ)), mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
      linarith [hz.2]
  -- the wall read backwards
  set θ : ℝ → ℝ := fun t => 1 - t * (1 - s₁) with hθ
  have θm : ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Icc s₁ 1 := fun t ht => by
    have h1 : 0 < 1 - s₁ := by linarith [hs.2]
    constructor
    · show s₁ ≤ 1 - t * (1 - s₁); nlinarith [ht.2]
    · show 1 - t * (1 - s₁) ≤ 1; nlinarith [ht.1]
  have θI : ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨hs.1.le.trans (θm t ht).1, (θm t ht).2⟩
  have θs : ∀ s ∈ Icc s₁ 1, ∃ t ∈ Icc (0 : ℝ) 1, θ t = s := fun s hs' => by
    have h1 : 0 < 1 - s₁ := by linarith [hs.2]
    refine ⟨(1 - s) / (1 - s₁), ⟨div_nonneg (by linarith [hs'.2]) h1.le, (div_le_one h1).2 (by linarith [hs'.1])⟩, ?_⟩
    show 1 - (1 - s) / (1 - s₁) * (1 - s₁) = s
    rw [div_mul_cancel₀ _ h1.ne']; ring
  set w : ℝ → ℂ := fun t => value (W.run (θ t)) with hw
  have ew : ∀ t ∈ Icc (0 : ℝ) 1, W.run (θ t) = pt (w t) := fun t ht => by
    obtain ⟨z, -, e1⟩ := fin _ (θm t ht)
    show _ = pt (value _); rw [e1, N59_2Fin.value_pt]
  have wc : ContinuousOn w (Icc 0 1) := fun t ht => by
    have h1 : ContinuousAt value (W.run (θ t)) := N4_5.continuousAt_value (by rw [ew t ht]; exact OnePoint.coe_ne_infty _)
    exact (ContinuousAt.comp (f := fun t => W.run (θ t)) h1 (Wc.comp (by fun_prop : Continuous θ)).continuousAt).continuousWithinAt
  have θi : ∀ {s t : ℝ}, θ s = θ t → s = t := fun {s t} e1 => by
    have h1 : 1 - s₁ ≠ 0 := by linarith [hs.2]
    exact mul_right_cancel₀ h1 (by have : 1 - s * (1 - s₁) = 1 - t * (1 - s₁) := e1; linarith)
  have wi : InjOn w (Icc 0 1) := fun s hs' t ht e1 => θi (Ws (θI s hs') (θI t ht) (by rw [ew s hs', ew t ht, e1]))
  have w0 : w 0 = q := by show value (W.run (1 - 0 * (1 - s₁))) = _; rw [zero_mul, sub_zero, W1, N59_2Fin.value_pt]
  have wu : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (w t).im := fun t ht => by
    have h0 : θ t < 1 := by
      have : 0 < 1 - s₁ := by linarith [hs.2]
      show 1 - t * (1 - s₁) < 1; nlinarith [ht.1]
    have h1 := up (θ t) ⟨(θm t (Ioc_subset_Icc_self ht)).1, h0⟩
    rw [ew t (Ioc_subset_Icc_self ht)] at h1
    exact N17_2Chart.mem_half.1 h1
  -- the window
  have cK : IsClosed ((Z .left).trace ∪ W.run '' Icc 0 s₁) :=
    ((isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed).union (isCompact_Icc.image Wc).isClosed
  set O' : Set ℂ := O ∩ pt ⁻¹' ((Z .left).trace ∪ W.run '' Icc 0 s₁)ᶜ with hO'
  have oO : IsOpen O' := hO.inter (cK.isOpen_compl.preimage OnePoint.continuous_coe)
  have qO : (q : ℂ) ∈ O' := ⟨hq, by
    rintro (h1 | ⟨t, ht, e1⟩)
    · exact foot_left h h1
    · have := Ws ⟨ht.1, ht.2.trans hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e1.trans W1.symm)
      linarith [ht.2, hs.2]⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 oO _ qO
  have hy : ∀ y ∈ Icc (q - ρ / 2) q, (y : ℂ) ∈ O' := fun y hy => hb (by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  obtain ⟨c, hc, hcO⟩ : ∃ c ∈ Ioc (0 : ℝ) 1, w '' Icc 0 c ⊆ O' := by
    have h1 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), w t ∈ O' := (wc 0 ⟨le_rfl, zero_le_one⟩).eventually_mem (oO.mem_nhds (by rw [w0]; exact qO))
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine h2 ⟨?_, ht.1, ht.2.trans (min_le_right _ _)⟩
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2.trans (min_le_left _ _)]
  obtain ⟨L, L1, L2, L3, L4, L5⟩ := side_piece wc wi w0 wu (show q - ρ / 2 < q by linarith) (Ioc_subset_Icc_self hc) oO hcO hy
  have hs1 : 0 < 1 - s₁ := by linarith [hs.2]
  -- the set is outside of the band
  have Lrim : ∀ z ∈ L, pt z ∉ (filled Z q).rim := fun z hz h1 => by
    rw [N72_4Fin.Run.rim_eq h] at h1
    rcases h1 with (h1 | ⟨t, ht, e1⟩) | ⟨y, -, e1⟩
    · exact (L2 hz).2 (Or.inl h1)
    · rcases le_total t s₁ with h2 | h2
      · exact (L2 hz).2 (Or.inr ⟨t, ⟨ht.1, h2⟩, e1⟩)
      · obtain ⟨u, hu, rfl⟩ := θs t ⟨h2, ht.2⟩
        rw [← hW, ew u hu] at e1
        exact (L3 z hz).2 ⟨u, hu, OnePoint.coe_injective e1⟩
    · have h2 := (L3 z hz).1
      rw [← OnePoint.coe_injective (e1 : pt (y : ℂ) = pt z), Complex.ofReal_im] at h2
      exact lt_irrefl _ h2
  have Lcl : ∀ z ∈ L, pt z ∉ (filled Z q).closed := fun z hz h1 => by
    have cB := N57_2Fin.band_closed (filled Z q)
    have fB := h.weak.front (N72_4Fin.Run.closed_ne h)
    have L' : IsPreconnected (pt '' L) := L1.image _ OnePoint.continuous_coe.continuousOn
    have hsub : pt '' L ⊆ interior (filled Z q).closed := by
      refine L'.subset_left_of_subset_union isOpen_interior cB.isOpen_compl (disjoint_left.2 fun y h3 h4 => h4 (interior_subset h3)) ?_
        ⟨pt z, ⟨z, hz, rfl⟩, ?_⟩
      · rintro _ ⟨y, hy', rfl⟩
        by_cases h3 : pt y ∈ (filled Z q).closed
        · left; by_contra h4
          exact Lrim y hy' (fB ▸ cB.frontier_eq ▸ ⟨h3, h4⟩)
        · exact Or.inr h3
      · by_contra h4
        exact Lrim z hz (fB ▸ cB.frontier_eq ▸ ⟨h1, h4⟩)
    have h5 : closure L ⊆ pt ⁻¹' (filled Z q).closed :=
      closure_minimal (fun y hy' => show pt y ∈ (filled Z q).closed from interior_subset (hsub ⟨y, hy', rfl⟩)) (cB.preimage OnePoint.continuous_coe)
    have h6 : q ≤ q - ρ / 2 := closed_low h (h5 (L5 (q - ρ / 2) ⟨le_rfl, by linarith⟩))
    linarith
  have c1 : c * (1 - s₁) < 1 := by nlinarith [hc.2, hs.1, hc.1]
  have c2 : 0 < c * (1 - s₁) := mul_pos hc.1 hs1
  have c3 : s₁ ≤ 1 - c * (1 - s₁) := by nlinarith [hc.2]
  refine ⟨1 - c * (1 - s₁), ⟨by linarith, by linarith⟩, L, ρ / 2, half_pos hρ, L1, fun z hz => (L2 hz).1, fun z hz => (L3 z hz).1,
    fun z hz h1 => Lcl z hz (h.cover h1), fun t ht => ?_, fun t ht => up t ⟨c3.trans ht.1, ht.2⟩, L5⟩
  obtain ⟨u, hu, rfl⟩ := θs t ⟨c3.trans ht.1, ht.2⟩
  have huc : u ≤ c := by
    have h1 : 1 - c * (1 - s₁) ≤ 1 - u * (1 - s₁) := ht.1
    exact le_of_mul_le_mul_right (by linarith) hs1
  exact ⟨w u, ⟨L4 ⟨u, ⟨hu.1, huc⟩, rfl⟩, (hcO ⟨u, ⟨hu.1, huc⟩, rfl⟩).1⟩, ew u hu⟩

end IGBlueprint.Lib.N72_7Fin.Fca
