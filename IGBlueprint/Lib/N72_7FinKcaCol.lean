import IGBlueprint.Lib.N72_7FinFcaOut

/-!
# Node 72.7, `CarryP`: beside the left wall

`side_right`: the mirror image of `Fca.side_piece`. `beside_left`: at the critical weight there is, near `1 + foot`, a connected set outside of the band from the root which has the
end of the first part of the left wall and the line just beyond `1 + foot` in its closure.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Kca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Root filled real_cl)
open IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N72_7Fin.Fca (side_piece)
open QuantumZipper (H)

/-- The mirror. -/
def mir (z : ℂ) : ℂ := -(starRingEnd ℂ) z

theorem mir_cont : Continuous mir := Complex.continuous_conj.neg
theorem mir_mir (z : ℂ) : mir (mir z) = z := by simp [mir]
theorem mir_im (z : ℂ) : (mir z).im = z.im := by simp [mir]
theorem mir_real (y : ℝ) : mir (y : ℂ) = ((-y : ℝ) : ℂ) := by simp [mir]
theorem mir_inj : Function.Injective mir := fun z w h => by rw [← mir_mir z, h, mir_mir]

theorem mir_cl {L : Set ℂ} {z : ℂ} (h : mir z ∈ closure L) : z ∈ closure (mir '' L) := by
  have := image_closure_subset_closure_image mir_cont ⟨_, h, rfl⟩
  rwa [mir_mir] at this

/-- **The other side of an arc at the line.** -/
theorem side_right {w : ℝ → ℂ} (hw : ContinuousOn w (Icc 0 1)) (hi : InjOn w (Icc 0 1)) {y₀ y₁ : ℝ} (w0 : w 0 = y₀) (hu : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (w t).im)
    (hy : y₀ < y₁) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {O : Set ℂ} (hO : IsOpen O) (h1 : w '' Icc 0 c ⊆ O) (h2 : ∀ y ∈ Icc y₀ y₁, (y : ℂ) ∈ O) :
    ∃ L : Set ℂ, IsPreconnected L ∧ L ⊆ O ∧ (∀ z ∈ L, 0 < z.im ∧ z ∉ w '' Icc 0 1) ∧ w '' Icc 0 c ⊆ closure L ∧ ∀ y ∈ Icc y₀ y₁, (y : ℂ) ∈ closure L := by
  obtain ⟨L, a1, a2, a3, a4, a5⟩ := side_piece (w := mir ∘ w) (y₀ := -y₀) (y₁ := -y₁) (mir_cont.comp_continuousOn hw) (mir_inj.comp_injOn hi)
    (by show mir (w 0) = _; rw [w0, mir_real]) (fun t ht => by show 0 < (mir (w t)).im; rw [mir_im]; exact hu t ht) (neg_lt_neg hy) hc (hO.preimage mir_cont)
    (by rintro _ ⟨t, ht, rfl⟩; show mir (mir (w t)) ∈ O; rw [mir_mir]; exact h1 ⟨t, ht, rfl⟩)
    (fun y hy => by show mir (y : ℂ) ∈ O; rw [mir_real]; exact h2 _ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  refine ⟨mir '' L, a1.image _ mir_cont.continuousOn, ?_, ?_, ?_, fun y hy => mir_cl ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact a2 hz
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨by rw [mir_im]; exact (a3 z hz).1, ?_⟩
    rintro ⟨t, ht, e⟩
    exact (a3 z hz).2 ⟨t, ht, by show mir (w t) = z; rw [e, mir_mir]⟩
  · rintro _ ⟨t, ht, rfl⟩; exact mir_cl (a4 ⟨t, ht, rfl⟩)
  · rw [mir_real]; exact a5 _ ⟨by linarith [hy.2], by linarith [hy.1]⟩

variable {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}

/-- The walls do not meet the line just beyond `1 + q`. -/
theorem wall_gap (h : Root K e r Y Z q V) (s : Side) {x : ℝ} (h1 : 1 + q < x) (h2 : x ≤ 1) : realPt x ∉ (Z s).trace := by
  have hq := h.foot
  rintro ⟨t, ht, e1⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0] at e1; exact absurd (e1.symm.trans (h.walls s).1) (OnePoint.coe_ne_infty _)
  rcases ht.2.eq_or_lt with h3 | h3
  · rw [h3] at e1
    cases s
    · have := realPt_inj (e1.symm.trans h.endL); linarith [hq.1]
    · have := realPt_inj (e1.symm.trans h.endR); linarith [hq.1, hq.2]
  rcases h.real s t ⟨h0, h3⟩ (e1 ▸ ⟨x, rfl⟩) with ⟨j, hj, y, hy, e2⟩ | ⟨-, -, h4⟩
  · have h5 : y = x := realPt_inj (e2.trans e1)
    subst h5
    rcases hj.eq_or_lt with h6 | h6
    · rw [← h6] at hy; have := hy.2; push_cast at this; linarith
    · have : (2 : ℝ) ≤ j := by exact_mod_cast h6
      linarith [hy.1]
  · rw [e1] at h4
    have h5 : (value (realPt x)).re = x := by show (value (pt _)).re = _; rw [N59_2Fin.value_pt]; simp
    rw [h5] at h4; linarith [h4.2]

/-- The right wall does not meet `1 + q`. -/
theorem wall_copy (h : Root K e r Y Z q V) : realPt (1 + q) ∉ (Z .right).trace := by
  have hq := h.foot
  rintro ⟨t, ht, e1⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0] at e1; exact absurd (e1.symm.trans (h.walls .right).1) (OnePoint.coe_ne_infty _)
  rcases ht.2.eq_or_lt with h3 | h3
  · rw [h3] at e1
    have := realPt_inj (e1.symm.trans h.endR); linarith
  rcases h.real .right t ⟨h0, h3⟩ (e1 ▸ ⟨_, rfl⟩) with ⟨j, hj, y, hy, e2⟩ | ⟨-, h4, -⟩
  · have h5 : y = 1 + q := realPt_inj (e2.trans e1)
    subst h5
    rcases hj.eq_or_lt with h6 | h6
    · rw [← h6] at hy; have := hy.2; push_cast at this; linarith
    · have : (2 : ℝ) ≤ j := by exact_mod_cast h6
      linarith [hy.1, hq.2]
  · cases h4

theorem closed_gap (h : Root K e r Y Z q V) {x : ℝ} (h1 : 1 + q < x) (h2 : x ≤ 1) : realPt x ∉ (filled Z q).closed := by
  rintro (h3 | h3)
  · obtain ⟨C, hC, h4⟩ := mem_iUnion₂.1 h3
    exact absurd (h.disks C hC h4) (N72_4Fin.Run.real_half x)
  · rw [N72_4Fin.Run.rim_eq h] at h3
    rcases h3 with (h3 | h3) | ⟨y, hy, e1⟩
    · exact wall_gap h .left h1 h2 h3
    · exact wall_gap h .right h1 h2 h3
    · have := realPt_inj e1; linarith [hy.2, h.foot.1]

/-- **Beside the left wall.** -/
theorem beside_left (h : Root K e r Y Z q V) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (W1 : (Z .left).run t₁ = pt ((1 + q : ℝ) : ℂ))
    (hdis : Disjoint ((Z .left).run '' Ioo 0 t₁) (realPt '' Icc 0 (1 + q))) (htail : (Z .left).run '' Icc t₁ 1 ⊆ realPt '' Icc 0 (1 + q))
    {O : Set ℂ} (hO : IsOpen O) (hq : ((1 + q : ℝ) : ℂ) ∈ O) :
    ∃ c₀ ∈ Ioo (0 : ℝ) t₁, ∃ L : Set ℂ, ∃ τ > 0, IsPreconnected L ∧ L ⊆ O ∧ L ⊆ H ∧ (∀ z ∈ L, pt z ∉ Y.trace) ∧
      (∀ t ∈ Icc c₀ t₁, ∃ z ∈ closure L ∩ O, (Z .left).run t = pt z) ∧ (∀ t ∈ Ico c₀ t₁, (Z .left).run t ∈ half) ∧
      ∀ y ∈ Icc (1 + q) (1 + q + τ), (y : ℂ) ∈ closure L := by
  have hq0 := h.foot
  set W := Z .left with hW
  set b := 1 + q with hb
  have b0 : 0 < b := by linarith [hq0.1]
  have b1 : b < 1 := by linarith [hq0.2]
  have Wc : Continuous W.run := N17_2Window.continuous_run W
  have Ws : W.Simple := (h.walls .left).2.1
  have Wcl : ∀ t ∈ Icc (0 : ℝ) 1, W.run t ∈ closure half := fun t ht =>
    h.inside (Or.inr (by rw [N72_4Fin.Run.rim_eq h]; exact Or.inl (Or.inl ⟨t, ht, rfl⟩)))
  -- the end of the wall
  set R₀ := min b (1 - b) with hR₀
  have R0 : 0 < R₀ := lt_min b0 (by linarith)
  have n1 : ∀ᶠ t in 𝓝 t₁, W.run t ∈ pt '' ball (b : ℂ) R₀ :=
    Wc.continuousAt.eventually_mem ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by rw [W1]; exact ⟨_, mem_ball_self R0, rfl⟩))
  obtain ⟨η, hη, n2⟩ := Metric.eventually_nhds_iff.1 n1
  obtain ⟨s₁, hs, hsη⟩ : ∃ s₁ ∈ Ioo (0 : ℝ) t₁, t₁ - s₁ < η :=
    ⟨max (t₁ / 2) (t₁ - η / 2), ⟨lt_max_of_lt_left (by linarith [ht₁.1]), max_lt (by linarith [ht₁.1]) (by linarith)⟩, by linarith [le_max_right (t₁ / 2) (t₁ - η / 2)]⟩
  have fin : ∀ t ∈ Icc s₁ t₁, ∃ z ∈ ball (b : ℂ) R₀, W.run t = pt z := fun t ht => by
    obtain ⟨z, hz, e1⟩ := n2 (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact ⟨z, hz, e1.symm⟩
  have up : ∀ t ∈ Ico s₁ t₁, W.run t ∈ half := fun t ht => by
    obtain ⟨z, hz, e1⟩ := fin t ⟨ht.1, ht.2.le⟩
    have t01 : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_le ht.1, ht.2.trans ht₁.2⟩
    rcases half_cases (Wcl t (Ioo_subset_Icc_self t01)) with h2 | h2 | ⟨y, h2⟩
    · exact h2
    · rw [e1] at h2; exact absurd h2 (OnePoint.coe_ne_infty _)
    · exfalso
      have h3 := h2
      rw [e1] at h3
      rw [OnePoint.coe_injective (h3 : pt z = pt (y : ℂ)), mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
      have m1 := min_le_left b (1 - b)
      have m2 := min_le_right b (1 - b)
      rcases le_or_gt y b with h4 | h4
      · exact disjoint_left.1 hdis ⟨t, ⟨t01.1, ht.2⟩, rfl⟩ ⟨y, ⟨by linarith [hz.1], h4⟩, h2.symm⟩
      · exact wall_gap h .left h4 (by linarith [hz.2]) ⟨t, Ioo_subset_Icc_self t01, h2⟩
  have hs1 : 0 < t₁ - s₁ := by linarith [hs.2]
  -- the wall read backwards
  set θ : ℝ → ℝ := fun t => t₁ - t * (t₁ - s₁) with hθ
  have θm : ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Icc s₁ t₁ := fun t ht => by
    constructor
    · show s₁ ≤ t₁ - t * (t₁ - s₁); nlinarith [ht.2]
    · show t₁ - t * (t₁ - s₁) ≤ t₁; nlinarith [ht.1]
  have θI : ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨hs.1.le.trans (θm t ht).1, (θm t ht).2.trans ht₁.2.le⟩
  have θs : ∀ s ∈ Icc s₁ t₁, ∃ t ∈ Icc (0 : ℝ) 1, θ t = s := fun s hs' => by
    refine ⟨(t₁ - s) / (t₁ - s₁), ⟨div_nonneg (by linarith [hs'.2]) hs1.le, (div_le_one hs1).2 (by linarith [hs'.1])⟩, ?_⟩
    show t₁ - (t₁ - s) / (t₁ - s₁) * (t₁ - s₁) = s
    rw [div_mul_cancel₀ _ hs1.ne']; ring
  set w : ℝ → ℂ := fun t => value (W.run (θ t)) with hw
  have ew : ∀ t ∈ Icc (0 : ℝ) 1, W.run (θ t) = pt (w t) := fun t ht => by
    obtain ⟨z, -, e1⟩ := fin _ (θm t ht)
    show _ = pt (value _); rw [e1, N59_2Fin.value_pt]
  have wc : ContinuousOn w (Icc 0 1) := fun t ht => by
    have h1 : ContinuousAt value (W.run (θ t)) := N4_5.continuousAt_value (by rw [ew t ht]; exact OnePoint.coe_ne_infty _)
    exact (ContinuousAt.comp (f := fun t => W.run (θ t)) h1 (Wc.comp (by fun_prop : Continuous θ)).continuousAt).continuousWithinAt
  have θi : ∀ {s t : ℝ}, θ s = θ t → s = t := fun {s t} e1 =>
    mul_right_cancel₀ hs1.ne' (by have : t₁ - s * (t₁ - s₁) = t₁ - t * (t₁ - s₁) := e1; linarith)
  have wi : InjOn w (Icc 0 1) := fun s hs' t ht e1 => θi (Ws (θI s hs') (θI t ht) (by rw [ew s hs', ew t ht, e1]))
  have w0 : w 0 = (b : ℝ) := by show value (W.run (t₁ - 0 * (t₁ - s₁))) = _; rw [zero_mul, sub_zero, W1, N59_2Fin.value_pt]
  have wu : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (w t).im := fun t ht => by
    have h0 : θ t < t₁ := by show t₁ - t * (t₁ - s₁) < t₁; nlinarith [ht.1]
    have h1 := up (θ t) ⟨(θm t (Ioc_subset_Icc_self ht)).1, h0⟩
    rw [ew t (Ioc_subset_Icc_self ht)] at h1
    exact N17_2Chart.mem_half.1 h1
  -- the window
  have cK : IsClosed ((Z .right).trace ∪ W.run '' Icc 0 s₁) :=
    ((isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed).union (isCompact_Icc.image Wc).isClosed
  set O' : Set ℂ := O ∩ pt ⁻¹' ((Z .right).trace ∪ W.run '' Icc 0 s₁)ᶜ with hO'
  have oO : IsOpen O' := hO.inter (cK.isOpen_compl.preimage OnePoint.continuous_coe)
  have qO : (b : ℂ) ∈ O' := ⟨hq, by
    rintro (h1 | ⟨t, ht, e1⟩)
    · exact wall_copy h h1
    · have := Ws ⟨ht.1, ht.2.trans (hs.2.trans ht₁.2).le⟩ (Ioo_subset_Icc_self ht₁) (e1.trans W1.symm)
      linarith [ht.2, hs.2]⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 oO _ qO
  set τ := min (ρ / 2) (1 - b) with hτ
  have τ0 : 0 < τ := lt_min (half_pos hρ) (by linarith)
  have τ1 : τ ≤ ρ / 2 := min_le_left _ _
  have τ2 : τ ≤ 1 - b := min_le_right _ _
  have hy : ∀ y ∈ Icc b (b + τ), (y : ℂ) ∈ O' := fun y hy => hball (by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  obtain ⟨c, hc, hcO⟩ : ∃ c ∈ Ioc (0 : ℝ) 1, w '' Icc 0 c ⊆ O' := by
    have h1 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), w t ∈ O' := (wc 0 ⟨le_rfl, zero_le_one⟩).eventually_mem (oO.mem_nhds (by rw [w0]; exact qO))
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine h2 ⟨?_, ht.1, ht.2.trans (min_le_right _ _)⟩
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2.trans (min_le_left _ _)]
  obtain ⟨L, L1, L2, L3, L4, L5⟩ := side_right wc wi w0 wu (show b < b + τ by linarith) (Ioc_subset_Icc_self hc) oO hcO hy
  -- the set is outside of the band
  have Lre : ∀ z ∈ L, ∀ y : ℝ, realPt y ≠ pt z := fun z hz y e1 => by
    have h2 := (L3 z hz).1
    rw [← OnePoint.coe_injective (e1 : pt (y : ℂ) = pt z), Complex.ofReal_im] at h2
    exact lt_irrefl _ h2
  have Lrim : ∀ z ∈ L, pt z ∉ (filled Z q).rim := fun z hz h1 => by
    rw [N72_4Fin.Run.rim_eq h] at h1
    rcases h1 with (⟨t, ht, e1⟩ | h1) | ⟨y, -, e1⟩
    · rcases le_total t s₁ with h2 | h2
      · exact (L2 hz).2 (Or.inr ⟨t, ⟨ht.1, h2⟩, e1⟩)
      rcases le_total t t₁ with h3 | h3
      · obtain ⟨u, hu, rfl⟩ := θs t ⟨h2, h3⟩
        rw [← hW, ew u hu] at e1
        exact (L3 z hz).2 ⟨u, hu, OnePoint.coe_injective e1⟩
      · obtain ⟨y, -, e2⟩ := htail ⟨t, ⟨h3, ht.2⟩, rfl⟩
        exact Lre z hz y (e2.trans e1)
    · exact (L2 hz).2 (Or.inl h1)
    · exact Lre z hz y e1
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
    exact closed_gap h (show 1 + q < b + τ by linarith) (by linarith) (h5 (L5 (b + τ) ⟨by linarith, le_rfl⟩))
  have c2 : 0 < c * (t₁ - s₁) := mul_pos hc.1 hs1
  have c3 : s₁ ≤ t₁ - c * (t₁ - s₁) := by nlinarith [hc.2]
  refine ⟨t₁ - c * (t₁ - s₁), ⟨by linarith [hs.1], by linarith⟩, L, τ, τ0, L1, fun z hz => (L2 hz).1, fun z hz => (L3 z hz).1,
    fun z hz h1 => Lcl z hz (h.cover h1), fun t ht => ?_, fun t ht => up t ⟨c3.trans ht.1, ht.2⟩, L5⟩
  obtain ⟨u, hu, rfl⟩ := θs t ⟨c3.trans ht.1, ht.2⟩
  have huc : u ≤ c := by
    have h1 : t₁ - c * (t₁ - s₁) ≤ t₁ - u * (t₁ - s₁) := ht.1
    exact le_of_mul_le_mul_right (by linarith) hs1
  exact ⟨w u, ⟨L4 ⟨u, ⟨hu.1, huc⟩, rfl⟩, (hcO ⟨u, ⟨hu.1, huc⟩, rfl⟩).1⟩, ew u hu⟩

end IGBlueprint.Lib.N72_7Fin.Kca
