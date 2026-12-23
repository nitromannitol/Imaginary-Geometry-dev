import IGBlueprint.Lib.N14_1FinTrcInnCor
import IGBlueprint.Lib.N14_1FinTrcInnWin
import IGBlueprint.Lib.N14_1FinTrcBox

/-!
# Node 11.4 for models without returns: the step `LeftIn`

`leftIn : LeftIn`: the longer left test is contained in the left test `Short` and leaves room for the right curve; the record of
every curve in `Short` is close to the curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcInn
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The two ends of a curve are short in the metric of the sphere. -/
theorem ends_small (c : ℝ) : ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ (n : ℕ) (p : Sph), (low (c - n) p → dist p (pt 0) ≤ δ n) ∧ (high (n - c) p → dist p pole ≤ δ n) := by
  let A : ℕ → Set ℝ := fun n => {d | ∃ p : Sph, (low (c - n) p ∧ d = dist p (pt 0)) ∨ (high (n - c) p ∧ d = dist p pole)}
  have hb : ∀ n, BddAbove (A n) := fun n => ⟨Real.pi, by
    rintro d ⟨p, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> exact (CurveBorel.dist_le_sdist _ _).trans (CurveBorel.sdist_le_pi _ _)⟩
  have hne : ∀ n, (A n).Nonempty := fun n => ⟨_, pt 0, Or.inl ⟨Or.inl rfl, rfl⟩⟩
  have h0 : ∀ n, 0 ≤ sSup (A n) := fun n => by
    obtain ⟨d, hd⟩ := hne n
    refine le_trans ?_ (le_csSup (hb n) hd)
    obtain ⟨p, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hd <;> exact dist_nonneg
  refine ⟨fun n => sSup (A n), h0, ?_, fun n p => ⟨fun h => le_csSup (hb n) ⟨p, Or.inl ⟨h, rfl⟩⟩,
    fun h => le_csSup (hb n) ⟨p, Or.inr ⟨h, rfl⟩⟩⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b, h1⟩ := low_small (U := ball (pt 0) (ε / 2)) isOpen_ball (mem_ball_self (half_pos hε))
  obtain ⟨b', h2⟩ := low_small (U := antiExchange ⁻¹' ball pole (ε / 2)) (isOpen_ball.preimage continuous_anti)
    (by show antiExchange (pt 0) ∈ ball pole (ε / 2); rw [N3_2.anti_zero]; exact mem_ball_self (half_pos hε))
  obtain ⟨N, hN⟩ := exists_nat_ge (c - min b b')
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
  have hm1 := min_le_left b b'
  have hm2 := min_le_right b b'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  refine lt_of_le_of_lt (csSup_le (hne n) ?_) (half_lt_self hε)
  rintro d ⟨p, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
  · exact (h1 p (N10_8Fin.low_mono (by linarith) h)).le
  · have h3 := h2 (antiExchange p) (low_anti.2 (N10_8Fin.high_mono (by linarith) h))
    have h3 : antiExchange (antiExchange p) ∈ ball pole (ε / 2) := h3
    rw [anti_anti] at h3
    exact (mem_ball.1 h3).le

/-- The sector of the angles up to `φ` for the levels up to `b`. -/
def sector (b φ : ℝ) : Set Sph := logPoint '' {ζ : ℂ | ζ.re ∈ Icc (-b) b ∧ ζ.im ∈ Icc 0 φ}

theorem sector_closed (b φ : ℝ) : IsClosed (sector b φ) := by
  have h : IsCompact {ζ : ℂ | ζ.re ∈ Icc (-b) b ∧ ζ.im ∈ Icc 0 φ} := isCompact_Icc.reProdIm isCompact_Icc
  exact (h.image continuous_logPoint).isClosed

theorem toV_sub {E : EndBox} (hE : E.valid) (Γ : Curve) : (E.toV Γ).trace ⊆ Γ.trace := by
  obtain ⟨T, σ, h, -, -⟩ := exists_cut hE Γ
  have iσ : σ ∈ I := ⟨h.σ_mem.1, h.σ_mem.2.trans h.T_mem.2⟩
  rw [h.toV, seg_trace (run_cont Γ) I0 iσ, uIcc_of_le iσ.1, trace_run Γ]
  exact image_mono (Icc_subset_Icc le_rfl iσ.2)

/-- The region of the exterior part is below the level `5 a`. -/
theorem lextS_low {a : ℝ} {E : EndBox} {Γ : Curve} (hE : E.valid) (ha : 0 < a) (hΓ : Γ.trace ⊆ band 0 (4 * a))
    (hA : E.area ⊆ band 0 (4 * a)) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ≤ σ₀, ∀ p ∈ lextS σ a Γ E, low (5 * a) p := by
  have hc : IsCompact (Γ.trace ∪ E.area) := by
    rw [trace_run]
    exact (isCompact_Icc.image (N17_2Window.continuous_run Γ)).union (frame_compact.image_of_continuousOn hE.1)
  obtain ⟨ρ, hρ, h⟩ := gap hc (N10_9Fin.isClosed_not_low (5 * a)) (disjoint_left.2 fun p hp hn =>
    hn (N10_8Fin.not_high_low (by linarith) (union_subset hΓ hA hp).1))
  refine ⟨ρ, hρ, fun σ hσ p hp => ?_⟩
  rcases hp with (hp | ⟨q, hq, hd⟩) | hp
  · exact N10_8Fin.low_mono (by linarith) hp
  · exact not_not.1 (h q (Or.inl (toV_sub hE Γ hq)) p ((CurveBorel.dist_le_sdist _ _).trans_lt (hd.trans_le hσ)))
  · exact not_not.1 (h p (Or.inr (tipZone_area E hp)) p (by rw [dist_self]; exact hρ))

/-- **The order of the two passages.** -/
theorem order {n : ℕ} {x : Curve} {b : ℝ} (hb : b ≤ n) {T : End → ℝ} (h0 : ∀ e, 0 ≤ T e) (h1 : ∀ e, T e ≤ 1)
    (h : ∀ e, ∀ s ∈ Icc 0 (T e), low b (pic n e x s)) : T .bottom + T .top ≤ 1 := by
  by_contra hn
  have h2 := h .bottom (1 - T .top) ⟨by linarith [h1 .top], by linarith⟩
  refine both_low hb h2 ?_
  rw [sub_sub_cancel]
  exact h .top (T .top) ⟨h0 _, le_rfl⟩

/-- **The record of a curve in `Short` is close to the curve.** -/
theorem close_of_short {a σ : ℝ} {γ : End → Curve} {G : End → EndBox} (hG : ∀ e, (G e).valid) {n : ℕ} (hn : 5 * a ≤ n)
    (hlow : ∀ e, ∀ p ∈ lextS σ a (turn e (γ e)) (G e), low (5 * a) p) (harea : ∀ e, ∀ p ∈ (G e).area, low (5 * a) p)
    {δ : ℝ} (h0 : 0 ≤ δ) (hδ : ∀ p, (low (5 * a - n) p → dist p (pt 0) ≤ δ) ∧ (high (n - 5 * a) p → dist p pole ≤ δ))
    {x : Curve} (hx : x ∈ Short a σ γ G n) : dist (reading n G x) x ≤ Real.pi / 2 * (2 * δ) := by
  have hc := fun e => (pic_cont n e x).continuousOn (s := I)
  have hP : ∀ e, N14_1FinTrc.Pass (G e) (lextS σ a (turn e (γ e)) (G e)) (seg (pic n e x) 0 1) := fun e => cen_eq n e x ▸ (hx e).1
  have h1 : ∀ e, ∃ S T, Cross (G e) (pic n e x) S T := fun e => cross_of (hG e) (hc e) (hP e).ext.1 (hP e).inn.1
  choose S T hST using h1
  have hl : ∀ e, ∀ s ∈ Icc 0 (T e), low (5 * a) (pic n e x s) := fun e s hs => by
    have h := hST e
    have iS : S e ∈ I := ⟨h.S0, h.ST.trans h.T1⟩
    have iT : T e ∈ I := ⟨h.S0.trans h.ST, h.T1⟩
    obtain ⟨-, e1, e2, -, -⟩ := h.pieces (hG e) (hc e) le_rfl h.S0 h.T1 le_rfl
    rcases le_total s (S e) with h2 | h2
    · refine hlow e _ ((hP e).out ?_)
      rw [e2, seg_trace (hc e) I0 iS, uIcc_of_le h.S0]
      exact ⟨s, ⟨hs.1, h2⟩, rfl⟩
    · have h3 : pic n e x s ∈ ((G e).crossing (seg (pic n e x) 0 1)).trace := by
        rw [e1, seg_trace (hc e) iS iT, uIcc_of_le h.ST]
        exact ⟨s, ⟨h2, hs.2⟩, rfl⟩
      obtain ⟨z, hz, h4⟩ := (hP e).mid h3
      exact harea e _ ⟨z, hz.1, h4⟩
  have hord := order hn (fun e => (hST e).S0.trans (hST e).ST) (fun e => (hST e).T1) hl
  have b1 := (hST .bottom).ST
  have t1 := (hST .top).ST
  obtain ⟨e1, -⟩ := reading_seg hG hST (by linarith) (by linarith)
  rw [e1]
  have key : ∀ {p q r : Sph}, dist p r ≤ δ → dist q r ≤ δ → dist p q ≤ 2 * δ := fun {p q r} h h' => by
    linarith [dist_triangle_right p q r]
  have h2 : ∀ s ∈ Icc 0 (S .bottom), dist (x.run s) (pt 0) ≤ δ := fun s hs =>
    (hδ _).1 (low_bottom.1 (hl .bottom s ⟨hs.1, hs.2.trans b1⟩))
  have h4 : ∀ s ∈ Icc (1 - S .top) 1, dist (x.run s) pole ≤ δ := fun s hs => by
    have h3 := low_top.1 (hl .top (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    rw [sub_sub_cancel] at h3
    exact (hδ _).2 h3
  have hfin := trim (N17_2Window.continuous_run x) (hST .bottom).S0 (show S .bottom ≤ 1 - S .top by linarith)
    (by linarith [(hST .top).S0]) (show 0 ≤ 2 * δ by positivity)
    (fun s hs => key (h2 _ ⟨(hST .bottom).S0, le_rfl⟩) (h2 s hs))
    fun s hs => key (h4 _ ⟨le_rfl, by linarith [(hST .top).S0]⟩) (h4 s hs)
  rwa [← seg_run x] at hfin

/-- **The longer left test is contained in the left test and leaves room.** -/
theorem short_of_long {a θ σ ρ : ℝ} (ha : 0 < a) {γ : End → Curve} {G : End → EndBox} (hf : ∀ e, Fits a θ (G e) (turn e (γ e)))
    {n : ℕ} (hn : 5 * a ≤ n)
    (hcore : ∀ e, ∀ (F : ℝ → Sph), ContinuousOn F I → ∀ u t : ℝ, 0 ≤ u → u < t → t ≤ 1 →
      (∀ s ∈ Icc 0 u, ¬ high (-(7 * a / 2)) (F s)) → (∀ s ∈ Icc t 1, ¬ low (7 * a / 2) (F s)) →
      dist (seg F u t) (turn e (γ e)) < ρ → (∃ S T, Thru (G e) (turn e (γ e)) σ F u t S T) ∧
        ∀ s ∈ Icc u t, F s ∉ sector (3 * a) (3 * θ / 2))
    {x : Curve} (hx : x ∈ LongL a ρ n γ) (hL : Lft x) : x ∈ Short a σ γ G n ∧ Roomy a θ n x := by
  have hG := fun e => (hf e).valid
  have hc := fun e => (pic_cont n e x).continuousOn (s := I)
  choose u t hu hut ht k1 k2 k3 k4 using fun e => window hL.chord ha (hx e)
  have h1 := fun e => hcore e _ (hc e) (u e) (t e) (hu e) (hut e) (ht e) (k1 e) (k2 e) (k4 e)
  choose S T hST using fun e => (h1 e).1
  have hX := fun e => (hST e).cross
  have iS : ∀ e, S e ∈ I := fun e => ⟨(hX e).S0, (hX e).ST.trans (hX e).T1⟩
  have iT : ∀ e, T e ∈ I := fun e => ⟨(hX e).S0.trans (hX e).ST, (hX e).T1⟩
  have hord := order hn (fun e => (iT e).1) (fun e => (iT e).2) fun e s hs => k3 e s ⟨hs.1, hs.2.trans (hST e).Tt⟩
  have b1 := (hX .bottom).ST
  have t1 := (hX .top).ST
  obtain ⟨-, hR⟩ := reading_seg hG hX (by linarith) (by linarith)
  have hoth : ∀ e, T e ≤ 1 - S (oth e) := fun e => by
    cases e
    · show T .bottom ≤ 1 - S .top; linarith
    · show T .top ≤ 1 - S .bottom; linarith
  refine ⟨fun e => ⟨?_, ?_⟩, fun e ζ h2 h3 h4 h5 => ?_⟩
  · rw [cen_eq]
    obtain ⟨-, e1, e2, e3, -⟩ := (hX e).pieces (hG e) (hc e) le_rfl (hX e).S0 (hX e).T1 le_rfl
    have tv : (seg (pic n e x) 0 (S e)).trace = pic n e x '' Icc 0 (S e) := by
      rw [seg_trace (hc e) I0 (iS e), uIcc_of_le (iS e).1]
    have tw : (seg (pic n e x) (T e) 1).trace = pic n e x '' Icc (T e) 1 := by
      rw [seg_trace (hc e) (iT e) I1, uIcc_of_le (iT e).2]
    have tm : ∀ β α : ℝ, β + 1 / 8 ≤ α → Tame (G e) β α ((G e).crossing (seg (pic n e x) 0 1)) := fun β α h => by
      rw [e1]; exact tame_seg (hc e) (iS e) (iT e) (hX e).ST (by linarith) (hG e).2.1 ((hST e).tame β α h)
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, tm _ _ (by norm_num), tm _ _ (by norm_num)⟩
    · rw [e2, (seg_ends (hc e) I0 (iS e)).2]; exact (hX e).v
    · rw [e2, tv, disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, h⟩
      exact (hST e).ext s hs ⟨z, ⟨hz.1, hz.2.1⟩, h⟩
    · rw [e2, tv]
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total s (u e) with h | h
      · exact Or.inl (Or.inl (N10_8Fin.not_high_low (by linarith) (k1 e s ⟨hs.1, h⟩)))
      · exact Or.inl (Or.inr ((hST e).nearV s ⟨h, hs.2⟩))
    · rw [e1, seg_trace (hc e) (iS e) (iT e), uIcc_of_le (hX e).ST]
      rintro _ ⟨s, hs, rfl⟩
      exact (hST e).mid s hs
    · rw [e3, (seg_ends (hc e) (iT e) I1).1]; exact (hX e).w
    · rw [e3, tw, disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, h⟩
      exact (hST e).inn s hs ⟨z, ⟨hz.1, hz.2.1⟩, h⟩
    · rw [e3, tw, disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨z, hz, h⟩
      exact (hST e).inn s hs ⟨z, ⟨hz.1, by rw [hz.2]; norm_num⟩, h⟩
  · have i1 : 1 - S (oth e) ∈ I := ⟨by linarith [(iS (oth e)).2], by linarith [(iS (oth e)).1]⟩
    rw [hR e, ((hX e).pieces (hG e) (hc e) (hX e).S0 le_rfl (hoth e) i1.2).2.2.2.1, seg_trace (hc e) (iT e) i1,
      uIcc_of_le (hoth e)]
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s (t e) with h | h
    · exact Or.inr (Or.inl ((hST e).nearW s ⟨hs.1, h⟩))
    · exact Or.inl (N10_8Fin.not_low_high (by linarith) (k2 e s ⟨h, hs.2.trans i1.2⟩))
  · rw [cen_eq, seg_trace (hc e) I0 I1, uIcc_of_le zero_le_one] at h5
    obtain ⟨s, hs, h6⟩ := h5
    obtain ⟨h7, h8⟩ := abs_le.1 h4
    rcases le_total s (u e) with h | h
    · exact k1 e s ⟨hs.1, h⟩ (by rw [h6, N10_9Fin.high_log]; linarith)
    rcases le_total s (t e) with h' | h'
    · exact (h1 e).2 s ⟨h, h'⟩ ⟨ζ, ⟨⟨h7, h8⟩, h2, h3⟩, h6.symm⟩
    · exact k2 e s ⟨h', hs.2⟩ (by rw [h6, N10_9Fin.low_log]; linarith)

/-- **Step 3 of the transition.** -/
theorem leftIn : LeftIn := by
  intro a θ ha1 hθ hθ' γ hγ G hf
  have ha : 0 < a := one_pos.trans_le ha1
  have hG := fun e => (hf e).valid
  have harm := fun e => arm_turn (hγ e).toModel e
  have hband : ∀ e, (turn e (γ e)).trace ⊆ band 0 (4 * a) := fun e p hp => by
    obtain ⟨ζ, -, -, h, rfl⟩ := (harm e).pts p hp
    exact N14_1FinTrcBox.band_log.2 h
  choose σ₀ s0 hσ₀ using fun e => lextS_low (hG e) ha (hband e) fun p hp =>
    ⟨fun h => ((hf e).low hp).1 (N10_8Fin.high_mono (by linarith) h), fun h => ((hf e).low hp).2 (N10_8Fin.low_mono (by linarith) h)⟩
  refine ⟨min (σ₀ .bottom) (σ₀ .top), lt_min (s0 _) (s0 _), fun σ hσ hσ' => ?_⟩
  have hσe : ∀ e, σ ≤ σ₀ e := fun e => by
    cases e
    exacts [hσ'.trans (min_le_left _ _), hσ'.trans (min_le_right _ _)]
  choose ρ r0 hρ using fun e => core (hf e) (harm e).simple ha (sector_closed (3 * a) (3 * θ / 2)) (by
    rw [disjoint_left]
    rintro _ hp ⟨ζ, ⟨-, h1, h2⟩, rfl⟩
    exact (harm e).clear ζ h1 (by linarith) hp) hσ
  obtain ⟨δ, d0, dt, hδ⟩ := ends_small (5 * a)
  obtain ⟨N, hN⟩ := exists_nat_ge (5 * a)
  have hρe : ∀ e, min (ρ .bottom) (ρ .top) ≤ ρ e := fun e => by
    cases e
    exacts [min_le_left _ _, min_le_right _ _]
  refine ⟨min (ρ .bottom) (ρ .top), N, fun n => Real.pi / 2 * (2 * δ n), lt_min (r0 _) (r0 _), ?_, fun n hn => ?_⟩
  · simpa using (dt.const_mul 2).const_mul (Real.pi / 2)
  have hn' : 5 * a ≤ n := hN.trans (Nat.cast_le.2 hn)
  refine ⟨fun x hx hL => short_of_long ha hf hn' (fun e F hF u t h1 h2 h3 h4 h5 h6 =>
    hρ e F hF u t h1 h2 h3 h4 h5 (h6.trans_le (hρe e))) hx hL, fun x hx => ?_⟩
  exact close_of_short hG hn' (fun e => hσ₀ e σ (hσe e))
    (fun e p hp => N10_8Fin.low_mono (by linarith) (area_not_high (hf e) ha hp)) (d0 n) (hδ n) hx

end IGBlueprint.Lib.N14_1FinTrcInn
