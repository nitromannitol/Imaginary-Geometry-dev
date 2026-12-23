import IGBlueprint.Lib.N57_1FinCrv
import IGBlueprint.Lib.N17_1FinCut

/-!
# Node 57.1: two curves which agree until a point and infinity are separated

`avail_early`: a curve which starts at zero does not separate `v` from infinity at once. `split_pos`: so the common piece is not trivial.
`branch_abs`: if the second curve stays off a neighborhood of zero after a time in the common piece, the early cuts of the first are early cuts of the
second, and the second never returns to zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_1Fin (part_run)

local notation "I" => unitInterval

variable {v : ℂ} {c X : Curve}

theorem isOpen_sBall (r : ℝ) : IsOpen (sBall (pt 0) r) := by
  have h := (N6_3.isClosed_outside (pt 0) r).isOpen_compl
  rwa [N6_3.outside, compl_compl] at h

theorem zero_sBall {r : ℝ} (hr : 0 < r) : pt 0 ∈ sBall (pt 0) r := by
  show sdist _ _ < r
  rw [CurveBorel.sdist_self]; exact hr

/-- The component of `v`. -/
def cmp (v : ℂ) (B : Set Sph) : Set Sph := connectedComponentIn (half \ B) (pt v)

/-- **`v` and infinity are not separated at once.** -/
theorem avail_early (hv : v ∈ H) {a : Curve} (ha : a.run 0 = pt 0) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) δ,
    pole ∉ (a.part 0 t).trace ∧ pt v ∈ half \ (a.part 0 t).trace ∧ pole ∈ closure (cmp v (a.part 0 t).trace) := by
  have him : (0 : ℝ) < v.im := hv
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h => by rw [h] at him; simp at him
  have hO : IsOpen (pt '' Metric.ball (0 : ℂ) ‖v‖) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), a.run t ∈ pt '' Metric.ball (0 : ℂ) ‖v‖ :=
    (N17_2Window.continuous_run a).continuousAt.eventually (hO.mem_nhds (by rw [ha]; exact ⟨0, Metric.mem_ball_self hv0, rfl⟩))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun t ht => ?_⟩
  have hB : (a.part 0 t).trace ⊆ pt '' Metric.ball (0 : ℂ) ‖v‖ := by
    rw [N15_1.trace_part a le_rfl ht.1 (ht.2.trans (min_le_right _ _))]
    rintro _ ⟨s, hs, rfl⟩
    refine h2 ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2, ht.2, min_le_left (δ / 2) 1]
  have hoff : ∀ s : ℝ, 1 ≤ s → pt ((s : ℂ) * v) ∈ half \ (a.part 0 t).trace := fun s hs => by
    refine ⟨⟨_, ?_, rfl⟩, fun h => ?_⟩
    · show 0 < ((s : ℂ) * v).im
      rw [Complex.im_ofReal_mul]; exact mul_pos (by linarith) him
    · obtain ⟨z, hz, e⟩ := hB h
      rw [OnePoint.coe_injective e, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hz
      nlinarith
  have hv1 : pt v ∈ half \ (a.part 0 t).trace := by simpa using hoff 1 le_rfl
  refine ⟨fun h => ?_, hv1, ?_⟩
  · obtain ⟨z, -, e⟩ := hB h; exact OnePoint.coe_ne_infty z e
  · have hrc : Continuous fun s : ℝ => pt ((s : ℂ) * v) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
    have hsub : (fun s : ℝ => pt ((s : ℂ) * v)) '' Ici 1 ⊆ cmp v (a.part 0 t).trace := by
      refine (isPreconnected_Ici.image _ hrc.continuousOn).subset_connectedComponentIn ⟨1, self_mem_Ici, by simp⟩ ?_
      rintro _ ⟨s, hs, rfl⟩; exact hoff s hs
    have hlim : Tendsto (fun s : ℝ => pt ((s : ℂ) * v)) atTop (𝓝 pole) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have e : (fun s : ℝ => ‖(s : ℂ) * v‖) = fun s => |s| * ‖v‖ := by
        funext s; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [e]
      exact tendsto_abs_atTop_atTop.atTop_mul_const hv0
    exact closure_mono hsub (mem_closure_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 1] with s hs using ⟨s, hs, rfl⟩))

/-- The common piece of two curves with one split, and an early available time in it. -/
theorem split_pos (hv : v ∈ H) (hc : c.run 0 = pt 0) (h : agreeToSplit half pole (pt v) c X) :
    X.run 0 = pt 0 ∧ ∃ σ ∈ Ioc (0 : ℝ) 1, ∃ τ ∈ Ioc (0 : ℝ) 1, (∀ u ∈ I, c.run (σ * u) = X.run (τ * u)) ∧
      ∃ t ∈ Ioc (0 : ℝ) σ, pt v ∈ half \ (c.part 0 t).trace ∧ pole ∈ closure (cmp v (c.part 0 t).trace) := by
  have hbd : ∀ b : Curve, BddAbove (insert 0 {t ∈ I | availableTogether half pole (pt v) b t}) := fun b =>
    ⟨1, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.2]⟩
  have hsup : ∀ b : Curve, sSup (insert 0 {t ∈ I | availableTogether half pole (pt v) b t}) ∈ I := fun b =>
    ⟨le_csSup (hbd b) (mem_insert _ _), csSup_le (insert_nonempty _ _) (by rintro x (rfl | hx); exacts [zero_le_one, hx.1.2])⟩
  have key : ∀ b : Curve, b.run 0 = pt 0 → ∃ t, 0 < t ∧ t ≤ sSup (insert 0 {t ∈ I | availableTogether half pole (pt v) b t}) ∧
      pt v ∈ half \ (b.part 0 t).trace ∧ pole ∈ closure (cmp v (b.part 0 t).trace) := fun b hb => by
    obtain ⟨δ, h0, h1, h2⟩ := avail_early hv hb
    obtain ⟨h3, h4, h5⟩ := h2 δ ⟨h0.le, le_rfl⟩
    refine ⟨δ, h0, le_csSup (hbd b) (.inr ⟨⟨h0.le, h1⟩, h3, h4.2, _, ⟨_, h4, rfl⟩, h5, ?_⟩), h4, h5⟩
    exact subset_closure (mem_connectedComponentIn h4)
  have hu : ∀ u ∈ I, c.run (_ * u) = X.run (_ * u) := fun u hu => by
    have e : c.part 0 _ = X.part 0 _ := h
    rw [← part_run c (hsup c) hu, e, part_run X (hsup X) hu]
  have hX : X.run 0 = pt 0 := by
    have := hu 0 ⟨le_rfl, zero_le_one⟩
    rw [mul_zero, mul_zero, hc] at this; exact this.symm
  obtain ⟨t, a1, a2, a3⟩ := key c hc
  obtain ⟨t', b1, b2, -⟩ := key X hX
  exact ⟨hX, _, ⟨a1.trans_le a2, (hsup c).2⟩, _, ⟨b1.trans_le b2, (hsup X).2⟩, hu, t, ⟨a1, a2⟩, a3⟩

/-- **Early cuts pass to a second curve** with the same beginning, which later stays off zero. -/
theorem branch_abs {σ τ t ε : ℝ} (hc : c.run 0 = pt 0) (hX : X.run 0 = pt 0) (hσ : σ ∈ Ioc (0 : ℝ) 1) (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (he : ∀ u ∈ I, c.run (σ * u) = X.run (τ * u)) (ht : t ∈ Ioc (0 : ℝ) σ) (hε : 0 < ε)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, c.run s ≠ pt 0) (h2 : ∀ s ∈ Icc (τ * (t / σ)) 1, X.run s ∉ sBall (pt 0) ε)
    (h3 : Early c) : Early X ∧ Leaves X := by
  have hb : τ * (t / σ) ≤ τ := mul_le_of_le_one_right hτ.1.le ((div_le_one hσ.1).2 ht.2)
  have hrun : ∀ s ∈ Icc (0 : ℝ) τ, X.run s = c.run (σ * (s / τ)) := fun s hs => by
    rw [he (s / τ) ⟨div_nonneg hs.1 hτ.1.le, (div_le_one hτ.1).2 hs.2⟩, mul_div_cancel₀ _ hτ.1.ne']
  constructor
  · intro η hη
    have hO : ∀ᶠ s in 𝓝 (0 : ℝ), c.run s ∈ sBall (pt 0) ε :=
      (N17_2Window.continuous_run c).continuousAt.eventually ((isOpen_sBall ε).mem_nhds (by rw [hc]; exact zero_sBall hε))
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 hO
    have hpos : 0 < min (min δ t) (η * σ / τ) := lt_min (lt_min hδ ht.1) (div_pos (mul_pos hη hσ.1) hτ.1)
    obtain ⟨a, ha, h5⟩ := h3 _ hpos
    obtain ⟨h6, h7⟩ := cut_iff.1 h5
    have a1 : a < δ := ha.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have a2 : a < t := ha.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have a3 : a < η * σ / τ := ha.2.trans_le (min_le_right _ _)
    have a4 : a < σ := a2.trans_le ht.2
    have hs0 : 0 < τ * (a / σ) := mul_pos hτ.1 (div_pos ha.1 hσ.1)
    have hs1 : τ * (a / σ) < τ := mul_lt_of_lt_one_right hτ.1 ((div_lt_one hσ.1).2 a4)
    -- the two clocks
    have clock : ∀ s, σ * (s / τ) ≤ a ↔ s ≤ τ * (a / σ) := fun s => by
      rw [← le_div_iff₀' hσ.1, div_le_iff₀' hτ.1]
    have clock' : ∀ s, a ≤ σ * (s / τ) ↔ τ * (a / σ) ≤ s := fun s => by
      rw [← div_le_iff₀' hσ.1, le_div_iff₀' hτ.1]
    have back : ∀ s, σ * (s / τ) = a → s = τ * (a / σ) := fun s e => le_antisymm ((clock s).1 e.le) ((clock' s).1 e.ge)
    refine ⟨τ * (a / σ), ⟨hs0, ?_⟩, cut_iff.2 ⟨⟨hs0, hs1.trans_le hτ.2⟩, fun p hp q hq hpq => ?_⟩⟩
    · rw [lt_div_iff₀ hτ.1] at a3
      rw [← mul_div_assoc, div_lt_iff₀ hσ.1]; linarith
    · have hp1 := hrun p ⟨hp.1, hp.2.trans hs1.le⟩
      have p1 : 0 ≤ σ * (p / τ) := mul_nonneg hσ.1.le (div_nonneg hp.1 hτ.1.le)
      have p2 := (clock p).2 hp.2
      rcases le_or_gt q τ with hq1 | hq1
      · have hq2 := hrun q ⟨hs0.le.trans hq.1, hq1⟩
        have q2 := (clock' q).2 hq.1
        have q3 : σ * (q / τ) ≤ 1 := (mul_le_of_le_one_right hσ.1.le ((div_le_one hτ.1).2 hq1)).trans hσ.2
        obtain ⟨e1, e2⟩ := h7 _ ⟨p1, p2⟩ _ ⟨q2, q3⟩ (by rw [← hp1, ← hq2, hpq])
        exact ⟨back p e1, back q e2⟩
      · refine absurd ?_ (h2 q ⟨hb.trans hq1.le, hq.2⟩)
        rw [← hpq, hp1]
        refine h4 ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg p1]; exact p2.trans_lt a1
  · rintro s hs ⟨q, hq, e⟩
    have hq0 : 0 < q := hs.1.trans_le hq.1
    have e : X.run q = pt 0 := e.trans hX
    rcases le_or_gt q τ with hq1 | hq1
    · rw [hrun q ⟨hq0.le, hq1⟩] at e
      exact h1 _ ⟨mul_pos hσ.1 (div_pos hq0 hτ.1), (mul_le_of_le_one_right hσ.1.le ((div_le_one hτ.1).2 hq1)).trans hσ.2⟩ e
    · exact h2 q ⟨hb.trans hq1.le, hq.2⟩ (e ▸ zero_sBall hε)

end IGBlueprint.Lib.N57_1Fin
