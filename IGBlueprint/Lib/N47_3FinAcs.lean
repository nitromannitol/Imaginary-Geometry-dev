import IGBlueprint.Lib.N47_3FinTrk
import IGBlueprint.Lib.N47_3FinGrm
import IGBlueprint.Lib.N59_2FinTip

/-!
# Node 47.3, `ContStep`: an interior tip

`slit_cover`: near an interior tip the chart covers all points off the slit. `slit_one`: the tip has one preimage. `tipArc_seen`: the points of a stem and
of a simple walk which leaves it end with an arc. `Run.fresh`: after an interior tip the walk goes on as a fresh strand.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N59_2Fin (TipArc)
open QuantumZipper (Hbar)

variable {r : ℝ} {T : Set ℂ} {a : ℂ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {γ : ℝ → ℂ} {R : Set ℂ}

theorem ball_up (ha : a ∈ H) : ∃ δ > 0, ball a δ ⊆ H := Metric.isOpen_iff.1 N59_2Fin.isOpen_uh a ha

/-- Points of the half-plane near a preimage of the tip. -/
theorem near_pre (h : Slit r T a f θ) {x : ℝ} (hx : f x = a) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : ∃ z ∈ H, |z.re - x| < η ∧ f z ∈ ball a δ := by
  have h1 : ∀ᶠ z in 𝓝[H] (x : ℂ), f z ∈ ball a δ :=
    ((h.plate.cont x (real_mem x)).mono H_sub).eventually (by rw [hx]; exact ball_mem_nhds a hδ)
  have : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh (real_mem x))
  obtain ⟨z, h2, h3, h4⟩ := (h1.and (Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds (x : ℂ) hη)))).exists
  refine ⟨z, h3, ?_, h2⟩
  have := (Complex.abs_re_le_norm (z - x)).trans_lt (by rw [← dist_eq_norm]; exact h4)
  simpa using this

/-- **Near an interior tip the chart covers all points off the slit.** -/
theorem slit_conn (h : Slit r T a f θ) (hT : TipArc T a γ R) {δ : ℝ} (hδ : 0 < δ) (hδH : ball a δ ⊆ H) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ p ∈ ball a δ' \ T, ∃ Q ⊆ (ball a δ \ T) ∩ f '' H, IsPreconnected Q ∧ p ∈ Q ∧ ∀ q ∈ ball a δ' \ T, q ∈ Q := by
  obtain ⟨δ', hδ', hle, hc⟩ := hT.local_conn hδ
  refine ⟨δ', hδ', hle, fun p hp => ⟨connectedComponentIn (ball a δ \ T) p, ?_, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn ⟨ball_subset_ball hle hp.1, hp.2⟩, fun q hq => hc p hp q hq⟩⟩
  refine subset_inter (connectedComponentIn_subset _ _) ?_
  obtain ⟨z, hz, -, hz2⟩ := near_pre h (x := 0) (by rw [Complex.ofReal_zero]; exact h.tip) hδ' one_pos
  refine h.grab isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans hδH))
    (fun w hw => (connectedComponentIn_subset _ _ hw).2) ⟨f z, hc p hp _ ⟨hz2, h.disj z hz⟩, mem_image_of_mem _ hz⟩

theorem slit_cover (h : Slit r T a f θ) (hT : TipArc T a γ R) (ha : a ∈ H) : ∃ δ > 0, ∀ z ∈ ball a δ, z ∉ T → z ∈ f '' H := by
  obtain ⟨δ, hδ, hδH⟩ := ball_up ha
  obtain ⟨δ', hδ', -, h1⟩ := slit_conn h hT hδ hδH
  refine ⟨δ', hδ', fun z hz hzT => ?_⟩
  obtain ⟨Q, h2, -, h3, -⟩ := h1 z ⟨hz, hzT⟩
  exact (h2 h3).2

/-- **The tip has one preimage.** -/
theorem slit_one (h : Slit r T a f θ) (hT : TipArc T a γ R) (ha : a ∈ H) {x y : ℝ} (hx : f x = a) (hy : f y = a) : x = y := by
  wlog hxy : x < y generalizing x y
  · by_contra hne
    exact hne (this hy hx (lt_of_le_of_ne (not_lt.1 hxy) (Ne.symm hne))).symm
  exfalso
  refine N4_5ZB.not_const_on_interval (F := f) h.plate.cont h.plate.hol h.plate.inj hxy (p := a) fun c hc => ?_
  obtain ⟨δ₀, hδ₀, hδH⟩ := ball_up ha
  -- points on the vertical line over `c` whose images are close to `a`
  have key : ∀ n : ℕ, ∃ w ∈ H, w.re = c ∧ f w ∈ ball a (min δ₀ (1 / ((n : ℝ) + 1))) := fun n => by
    have hδ : 0 < min δ₀ (1 / ((n : ℝ) + 1)) := lt_min hδ₀ Nat.one_div_pos_of_nat
    obtain ⟨δ', hδ', -, h1⟩ := slit_conn h hT hδ ((ball_subset_ball (min_le_left _ _)).trans hδH)
    obtain ⟨z₁, hz₁, hz₁r, hz₁b⟩ := near_pre h hx hδ' (η := c - x) (by linarith [hc.1])
    obtain ⟨z₂, hz₂, hz₂r, hz₂b⟩ := near_pre h hy hδ' (η := y - c) (by linarith [hc.2])
    obtain ⟨Q, h2, h3, h4, h5⟩ := h1 _ ⟨hz₁b, h.disj _ hz₁⟩
    have h6 := h5 _ ⟨hz₂b, h.disj _ hz₂⟩
    have hre := (h3.image _ ((inv_diff h.plate).continuousOn.mono (h2.trans inter_subset_right))).image Complex.re Complex.continuous_re.continuousOn
    obtain ⟨_, ⟨w, hw, rfl⟩, hwc⟩ := hre.Icc_subset ⟨z₁, ⟨_, h4, inv_left h.plate hz₁⟩, rfl⟩ ⟨z₂, ⟨_, h6, inv_left h.plate hz₂⟩, rfl⟩
      (show c ∈ Icc _ _ from ⟨by linarith [(abs_lt.1 hz₁r).2], by linarith [(abs_lt.1 hz₂r).1]⟩)
    exact ⟨inv f w, inv_mem (h2 hw).2, hwc, by rw [inv_right (h2 hw).2]; exact (h2 hw).1.1⟩
  choose w hw hwc hwa using key
  have hl : Tendsto (fun n => f (w n)) atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => ((mem_ball.1 (hwa n)).trans_le (min_le_right _ _)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨D, hD⟩ := bound_of h.plate (‖a‖ + δ₀)
  have hb : ∀ n, w n ∈ closedBall (0 : ℂ) D := fun n => by
    rw [mem_closedBall_zero_iff]
    refine hD _ (H_sub (hw n)) ?_
    have h1 := (mem_ball.1 (hwa n)).trans_le (min_le_left _ _)
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (f (w n)) a]
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall (0 : ℂ) D).tendsto_subseq hb
  have hzc : z ∈ Hbar := isClosed_Hbar.mem_of_tendsto hz (Eventually.of_forall fun n => H_sub (hw _))
  have hzr : z.re = c := (isClosed_eq Complex.continuous_re continuous_const : IsClosed {z : ℂ | z.re = c}).mem_of_tendsto hz (Eventually.of_forall fun n => hwc _)
  have h1 : f z = a := tendsto_nhds_unique
    ((h.plate.cont z hzc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall fun n => H_sub (hw _)⟩)) (hl.comp hφ.tendsto_atTop)
  have h2 : z.im = 0 := by
    by_contra h3
    exact h.disj z (lt_of_le_of_ne hzc (Ne.symm h3)) (h1 ▸ h.mem)
  have h5 : z = ((c : ℝ) : ℂ) := Complex.ext (by simpa using hzr) (by simp [h2])
  rw [← h5]; exact h1

variable {A S : Curve} {t : ℝ}

/-- **The points of a stem and of a simple walk end with an arc.** -/
theorem tipArc_seen (hA : A.Simple) (hS : pole ∉ S.trace) (hf : A.finish = pole) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hoff : ∀ s ∈ Ioo (0 : ℝ) 1, A.run s ∉ S.trace) : ∃ γ R, TipArc (seen S A t) (value (A.run t)) γ R := by
  have h2 : 0 < t / 2 := by linarith [ht.1]
  have h3 : t / 2 < t := by linarith
  have hnp : ∀ s ∈ Icc 0 t, A.run s ≠ pole := fun s hs h => by
    have := hA ⟨hs.1, hs.2.trans ht.2.le⟩ N43_4Fin.mem1 (h.trans hf.symm)
    linarith [hs.2, ht.2]
  set c := A.part (t / 2) t
  have hcs : c.Simple := arc_simple hA h2.le h3 ht.2.le
  have hct : c.trace = A.run '' Icc (t / 2) t := N15_1.trace_part A h2.le h3.le ht.2.le
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (t / 2) t, A.run x = c.run u := fun u hu => by
    have : c.run u ∈ c.trace := ⟨u, hu, rfl⟩
    rwa [hct] at this
  have hcp : ∀ u ∈ Icc (0 : ℝ) 1, c.run u ≠ pole := fun u hu => by
    obtain ⟨x, hx, e⟩ := hc u hu; rw [← e]; exact hnp x ⟨h2.le.trans hx.1, hx.2⟩
  have hst : c.run 0 = A.run (t / 2) := N1_1J.part_start A (t / 2) t
  refine ⟨fun u => value (c.run u), pt ⁻¹' (S.trace ∪ A.run '' Icc 0 (t / 2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine N59_2Fin.isCompact_preimage ((N4_1.isCompact_trace S).union (isCompact_Icc.image (N17_2Window.continuous_run A))) ?_
    rintro (h | ⟨x, hx, h⟩)
    · exact hS h
    · exact hnp x ⟨hx.1, hx.2.trans h3.le⟩ h
  · exact fun u hu => ((N59_2Fin.continuousAt_value' (hcp u hu)).comp (N17_2Window.continuous_run c).continuousAt).continuousWithinAt
  · intro u hu u' hu' h
    refine hcs hu hu' ?_
    rw [← N59_2Fin.pt_value (hcp u hu), ← N59_2Fin.pt_value (hcp u' hu')]
    exact congrArg pt h
  · show value c.finish = _
    rw [N1_1J.part_finish A (t / 2) t]
  · have h4 : (fun u => value (c.run u)) '' Icc 0 1 = pt ⁻¹' c.trace := by
      rw [N59_2Fin.preimage_pt (K := c.trace) fun h => by obtain ⟨u, hu, h⟩ := h; exact hcp u hu h]; unfold Curve.trace; rw [image_image]
    rw [h4, ← preimage_union, union_assoc, hct, ← image_union, Icc_union_Icc_eq_Icc h2.le h3.le]
    show pt ⁻¹' (S.trace ∪ (A.part 0 t).trace) = _
    rw [N15_1.trace_part A le_rfl ht.1.le ht.2.le]
  · rintro u hu hu'
    have hu0 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have h4 : c.run u ∈ S.trace ∪ A.run '' Icc 0 (t / 2) := by
      have : pt (value (c.run u)) ∈ S.trace ∪ A.run '' Icc 0 (t / 2) := hu'
      rwa [N59_2Fin.pt_value (hcp u hu0)] at this
    obtain ⟨x, hx, e⟩ := hc u hu0
    have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨h2.le.trans hx.1, hx.2.trans ht.2.le⟩
    rcases h4 with h4 | ⟨y, hy, h4⟩
    · exact hoff x ⟨h2.trans_le hx.1, hx.2.trans_lt ht.2⟩ (e ▸ h4)
    · have h5 : y = x := hA ⟨hy.1, hy.2.trans (h3.le.trans ht.2.le)⟩ hx1 (h4.trans e.symm)
      have h6 : x = t / 2 := le_antisymm (h5 ▸ hy.2) hx.1
      exact hu.1.ne' (hcs hu0 ⟨le_rfl, zero_le_one⟩ (by rw [hst, ← e, h6]))

end IGBlueprint.Lib.N47_3Fin
