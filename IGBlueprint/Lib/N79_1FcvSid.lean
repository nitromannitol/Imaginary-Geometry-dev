import IGBlueprint.Lib.N79_1FcvLin
import IGBlueprint.Lib.N79_1FogeoNbh

/-!
# `ForeCoverStep` of 79.1, part 2: the point where the second line starts

`up_of`, `down_of`: the sides of `gl e` and of `e.tipLog` agree. `start_up`, `start_down`: a real point left (right) of the tip which the line does not
meet after the stub lies above (below) `gl e`. `closing_both`: the closing point is on the two sheets of the stub. `free_start`: so the line does not meet it later.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fogeo
open QuantumZipper (H)

variable {e : PlaneRay}

theorem far_up {f : ℝ → ℂ} (hf : ProperLine f) (R : ℝ) : ∀ᶠ Y : ℝ in atTop, (R : ℂ) + (Y : ℂ) * I ∈ upSet f := N29_5.far_mem_upSet hf R

/-- **The numbers of turns agree.** -/
theorem side_eq (he : Fine e) : ∀ y ∈ H, ∀ j j' : ℤ, LineArg e.tipLog (Psi e 1 y) j → LineArg (gl e) (-I * y) j' → j = j' := by
  obtain ⟨N, hN⟩ := side_const he
  have h0 : N = 0 := by
    have h1 := (far_up he.line (Psi e 1 I).re).and (tendsto_atTop_add_const_left atTop (-(Psi e 1 I).im) tendsto_id |>.eventually (far_up (gl_line he) 1))
    have h2 : Tendsto (fun k : ℕ => (Psi e 1 I).im + 2 * π * k) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos)
    obtain ⟨k, k1, k2⟩ := (h2.eventually h1).exists
    have hI : I + 2 * π * ((-k : ℤ) : ℂ) ∈ H := by
      show 0 < (I + 2 * π * ((-k : ℤ) : ℂ)).im
      rw [im_shift]; simp
    have e1 : Psi e 1 (I + 2 * π * ((-k : ℤ) : ℂ)) = ((Psi e 1 I).re : ℂ) + (((Psi e 1 I).im + 2 * π * k : ℝ) : ℂ) * I := by
      rw [Psi_period]
      conv_lhs => rw [← Complex.re_add_im (Psi e 1 I)]
      push_cast; ring
    have e2 : -I * (I + 2 * π * ((-k : ℤ) : ℂ)) = ((1 : ℝ) : ℂ) + ((-(Psi e 1 I).im + id ((Psi e 1 I).im + 2 * π * k) : ℝ) : ℂ) * I := by
      simp only [id]; push_cast; linear_combination -Complex.I_sq
    have := hN _ hI 0 0 (by rw [e1]; exact (lineArg_sides he.line).1 _ k1) (by rw [e2]; exact (lineArg_sides (gl_line he)).1 _ k2)
    omega
  intro y hy j j' h1 h2
  rw [hN y hy j j' h1 h2, h0, add_zero]

/-- A point of the half plane which is not on `gl e` has its image off the line. -/
theorem off_line (he : Fine e) {y : ℂ} (hy : y ∈ H) (h : -I * y ∉ range (gl e)) : Psi e 1 y ∉ range e.tipLog := by
  rintro ⟨s, hs⟩
  rcases le_or_gt s 1 with h1 | h1
  · exact off_stub he hy h1 hs.symm
  · have h2 := Psi_om he.gen he.ne 1 (aft s)
    rw [aft_of h1.le, hs] at h2
    have hv := vis_om he.gen he.ne 1 (aft s)
    have h3 : om e 1 (aft s) ∈ H := by
      refine lt_of_le_of_ne hv.1 fun h0 => ?_
      have h4 := inv_exp he.gen hv
      rw [h2, ← inv_exp he.gen (vis_of_pos he.gen 1 hy)] at h4
      have h5 : ‖cexp (I * om e 1 (aft s))‖ = 1 := by rw [Complex.norm_exp]; simp [← h0]
      have h6 := (gen_disk he.gen 1).1.1.2.2.1.mapsTo (mem_image_of_mem pt (exp_mem_D hy))
      rw [← h4] at h6
      have h7 := inv_exp he.gen hv
      have h8 := real_trace he.gen (x := (om e 1 (aft s)).re) (by rw [ofReal_re_of h0.symm]; exact hv)
      rw [ofReal_re_of h0.symm] at h8
      rw [h7] at h6
      exact connectedComponentIn_subset _ _ h6 (mem_image_of_mem pt h8)
    have h4 := Psi_inj he.gen 1 h3 hy h2
    exact h ⟨s, by rw [gl_high h1.le, h4]⟩

theorem up_of (he : Fine e) {y : ℂ} (hy : y ∈ H) (h : -I * y ∈ upSet (gl e)) : Psi e 1 y ∈ upSet e.tipLog := by
  have hs := he.line.sides
  have hs' := (gl_line he).sides
  have h1 : -I * y ∉ range (gl e) := by have : -I * y ∈ (range (gl e))ᶜ := hs'.2.2.2.1 ▸ Or.inl h; exact this
  have h2 : Psi e 1 y ∈ upSet e.tipLog ∪ downSet e.tipLog := by rw [hs.2.2.2.1]; exact off_line he hy h1
  refine h2.resolve_right fun h3 => ?_
  have := side_eq he y hy _ _ ((lineArg_sides he.line).2 _ h3) ((lineArg_sides (gl_line he)).1 _ h)
  omega

theorem down_of (he : Fine e) {y : ℂ} (hy : y ∈ H) (h : -I * y ∈ downSet (gl e)) : Psi e 1 y ∈ downSet e.tipLog := by
  have hs := he.line.sides
  have hs' := (gl_line he).sides
  have h1 : -I * y ∉ range (gl e) := by have : -I * y ∈ (range (gl e))ᶜ := hs'.2.2.2.1 ▸ Or.inr h; exact this
  have h2 : Psi e 1 y ∈ upSet e.tipLog ∪ downSet e.tipLog := by rw [hs.2.2.2.1]; exact off_line he hy h1
  refine h2.resolve_left fun h3 => ?_
  have := side_eq he y hy _ _ ((lineArg_sides he.line).1 _ h3) ((lineArg_sides (gl_line he)).2 _ h)
  omega

/-- The region at a real point: a ball and a quadrant. -/
theorem region (he : Fine e) {y : ℝ} (h : ∀ c, om e 1 c ≠ y) (hy : y ≠ -e.U 1) : ∃ r > 0, ball (-I * (y : ℂ)) r ⊆ (range (gl e))ᶜ := by
  have h1 : -I * (y : ℂ) ∈ (range (gl e))ᶜ := by
    rintro ⟨s, hs⟩
    rcases le_total s 1 with h2 | h2
    · rw [gl_low he h2] at hs
      have := congrArg Complex.im hs
      simp at this; exact hy (by linarith)
    · rw [gl_high h2] at hs
      exact h _ (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) hs)
  exact Metric.isOpen_iff.1 (N54_2Fin.range_closed (gl_line he)).isOpen_compl _ h1

theorem quad_off (he : Fine e) {z : ℂ} (h1 : z.re < 0) (h2 : z.im ≠ e.U 1) : z ∉ range (gl e) := by
  rintro ⟨s, rfl⟩
  rcases le_total s 1 with h | h
  · rw [gl_low he h] at h2; simp at h2
  · rw [gl_re, min_eq_right (by linarith)] at h1; linarith [om_im he (aft s)]

/-- The ball and the quadrant lie on one side. -/
theorem region_side (he : Fine e) {y : ℝ} (h : ∀ c, om e 1 c ≠ y) (hy : y ≠ -e.U 1) {J : Set ℝ} (hJ : Convex ℝ J) (hyJ : -y ∈ J) (hU : e.U 1 ∉ J)
    {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hc : A ∪ B = (range (gl e))ᶜ) {Y : ℝ} (hY : Y ∈ J)
    (hA' : ((-1 : ℝ) : ℂ) + (Y : ℂ) * I ∈ A) : ∀ᶠ z in 𝓝 (y : ℂ), -I * z ∈ A := by
  obtain ⟨r, hr, hb⟩ := region he h hy
  set Q : Set ℂ := {z | z.re < 0 ∧ z.im ∈ J} with hQ
  have hQc : Convex ℝ Q := (convex_halfSpace_re_lt 0).inter (hJ.linear_preimage Complex.imLm)
  have hw : -I * (y : ℂ) - ((r / 2 : ℝ) : ℂ) ∈ ball (-I * (y : ℂ)) r ∩ Q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · simp; linarith
    · simpa using hyJ
  have hP : IsPreconnected (ball (-I * (y : ℂ)) r ∪ Q) := (convex_ball _ _).isPreconnected.union _ hw.1 hw.2 hQc.isPreconnected
  have hsub : ball (-I * (y : ℂ)) r ∪ Q ⊆ A ∪ B := by
    rw [hc]; exact union_subset hb fun z hz => quad_off he hz.1 fun h0 => hU (h0 ▸ hz.2)
  have hAs := hP.subset_left_of_subset_union hA hB hAB hsub ⟨_, Or.inr (show _ ∈ Q by constructor <;> simp [hY]), hA'⟩
  have hc' : ContinuousAt (fun z : ℂ => -I * z) (y : ℂ) := by fun_prop
  exact (hc'.eventually (ball_mem_nhds _ hr)).mono fun z hz => hAs (Or.inl hz)

theorem start_up (he : Fine e) {y : ℝ} (h : ∀ c, om e 1 c ≠ y) (hy : y < -e.U 1) : ∀ᶠ z in 𝓝 (y : ℂ), -I * z ∈ upSet (gl e) := by
  obtain ⟨a, b, c, d, -⟩ := (gl_line he).sides
  obtain ⟨Y, h1, h2⟩ := ((far_up (gl_line he) (-1)).and (eventually_gt_atTop (e.U 1))).exists
  exact region_side he h hy.ne (convex_Ioi (e.U 1)) (show e.U 1 < -y by linarith) self_notMem_Ioi a b c d h2 h1

theorem start_down (he : Fine e) {y : ℝ} (h : ∀ c, om e 1 c ≠ y) (hy : -e.U 1 < y) : ∀ᶠ z in 𝓝 (y : ℂ), -I * z ∈ downSet (gl e) := by
  have hg := gl_line he
  obtain ⟨a, b, c, d, -⟩ := hg.sides
  obtain ⟨M, hM⟩ := hg.exists_im_bound (-1) (-1)
  have h1 : ((-1 : ℝ) : ℂ) + ((min (e.U 1 - 1) (-M - 1) : ℝ) : ℂ) * I ∈ downSet (gl e) := by
    refine hg.mem_downSet_of_ray fun t ht ⟨s, hs⟩ => ?_
    have hre : (gl e s).re = -1 := by rw [hs]; simp
    have him : (gl e s).im ≤ -M - 1 := by rw [hs]; simp; right; linarith [min_le_right (e.U 1 - 1) (-M - 1)]
    have := abs_lt.1 (hM s ⟨hre.ge, hre.le⟩)
    linarith [this.1]
  exact region_side he h hy.ne' (convex_Iio (e.U 1)) (show -y < e.U 1 by linarith) self_notMem_Iio b a c.symm (by rw [union_comm]; exact d)
    (show _ < e.U 1 by linarith [min_le_left (e.U 1 - 1) (-M - 1)]) h1

/-! ### The closing point -/

/-- **The closing point is on the two sheets of the stub.** -/
theorem closing_both (he : Fine e) (hX : e.X 1 ∈ Ioo 0 (2 * π)) (hv : Vis e 1 ((-e.U 1 + (2 * π - e.X 1) : ℝ) : ℂ)) :
    (∃ s ≤ 1, e.tipLog s = Psi e 1 ((-e.U 1 + (2 * π - e.X 1) : ℝ) : ℂ)) ∧
      ∃ s ≤ 1, deck (-1) (e.tipLog s) = Psi e 1 ((-e.U 1 + (2 * π - e.X 1) : ℝ) : ℂ) := by
  have h0 := hX.1
  have h2 := hX.2
  set c : ℝ := -e.U 1 + (2 * π - e.X 1) with hc
  have hcont : ContinuousAt (fun x : ℝ => Psi e 1 (x : ℂ)) c := by
    have h3 := Psi_cont he.gen hv
    have h4 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 c) (𝓝[{z | 0 ≤ z.im}] (c : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto c, Eventually.of_forall fun x => by simp⟩
    exact h3.tendsto.comp h4
  have hcl : ∀ j : ℤ, IsClosed {z | ∃ i ∈ ({j} : Set ℤ), ∃ s ∈ Iic (1 : ℝ), deck i (e.tipLog s) = z} := fun j => sheets_closed he.line {j} isClosed_Iic
  constructor
  · have h3 := (hcl 0).mem_of_tendsto (b := 𝓝[<] c) (hcont.tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [Ioo_mem_nhdsLT (show -e.U 1 < c by linarith)] with x hx
      have hv' := vis_bank he hX (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith [hx.2] |> fun h : x + e.U 1 < 2 * π - e.X 1 => h.ne)
      obtain ⟨s, h1, -, h3⟩ := bank_lower he hv' ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨0, rfl, s, h1.1, by rw [deck0, h3]⟩)
    obtain ⟨_, rfl, s, hs, h4⟩ := h3
    exact ⟨s, hs, by rw [← h4, deck0]⟩
  · have h3 := (hcl (-1)).mem_of_tendsto (b := 𝓝[>] c) (hcont.tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [Ioo_mem_nhdsGT (show c < -e.U 1 + 2 * π by linarith)] with x hx
      have h5 : 2 * π - e.X 1 < x + e.U 1 := by linarith [hx.1]
      have hv' := vis_bank he hX (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ h5.ne'
      obtain ⟨s, h1, -, h3⟩ := bank_upper he hv' ⟨h5, by linarith [hx.2]⟩
      exact ⟨-1, rfl, s, h1.1, by rw [h3]; simp only [deck, fullTurn]; push_cast; ring⟩)
    obtain ⟨_, rfl, s, hs, h4⟩ := h3
    exact ⟨s, hs, h4⟩

/-- **The line does not meet the closing point after the stub.** -/
theorem free_start (he : Fine e) (hX : e.X 1 ∈ Ioo 0 (2 * π)) (c : ℝ≥0) :
    om e 1 c ≠ ((-e.U 1 + (2 * π - e.X 1) : ℝ) : ℂ) ∧ om e 1 c ≠ ((-e.U 1 - e.X 1 : ℝ) : ℂ) := by
  have h0 := hX.1
  have h2 := hX.2
  have hP := Psi_om he.gen he.ne 1 c
  have hv := vis_om he.gen he.ne 1 c
  have hpos : ∀ z : ℝ, z ≠ -e.U 1 → om e 1 c = (z : ℂ) → 0 < c := fun z hz h => by
    refine pos_iff_ne_zero.2 fun h3 => hz ?_
    rw [h3, om_zero he.gen] at h
    exact (Complex.ofReal_injective h).symm
  constructor
  · intro h
    have h3 := hpos _ (by linarith |> fun h : -e.U 1 < -e.U 1 + (2 * π - e.X 1) => h.ne') h
    rw [h] at hP hv
    obtain ⟨⟨s, hs, h4⟩, -⟩ := closing_both he hX hv
    have h5 := he.line.inj (h4.trans hP)
    have : (0 : ℝ) < c := h3
    linarith
  · intro h
    have h3 := hpos _ (by linarith |> fun h : -e.U 1 - e.X 1 < -e.U 1 => h.ne) h
    have e1 : ((-e.U 1 + (2 * π - e.X 1) : ℝ) : ℂ) = om e 1 c + 2 * π * ((1 : ℤ) : ℂ) := by rw [h]; push_cast; ring
    have h6 := closing_both he hX (by rw [e1]; exact vis_period hv 1)
    obtain ⟨-, s, hs, h4⟩ := h6
    rw [e1, Psi_period, hP] at h4
    have h7 : deck (-1) (e.tipLog s) = deck (-1) (e.tipLog (1 + c)) := by rw [h4]; simp only [deck, fullTurn]; push_cast; ring
    have h5 := he.line.inj (N54_2Fin.deck_inj h7)
    have : (0 : ℝ) < c := h3
    linarith

end IGBlueprint.Lib.N79_1Fcv
