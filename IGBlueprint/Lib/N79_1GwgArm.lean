import IGBlueprint.Lib.N79_1GwgInv
import IGBlueprint.Lib.N80_3FinGrwFrc
import IGBlueprint.Lib.N64_7FinLab
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.N20_0Driver

/-!
# Node 79.1, `GrowGrow`: the two arms

`label`: at each time a real point between the driver and its next lift is read into the lifted path, its next lift, or the real
segment between the first driver and its next lift. No force is needed.
`cover_shift`: the lifted inverse maps of a ray started at two times.
`edge_left`, `edge_right`: what `grownAlong` says of the new inner edge, in the half-plane.
`edge_class`: the inner edge of the later cut, read in the strip of the earlier cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N79_1Gwg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin IGBlueprint.Lib.N80_3Fin.Grw
open IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep)

/-! ### The label of a real point -/

section Label
variable {W : Angle}

theorem deck1 (hA : AllGen W) (t : ℝ≥0) (z : ℂ) (n : ℤ) : radialCoverInv W t (z + n * (2 * π)) = radialCoverInv W t z + n * (2 * π) := by
  have h := (radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.2 z n
  rwa [show (2 * π * n : ℂ) = n * (2 * π) by ring] at h

/-- **The label.** -/
theorem label (hA : AllGen W) {t : ℝ≥0} {y : ℝ} (hy : y ∈ Icc (W t) (W t + 2 * π)) :
    (∃ u ≤ t, radialCoverInv W t y = radialCoverTip W u) ∨ (∃ u ≤ t, radialCoverInv W t y = radialCoverTip W u + 2 * π) ∨
      ∃ x ∈ Icc (W 0) (W 0 + 2 * π), radialCoverInv W t y = ((x : ℝ) : ℂ) := by
  have next : ∀ u : ℝ≥0, radialCoverInv W u ((W u + 2 * π : ℝ) : ℂ) = radialCoverTip W u + 2 * π := fun u => by
    have h := deck1 hA u (W u) 1
    rw [Int.cast_one, one_mul] at h
    push_cast; exact h
  rcases hy.1.eq_or_lt with h1 | h1
  · exact .inl ⟨t, le_rfl, by rw [← h1]; rfl⟩
  rcases hy.2.eq_or_lt with h2 | h2
  · exact .inr (.inl ⟨t, le_rfl, by rw [h2]; exact next t⟩)
  have hWc : Continuous fun u : ℝ => W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have hp := N23_1Fin.continuousOn_backre hA t y (a := 0) (b := t) le_rfl
  have et := N64_7Fin.step_self hA t y
  have hd := hp.sub hWc.continuousOn
  obtain ⟨a, ha, a1, -, a3⟩ := N64_7Fin.back_track (t := t) t.2 (J := fun u => (coverStep W u.toNNReal t y).im)
    (D := fun _ => 1) (N := fun u => min ((coverStep W u.toNNReal t y).re - W u.toNNReal) (2 * π - ((coverStep W u.toNNReal t y).re - W u.toNNReal)))
    (N64_7Fin.continuousOn_backim hA t y le_rfl) continuousOn_const (hd.inf (continuousOn_const.sub hd))
    (by simp only [Real.toNNReal_coe, et, Complex.ofReal_im]) one_pos
    (by simp only [Real.toNNReal_coe, et, Complex.ofReal_re]; exact lt_min (by linarith) (by linarith))
    (fun _ _ _ => le_rfl)
    (fun a ha b1 _ b3 => N64_7Fin.real_ext hA t y ha b1 ⟨(lt_min_iff.1 b3).1, by linarith [(lt_min_iff.1 b3).2]⟩)
  have hv := N64_7Fin.value_at hA ha.2 a1
  have hat : a.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 ha.2
  rcases a3 with a3 | ⟨rfl, a3⟩
  · rcases min_choice ((coverStep W a.toNNReal t y).re - W a.toNNReal) (2 * π - ((coverStep W a.toNNReal t y).re - W a.toNNReal)) with h | h
    · refine .inl ⟨_, hat, ?_⟩
      rw [hv, show (coverStep W a.toNNReal t y).re = W a.toNNReal by simp only [h] at a3; linarith]; rfl
    · refine .inr (.inl ⟨_, hat, ?_⟩)
      rw [hv, show (coverStep W a.toNNReal t y).re = W a.toNNReal + 2 * π by simp only [h] at a3; linarith]; exact next _
  · rw [Real.toNNReal_zero] at hv a3
    obtain ⟨b1, b2⟩ := lt_min_iff.1 a3
    exact .inr (.inr ⟨(coverStep W 0 t y).re, ⟨by linarith, by linarith⟩, hv.trans (N64_7Fin.value_zero hA _)⟩)

/-- The label one turn below. -/
theorem label_below (hA : AllGen W) {t : ℝ≥0} {y : ℝ} (hy : y ∈ Icc (W t - 2 * π) (W t)) :
    (∃ u ≤ t, radialCoverInv W t y = radialCoverTip W u) ∨ (∃ u ≤ t, radialCoverInv W t y = radialCoverTip W u - 2 * π) ∨
      ∃ x ∈ Icc (W 0 - 2 * π) (W 0), radialCoverInv W t y = ((x : ℝ) : ℂ) := by
  have h := deck1 hA t y 1
  rw [Int.cast_one, one_mul, show (y : ℂ) + 2 * π = ((y + 2 * π : ℝ) : ℂ) by push_cast; ring] at h
  rcases label hA (y := y + 2 * π) ⟨by linarith [hy.1], by linarith [hy.2]⟩ with ⟨u, hu, e⟩ | ⟨u, hu, e⟩ | ⟨x, hx, e⟩
  · exact .inr (.inl ⟨u, hu, by rw [← e, h]; ring⟩)
  · exact .inl ⟨u, hu, by rw [h] at e; exact add_right_cancel e⟩
  · exact .inr (.inr ⟨x - 2 * π, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by rw [h] at e; push_cast; rw [← e]; ring⟩)

end Label

/-- **Two starting times of one ray.** -/
theorem cover_shift {e : PlaneRay} (he : e.generated) (s : ℝ) (u : ℝ≥0) : ∃ k : ℤ,
    (∀ r, (e.inward s).W (u + r) = (e.inward (s + u)).W r + k * (2 * π)) ∧
    (∀ (t : ℝ≥0) (z : ℂ), 0 ≤ z.im → radialCoverInv (e.inward s).W (u + t) (z + k * (2 * π)) =
      radialCoverInv (e.inward s).W u (radialCoverInv (e.inward (s + u)).W t z + k * (2 * π))) ∧
    ∀ r, radialCoverTip (e.inward s).W (u + r) = radialCoverInv (e.inward s).W u (radialCoverTip (e.inward (s + u)).W r + k * (2 * π)) := by
  obtain ⟨k, hk⟩ := N28_1Fin.shift_inward e s u
  have hA := N28_1Fin.inward_allGen he s
  have hB := N28_1Fin.inward_allGen he (s + u)
  have h1 : ∀ r, (e.inward s).W (u + r) = (e.inward (s + u)).W r + k * (2 * π) := fun r => by
    have := hk r
    rw [show 2 * π * (k : ℝ) = k * (2 * π) by ring] at this
    exact this
  have hc : ∀ r, cis (RadSew.shiftW (e.inward s).W u r) = cis ((e.inward (s + u)).W r) := fun r => by
    rw [show RadSew.shiftW (e.inward s).W u r = (e.inward s).W (u + r) from rfl, h1, N79_Arms.cis_turns]
  have hinv : ∀ t, radialCoverInv (RadSew.shiftW (e.inward s).W u) t = radialCoverInv (e.inward (s + u)).W t := fun t =>
    N28_1Fin.radialCoverInv_congr (congrFun (N20_0.radial_geometry_of_cis hc).2.2.1 t)
  have h2 : ∀ (t : ℝ≥0) (z : ℂ), 0 ≤ z.im → radialCoverInv (e.inward s).W (u + t) (z + k * (2 * π)) =
      radialCoverInv (e.inward s).W u (radialCoverInv (e.inward (s + u)).W t z + k * (2 * π)) := fun t z hz => by
    have him : (z + k * (2 * π)).im = z.im := by
      rw [show ((k : ℂ) * (2 * π)) = ((k * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.add_im, Complex.ofReal_im, add_zero]
    rw [N23_1Fin.coverInv_step hA (u := u) (v := u + t) le_self_add (by rw [him]; exact hz)]
    unfold coverStep
    rw [add_tsub_cancel_left, hinv, deck1 hB]
  refine ⟨k, h1, h2, fun r => ?_⟩
  have h3 := h2 r ((e.inward (s + u)).W r) (by simp)
  rw [show (((e.inward (s + u)).W r : ℂ) + k * (2 * π)) = (((e.inward s).W (u + r) : ℝ) : ℂ) by rw [h1]; push_cast; ring] at h3
  exact h3

variable {I J : AnnularCut} {e : PlaneRay} {Θ Θ' : ℂ → ℂ} {θ θ' : ℝ → ℝ} {C : Curve} {σ : ℝ → ℝ}

section
variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ)
  (hJ : J.marked) (S' : StripC J e Θ' θ') {t : ℝ≥0} (ht : J.time = I.time + t)
include hI he hst S hJ S' ht

/-- What a growth says of the new inner edge between the driver and the mark. -/
theorem edge_left (hθ : θ I.driver = e.w I.time) (hC : Piece I e C σ) (h1 : σ 1 = t) (hθ' : θ' J.driver = (e.inward I.time).W t)
    {Φ : ℂ → ℂ} (hc : ContinuousOn Φ J.openStrip) (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hd : Tendsto Φ (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝 (value C.finish)))
    {y : ℝ} (hy : ∃ z, pt z ∈ (I.pieces C true).1.trace ∧ Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 z)) :
    (∃ s ∈ Icc (θ I.force) (θ I.driver), radialCoverInv (e.inward I.time).W t (θ' y : ℂ) = (s : ℂ)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, radialCoverInv (e.inward I.time).W t (θ' y : ℂ) = Θ (value (C.run u)) := by
  have hm := hI.2.2.2.1
  have hf := hI.2.2.2.2.2.2.1
  have hg := glue hI he hst S hJ S' ht hθ hC h1 hθ' hc hΦ hd
  have hread := fun (z : ℂ) hz hl => read_edge he S hJ S' (y := y) (z := z) (fun w hw => (hΦ w hw).1) hg hz hl
  obtain ⟨z, hz, hz'⟩ := hy
  rcases arm_left hC.start hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [uIcc_of_ge (by linarith [hf.1])] at hs
    exact Or.inl ⟨θ s, ⟨S.anti.antitone hs.2, S.anti.antitone hs.1⟩, (hread _ (by simpa using hm) hz').trans (S.edge s)⟩
  · exact Or.inr ⟨u, hu, hread _ (hC.mem hm hu).1 hz'⟩

/-- What a growth says of the new inner edge between the mark and the next driver. -/
theorem edge_right (hθ : θ I.driver = e.w I.time) (hC : Piece I e C σ) (h1 : σ 1 = t) (hθ' : θ' J.driver = (e.inward I.time).W t)
    {Φ : ℂ → ℂ} (hc : ContinuousOn Φ J.openStrip) (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hd : Tendsto Φ (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝 (value C.finish)))
    {y : ℝ} (hy : ∃ z, pt z ∈ (I.pieces C true).2.trace ∧ Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 z)) :
    (∃ s ∈ Icc (θ I.driver - 2 * π) (θ I.force), radialCoverInv (e.inward I.time).W t (θ' y : ℂ) = (s : ℂ)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, radialCoverInv (e.inward I.time).W t (θ' y : ℂ) = Θ (value (C.run u)) - 2 * π := by
  have hm := hI.2.2.2.1
  have hf := hI.2.2.2.2.2.2.1
  have hg := glue hI he hst S hJ S' ht hθ hC h1 hθ' hc hΦ hd
  have hread := fun (z : ℂ) hz hl => read_edge he S hJ S' (y := y) (z := z) (fun w hw => (hΦ w hw).1) hg hz hl
  obtain ⟨z, hz, hz'⟩ := hy
  rcases arm_right hC.start (fun u hu => (hC.mem hm hu).2) hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [uIcc_of_le (by linarith [hf.2])] at hs
    refine Or.inl ⟨θ s, ⟨?_, S.anti.antitone hs.1⟩, (hread _ (by simpa using hm) hz').trans (S.edge s)⟩
    rw [← S.perθ]; exact S.anti.antitone hs.2
  · refine Or.inr ⟨u, hu, (hread _ ?_ hz').trans (S.per _ (hC.mem hm hu).1)⟩
    simpa using (hC.mem hm hu).1

omit hJ ht in
/-- **The later inner edge in the earlier strip.** -/
theorem edge_class (hθ : θ I.driver = e.w I.time) (hC : Piece I e C σ) (h1 : σ 1 = t) (hθ' : θ' J.driver = (e.inward I.time).W t)
    {z : ℂ} (hz : z.re ∈ Ico 0 I.modulus) {y : ℝ} (hy : y ∈ Icc J.driver (J.driver + fullTurn))
    (h : Θ z = radialCoverInv (e.inward I.time).W t (θ' y : ℂ)) :
    (∃ u ∈ Icc (0 : ℝ) 1, z = value (C.run u)) ∨ (∃ u ∈ Icc (0 : ℝ) 1, z = value (C.run u) + 2 * π * Complex.I) ∨
      ∃ s ∈ Icc I.driver (I.driver + fullTurn), z = s * Complex.I := by
  have hm := hI.2.2.2.1
  have hA := N28_1Fin.inward_allGen he I.time
  have htip : ∀ v ≤ t, ∃ u ∈ Icc (0 : ℝ) 1, radialCoverTip (e.inward I.time).W v = Θ (value (C.run u)) := fun v hv => by
    have h3 : (v : ℝ) ∈ Icc (σ 0) (σ 1) := by rw [hC.zero, h1]; exact ⟨v.2, NNReal.coe_le_coe.2 hv⟩
    obtain ⟨u, hu, huv⟩ := intermediate_value_Icc zero_le_one hC.cont h3
    have h4 := hC.lift_eq hI he hst S hθ hu
    rw [huv, Real.toNNReal_coe] at h4
    exact ⟨u, hu, h4⟩
  have hy' : θ' y ∈ Icc ((e.inward I.time).W t - 2 * π) ((e.inward I.time).W t) := by
    rw [← hθ', ← S'.perθ]; exact ⟨S'.anti.antitone hy.2, S'.anti.antitone hy.1⟩
  rcases label_below hA hy' with ⟨v, hv, h2⟩ | ⟨v, hv, h2⟩ | ⟨x, hx, h2⟩
  · obtain ⟨u, hu, h3⟩ := htip v hv
    exact .inl ⟨u, hu, S.inj hz (hC.mem hm hu).1 (h.trans (h2.trans h3))⟩
  · obtain ⟨u, hu, h3⟩ := htip v hv
    refine .inr (.inl ⟨u, hu, S.inj hz (by simpa using (hC.mem hm hu).1) (h.trans (h2.trans ?_))⟩)
    rw [S.per _ (hC.mem hm hu).1, h3]
  · rw [N28_1Fin.inward_W0, ← hθ, ← S.perθ] at hx
    obtain ⟨s, hs, h3⟩ := intermediate_value_Icc' (f := θ) (by linarith [Real.two_pi_pos]) S.contθ.continuousOn hx
    exact .inr (.inr ⟨s, hs, S.inj hz (by simpa using hm) (h.trans (h2.trans (by rw [S.edge, h3])))⟩)

end

/-! ### Points of the two arms -/

theorem seg_trace (x y : ℝ) {s : ℝ} (hs : s ∈ uIcc x y) : pt (s * Complex.I) ∈ ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace := by
  rw [N61_3Fin.map_trace N79_1Rul.cont_timesI.continuousOn, N62_7Fin.Slit.line_trace]
  exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩

theorem mem_left (hC : C.start = I.start false) (hfin : ∀ u ∈ Icc (0 : ℝ) 1, pt (value (C.run u)) = C.run u) {z : ℂ}
    (hz : (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value (C.run u)) :
    pt z ∈ (I.pieces C true).1.trace := by
  have h3 : (I.pieces C true).1 = ((linePiece I.force I.driver).map (atInfinity fun z => z * Complex.I)).join C := by
    unfold AnnularCut.pieces; rfl
  rw [h3, N53_2Fin.trace_join_on ((seg_facts I.force I.driver).1.trans hC.symm)]
  rcases hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
  · exact .inl (seg_trace _ _ (by rw [uIcc_comm]; exact Icc_subset_uIcc hs))
  · exact .inr ⟨u, hu, (hfin u hu).symm⟩

theorem mem_right (hC : C.start = I.start false) (hfin : ∀ u ∈ Icc (0 : ℝ) 1, pt (value (C.run u)) = C.run u) {z : ℂ}
    (hz : (∃ s ∈ Icc I.force (I.driver + fullTurn), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value (C.run u) + 2 * π * Complex.I) :
    pt z ∈ (I.pieces C true).2.trace := by
  have h3 : (I.pieces C true).2 = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity fun z => z * Complex.I)).join
      (AnnularCut.liftShift C 1) := by
    unfold AnnularCut.pieces; rfl
  have h4 : (AnnularCut.liftShift C 1).start = pt (((I.driver + fullTurn : ℝ) : ℂ) * Complex.I) := by
    show (C.map _).start = _
    rw [N53_2Fin.start_map_on (N79_1Rul.cont_deck 1).continuousOn, hC]
    show pt (deck 1 (I.driver * Complex.I)) = _
    unfold deck; congr 1; push_cast; ring
  rw [h3, N53_2Fin.trace_join_on ((seg_facts I.force (I.driver + fullTurn)).1.trans h4.symm), N79_1Rul.shift_trace]
  rcases hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
  · exact .inl (seg_trace _ _ (Icc_subset_uIcc hs))
  · refine .inr ⟨C.run u, ⟨u, hu, rfl⟩, ?_⟩
    rw [← hfin u hu]
    show pt (deck 1 (value (C.run u))) = _
    unfold deck fullTurn; congr 1
    rw [show value (pt (value (C.run u))) = value (C.run u) from rfl]
    push_cast; ring

/-- A continuous function off a closed set at one point of an interval is off it on a whole interval. -/
theorem open_bad {f : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) {T : Set ℂ} (hT : IsClosed T) {y : ℝ}
    (hy : y ∈ Icc a b) (h : f y ∉ T) : ∃ F F' : ℝ, F < F' ∧ Icc F F' ⊆ Icc a b ∧ ∀ x ∈ Icc F F', f x ∉ T := by
  have h1 : ∀ᶠ x in 𝓝[Icc a b] y, f x ∉ T := (hf y hy).eventually (hT.isOpen_compl.mem_nhds h)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨max a (y - ε / 2), min b (y + ε / 2), ?_, Icc_subset_Icc (le_max_left _ _) (min_le_left _ _), fun x hx => hb ⟨?_, ?_⟩⟩
  · exact max_lt (lt_min hab (by linarith [hy.1])) (lt_min (by linarith [hy.2]) (by linarith))
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right a (y - ε / 2)).trans hx.1], by linarith [hx.2.trans (min_le_right b (y + ε / 2))]⟩
  · exact ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩

theorem closed_trace (c : Curve) : IsClosed {z : ℂ | pt z ∈ c.trace} :=
  (N27_3Fin.isCompact_trace c).isClosed.preimage OnePoint.continuous_coe

end IGBlueprint.Lib.N79_1Gwg
