import IGBlueprint.Lib.N14_1FinTrcInnCut
import IGBlueprint.Lib.N14_1FinTstArc
import IGBlueprint.Lib.N14_1FinTstBot
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N10_9FinWn

/-!
# The step `LeftIn`: the test of a window in its picture

* `low_pic`, `high_pic`: the levels in a picture. `both_low`: no time is low in both pictures.
* `window`: the test `Win` as times of the path of the picture.
* `cross_of`: the times of a curve which passes a box. `trim`: a curve without two short ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcInn
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Levels -/

theorem mirror_facts (p : Sph) : (mirror p = pole ↔ p = pole) ∧ (mirror p = pt 0 ↔ p = pt 0) ∧ level (mirror p) = level p := by
  have h0 : mirror (pt 0) = pt 0 := by show pt _ = pt 0; simp
  have h1 : mirror pole = pole := rfl
  have hi : ∀ q, mirror (mirror q) = q := N1_1.mirror_mirror
  refine ⟨⟨fun h => by rw [← hi p, h, h1], fun h => by rw [h, h1]⟩, ⟨fun h => by rw [← hi p, h, h0], fun h => by rw [h, h0]⟩, ?_⟩
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show Real.log ‖-(starRingEnd ℂ) z‖ = Real.log ‖z‖
    rw [norm_neg, RCLike.norm_conj]

theorem low_anti {ℓ : ℝ} {p : Sph} : low ℓ (antiExchange p) ↔ high (-ℓ) p := by
  rw [← N10_8Fin.low_exch]
  obtain ⟨h1, h2, h3⟩ := mirror_facts (exchange p)
  show (mirror (exchange p) = pt 0 ∨ (mirror (exchange p) ≠ pole ∧ level (mirror (exchange p)) < ℓ)) ↔ _
  rw [h2, h3, Ne, h1]; rfl

theorem high_anti {ℓ : ℝ} {p : Sph} : high ℓ (antiExchange p) ↔ low (-ℓ) p := by
  have h := low_anti (ℓ := -ℓ) (p := antiExchange p)
  rw [anti_anti, neg_neg] at h
  exact h.symm

theorem low_bottom {n : ℕ} {x : Curve} {b s : ℝ} : low b (pic n .bottom x s) ↔ low (b - n) (x.run s) := by
  show low b (N10_9Fin.dl _ _) ↔ _
  rw [N10_9Fin.low_dl, show lev n .bottom + b = b - n by simp [lev, End.sign]; ring]

theorem low_top {n : ℕ} {x : Curve} {b s : ℝ} : low b (pic n .top x s) ↔ high (n - b) (x.run (1 - s)) := by
  show low b (antiExchange (N10_9Fin.dl _ _)) ↔ _
  rw [low_anti, N10_9Fin.high_dl, show lev n .top + -b = n - b by simp [lev, End.sign]; ring]

/-- **No time is low in both pictures.** -/
theorem both_low {n : ℕ} {e : End} {x : Curve} {b s : ℝ} (hb : b ≤ n) (h1 : low b (pic n e x s))
    (h2 : low b (pic n (oth e) x (1 - s))) : False := by
  cases e
  · have h2 := low_top.1 h2
    rw [sub_sub_cancel] at h2
    exact N10_8Fin.high_not_low (N10_8Fin.high_mono (by linarith) h2) (low_bottom.1 h1)
  · exact N10_8Fin.high_not_low (N10_8Fin.high_mono (by linarith) (low_top.1 h1)) (low_bottom.1 h2)

/-! ### The arc of a path -/

theorem arc_path {F : ℝ → Sph} (hf : Continuous F) {A : ℝ} (hA : 0 < A) (h0 : F 0 = pt 0) (h1 : F 1 = pole) :
    ∃ u t : ℝ, 0 ≤ u ∧ u < t ∧ t ≤ 1 ∧ F u ∈ atLevel (-A) ∧ F t ∈ atLevel A ∧
      (∀ i ∈ Icc 0 t, ¬ high A (F i)) ∧ (∀ i ∈ Icc u t, ¬ low (-A) (F i)) ∧ arc A (seg F 0 1) = seg F u t := by
  obtain ⟨u, t, hu, hut, ht, l1, l2, l3, l4, l5⟩ := arc_times hf hA h0 h1
  have hF : ContinuousOn F I := hf.continuousOn
  have ht0 : 0 < t := hu.trans_lt hut
  have it : t ∈ I := ⟨ht0.le, ht⟩
  have iu : u ∈ I := ⟨hu, hut.le.trans ht⟩
  refine ⟨u, t, hu, hut, ht, l1, l2, fun i hi h => ?_, fun i hi h => ?_, ?_⟩
  · rcases hi.2.eq_or_lt with rfl | h2
    · exact l2.1 h
    · exact N10_8Fin.high_not_low h (l4 i ⟨hi.1, h2⟩)
  · rcases hi.1.eq_or_lt with rfl | h2
    · exact l1.2 h
    · exact N10_8Fin.high_not_low (l5 i ⟨h2, hi.2⟩) h
  have e1 : (seg F 0 1).through (atLevel A) = seg F 0 t := by
    refine (seg_through_eq hF I0 I1 (N14_1.isClosed_atLevel A) it (fun y hy hyt h => ?_) ?_).trans ?_
    · rw [show (0 : ℝ) + (1 - 0) * y = y by ring] at h
      exact h.2 (l4 y ⟨hy.1, hyt⟩)
    · rwa [show (0 : ℝ) + (1 - 0) * t = t by ring]
    · rw [show (0 : ℝ) + (1 - 0) * t = t by ring]
  have hx : (t - u) / t ∈ I := ⟨div_nonneg (sub_pos.2 hut).le ht0.le, (div_le_one ht0).2 (by linarith)⟩
  have ex : t + (0 - t) * ((t - u) / t) = u := by field_simp; ring
  have e2 : (seg F t 0).through (atLevel (-A)) = seg F t u := by
    refine (seg_through_eq hF it I0 (N14_1.isClosed_atLevel (-A)) hx (fun y hy hyt h => ?_) ?_).trans ?_
    · have h3 : y * t < t - u := (lt_div_iff₀ ht0).1 hyt
      exact h.1 (l5 _ ⟨by nlinarith, by nlinarith [hy.1]⟩)
    · rwa [ex]
    · rw [ex]
  unfold arc
  rw [e1, seg_rev hF I0 it, e2, seg_rev hF it iu]

/-- **The test of a window in its picture.** -/
theorem window {x γ : Curve} (hx : halfChord x) {a ρ : ℝ} (ha : 0 < a) {n : ℕ} {e : End} (h : Win (4 * a) ρ (lev n e) γ x) :
    ∃ u t : ℝ, 0 ≤ u ∧ u < t ∧ t ≤ 1 ∧ (∀ s ∈ Icc 0 u, ¬ high (-(7 * a / 2)) (pic n e x s)) ∧
      (∀ s ∈ Icc t 1, ¬ low (7 * a / 2) (pic n e x s)) ∧ (∀ s ∈ Icc 0 t, low (5 * a) (pic n e x s)) ∧
      dist (seg (pic n e x) u t) (turn e γ) < ρ := by
  obtain ⟨h1, h2, h3⟩ := h
  set H := lev n e with hH
  have hr := N17_2Window.continuous_run x
  set f : ℝ → Sph := fun s => N10_9Fin.dl H (x.run s) with hf
  have hfc : Continuous f := (dl_cont H).comp hr
  obtain ⟨u, t, hu, hut, ht, l1, l2, l3, l4, l5⟩ := arc_path hfc (A := 4 * a) (by positivity)
    (by show N10_9Fin.dl H x.start = _; rw [hx.1]; exact N10_9Fin.dl_eq_zero.2 rfl)
    (by show N10_9Fin.dl H x.finish = _; rw [hx.2.1]; rfl)
  have e1 : moveHeight H x = seg f 0 1 := by
    conv_lhs => rw [seg_run x]
    exact map_seg (dl_cont H) (run_cont x) I0 I1
  rw [e1, l5] at h1
  have k1 : ∀ s ∈ Icc 0 u, ¬ high (-(7 * a / 2)) (f s) := fun s hs hh => by
    rcases hs.2.eq_or_lt with rfl | hsu
    · exact l1.1 (N10_8Fin.high_mono (by linarith) hh)
    · refine h3 s u hs.1 hsu (hut.le.trans ht) ?_ ?_
      · have := N10_9Fin.high_dl.1 hh
        rwa [show H - 29 * (4 * a) / 32 + 4 * a / 32 = H + -(7 * a / 2) by ring]
      · have := N10_9Fin.low_dl.1 (N10_8Fin.not_high_low (show -(4 * a) < -(15 * a / 4) by linarith) l1.1)
        rwa [show H - 29 * (4 * a) / 32 - 4 * a / 32 = H + -(15 * a / 4) by ring]
  have k2 : ∀ s ∈ Icc t 1, ¬ low (7 * a / 2) (f s) := fun s hs hh => by
    rcases hs.1.eq_or_lt with rfl | hsu
    · exact l2.2 (N10_8Fin.low_mono (by linarith) hh)
    · refine h2 t s (hu.trans hut.le) hsu hs.2 ?_ ?_
      · have := N10_9Fin.high_dl.1 (N10_8Fin.not_low_high (show 15 * a / 4 < 4 * a by linarith) l2.2)
        rwa [show H + 29 * (4 * a) / 32 + 4 * a / 32 = H + 15 * a / 4 by ring]
      · have := N10_9Fin.low_dl.1 hh
        rwa [show H + 29 * (4 * a) / 32 - 4 * a / 32 = H + 7 * a / 2 by ring]
  have iu : u ∈ I := ⟨hu, hut.le.trans ht⟩
  have it : t ∈ I := ⟨hu.trans hut.le, ht⟩
  cases e
  · exact ⟨u, t, hu, hut, ht, k1, k2, fun s hs => N10_8Fin.not_high_low (by linarith) (l3 s hs), h1⟩
  · have hp : ∀ s, pic n .top x s = antiExchange (f (1 - s)) := fun _ => rfl
    refine ⟨1 - t, 1 - u, by linarith, by linarith, by linarith, fun s hs hh => ?_, fun s hs hh => ?_, fun s hs => ?_, ?_⟩
    · rw [hp, high_anti, neg_neg] at hh
      exact k2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ hh
    · rw [hp, low_anti] at hh
      exact k1 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ hh
    · rw [hp, low_anti]
      by_cases h5 : 1 - s ≤ t
      · exact N10_8Fin.not_low_high (by linarith) (l4 _ ⟨by linarith [hs.2], h5⟩)
      · exact N10_8Fin.not_low_high (by linarith) (k2 _ ⟨(not_le.1 h5).le, by linarith [hs.1]⟩)
    · have e2 : seg (pic n .top x) (1 - t) (1 - u) = ((seg f u t).map antiExchange).rev := by
        rw [map_seg continuous_anti hfc.continuousOn iu it, seg_rev (continuous_anti.comp hfc).continuousOn iu it]
        refine N17_2Chart.ofFun_congr fun s => ?_
        show antiExchange (f (1 - (1 - t + (1 - u - (1 - t)) * s))) = antiExchange (f (t + (u - t) * s))
        congr 2; ring
      rw [e2]
      refine ((N17_2Rev.dist_rev_le _ _).trans (le_of_eq ?_)).trans_lt h1
      rw [N1_1.map_eq_cmap N3_2.iso_anti, N1_1.map_eq_cmap N3_2.iso_anti, N1_1.dist_cmap]

/-! ### The times of a curve which passes a box -/

theorem cross_of {E : EndBox} {F : ℝ → Sph} (hE : E.valid) (hz : ContinuousOn F I) (hv : (E.toV (seg F 0 1)).finish ∈ E.v)
    (hw : (E.fromW (seg F 0 1)).start ∈ E.w) : ∃ S T, Cross E F S T := by
  obtain ⟨T, hT, a1, a2, a3⟩ := seg_through hz I0 I1 (w_closed hE)
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  have h1 : E.toW (seg F 0 1) = seg F 0 T := a3
  obtain ⟨x, hx, b1, b2, b3⟩ := seg_through hz hT I0 (v_closed hE)
  set S := T + (0 - T) * x with hS
  have hσ : S ∈ Icc 0 T := ⟨by nlinarith [hT.1, hx.2], by nlinarith [hT.1, hx.1]⟩
  have iS : S ∈ I := ⟨hσ.1, hσ.2.trans hT.2⟩
  have key : ∀ s ∈ Ioc S T, F s ∉ E.v := fun s hs => by
    have hT0 : 0 < T := hσ.1.trans_lt (hs.1.trans_le hs.2)
    have e : s = T + (0 - T) * ((T - s) / T) := by field_simp; ring
    have := b1 ((T - s) / T) ⟨div_nonneg (sub_nonneg.2 hs.2) hT0.le, (div_le_one hT0).2 (by linarith [hσ.1, hs.1])⟩
      (by rw [div_lt_iff₀ hT0]; nlinarith [hs.1])
    rwa [← e] at this
  have h2 : E.crossing (seg F 0 1) = seg F S T := by
    unfold EndBox.crossing; rw [h1, seg_rev hz I0 hT, b3, seg_rev hz hT iS]
  have h3 : E.toV (seg F 0 1) = seg F 0 S := by
    unfold EndBox.toV
    rw [h2, seg_rev hz iS hT, h1, seg_rev hz I0 hT, hS, seg_after hz hT I0 hx, ← hS, seg_rev hz iS I0]
  have h4 : E.fromW (seg F 0 1) = seg F T 1 := by
    unfold EndBox.fromW
    have e : T = 0 + (1 - 0) * T := by ring
    rw [h1]
    conv_lhs => rw [e]
    rw [seg_after hz I0 I1 hT, ← e]
  rw [h3, (seg_ends hz I0 iS).2] at hv
  rw [h4, (seg_ends hz hT I1).1] at hw
  exact ⟨S, T, hσ.1, hσ.2, hT.2, hw, fun s hs => a1 s ⟨hs.1, hs.2.le.trans hT.2⟩ hs.2, hv, key⟩

/-! ### A curve without two short ends -/

theorem trim {F : ℝ → Sph} (hF : Continuous F) {a b ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hε : 0 ≤ ε)
    (h1 : ∀ s ∈ Icc 0 a, dist (F a) (F s) ≤ ε) (h2 : ∀ s ∈ Icc b 1, dist (F b) (F s) ≤ ε) :
    dist (seg F a b) (seg F 0 1) ≤ Real.pi / 2 * ε := by
  let c : ℝ → ℝ := fun s => max a (min b s)
  have hc : Continuous c := by fun_prop
  have e1 : seg F a b = Curve.ofFun (F ∘ c) := by
    let p : RawCurve := ⟨fun u => F (c u), (hF.comp hc).comp continuous_subtype_val⟩
    let q : RawCurve := ⟨fun u => F (a + (b - a) * u), by fun_prop⟩
    have ep : Curve.ofFun (F ∘ c) = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
    have eq : seg F a b = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw fun _ => rfl
    rw [ep, eq]
    symm
    rcases hab.eq_or_lt with rfl | hlt
    · refine congrArg _ (ContinuousMap.ext fun u => ?_)
      show F (max a (min a u)) = F (a + (a - a) * u)
      rw [max_eq_left (min_le_left _ _), sub_self, zero_mul, add_zero]
    · have hd : 0 < b - a := sub_pos.2 hlt
      have hm : ∀ u : ℝ, (c u - a) / (b - a) ∈ I := fun u =>
        ⟨div_nonneg (sub_nonneg.2 (le_max_left _ _)) hd.le, (div_le_one hd).2 (sub_le_sub_right (max_le hab (min_le_left _ _)) _)⟩
      refine N6_3.ofRaw_comp_mono (ψ := fun u : I => (⟨(c u - a) / (b - a), hm u⟩ : I)) ?_ ?_ ?_ ?_ ?_
      · exact Continuous.subtype_mk (((hc.comp continuous_subtype_val).sub continuous_const).div_const _) _
      · intro u v huv
        have h3 : (u : ℝ) ≤ v := huv
        exact Subtype.mk_le_mk.2 (div_le_div_of_nonneg_right (sub_le_sub_right (max_le_max le_rfl (min_le_min le_rfl h3)) _) hd.le)
      · refine Subtype.ext ?_
        show (max a (min b 0) - a) / (b - a) = 0
        rw [min_eq_right (ha.trans hab), max_eq_left ha, sub_self, zero_div]
      · refine Subtype.ext ?_
        show (max a (min b 1) - a) / (b - a) = 1
        rw [min_eq_left hb, max_eq_right hab, div_self hd.ne']
      · intro u
        show F (c u) = F (a + (b - a) * ((c u - a) / (b - a)))
        congr 1; field_simp; ring
  rw [e1, seg_all]
  refine N8_4Fin.dist_ofFun (hF.comp hc).continuousOn hF.continuousOn hε fun s hs => ?_
  show dist (F (max a (min b s))) (F s) ≤ ε
  rcases le_total s a with h | h
  · rw [min_eq_right (h.trans hab), max_eq_left h]; exact h1 s ⟨hs.1, h⟩
  · rcases le_total s b with h' | h'
    · rw [min_eq_right h', max_eq_right h, dist_self]; exact hε
    · rw [min_eq_left h', max_eq_right hab]; exact h2 s ⟨h', hs.2⟩

end IGBlueprint.Lib.N14_1FinTrcInn
