import IGBlueprint.Lib.N79_1FedWgtHld
import IGBlueprint.Lib.N79_1FedSrpPts
import IGBlueprint.Lib.N79_1RulStyBas

/-!
# `TurnSide` of node 79.1: the topology

`turn_range`: the turn of the secants to a boundary point, from the side of the start. `contact_order`: the contacts of the path with the inner edge
on one side of the start come in their order. `low_up`, `low_down`: a point which is `Low` for a copy of the path is on the side of the copy on which
the edge near the contact is.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1FedTsd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulOrd (Graph full Tail deck_eq)
open IGBlueprint.Lib.N79_1Cross (ext)

/-- The principal argument is a continuous lift on the closed right half-plane without 0. -/
theorem slit {w : ℂ} (h : 0 ≤ w.re) (h0 : w ≠ 0) : w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hn
  push Not at hn
  exact h0 (Complex.ext (le_antisymm hn.1 h) hn.2)

theorem argOf_neg {t : ℝ} {z : ℂ} (h : ArgOf t (-z)) : ArgOf (t + π) z := by
  have h2 : ArgOf π (-1) := by
    have := N27_1Fin.argOf_arg (w := (-1:ℂ)) (by norm_num)
    rwa [Complex.arg_neg_one] at this
  have h3 := N27_2.arg_mul h h2
  rwa [mul_neg_one, neg_neg] at h3

/-- **The turn of the secants to a boundary point.** -/
theorem turn_range {v : ℝ → ℂ} {θ : ℝ → ℝ} {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (hv : ContinuousOn v (Icc 0 t)) (hθ : ContinuousOn θ (Icc 0 a))
    (hl : ∀ u ∈ Icc 0 a, ArgOf (θ u) (v t - v u)) (hre : ∀ u ∈ Icc 0 a, 0 ≤ (v u - v t).re) (h0 : (v 0 - v t).re = 0) (hb : |θ 0| ≤ π / 2) :
    ((v 0).im < (v t).im → ∀ u ∈ Icc 0 a, θ u = (v u - v t).arg + π) ∧ ((v t).im < (v 0).im → ∀ u ∈ Icc 0 a, θ u = (v u - v t).arg - π) := by
  have hpi := Real.pi_pos
  have hft : fullTurn = 2 * π := rfl
  have h00 : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl, ha⟩
  have hne : ∀ u ∈ Icc 0 a, v u - v t ≠ 0 := fun u hu e => (hl u hu).1 (by rw [← neg_sub, e, neg_zero])
  have hc : ContinuousOn (fun u => (v u - v t).arg + π) (Icc 0 a) := by
    refine ContinuousOn.add (fun u hu => ?_) continuousOn_const
    have h1 : ContinuousWithinAt (fun u => v u - v t) (Icc 0 a) u := ((hv.mono (Icc_subset_Icc_right hat.le)) u hu).sub continuousWithinAt_const
    exact ContinuousAt.comp_continuousWithinAt (f := fun u => v u - v t) (Complex.continuousAt_arg (slit (hre u hu) (hne u hu))) h1
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (B := fun u => v t - v u) isPreconnected_Icc ⟨0, h00⟩ hθ hc hl fun u hu =>
    argOf_neg (by rw [neg_sub]; exact N27_1Fin.argOf_arg (hne u hu))
  have h1 := hk 0 h00
  have hb' := abs_le.1 hb
  rw [hft] at h1
  refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · have hA : (v 0 - v t).arg = -(π / 2) := Complex.arg_eq_neg_pi_div_two_iff.2 ⟨h0, by rw [Complex.sub_im]; linarith⟩
    rw [hA] at h1
    have k1 : (k:ℝ) < 1 := by nlinarith [hb'.2]
    have k2 : (-1:ℝ) < k := by nlinarith [hb'.1]
    have k3 : k < 1 := by exact_mod_cast k1
    have k4 : -1 < k := by exact_mod_cast k2
    have k5 : k = 0 := by omega
    have h2 := hk u hu
    rw [k5] at h2; simpa using h2
  · have hA : (v 0 - v t).arg = π / 2 := Complex.arg_eq_pi_div_two_iff.2 ⟨h0, by rw [Complex.sub_im]; linarith⟩
    rw [hA] at h1
    have k1 : (k:ℝ) < 0 := by nlinarith [hb'.2]
    have k2 : (-2:ℝ) < k := by nlinarith [hb'.1]
    have k3 : k < 0 := by exact_mod_cast k1
    have k4 : -2 < k := by exact_mod_cast k2
    have k5 : k = -1 := by omega
    have h2 := hk u hu
    rw [k5, hft] at h2; push_cast at h2; linarith

variable {M d : ℝ} {A : Curve} {W : ℂ} {s t : ℝ}

/-- After a contact the secants from the contact have no whole turn, since the line ends on the right. -/
theorem after_contact (g : Graph M A W) (hs : 0 < s) (h0 : (ext A s).re = 0) (hst : s < t) : |logSecants univ (ext A) s t| ≤ π / 2 := by
  have hL := N29_1.logSecants_spec g.proper
  set f := ext A with hf
  have hc : Continuous f := g.proper.cont
  have hpi := Real.pi_pos
  have hft : fullTurn = 2 * π := rfl
  -- a time after which the line is on the right of its past
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s)).bddAbove_image (f := fun u => (f u).re) (Complex.continuous_re.comp hc).continuousOn
  obtain ⟨w, hw1, hw2⟩ := ((g.proper.hi.eventually_gt_atTop R).and (eventually_gt_atTop s)).exists
  have hw1 : R < (f w).re := hw1
  have hpos : ∀ u ∈ Icc 0 s, 0 < (f w - f u).re := fun u hu => by
    have := hR ⟨u, hu, rfl⟩
    rw [Complex.sub_re]; linarith
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (B := fun u => f w - f u) (f := fun u => logSecants univ f u w) (g := fun u => (f w - f u).arg) isPreconnected_Icc
    ⟨0, ⟨le_rfl, hs.le⟩⟩ (hL.1.1.comp (f := fun u : ℝ => (u, w)) (by fun_prop) fun u hu => ⟨trivial, trivial, lt_of_le_of_lt hu.2 hw2⟩)
    (fun u hu => ((Complex.continuousAt_arg (Or.inl (hpos u hu))).comp (f := fun u => f w - f u) (by fun_prop)).continuousWithinAt)
    (fun u hu => hL.1.2 (u, w) ⟨trivial, trivial, lt_of_le_of_lt hu.2 hw2⟩)
    (fun u hu => N27_1Fin.argOf_arg fun e => by have := hpos u hu; rw [e] at this; simp at this)
  have small : ∀ {x y : ℝ} {k : ℤ}, |x| ≤ π / 2 → |y| < π / 2 → x = y + fullTurn * k → k = 0 := fun {x y k} h1 h2 h3 => by
    have a1 := abs_le.1 h1
    have a2 := abs_lt.1 h2
    rw [hft] at h3
    have k1 : (k:ℝ) < 1 := by nlinarith [a1.2]
    have k2 : (-1:ℝ) < k := by nlinarith [a1.1]
    have k3 : k < 1 := by exact_mod_cast k1
    have k4 : -1 < k := by exact_mod_cast k2
    omega
  have k0 : k = 0 := small (N79_1RulCal.start_arg (p := ⟨0, 0, 0⟩) (s := false) g (hs.trans hw2))
    (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hpos 0 ⟨le_rfl, hs.le⟩))) (hk 0 ⟨le_rfl, hs.le⟩)
  have hsw : logSecants univ f s w = (f w - f s).arg := by
    have := hk s ⟨hs.le, le_rfl⟩
    rw [k0] at this; simpa using this
  have hre : ∀ u ∈ Ioi s, 0 ≤ (f u - f s).re := fun u hu => by
    rw [Complex.sub_re, h0, sub_zero]; exact g.re_nonneg (hs.trans hu).le
  have hne : ∀ u ∈ Ioi s, f u - f s ≠ 0 := fun u hu e => (ne_of_gt hu) (g.proper.inj (sub_eq_zero.1 e))
  obtain ⟨j, hj⟩ := N29_13Fin.lift_const (B := fun u => f u - f s) (f := fun u => logSecants univ f s u) (g := fun u => (f u - f s).arg) isPreconnected_Ioi
    ⟨t, hst⟩ (hL.1.1.comp (f := fun u : ℝ => (s, u)) (by fun_prop) fun u hu => ⟨trivial, trivial, hu⟩)
    (fun u hu => ((Complex.continuousAt_arg (slit (hre u hu) (hne u hu))).comp (f := fun u => f u - f s) (by fun_prop)).continuousWithinAt)
    (fun u hu => hL.1.2 (s, u) ⟨trivial, trivial, hu⟩) (fun u hu => N27_1Fin.argOf_arg (hne u hu))
  have hb : ∀ u ∈ Ioi s, |(f u - f s).arg| ≤ π / 2 := fun u hu => Complex.abs_arg_le_pi_div_two_iff.2 (hre u hu)
  have j0 : j = 0 := by
    have h1 := hj w hw2
    rw [hsw] at h1
    have h2 : fullTurn * (j:ℝ) = 0 := by linarith
    rw [hft] at h2
    have h3 : (j:ℝ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · exact h
    exact_mod_cast h3
  have h4 := hj t hst
  rw [j0] at h4
  simp only [Int.cast_zero, mul_zero, add_zero] at h4
  rw [h4]; exact hb t hst

/-- **The contacts on one side of the start come in their order.** -/
theorem contact_order (g : Graph M A ((d : ℂ) * Complex.I)) (hs : 0 < s) (hst : s < t) (h0 : (ext A s).re = 0) (h1 : (ext A t).re = 0) :
    (d < (ext A t).im → (ext A s).im < (ext A t).im) ∧ ((ext A t).im < d → (ext A t).im < (ext A s).im) := by
  have hL := N29_1.logSecants_spec g.proper
  have hS := after_contact g hs h0 hst
  have hz := N79_1RulCal.start_arg (p := ⟨0, 0, 0⟩) (s := false) g (hs.trans hst)
  set f := ext A with hf
  have hf0 : f 0 = (d : ℂ) * Complex.I := g.ext_zero
  have hc : Continuous f := g.proper.cont
  have hpi := Real.pi_pos
  have hne : (f s).im ≠ (f t).im := fun e => hst.ne (g.proper.inj (Complex.ext (by rw [h0, h1]) e))
  obtain ⟨r1, r2⟩ := turn_range (v := f) (θ := fun u => logSecants univ f u t) hs.le hst hc.continuousOn
    (hL.1.1.comp (f := fun u : ℝ => (u, t)) (by fun_prop) fun u hu => ⟨trivial, trivial, lt_of_le_of_lt hu.2 hst⟩)
    (fun u hu => hL.1.2 (u, t) ⟨trivial, trivial, lt_of_le_of_lt hu.2 hst⟩)
    (fun u hu => by rw [Complex.sub_re, h1, sub_zero]; exact g.re_nonneg hu.1) (by rw [hf0, Complex.sub_re, h1]; simp) hz
  have h0i : (f 0).im = d := by rw [hf0]; simp
  have hsI : s ∈ Icc 0 s := ⟨hs.le, le_rfl⟩
  have hrs : (f s - f t).re = 0 := by rw [Complex.sub_re, h0, h1, sub_zero]
  have hS' := abs_le.1 hS
  constructor
  · intro h
    by_contra hcon
    have h2 : (f t).im < (f s).im := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hne)
    have h3 := r1 (by rw [h0i]; exact h) s hsI
    rw [Complex.arg_eq_pi_div_two_iff.2 ⟨hrs, by rw [Complex.sub_im]; linarith⟩] at h3
    linarith [hS'.2]
  · intro h
    by_contra hcon
    have h2 : (f s).im < (f t).im := lt_of_le_of_ne (not_lt.1 hcon) hne
    have h3 := r2 (by rw [h0i]; exact h) s hsI
    rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨hrs, by rw [Complex.sub_im]; linarith⟩] at h3
    linarith [hS'.1]

/-! ### The low side of a copy -/

theorem comp_joined {S : Set ℂ} {w v z : ℂ} (h : JoinedIn Sᶜ w v) (hv : v ∈ connectedComponentIn Sᶜ z) : w ∈ connectedComponentIn Sᶜ z := by
  have hz : z ∈ Sᶜ := by
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at hv; exact hv
  have h1 : connectedComponentIn Sᶜ v = connectedComponentIn Sᶜ z := connectedComponentIn_eq hv |>.symm
  rw [← h1]
  exact (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn ⟨1, h.somePath.target⟩
    (by rintro _ ⟨u, rfl⟩; exact h.somePath_mem u) ⟨0, h.somePath.source⟩

/-- A `Low` point is joined to the outside off the whole line of the copy. -/
theorem low_joined (g : Graph M A W) (k : ℤ) {Y : ℂ} {r : ℝ} (hY : Y.re = 0) (hr : r ≤ M) (hr2 : r ≤ |Y.im - (deck (-k) W).im|) {w : ℂ}
    (h : Low (copyOf A k) Y r w) : ∃ v : ℂ, v.re < 0 ∧ ‖v - Y‖ < r ∧ JoinedIn (range (deck (-k) ∘ ext A))ᶜ w v := by
  obtain ⟨v, hv, hj⟩ := h
  have hvm := hj.target_mem
  refine ⟨v, hv, mem_ball_iff_norm.1 hvm.1, hj.mono ?_⟩
  rintro z ⟨hz, hzc⟩ ⟨u, rfl⟩
  have hz' := mem_ball_iff_norm.1 hz
  have hre : ((deck (-k) ∘ ext A) u - Y).re = (ext A u).re := by
    show (deck (-k) (ext A u) - Y).re = _
    rw [deck_eq, Complex.sub_re, hY]; simp
  have him : ((deck (-k) ∘ ext A) u - Y).im = (ext A u).im + fullTurn * (-k) - Y.im := by
    show (deck (-k) (ext A u) - Y).im = _
    rw [deck_eq, Complex.sub_im]; simp
  rcases lt_or_ge u 0 with hu | hu
  · have h1 := (Complex.abs_im_le_norm _).trans_lt hz'
    rw [him, Graph.ext_neg u hu, g.start] at h1
    have h2 : (deck (-k) W).im = W.im + fullTurn * (-k) := by rw [deck_eq]; simp
    rw [h2, abs_sub_comm] at hr2
    have h3 : (W + (u : ℂ)).im = W.im := by simp
    rw [h3] at h1
    exact absurd (hr2.trans_lt' h1) (lt_irrefl _)
  · rcases le_or_gt 1 u with h1 | h1
    · have h2 := (Complex.re_le_norm _).trans_lt hz'
      rw [hre, g.re_ge h1] at h2
      linarith
    · refine hzc ?_
      show pt ((deck (-k) ∘ ext A) u + (k * (2 * π) : ℝ) * Complex.I) ∈ A.trace
      have hI : u ∈ Icc (0:ℝ) 1 := ⟨hu, h1.le⟩
      have e : (deck (-k) ∘ ext A) u + (k * (2 * π) : ℝ) * Complex.I = ext A u := by
        show deck (-k) (ext A u) + _ = _
        rw [deck_eq]; unfold fullTurn; push_cast; ring
      rw [e, g.pt_ext hI]; exact ⟨u, hI, rfl⟩

/-- Above the start of the copy the low points are on the upper side. -/
theorem low_up {f : ℝ → ℂ} (hf : ProperLine f) {a : ℂ} (ht : Tail f a) {Y w v : ℂ} {r : ℝ} (hr : r ≤ Y.im - a.im) (hv : v.re < 0) (hvY : ‖v - Y‖ < r)
    (h : JoinedIn (range f)ᶜ w v) : w ∈ upSet f := by
  have h1 := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hvY)).1
  rw [Complex.sub_im] at h1
  have h2 : v ∈ upSet f := ht.above hf hv (by linarith)
  exact h2.mono fun y hy => comp_joined h hy

/-- Below the start of the copy the low points are on the lower side. -/
theorem low_down {f : ℝ → ℂ} (hf : ProperLine f) {a : ℂ} (ht : Tail f a) {Y w v : ℂ} {r : ℝ} (hr : r ≤ a.im - Y.im) (hv : v.re < 0) (hvY : ‖v - Y‖ < r)
    (h : JoinedIn (range f)ᶜ w v) : w ∈ downSet f := by
  have h1 := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hvY)).2
  rw [Complex.sub_im] at h1
  have h2 : v ∈ downSet f := N79_1RulBas.below ht hf hv (by linarith)
  exact h2.mono fun y hy => comp_joined h hy

end IGBlueprint.Lib.N79_1FedTsd
