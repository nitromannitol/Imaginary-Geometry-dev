import IGBlueprint.Lib.N32_1FinIdx

/-! # Node 34.4: two proper lines with a common past

Two proper lines `f` and `g` which run through the same points up to the times `s` and `t`, and whose futures
avoid the open set `V`: a point of `V` is on the same side of both, if it is joined in `V` to a point left of
both futures. The side is read from the change of a logarithm of `f - z` along the line. -/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- A logarithm of a path without zeros, with a given value at one time. -/
theorem lift_exists {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ r, g r ≠ 0) (r₀ : ℝ) (θ : ℂ)
    (hθ : Complex.exp θ = g r₀) :
    ∃ L : ℝ → ℂ, Continuous L ∧ L r₀ = θ ∧ ∀ r, Complex.exp (L r) = g r := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun r => (⟨g r, h0 r⟩ : {w : ℂ // w ≠ 0}), hg.subtype_mk _⟩ r₀ θ (Subtype.ext hθ)
  exact ⟨F, F.continuous, hF0, fun r => congrArg Subtype.val (congrFun hF r)⟩

theorem turn_im' (n : ℤ) : (turn n).im = 2 * π * n := by
  simp [turn, fullTurn]

/-- Two branches which are both near the same value are equal. -/
theorem branch_eq {x y : ℝ} {k l : ℤ} (hx : |x - 2 * π * k| < π / 2) (hy : |y - 2 * π * l| < π / 2)
    (hxy : |x - y| < π / 2) : k = l := by
  rw [abs_lt] at hx hy hxy
  have h1 : (k : ℝ) - l < 1 := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h Real.two_pi_pos.le
    nlinarith [Real.pi_pos]
  have h2 : -1 < (k : ℝ) - l := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h Real.two_pi_pos.le
    nlinarith [Real.pi_pos]
  have h3 : k - l < 1 := by exact_mod_cast h1
  have h4 : -1 < k - l := by exact_mod_cast h2
  omega

theorem branch_eq' {x : ℝ} {k l : ℤ} (hx : |x - 2 * π * k| < π / 2) (hy : |x - 2 * π * l| < π / 2) :
    k = l :=
  branch_eq hx hy (by rw [sub_self, abs_zero]; positivity)

/-- On a connected set of times where the path is in the right half-plane the branch is one. -/
theorem end_branch {L : ℝ → ℂ} {S : Set ℝ} (hS : IsPreconnected S) (hne : S.Nonempty)
    (hL : ContinuousOn L S) (hre : ∀ r ∈ S, 0 < (Complex.exp (L r)).re) :
    ∃ k : ℤ, ∀ r ∈ S, |(L r).im - 2 * π * k| < π / 2 := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  obtain ⟨r₀, hr₀⟩ := hne
  have hc : Continuous fun r : S => L r - Complex.log (Complex.exp (L r)) := by
    have h1 : Continuous fun r : S => L r := hL.domRestrict
    exact h1.sub (Continuous.clog (Complex.continuous_exp.comp h1) fun r => Or.inl (hre r r.2))
  obtain ⟨n, hn⟩ := lifts_differ hc (continuous_const (y := (0 : ℂ))) (fun r => by
    rw [Complex.exp_sub, Complex.exp_log (Complex.exp_ne_zero _), div_self (Complex.exp_ne_zero _),
      Complex.exp_zero]) ⟨r₀, hr₀⟩
  refine ⟨n, fun r hr => ?_⟩
  have h := congrArg Complex.im (hn ⟨r, hr⟩)
  simp only [Complex.sub_im, zero_add, turn_im', Complex.log_im] at h
  rw [show (L r).im - 2 * π * n = (Complex.exp (L r)).arg by linarith]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre r hr))

/-- An integer attached to the points of a connected set, locally constant. -/
theorem carry {C : Set ℂ} (hC : IsPreconnected C) (P : ℂ → ℤ → Prop) (hex : ∀ z ∈ C, ∃ n, P z n)
    (hun : ∀ z ∈ C, ∀ n m, P z n → P z m → n = m)
    (hloc : ∀ z₀ ∈ C, ∀ᶠ z in 𝓝 z₀, ∀ n, P z₀ n → P z n)
    {a b : ℂ} (ha : a ∈ C) (hb : b ∈ C) {n : ℤ} (h : P a n) : P b n := by
  have : PreconnectedSpace C := Subtype.preconnectedSpace hC
  choose N hN using fun z : C => hex z z.2
  have hN' : IsLocallyConstant N := by
    refine (IsLocallyConstant.iff_eventually_eq N).2 fun x => ?_
    have h1 := (continuous_subtype_val.tendsto x).eventually (hloc x x.2)
    filter_upwards [h1] with y hy
    exact hun y y.2 _ _ (hN y) (hy _ (hN x))
  have e := hN'.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩
  have e1 : N ⟨a, ha⟩ = n := hun a ha _ _ (hN ⟨a, ha⟩) h
  rw [← e1, e]
  exact hN ⟨b, hb⟩

/-- The change of the branch of `log (f - z)` from one end to the other. -/
def Full (f : ℝ → ℂ) (z : ℂ) (n : ℤ) : Prop :=
  ∃ L : ℝ → ℂ, Continuous L ∧ (∀ r, Complex.exp (L r) = f r - z) ∧ ∃ (R : ℝ) (kp km : ℤ),
    (∀ r ≥ R, |(L r).im - 2 * π * kp| < π / 2) ∧
    (∀ r ≤ -R, |(L r).im - π - 2 * π * km| < π / 2) ∧ kp - km = n

theorem far_times {f : ℝ → ℂ} (hf : ProperLine f) (c : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ r ≥ R, c < (f r).re) ∧ ∀ r ≤ -R, (f r).re < c := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hf.hi.eventually_gt_atTop c)
  obtain ⟨B, hB⟩ := eventually_atBot.1 (hf.lo.eventually_lt_atBot c)
  refine ⟨max 0 (max A (-B)), le_max_left _ _, fun r hr => ?_, fun r hr => ?_⟩
  · exact hA r (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr)
  · refine hB r ?_
    have : -B ≤ max 0 (max A (-B)) := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith

/-- The two end branches of a logarithm of `f - z`. -/
theorem end_branches {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} {L : ℝ → ℂ} (hL : Continuous L)
    (he : ∀ r, Complex.exp (L r) = f r - z) :
    ∃ (R : ℝ) (kp km : ℤ), (∀ r ≥ R, |(L r).im - 2 * π * kp| < π / 2) ∧
      ∀ r ≤ -R, |(L r).im - π - 2 * π * km| < π / 2 := by
  obtain ⟨R, -, h1, h2⟩ := far_times hf z.re
  obtain ⟨kp, hp⟩ := end_branch (L := L) isPreconnected_Ici (nonempty_Ici (a := R)) hL.continuousOn
    fun r hr => by rw [he, Complex.sub_re]; exact sub_pos.2 (h1 r hr)
  obtain ⟨km, hm⟩ := end_branch (L := fun r => L r - π * Complex.I) isPreconnected_Iic
    (nonempty_Iic (a := -R)) (hL.sub continuous_const).continuousOn fun r hr => by
      rw [Complex.exp_sub, Complex.exp_pi_mul_I, he, div_neg, div_one, Complex.neg_re,
        Complex.sub_re]
      linarith [h2 r hr]
  refine ⟨R, kp, km, hp, fun r hr => ?_⟩
  simpa using hm r hr

theorem full_exists {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∉ range f) : ∃ n, Full f z n := by
  have h0 : ∀ r, f r - z ≠ 0 := fun r h => hz ⟨r, sub_eq_zero.1 h⟩
  obtain ⟨L, hL, -, he⟩ := lift_exists (g := fun r => f r - z) (hf.cont.sub continuous_const) h0 0 _ (Complex.exp_log (h0 0))
  obtain ⟨R, kp, km, h1, h2⟩ := end_branches hf hL he
  exact ⟨_, L, hL, he, R, kp, km, h1, h2, rfl⟩

theorem full_unique {f : ℝ → ℂ} {z : ℂ} {n m : ℤ} (h : Full f z n) (h' : Full f z m) : n = m := by
  obtain ⟨L, hL, he, R, kp, km, h1, h2, h3⟩ := h
  obtain ⟨L', hL', he', R', kp', km', h1', h2', h3'⟩ := h'
  obtain ⟨j, hj⟩ := lifts_differ hL hL' (fun r => by rw [he, he']) 0
  have him : ∀ r, (L' r).im = (L r).im - 2 * π * j := fun r => by
    rw [hj r, Complex.add_im, turn_im']; ring
  have shift : ∀ (x : ℝ) (k : ℤ), |x - 2 * π * k| < π / 2 → |x - 2 * π * j - 2 * π * ((k - j : ℤ) : ℝ)| < π / 2 := by
    intro x k hx
    rw [show x - 2 * π * j - 2 * π * ((k - j : ℤ) : ℝ) = x - 2 * π * k by push_cast; ring]
    exact hx
  have e1 : kp - j = kp' := by
    have a := shift _ _ (h1 (max R R') (le_max_left _ _))
    rw [← him] at a
    exact branch_eq' a (h1' _ (le_max_right _ _))
  have e2 : km - j = km' := by
    have hr : -(max R R') ≤ -R := neg_le_neg (le_max_left _ _)
    have hr' : -(max R R') ≤ -R' := neg_le_neg (le_max_right _ _)
    have a := shift _ _ (h2 _ hr)
    rw [show (L (-(max R R'))).im - π - 2 * π * j = (L' (-(max R R'))).im - π by rw [him]; ring] at a
    exact branch_eq' a (h2' _ hr')
  omega

/-- The change of the logarithm from `z₀` to a point near it, on times where the path stays away. -/
theorem nudge {g A : ℝ → ℂ} {S : Set ℝ} {z z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hg : Continuous g)
    (hA : ContinuousOn A S) (he : ∀ r ∈ S, Complex.exp (A r) = g r - z₀)
    (hfar : ∀ r ∈ S, δ ≤ ‖g r - z₀‖) (hz : ‖z - z₀‖ ≤ δ / 2) :
    let B := fun r => A r + Complex.log (1 + (z₀ - z) / (g r - z₀))
    ContinuousOn B S ∧ (∀ r ∈ S, Complex.exp (B r) = g r - z) ∧ ∀ r ∈ S, |(B r).im - (A r).im| < π / 2 := by
  intro B
  have h0 : ∀ r ∈ S, g r - z₀ ≠ 0 := fun r hr h => by
    have := hfar r hr
    rw [h, norm_zero] at this
    linarith
  have hre : ∀ r ∈ S, 0 < (1 + (z₀ - z) / (g r - z₀)).re := by
    intro r hr
    have h1 : ‖(z₀ - z) / (g r - z₀)‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 r hr)), norm_sub_rev]
      linarith [hfar r hr]
    have h2 := (Complex.abs_re_le_norm ((z₀ - z) / (g r - z₀))).trans h1
    rw [abs_le] at h2
    rw [Complex.add_re, Complex.one_re]
    linarith [h2.1]
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_⟩
  · refine hA.add (ContinuousOn.clog ?_ fun r hr => Or.inl (hre r hr))
    exact continuousOn_const.add (continuousOn_const.div (hg.continuousOn.sub continuousOn_const) h0)
  · have hne : 1 + (z₀ - z) / (g r - z₀) ≠ 0 := fun h => by
      have := hre r hr
      rw [h, Complex.zero_re] at this
      exact lt_irrefl _ this
    have := h0 r hr
    simp only [B]
    rw [Complex.exp_add, he r hr, Complex.exp_log hne, mul_add, mul_one, mul_div_cancel₀ _ this]
    ring
  · simp only [B, Complex.add_im, add_sub_cancel_left, Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre r hr))

theorem closed_range {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨hu, hd, -, hc, -⟩ := hf.sides
  rw [← isOpen_compl_iff, ← hc]
  exact hu.union hd

theorem full_nhds {f : ℝ → ℂ} (hf : ProperLine f) {z₀ : ℂ} (hz₀ : z₀ ∉ range f) :
    ∀ᶠ z in 𝓝 z₀, ∀ n, Full f z₀ n → Full f z n := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (closed_range hf).isOpen_compl z₀ hz₀
  have hfar : ∀ r, δ ≤ ‖f r - z₀‖ := fun r => by
    by_contra h
    exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 h) (mem_range_self r)
  filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hδ)] with z hz n hn
  rw [Metric.mem_ball, dist_eq_norm] at hz
  obtain ⟨L, hL, he, R, kp, km, h1, h2, h3⟩ := hn
  obtain ⟨hB, hBe, hBi⟩ := nudge (S := univ) hδ hf.cont hL.continuousOn (fun r _ => he r)
    (fun r _ => hfar r) hz.le
  have hB' := continuousOn_univ.1 hB
  have hBe' := fun r => hBe r (mem_univ r)
  obtain ⟨R', kp', km', h1', h2'⟩ := end_branches hf hB' hBe'
  have e1 : kp = kp' := branch_eq (h1 (max R R') (le_max_left _ _)) (h1' _ (le_max_right _ _))
    (by rw [abs_sub_comm]; exact hBi _ (mem_univ _))
  have e2 : km = km' := by
    refine branch_eq (h2 (-(max R R')) (neg_le_neg (le_max_left _ _)))
      (h2' (-(max R R')) (neg_le_neg (le_max_right R R'))) ?_
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
    exact hBi _ (mem_univ _)
  exact ⟨_, hB', hBe', R', kp', km', h1', h2', by omega⟩

/-- The value at a far point of the imaginary axis, above or below the middle part of the line. -/
theorem full_anchor {f : ℝ → ℂ} (hf : ProperLine f) {y R : ℝ} (hR : 0 ≤ R)
    (h1 : ∀ r ≥ R, 0 < (f r).re) (h2 : ∀ r ≤ -R, (f r).re < 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hy : ∀ r ∈ Icc (-R) R, (ε : ℝ) * ((f r).im - y) < 0) (hoff : (y : ℂ) * Complex.I ∉ range f) :
    Full f ((y : ℂ) * Complex.I) (if ε = 1 then 1 else 0) := by
  set z := (y : ℂ) * Complex.I with hz
  have hzre : z.re = 0 := by simp [hz]
  have hzim : z.im = y := by simp [hz]
  have h0 : ∀ r, f r - z ≠ 0 := fun r h => hoff ⟨r, sub_eq_zero.1 h⟩
  obtain ⟨L, hL, hL0, he⟩ := lift_exists (g := fun r => f r - z) (hf.cont.sub continuous_const) h0 (-R) _ (Complex.exp_log (h0 (-R)))
  have hεr : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by rcases hε with h | h <;> simp [h]
  obtain ⟨j, hj⟩ := end_branch (L := fun r => L r + ((ε : ℝ) * (π / 2) : ℝ) * Complex.I)
    (isPreconnected_Icc (a := -R) (b := R)) (nonempty_Icc.2 (by linarith))
    (hL.add continuous_const).continuousOn fun r hr => by
      have h3 := hy r hr
      rw [Complex.exp_add, he]
      rcases hεr with h | h <;> rw [h] at h3 ⊢
      · rw [show ((1 * (π / 2) : ℝ) : ℂ) * Complex.I = (π : ℂ) / 2 * Complex.I by push_cast; ring,
          Complex.exp_pi_div_two_mul_I, Complex.mul_I_re, Complex.sub_im, hzim]
        linarith
      · rw [show ((-1 * (π / 2) : ℝ) : ℂ) * Complex.I = -((π : ℂ) / 2 * Complex.I) by push_cast; ring,
          Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, mul_neg, Complex.neg_re,
          Complex.mul_I_re, neg_neg, Complex.sub_im, hzim]
        linarith
  have him : ∀ r, (L r + ((ε : ℝ) * (π / 2) : ℝ) * Complex.I).im = (L r).im + (ε : ℝ) * (π / 2) := by
    intro r
    rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
  have hRm : -R ∈ Icc (-R) R := ⟨le_rfl, by linarith⟩
  have hRp : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  -- the branches at the times beyond `R`
  obtain ⟨kp, hp⟩ := end_branch (L := L) isPreconnected_Ici (nonempty_Ici (a := R)) hL.continuousOn
    fun r hr => by rw [he, Complex.sub_re, hzre, sub_zero]; exact h1 r hr
  obtain ⟨km, hm'⟩ := end_branch (L := fun r => L r - π * Complex.I) isPreconnected_Iic
    (nonempty_Iic (a := -R)) (hL.sub continuous_const).continuousOn fun r hr => by
      rw [Complex.exp_sub, Complex.exp_pi_mul_I, he, div_neg, div_one, Complex.neg_re,
        Complex.sub_re, hzre, sub_zero]
      linarith [h2 r hr]
  have hm : ∀ r ≤ -R, |(L r).im - π - 2 * π * km| < π / 2 := fun r hr => by simpa using hm' r hr
  have hstart : (L (-R)).im = (f (-R) - z).arg := by rw [hL0, Complex.log_im]
  have hsre : (f (-R) - z).re < 0 := by
    rw [Complex.sub_re, hzre, sub_zero]; exact h2 _ le_rfl
  have hsim : (f (-R) - z).im = (f (-R)).im - y := by rw [Complex.sub_im, hzim]
  have hπ := Real.pi_pos
  have small : ∀ n : ℤ, -(2 * π) < 2 * π * n → 2 * π * n < 2 * π → n = 0 := by
    intro n a b
    have a' : (-1 : ℝ) < n := by
      by_contra h
      push Not at h
      nlinarith [mul_le_mul_of_nonneg_left h Real.two_pi_pos.le]
    have b' : (n : ℝ) < 1 := by
      by_contra h
      push Not at h
      nlinarith [mul_le_mul_of_nonneg_left h Real.two_pi_pos.le]
    have a'' : -1 < n := by exact_mod_cast a'
    have b'' : n < 1 := by exact_mod_cast b'
    omega
  have hbig : π / 2 < |(f (-R) - z).arg| := by
    refine not_le.1 fun hc => ?_
    exact absurd (Complex.abs_arg_le_pi_div_two_iff.1 hc) (not_le.2 hsre)
  have hy0 := hy (-R) hRm
  have hj0 := hj (-R) hRm
  have hjR := hj R hRp
  rw [him] at hj0 hjR
  rw [hstart] at hj0
  have hpR := abs_lt.1 (hp R self_mem_Ici)
  have hmR := abs_lt.1 (hm (-R) le_rfl)
  rw [hstart] at hmR
  have hπa := Complex.neg_pi_lt_arg (f (-R) - z)
  have hπb := Complex.arg_le_pi (f (-R) - z)
  have key : kp = 0 ∧ km = if ε = 1 then -1 else 0 := by
    rcases hε with h | h
    · subst h
      rw [Int.cast_one, one_mul] at hy0 hj0 hjR
      have ha1 : (f (-R) - z).arg < 0 := Complex.arg_neg_iff.2 (by rw [hsim]; exact hy0)
      rw [abs_of_neg ha1] at hbig
      have hj00 : j = 0 := by
        have := abs_lt.1 hj0
        exact small j (by linarith) (by linarith)
      rw [hj00, Int.cast_zero, mul_zero, sub_zero] at hjR
      have := abs_lt.1 hjR
      refine ⟨small kp (by linarith) (by linarith), ?_⟩
      have := small (km + 1) (by push_cast; linarith) (by push_cast; linarith)
      rw [if_pos rfl]
      omega
    · subst h
      rw [Int.cast_neg, Int.cast_one] at hy0 hj0 hjR
      have ha1 : 0 ≤ (f (-R) - z).arg := Complex.arg_nonneg_iff.2 (by rw [hsim]; linarith)
      rw [abs_of_nonneg ha1] at hbig
      have hj00 : j = 0 := by
        have := abs_lt.1 hj0
        exact small j (by linarith) (by linarith)
      rw [hj00, Int.cast_zero, mul_zero, sub_zero] at hjR
      have := abs_lt.1 hjR
      refine ⟨small kp (by linarith) (by linarith), ?_⟩
      rw [if_neg (by omega)]
      exact small km (by linarith) (by linarith)
  refine ⟨L, hL, he, R, kp, km, hp, hm, ?_⟩
  rw [key.1, key.2]
  split_ifs <;> omega

theorem full_side {f : ℝ → ℂ} (hf : ProperLine f) :
    (∀ z ∈ upSet f, Full f z 1) ∧ ∀ z ∈ downSet f, Full f z 0 := by
  obtain ⟨-, -, -, hcov, hUc, hDc, ⟨Y, hY⟩, ⟨Y', hY'⟩⟩ := hf.sides
  obtain ⟨R, hR, h1, h2⟩ := far_times hf 0
  have himc : Continuous fun r => (f r).im := Complex.continuous_im.comp hf.cont
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image himc.continuousOn
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := -R) (b := R)).bddBelow_image himc.continuousOn
  have hoffU : ∀ z ∈ upSet f, z ∉ range f := fun z hz => by
    have : z ∈ upSet f ∪ downSet f := Or.inl hz
    rwa [hcov] at this
  have hoffD : ∀ z ∈ downSet f, z ∉ range f := fun z hz => by
    have : z ∈ upSet f ∪ downSet f := Or.inr hz
    rwa [hcov] at this
  have run : ∀ (C : Set ℂ) (n : ℤ) (a : ℂ), IsPreconnected C → (∀ z ∈ C, z ∉ range f) → a ∈ C →
      Full f a n → ∀ z ∈ C, Full f z n := fun C n a hC hoff ha h z hz =>
    carry hC (Full f) (fun w hw => full_exists hf (hoff w hw))
      (fun w _ n m a b => full_unique a b) (fun w hw => full_nhds hf (hoff w hw)) ha hz h
  constructor
  · intro z hz
    have hyU := hY (max Y (M + 1)) (le_max_left _ _)
    refine run _ 1 _ hUc hoffU hyU ?_ z hz
    have := full_anchor hf hR h1 h2 1 (Or.inl rfl) (y := max Y (M + 1)) (fun r hr => by
      have h3 : (f r).im ≤ M := hM (mem_image_of_mem _ hr)
      rw [Int.cast_one, one_mul]
      linarith [le_max_right Y (M + 1)]) (hoffU _ hyU)
    simpa using this
  · intro z hz
    have hyD := hY' (min Y' (m - 1)) (min_le_left _ _)
    refine run _ 0 _ hDc hoffD hyD ?_ z hz
    have := full_anchor hf hR h1 h2 (-1) (Or.inr rfl) (y := min Y' (m - 1)) (fun r hr => by
      have h3 : m ≤ (f r).im := hm (mem_image_of_mem _ hr)
      rw [Int.cast_neg, Int.cast_one]
      linarith [min_le_right Y' (m - 1)]) (hoffD _ hyD)
    simpa using this

theorem up_iff {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∉ range f) : z ∈ upSet f ↔ Full f z 1 := by
  obtain ⟨-, -, -, hcov, -⟩ := hf.sides
  refine ⟨(full_side hf).1 z, fun h => ?_⟩
  have : z ∈ upSet f ∪ downSet f := by rw [hcov]; exact hz
  rcases this with h' | h'
  · exact h'
  · exact absurd (full_unique h ((full_side hf).2 z h')) one_ne_zero

/-! ## Two lines with a common past -/

/-- The difference of the last branches of the logarithms along the two futures, from a common value. -/
def Fork (f g : ℝ → ℂ) (s t : ℝ) (z : ℂ) (n : ℤ) : Prop :=
  ∃ A B : ℝ → ℂ, Continuous A ∧ Continuous B ∧ (∀ r, Complex.exp (A r) = f (max r s) - z) ∧
    (∀ r, Complex.exp (B r) = g (max r t) - z) ∧ A s = B t ∧ ∃ (R : ℝ) (k l : ℤ),
      (∀ r ≥ R, |(A r).im - 2 * π * k| < π / 2) ∧ (∀ r ≥ R, |(B r).im - 2 * π * l| < π / 2) ∧ k - l = n

theorem tail_branch {f : ℝ → ℂ} (hf : ProperLine f) {s : ℝ} {z : ℂ} {A : ℝ → ℂ} (hA : Continuous A)
    (he : ∀ r, Complex.exp (A r) = f (max r s) - z) :
    ∃ (R : ℝ) (k : ℤ), ∀ r ≥ R, |(A r).im - 2 * π * k| < π / 2 := by
  obtain ⟨R, -, h1, -⟩ := far_times hf z.re
  obtain ⟨k, hk⟩ := end_branch (L := A) isPreconnected_Ici (nonempty_Ici (a := max R s)) hA.continuousOn
    fun r hr => by
      rw [he, max_eq_left (le_trans (le_max_right _ _) hr), Complex.sub_re]
      exact sub_pos.2 (h1 r (le_trans (le_max_left _ _) hr))
  exact ⟨_, k, hk⟩

theorem fork_unique {f g : ℝ → ℂ} {s t : ℝ} {z : ℂ} {n m : ℤ} (h : Fork f g s t z n)
    (h' : Fork f g s t z m) : n = m := by
  obtain ⟨A, B, hA, hB, eA, eB, h0, R, k, l, hk, hl, hn⟩ := h
  obtain ⟨A', B', hA', hB', eA', eB', h0', R', k', l', hk', hl', hn'⟩ := h'
  obtain ⟨i, hi⟩ := lifts_differ hA' hA (fun r => by rw [eA, eA']) 0
  obtain ⟨j, hj⟩ := lifts_differ hB' hB (fun r => by rw [eB, eB']) 0
  have hij : turn i = turn j := by
    have := hi s
    rw [h0', hj t, h0] at this
    exact (add_left_cancel this).symm
  have hij' : i = j := by
    have := congrArg Complex.im hij
    rw [turn_im', turn_im'] at this
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' this
  have shift : ∀ (x : ℝ) (p : ℤ), |x - 2 * π * p| < π / 2 → |x + 2 * π * i - 2 * π * ((p + i : ℤ) : ℝ)| < π / 2 := by
    intro x p hx
    rw [show x + 2 * π * i - 2 * π * ((p + i : ℤ) : ℝ) = x - 2 * π * p by push_cast; ring]
    exact hx
  have e1 : k + i = k' := by
    have a := shift _ _ (hk (max R R') (le_max_left _ _))
    rw [show (A (max R R')).im + 2 * π * i = (A' (max R R')).im by rw [hi, Complex.add_im, turn_im']] at a
    exact branch_eq' a (hk' _ (le_max_right _ _))
  have e2 : l + i = l' := by
    have a := shift _ _ (hl (max R R') (le_max_left _ _))
    rw [show (B (max R R')).im + 2 * π * i = (B' (max R R')).im by
      rw [hj, Complex.add_im, turn_im', hij']] at a
    exact branch_eq' a (hl' _ (le_max_right _ _))
  omega

theorem fork_nhds {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {s t : ℝ} (hfg : f s = g t)
    {V : Set ℂ} (hVo : IsOpen V) (of : ∀ r ≥ s, f r ∉ V) (og : ∀ r ≥ t, g r ∉ V) {z₀ : ℂ}
    (hz₀ : z₀ ∈ V) : ∀ᶠ z in 𝓝 z₀, ∀ n, Fork f g s t z₀ n → Fork f g s t z n := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hVo z₀ hz₀
  have far : ∀ w, w ∉ V → δ ≤ ‖w - z₀‖ := fun w hw => by
    by_contra h
    exact hw (hball (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 h))
  have cf : Continuous fun r => f (max r s) := hf.cont.comp (continuous_id.max continuous_const)
  have cg : Continuous fun r => g (max r t) := hg.cont.comp (continuous_id.max continuous_const)
  filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hδ)] with z hz n hn
  rw [Metric.mem_ball, dist_eq_norm] at hz
  obtain ⟨A, B, hA, hB, eA, eB, h0, R, k, l, hk, hl, hn⟩ := hn
  obtain ⟨cA, eA', iA⟩ := nudge (S := univ) hδ cf hA.continuousOn (fun r _ => eA r)
    (fun r _ => far _ (of _ (le_max_right _ _))) hz.le
  obtain ⟨cB, eB', iB⟩ := nudge (S := univ) hδ cg hB.continuousOn (fun r _ => eB r)
    (fun r _ => far _ (og _ (le_max_right _ _))) hz.le
  have cA' := continuousOn_univ.1 cA
  have cB' := continuousOn_univ.1 cB
  obtain ⟨R1, k', hk'⟩ := tail_branch hf cA' (fun r => eA' r (mem_univ r))
  obtain ⟨R2, l', hl'⟩ := tail_branch hg cB' (fun r => eB' r (mem_univ r))
  have e1 : k = k' := branch_eq (hk (max R R1) (le_max_left _ _)) (hk' _ (le_max_right _ _))
    (by rw [abs_sub_comm]; exact iA _ (mem_univ _))
  have e2 : l = l' := branch_eq (hl (max R R2) (le_max_left _ _)) (hl' _ (le_max_right _ _))
    (by rw [abs_sub_comm]; exact iB _ (mem_univ _))
  refine ⟨_, _, cA', cB', fun r => eA' r (mem_univ r), fun r => eB' r (mem_univ r), ?_,
    max R1 R2, k', l', fun r hr => hk' r (le_trans (le_max_left _ _) hr),
    fun r hr => hl' r (le_trans (le_max_right _ _) hr), by omega⟩
  simp only [max_self, h0, hfg]

/-- Far to the left of both futures the two branches agree. -/
theorem fork_left {f g : ℝ → ℂ} {s t : ℝ} (hf : ProperLine f) (hg : ProperLine g) (hfg : f s = g t)
    {h : ℂ} (hlf : ∀ r ≥ s, h.re < (f r).re) (hlg : ∀ r ≥ t, h.re < (g r).re) : Fork f g s t h 0 := by
  have cf : Continuous fun r => f (max r s) - h :=
    (hf.cont.comp (continuous_id.max continuous_const)).sub continuous_const
  have cg : Continuous fun r => g (max r t) - h :=
    (hg.cont.comp (continuous_id.max continuous_const)).sub continuous_const
  have pf : ∀ r, 0 < (f (max r s) - h).re := fun r => by
    rw [Complex.sub_re]; exact sub_pos.2 (hlf _ (le_max_right _ _))
  have pg : ∀ r, 0 < (g (max r t) - h).re := fun r => by
    rw [Complex.sub_re]; exact sub_pos.2 (hlg _ (le_max_right _ _))
  have nf : ∀ r, f (max r s) - h ≠ 0 := fun r e => by
    have := pf r
    rw [e, Complex.zero_re] at this
    exact lt_irrefl _ this
  have ng : ∀ r, g (max r t) - h ≠ 0 := fun r e => by
    have := pg r
    rw [e, Complex.zero_re] at this
    exact lt_irrefl _ this
  obtain ⟨A, hA, hA0, eA⟩ := lift_exists cf nf s _ (Complex.exp_log (nf s))
  obtain ⟨B, hB, hB0, eB⟩ := lift_exists cg ng t _ (Complex.exp_log (ng t))
  have h0 : A s = B t := by rw [hA0, hB0, max_self, max_self, hfg]
  obtain ⟨k, hk⟩ := end_branch (L := A) isPreconnected_univ univ_nonempty hA.continuousOn
    fun r _ => by rw [eA]; exact pf r
  obtain ⟨l, hl⟩ := end_branch (L := B) isPreconnected_univ univ_nonempty hB.continuousOn
    fun r _ => by rw [eB]; exact pg r
  have e : k = l := by
    refine branch_eq' (x := (A s).im) (hk s (mem_univ _)) ?_
    rw [h0]; exact hl t (mem_univ _)
  exact ⟨A, B, hA, hB, eA, eB, h0, 0, k, l, fun r _ => hk r (mem_univ _), fun r _ => hl r (mem_univ _),
    by omega⟩

/-- Off both lines the two changes are the same, if the futures give no difference. -/
theorem full_same {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {s t : ℝ} (σ : Iic s ≃o Iic t)
    (he : ∀ r : Iic s, g (σ r) = f r) (hfg : f s = g t) {a : ℂ} (haf : a ∉ range f) (hag : a ∉ range g)
    (hfork : Fork f g s t a 0) : ∃ n, Full f a n ∧ Full g a n := by
  have nf : ∀ r, f r - a ≠ 0 := fun r h => haf ⟨r, sub_eq_zero.1 h⟩
  have ng : ∀ r, g r - a ≠ 0 := fun r h => hag ⟨r, sub_eq_zero.1 h⟩
  obtain ⟨L, hL, -, eL⟩ := lift_exists (g := fun r => f r - a) (hf.cont.sub continuous_const) nf s _ (Complex.exp_log (nf s))
  obtain ⟨M, hM, hM0, eM⟩ := lift_exists (g := fun r => g r - a) (hg.cont.sub continuous_const) ng t (L s) (by rw [eL, hfg])
  obtain ⟨R, kp, km, hp, hm⟩ := end_branches hf hL eL
  obtain ⟨R', kp', km', hp', hm'⟩ := end_branches hg hM eM
  have e1 : kp = kp' := by
    have h1 : Fork f g s t a (kp - kp') := by
      refine ⟨fun r => L (max r s), fun r => M (max r t), hL.comp (continuous_id.max continuous_const),
        hM.comp (continuous_id.max continuous_const), fun r => eL _, fun r => eM _, ?_,
        max (max R R') (max s t), kp, kp', fun r hr => ?_, fun r hr => ?_, rfl⟩
      · simp only [max_self, hM0]
      · have hs : s ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
        have hR : R ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
        simp only [max_eq_left hs]
        exact hp r hR
      · have ht : t ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
        have hR : R' ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
        simp only [max_eq_left ht]
        exact hp' r hR
    have := fork_unique h1 hfork
    omega
  have e2 : km = km' := by
    have : PreconnectedSpace (Iic s) := Subtype.preconnectedSpace isPreconnected_Iic
    have hσ : Continuous fun r : Iic s => ((σ r : Iic t) : ℝ) := continuous_subtype_val.comp σ.continuous
    have htop : ((σ ⟨s, self_mem_Iic⟩ : Iic t) : ℝ) = t := by
      refine le_antisymm (σ ⟨s, self_mem_Iic⟩).2 ?_
      have h : σ.symm ⟨t, self_mem_Iic⟩ ≤ ⟨s, self_mem_Iic⟩ := (σ.symm ⟨t, self_mem_Iic⟩).2
      have h' := σ.monotone h
      rw [σ.apply_symm_apply] at h'
      exact h'
    obtain ⟨j, hj⟩ := lifts_differ (X := Iic s) (f := fun r => M (σ r)) (g := fun r => L r)
      (hM.comp hσ) (hL.comp continuous_subtype_val) (fun r => by rw [eM, eL, he]) ⟨s, self_mem_Iic⟩
    have hj0 : turn j = 0 := by
      have := hj ⟨s, self_mem_Iic⟩
      simp only [htop, hM0] at this
      exact left_eq_add.1 this
    have r₀le : min (-R) s ≤ s := min_le_right _ _
    set u : ℝ := min (-R') (σ ⟨min (-R) s, r₀le⟩ : ℝ) with hu
    have hut : u ≤ t := le_trans (min_le_right _ _) (σ _).2
    set r := σ.symm ⟨u, hut⟩ with hr
    have hrle : r ≤ ⟨min (-R) s, r₀le⟩ := by
      have h : (⟨u, hut⟩ : Iic t) ≤ σ ⟨min (-R) s, r₀le⟩ := Subtype.coe_le_coe.1 (min_le_right _ _)
      have h' := σ.symm.monotone h
      rwa [σ.symm_apply_apply] at h'
    have hrR : (r : ℝ) ≤ -R := le_trans hrle (min_le_left _ _)
    have hσr : ((σ r : Iic t) : ℝ) = u := by rw [hr, σ.apply_symm_apply]
    have hML : M u = L r := by
      have := hj r
      rw [hσr, hj0, add_zero] at this
      exact this
    have b := hm' u (min_le_left _ _)
    rw [hML] at b
    exact branch_eq' (x := (L r).im - π) (hm _ hrR) b
  refine ⟨kp - km, ⟨L, hL, eL, max R R', kp, km, fun r hr => hp r (le_trans (le_max_left _ _) hr),
    fun r hr => hm r (le_trans hr (neg_le_neg (le_max_left _ _))), rfl⟩,
    ⟨M, hM, eM, max R R', kp', km', fun r hr => hp' r (le_trans (le_max_right _ _) hr),
    fun r hr => hm' r (le_trans hr (neg_le_neg (le_max_right _ _))), by omega⟩⟩

/-- Two proper lines with a common past: a point off both, joined in an open set which both futures avoid to a
point left of both futures, is above both or above none. -/
theorem same_side {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {s t : ℝ} (σ : Iic s ≃o Iic t)
    (he : ∀ r : Iic s, g (σ r) = f r) {V : Set ℂ} (hVo : IsOpen V) (of : ∀ r ≥ s, f r ∉ V)
    (og : ∀ r ≥ t, g r ∉ V) {a h : ℂ} (hah : JoinedIn V a h) (hlf : ∀ r ≥ s, h.re < (f r).re)
    (hlg : ∀ r ≥ t, h.re < (g r).re) (haf : a ∉ range f) (hag : a ∉ range g) :
    a ∈ upSet f ↔ a ∈ upSet g := by
  have htop : ((σ ⟨s, self_mem_Iic⟩ : Iic t) : ℝ) = t := by
    refine le_antisymm (σ ⟨s, self_mem_Iic⟩).2 ?_
    have h : σ.symm ⟨t, self_mem_Iic⟩ ≤ ⟨s, self_mem_Iic⟩ := (σ.symm ⟨t, self_mem_Iic⟩).2
    have h' := σ.monotone h
    rw [σ.apply_symm_apply] at h'
    exact h'
  have hfg : f s = g t := by
    have := he ⟨s, self_mem_Iic⟩
    rw [htop] at this
    exact this.symm
  obtain ⟨γ, hγ⟩ := hah
  have hC : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hsub : range γ ⊆ V := by
    rintro _ ⟨x, rfl⟩
    exact hγ x
  have hfork : Fork f g s t a 0 :=
    carry hC (Fork f g s t) (fun z hz => by
        have nf : ∀ r, f (max r s) - z ≠ 0 := fun r e =>
          of _ (le_max_right r s) (by rw [sub_eq_zero.1 e]; exact hsub hz)
        have ng : ∀ r, g (max r t) - z ≠ 0 := fun r e =>
          og _ (le_max_right r t) (by rw [sub_eq_zero.1 e]; exact hsub hz)
        have cf : Continuous fun r => f (max r s) - z :=
          (hf.cont.comp (continuous_id.max continuous_const)).sub continuous_const
        have cg : Continuous fun r => g (max r t) - z :=
          (hg.cont.comp (continuous_id.max continuous_const)).sub continuous_const
        obtain ⟨A, hA, -, eA⟩ := lift_exists cf nf s _ (Complex.exp_log (nf s))
        obtain ⟨B, hB, hB0, eB⟩ := lift_exists cg ng t (A s) (by rw [eA, max_self, max_self, hfg])
        obtain ⟨R, k, hk⟩ := tail_branch hf hA eA
        obtain ⟨R', l, hl⟩ := tail_branch hg hB eB
        exact ⟨_, A, B, hA, hB, eA, eB, hB0.symm, max R R', k, l,
          fun r hr => hk r (le_trans (le_max_left _ _) hr),
          fun r hr => hl r (le_trans (le_max_right _ _) hr), rfl⟩)
      (fun z _ n m a b => fork_unique a b)
      (fun z hz => fork_nhds hf hg hfg hVo of og (hsub hz))
      ⟨1, γ.target⟩ ⟨0, γ.source⟩ (fork_left hf hg hfg hlf hlg)
  obtain ⟨n, h1, h2⟩ := full_same hf hg σ he hfg haf hag hfork
  rw [up_iff hf haf, up_iff hg hag]
  exact ⟨fun a => by rw [full_unique a h1]; exact h2, fun a => by rw [full_unique a h2]; exact h1⟩

end IGBlueprint.Lib.N34_4

end
