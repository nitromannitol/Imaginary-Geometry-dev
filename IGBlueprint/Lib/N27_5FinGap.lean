import IGBlueprint.Lib.N27_4FinGate
import IGBlueprint.Lib.N27_3FinVerdictB
import IGBlueprint.Lib.N28_2FinRuleB

/-!
# Node 27.5: the signed gap does not depend on the straightening

`side_turn`: let `F` be a plane homeomorphism and `g` a local map, both with a pair lift, which carry
one arc to increasing real arcs through zero. Then the lift of the secants to the base point changes
by one number of turns on the arc and on the closed side `e` of it. Hence the frozen gap at a contact
is the same number for all straightenings (`gap_unique`), and a one-sided contact with positive height
obeys the frozen rule (`rule_of_bounce`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

theorem arg_contOn : ContinuousOn Complex.arg {w : ℂ | 0 ≤ w.im ∧ w ≠ 0} := by
  intro w hw
  rcases hw.1.lt_or_eq with h | h
  · exact (Complex.continuousAt_arg (Or.inr h.ne')).continuousWithinAt
  · rcases lt_trichotomy w.re 0 with h1 | h1 | h1
    · exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h1 h.symm).mono fun v hv => hv.1
    · exact absurd (Complex.ext h1 h.symm) hw.2
    · exact (Complex.continuousAt_arg (Or.inl h1)).continuousWithinAt

theorem halfArg_contOn (e : Side) :
    ContinuousOn (Flattening.halfArg e) {w : ℂ | 0 ≤ e.sign * w.im ∧ w ≠ 0} := by
  cases e with
  | left =>
    show ContinuousOn (fun w : ℂ => -(star w).arg) _
    refine (arg_contOn.comp continuous_star.continuousOn fun w hw => ⟨?_, ?_⟩).neg
    · have := hw.1; rw [sign_left] at this; simp; linarith
    · exact star_ne_zero.2 hw.2
  | right =>
    show ContinuousOn (fun w : ℂ => w.arg) _
    refine arg_contOn.mono fun w hw => ⟨?_, hw.2⟩
    have := hw.1; rw [sign_right] at this; linarith

theorem argOf_halfArg (e : Side) {w : ℂ} (hw : w ≠ 0) : ArgOf (Flattening.halfArg e w) w := by
  cases e with
  | left =>
    show ArgOf (-(star w).arg) w
    have h := argOf_star (argOf_arg (star_ne_zero.2 hw))
    rwa [star_star] at h
  | right => exact argOf_arg hw

theorem side_preconnected (e : Side) (ρ : ℝ) :
    IsPreconnected {w : ℂ | w ∈ ball (0 : ℂ) ρ ∧ 0 ≤ -e.sign * w.im ∧ w ≠ 0} := by
  have h := closedHalf_preconnected ρ
  cases e with
  | left =>
    convert h using 4
    rw [sign_left]; norm_num
  | right =>
    have h2 := h.image (fun w : ℂ => -w) continuous_neg.continuousOn
    convert h2 using 1
    ext w
    constructor
    · rintro ⟨h1, h3, h4⟩
      refine ⟨-w, ⟨by simpa using h1, ?_, neg_ne_zero.2 h4⟩, neg_neg w⟩
      rw [sign_right] at h3; simp; linarith
    · rintro ⟨v, ⟨h1, h3, h4⟩, rfl⟩
      refine ⟨by simpa using h1, ?_, neg_ne_zero.2 h4⟩
      rw [sign_right]; simp; linarith

variable {F : ℂ ≃ₜ ℂ} {L₁ L₂ : ℂ → ℂ → ℝ} {g : ℂ → ℂ} {U : Set ℂ} {α : ℝ → ℂ} {s d : ℝ}

/-- **Two lifts differ by one number of turns on the arc and on one side of it.** -/
theorem side_turn (h₁ : PairLift univ F L₁) (h₂ : PairLift U g L₂) (hU : U ∈ 𝓝 (α s))
    (hg : ContinuousOn g U) (hF : Straight F α s d) (hG : Straight g α s d)
    (hα : ContinuousOn α (Icc (s - d) (s + d)))
    (hreal : ∀ᶠ z in 𝓝 (α s), (g z).im = 0 → (F z).im = 0) (e : Side) :
    ∃ m : ℤ, (∀ᶠ w in 𝓝[>] s, L₂ (α s) (α w) = L₁ (α s) (α w) + m * fullTurn) ∧
      ∀ᶠ z in 𝓝 (α s), z ≠ α s → 0 ≤ -e.sign * (F z).im →
        L₂ z (α s) + Flattening.halfArg e (-F z) =
          L₁ z (α s) + Flattening.halfArg e (-g z) + m * fullTurn := by
  have hd := hF.pos
  have hαs : ContinuousAt α s := hα.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hside := same_side h₁ h₂ hU hg hF hG hα hreal
  -- a smaller arc inside `U`
  obtain ⟨d', hd', hdU⟩ : ∃ d' > 0, d' ≤ d ∧ MapsTo α (Icc (s - d') (s + d')) U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hαs hU)
    refine ⟨min d (ε / 2), lt_min hd (by linarith), min_le_left _ _, fun u hu => hεU ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_right d (ε / 2)]
  have hsub : Icc (s - d') (s + d') ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith [hdU.1]) (by linarith [hdU.1])
  obtain ⟨m, hm⟩ := arc_turn h₁ h₂ (hF.shrink hd' hdU.1) (hG.shrink hd' hdU.1) (hα.mono hsub) hdU.2
  refine ⟨m, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show s < s + d' by linarith)] with w hw
    have := hm w ⟨by linarith [hw.1], hw.2.le⟩ hw.1.ne'
    linarith
  -- a disc in the flattened plane
  have hgood : F.symm ⁻¹' (U ∩ {z | (0 < (F z).im ↔ 0 < (g z).im) ∧ ((F z).im < 0 ↔ (g z).im < 0)}) ∈
      𝓝 (0 : ℂ) := by
    refine F.symm.continuous.continuousAt ?_
    rw [show F.symm 0 = α s by rw [← hF.zero, F.symm_apply_apply]]
    exact inter_mem hU hside
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hgood
  let C := {w : ℂ | w ∈ ball (0 : ℂ) ρ ∧ 0 ≤ -e.sign * w.im ∧ w ≠ 0}
  have hCU : ∀ w ∈ C, F.symm w ∈ U := fun w hw => (hball hw.1).1
  have hne0 : ∀ w ∈ C, F.symm w ≠ α s := fun w hw he => hw.2.2 (by
    rw [← F.apply_symm_apply w, he, hF.zero])
  have hgi : ∀ w ∈ C, 0 ≤ e.sign * (-g (F.symm w)).im := by
    intro w hw
    have h1 := (hball hw.1).2
    simp only [mem_ofPred_eq, F.apply_symm_apply] at h1
    have h2 := hw.2.1
    rw [Complex.neg_im]
    cases e with
    | left =>
      rw [sign_left] at h2 ⊢
      by_contra! h3
      have := h1.2.2 (by linarith); linarith
    | right =>
      rw [sign_right] at h2 ⊢
      by_contra! h3
      have := h1.1.2 (by linarith); linarith
  let Y : ℂ → ℝ := fun w => Flattening.halfArg e (-w) + (L₂ (F.symm w) (α s) - L₁ (F.symm w) (α s))
  have hpU : α s ∈ U := mem_of_mem_nhds hU
  have hYc : ContinuousOn Y C := by
    have hp : ContinuousOn (fun w : ℂ => (F.symm w, α s)) C := by fun_prop
    have ha : ContinuousOn (fun w : ℂ => Flattening.halfArg e (-w)) C := by
      refine (halfArg_contOn e).comp continuous_neg.continuousOn fun w hw => ⟨?_, neg_ne_zero.2 hw.2.2⟩
      have := hw.2.1
      rw [Complex.neg_im]; linarith
    exact ha.add ((h₂.1.comp hp fun w hw => ⟨hCU w hw, hpU, hne0 w hw⟩).sub
      (h₁.1.comp hp fun w hw => ⟨mem_univ _, mem_univ _, hne0 w hw⟩))
  have hYa : ∀ w ∈ C, ArgOf (Y w) (-g (F.symm w)) := by
    intro w hw
    have h1 : ArgOf (Flattening.halfArg e (-w)) (F (α s) - F (F.symm w)) := by
      rw [F.apply_symm_apply, hF.zero, zero_sub]; exact argOf_halfArg e (neg_ne_zero.2 hw.2.2)
    have h2 := shift_arg h₁ h₂ (hCU w hw) hpU h1
    rwa [hG.zero, zero_sub] at h2
  -- a point of the arc before the contact
  have hsm : ∀ᶠ u in 𝓝[<] s, F (α u) ∈ ball (0 : ℂ) ρ ∧ u ∈ Ioo (s - d') s := by
    have h1 : ContinuousAt (fun u => F (α u)) s := F.continuous.continuousAt.comp hαs
    refine ((h1.eventually_mem (s := ball (0 : ℂ) ρ) ?_).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (by linarith))
    show ball (0 : ℂ) ρ ∈ 𝓝 (F (α s))
    rw [hF.zero]; exact isOpen_ball.mem_nhds (mem_ball_self hρ)
  obtain ⟨w₂, hw₂, hw₂d⟩ := hsm.exists
  have hw₂K : w₂ ∈ Icc (s - d') (s + d') := ⟨hw₂d.1.le, by linarith [hw₂d.2]⟩
  obtain ⟨r₂, hr₂, he₂⟩ := hF.backward (hsub hw₂K) hw₂d.2
  obtain ⟨r₃, hr₃, he₃⟩ := hG.backward (hsub hw₂K) hw₂d.2
  have hC₂ : F (α w₂) ∈ C := ⟨hw₂, by rw [he₂]; simp, by
    rw [he₂]; exact neg_ne_zero.2 (by exact_mod_cast hr₂.ne')⟩
  have hpos : ∀ r : ℝ, 0 < r → Flattening.halfArg e (-(-(r : ℂ))) = 0 := fun r hr => by
    rw [neg_neg]
    exact N27_4Fin.halfArg_pos e (Complex.ofReal_im _) (by simpa using hr)
  have hY₂ : Y (F (α w₂)) - Flattening.halfArg e (-g (F.symm (F (α w₂)))) = m * fullTurn := by
    show Flattening.halfArg e (-F (α w₂)) + (L₂ (F.symm (F (α w₂))) (α s) -
      L₁ (F.symm (F (α w₂))) (α s)) - _ = _
    have hne : α w₂ ≠ α s := by
      have := hne0 _ hC₂; rwa [F.symm_apply_apply] at this
    rw [F.symm_apply_apply, he₂, he₃, hpos _ hr₂, hpos _ hr₃, ← hm w₂ hw₂K hw₂d.2.ne,
      (h₂.2 _ (hdU.2 hw₂K) _ hpU hne).2, (h₁.2 _ (mem_univ _) _ (mem_univ _) hne).2]
    ring
  have h6 : ∀ᶠ z in 𝓝 (α s), F z ∈ ball (0 : ℂ) ρ :=
    F.continuous.continuousAt (by rw [hF.zero]; exact isOpen_ball.mem_nhds (mem_ball_self hρ))
  filter_upwards [h6] with z hz hzne hzi
  have hzC : F z ∈ C := ⟨hz, hzi, fun h => hzne (F.injective (h.trans hF.zero.symm))⟩
  have h7 := N27_4Fin.half_const (side_preconnected e ρ) hYc hYa hgi hzC hC₂
  rw [hY₂] at h7
  simp only [Y, F.symm_apply_apply] at h7
  linarith

/-! ### Independence of the straightening -/

variable {a b : Passage} {k s t D D' : ℝ} {e e' : Side}

theorem tendsto_pos (hp : a.pairedAt b s t) : Tendsto b.pos (𝓝 t) (𝓝 (a.pos s)) := by
  rw [hp.2.2]; exact localArc_continuousAt hp.2.1

/-- The incoming passage is off the contact point shortly before the contact. -/
theorem ne_before (hb : b.localArc t) : ∀ᶠ v in 𝓝[<] t, b.pos v ≠ b.pos t := by
  obtain ⟨d, hd, -, -, hi, -⟩ := hb
  filter_upwards [Ioo_mem_nhdsLT (show t - d < t by linarith)] with v hv h
  exact hv.2.ne (hi ⟨hv.1.le, by linarith [hv.2]⟩ ⟨by linarith, by linarith⟩ h)

/-- **The frozen gap is the same for all straightenings.** -/
theorem gap_congr {f f' : Flattening} (hf : f.straight a s) (hf' : f'.straight a s)
    (hp : a.pairedAt b s t) (hs : f.fromSide e b t) (h : f.gap e a b k s t D) :
    f'.gap e a b k s t D := by
  obtain ⟨d₁, hd₁, h1⟩ := straight_of hf hp.1
  obtain ⟨d₂, hd₂, h2⟩ := straight_of hf' hp.1
  obtain ⟨-, hF, hc, -⟩ := h1 (min d₁ d₂) (lt_min hd₁ hd₂) (min_le_left _ _)
  obtain ⟨-, hF', -, -⟩ := h2 (min d₁ d₂) (lt_min hd₁ hd₂) (min_le_right _ _)
  obtain ⟨c, hc1, hc2⟩ := side_turn hf.1 hf'.1 univ_mem f'.F.continuous.continuousOn hF hF' hc
    (by filter_upwards [hF'.on_arc hc] with z hz h0
        obtain ⟨u, hu, rfl⟩ := hz h0
        exact hF.real u hu) e
  obtain ⟨m, n, ⟨hm, hn⟩, rfl⟩ := h
  refine ⟨m + c, n + c, ⟨?_, ?_⟩, by push_cast; ring⟩
  · filter_upwards [hm, hc1] with u h3 h4
    unfold Flattening.angle at h3 ⊢
    rw [h4]; push_cast; linarith
  · filter_upwards [hn, ne_before hp.2.1, hs.1,
      ((tendsto_pos hp).mono_left nhdsWithin_le_nhds).eventually hc2] with v h3 h4 h5 h6
    have h7 := h6 (by rw [hp.2.2]; exact h4) h5
    unfold Flattening.angle at h3 ⊢
    rw [hp.2.2] at h7
    push_cast
    linarith

/-- The branch integers are determined. -/
theorem gap_unique {f : Flattening} (h : f.gap e a b k s t D) (h' : f.gap e a b k s t D') : D = D' := by
  obtain ⟨m, n, ⟨hm, hn⟩, rfl⟩ := h
  obtain ⟨m', n', ⟨hm', hn'⟩, rfl⟩ := h'
  obtain ⟨u, hu, hu'⟩ := (hm.and hm').exists
  obtain ⟨v, hv, hv'⟩ := (hn.and hn').exists
  have hft := ft_pos
  have e1 : (m : ℝ) = m' := mul_left_cancel₀ hft.ne' (hu.symm.trans hu')
  have e2 : (n : ℝ) = n' := mul_left_cancel₀ hft.ne' (add_left_cancel (hv.symm.trans hv'))
  have e1' : m = m' := by exact_mod_cast e1
  have e2' : n = n' := by exact_mod_cast e2
  rw [e1', e2']

/-- At a one-sided contact the side of arrival is the side of the contact. -/
theorem side_unique (h : a.onSide b s t e) {f : Flattening} (hf : f.straight a s)
    (hs : ∃ᶠ v in 𝓝[<] t, 0 < f.height e' b v) : e' = e := by
  by_contra hne
  have he : e' = e.opp := by cases e <;> cases e' <;> simp_all [Side.opp]
  obtain ⟨hp, f', hf', hon⟩ := h
  obtain ⟨v, hv, h1, h2⟩ := (hs.and_eventually ((hon.filter_mono nhdsWithin_le_nhds).and
    ((height_congr hf hf' hp e').filter_mono nhdsWithin_le_nhds))).exists
  have h3 := h2.1 hv
  rw [he, height_opp] at h3
  linarith

/-- A one-sided contact is no crossing. -/
theorem not_cross (h : a.onSide b s t e) : ¬ a.crossesAt b s t e' := by
  rintro ⟨-, f, hf, h1, h2⟩
  have e1 := side_unique h hf h1
  subst e1
  obtain ⟨hp, f', hf', hon⟩ := h
  obtain ⟨v, hv, h3, h4⟩ := (h2.and_eventually ((hon.filter_mono nhdsWithin_le_nhds).and
    ((height_congr hf hf' hp e'.opp).filter_mono nhdsWithin_le_nhds))).exists
  have h5 := h4.1 hv
  rw [height_opp] at h5
  linarith

theorem sameOut_of_matchedOut (h : a.matchedOut b k s t) : a.sameOut b s t := by
  obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h
  exact ⟨u, hu, v, hv, h1, h2, h3.1⟩

theorem not_sameOut (h : a.noCommonNear b s t) : ¬ a.sameOut b s t := by
  obtain ⟨N, hN, V, hV, h⟩ := h
  exact h s (mem_of_mem_nhds hN) t (mem_of_mem_nhds hV)

theorem signed_unique (h1 : a.onSide b s t e) (h2 : a.signed b k s t e D)
    (h3 : a.signed b k s t e' D') : e' = e ∧ D' = D := by
  obtain ⟨hp, f, hf, hs, hg⟩ := h2
  obtain ⟨-, f', hf', hs', hg'⟩ := h3
  obtain rfl := side_unique h1 hf' hs'.2
  exact ⟨rfl, (gap_unique (gap_congr hf' hf hp hs' hg') hg)⟩

/-- **The frozen rule at a one-sided contact with a positive height in the range.** No contact is
excluded before the visit. -/
theorem rule_of_bounce (h1 : a.onSide b s t e) (h2 : a.signed b k s t e D)
    (h3 : a.noCommonNear b s t) (h4 : 0 < e.sign * D) (h5 : e.sign * D < 2 * lam k - π * chi k)
    (hk : 0 < chi k) : a.rule b k s t := by
  refine ⟨⟨e, D, h2⟩, fun e' D' h => ?_, fun e' h => absurd h (not_cross h1)⟩
  obtain ⟨rfl, rfl⟩ := signed_unique h1 h2 h
  have hpi := Real.pi_pos
  obtain ⟨-, f, -, -, m, n, -, h6⟩ := h2
  refine ⟨⟨by nlinarith, h5⟩, ⟨n - m, h6⟩, ⟨fun h => absurd h (not_lt.2 h4.le), fun h =>
    absurd h (not_cross h1)⟩, ⟨fun h => absurd h h4.ne', fun h =>
      absurd (sameOut_of_matchedOut h) (not_sameOut h3)⟩, ⟨fun _ => ⟨h1, h3⟩, fun _ => h4⟩⟩

end IGBlueprint.Lib.N27_5Fin
