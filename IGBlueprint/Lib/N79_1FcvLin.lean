import IGBlueprint.Lib.N29_7FinOld
import IGBlueprint.Lib.N29_1LineArgSide
import IGBlueprint.Lib.N29_5Orient

/-!
# `ForeCoverStep` of 79.1, part 1: the sides of a line and of its part after the stub

`gl e`: the line `e` after the time 1, read in the cover of the outside of the stub (`om e 1`, turned by a quarter), continued by a straight ray to the left.
`side_const`: a point `y` of the half plane has the same side for `gl e` as its image `Psi e 1 y` has for `e.tipLog`, up to a fixed number of turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open QuantumZipper (H)

variable {e : PlaneRay}

/-- The time after the stub. -/
def aft (s : ℝ) : ℝ≥0 := (s - 1).toNNReal

theorem aft_cont : Continuous aft := continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
theorem aft_of {s : ℝ} (h : 1 ≤ s) : (1 : ℝ) + aft s = s := by unfold aft; rw [Real.coe_toNNReal _ (by linarith)]; ring
theorem aft_zero {s : ℝ} (h : s ≤ 1) : aft s = 0 := Real.toNNReal_of_nonpos (by linarith)

/-- The line after the stub in the cover, continued to the left. -/
def gl (e : PlaneRay) (s : ℝ) : ℂ := -I * om e 1 (aft s) + ((min (s - 1) 0 : ℝ) : ℂ)

theorem gl_re (s : ℝ) : (gl e s).re = (om e 1 (aft s)).im + min (s - 1) 0 := by simp [gl]

theorem gl_low (he : Fine e) {s : ℝ} (h : s ≤ 1) : gl e s = -I * ((-e.U 1 : ℝ) : ℂ) + ((s - 1 : ℝ) : ℂ) := by
  unfold gl; rw [aft_zero h, om_zero he.gen, min_eq_left (by linarith)]

theorem gl_high {s : ℝ} (h : 1 ≤ s) : gl e s = -I * om e 1 (aft s) := by
  unfold gl; rw [min_eq_right (by linarith)]; simp

theorem om_im (he : Fine e) (c : ℝ≥0) : 0 ≤ (om e 1 c).im := (vis_om he.gen he.ne 1 c).1

theorem gl_cont (he : Fine e) : Continuous (gl e) := by
  have h1 := (om_cont he.gen 1).comp aft_cont
  exact (continuous_const.mul h1).add (Complex.continuous_ofReal.comp (by fun_prop))

theorem gl_line (he : Fine e) : ProperLine (gl e) := by
  refine ⟨gl_cont he, fun s t h => ?_, ?_, ?_⟩
  · have hre := congrArg Complex.re h
    rcases lt_or_ge s 1 with hs | hs <;> rcases lt_or_ge t 1 with ht | ht
    · rw [gl_low he hs.le, gl_low he ht.le] at hre; simp at hre; exact hre
    · rw [gl_low he hs.le, gl_re, min_eq_right (by linarith)] at hre
      have := om_im he (aft t); simp at hre; linarith
    · rw [gl_low he ht.le, gl_re, min_eq_right (by linarith)] at hre
      have := om_im he (aft s); simp at hre; linarith
    · rw [gl_high hs, gl_high ht] at h
      have h1 : om e 1 (aft s) = om e 1 (aft t) := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h
      have h2 := congrArg (Psi e 1) h1
      rw [Psi_om he.gen he.ne, Psi_om he.gen he.ne, aft_of hs, aft_of ht] at h2
      exact he.line.inj h2
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right atBot (-1 : ℝ) tendsto_id)
    filter_upwards [eventually_le_atBot 1] with s hs
    simp only [Function.comp_apply, gl_low he hs, id]; simp
  · have h1 := (om_infty he.gen he.log 1).comp (tendsto_real_toNNReal_atTop.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    simp only [Function.comp_apply, gl_re, min_eq_right (show (0 : ℝ) ≤ s - 1 by linarith), add_zero]; rfl

/-- The image of a point of the half plane is not on the stub. -/
theorem off_stub (he : Fine e) {y : ℂ} (hy : y ∈ H) {s : ℝ} (hs : s ≤ 1) : Psi e 1 y ≠ e.tipLog s := fun h => by
  have h1 := real_of_old he hs (vis_of_pos he.gen 1 hy) (by rw [h, he.exp])
  have h2 : (0 : ℝ) < y.im := hy
  linarith

/-- A logarithm of the secants from the stub: near the far left it differs from the principal one by a fixed number of turns. -/
theorem exists_start (he : Fine e) : ∃ (ℓ : ℝ × ℂ → ℂ) (m : ℤ), ContinuousOn ℓ (univ ×ˢ H) ∧
    (∀ s ≤ 1, ∀ y ∈ H, ArgOf (ℓ (s, y)).im (Psi e 1 y - e.tipLog s)) ∧
    ∀ y ∈ H, ∀ᶠ s in atBot, (ℓ (s, y)).im = (Psi e 1 y - e.tipLog s).arg + m * (2 * π) := by
  have hP := (Psi_diff he.gen 1).continuousOn
  obtain ⟨ℓ, h1, h2⟩ := exists_log_convex (W := (univ : Set ℝ) ×ˢ H) (convex_univ.prod convex_H) (isOpen_univ.prod H_open)
    (univ_nonempty.prod H_nonempty) (q := fun x : ℝ × ℂ => Psi e 1 x.2 - e.tipLog (min x.1 1))
    ((hP.comp continuous_snd.continuousOn fun x hx => hx.2).sub (he.cont.comp (by fun_prop)).continuousOn)
    (fun x hx => sub_ne_zero.2 (off_stub he hx.2 (min_le_right _ _)))
  have h3 : ∀ s ≤ 1, ∀ y ∈ H, ArgOf (ℓ (s, y)).im (Psi e 1 y - e.tipLog s) := fun s hs y hy => by
    have := h2 (s, y) ⟨mem_univ _, hy⟩
    simp only [min_eq_left hs] at this
    rw [← this]; exact argOf_exp_im _
  have loc : ∀ y₁ ∈ H, ∃ m : ℤ, ∀ᶠ y in 𝓝 y₁, ∀ᶠ s in atBot, (ℓ (s, y)).im = (Psi e 1 y - e.tipLog s).arg + m * (2 * π) := by
    intro y₁ hy₁
    have c1 : ContinuousAt (fun y => (Psi e 1 y).re) y₁ := Complex.continuous_re.continuousAt.comp (hP.continuousAt (H_open.mem_nhds hy₁))
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (H_open.mem_nhds hy₁) (c1 (Ioi_mem_nhds (show (Psi e 1 y₁).re - 1 < (Psi e 1 y₁).re by linarith))))
    obtain ⟨S, hS⟩ := eventually_atBot.1 ((he.line.lo.eventually (eventually_lt_atBot ((Psi e 1 y₁).re - 1))).and (eventually_le_atBot 1))
    have hre : ∀ x ∈ Iic S ×ˢ ball y₁ r, 0 < (Psi e 1 x.2 - e.tipLog x.1).re := fun x hx => by
      have a1 := (hS x.1 hx.1).1
      have a2 : (Psi e 1 y₁).re - 1 < (Psi e 1 x.2).re := (hb hx.2).2
      simp only [Function.comp_apply] at a1
      rw [Complex.sub_re]; linarith
    obtain ⟨m, hm⟩ := arg_const (S := Iic S ×ˢ ball y₁ r) ((convex_Iic S).prod (convex_ball y₁ r)).isPreconnected
      (x := fun x => (ℓ x).im) (y := fun x => (Psi e 1 x.2 - e.tipLog x.1).arg) (z := fun x => Psi e 1 x.2 - e.tipLog x.1)
      (Complex.continuous_im.comp_continuousOn (h1.mono fun x hx => ⟨mem_univ _, (hb hx.2).1⟩))
      (fun x hx => ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ × ℂ => Psi e 1 x.2 - e.tipLog x.1) (Complex.continuousAt_arg (Or.inl (hre x hx)))
        (((hP.comp (f := fun x : ℝ × ℂ => x.2) continuous_snd.continuousOn fun x hx => (hb hx.2).1).sub (he.cont.comp continuous_fst).continuousOn) x hx))
      (fun x hx => h3 x.1 (hS x.1 hx.1).2 x.2 (hb hx.2).1)
      (fun x hx => argOf_principal fun h0 => by have := hre x hx; rw [h0] at this; simp at this)
    exact ⟨m, by filter_upwards [ball_mem_nhds y₁ hr] with y hy using (eventually_le_atBot S).mono fun s hs => hm (s, y) ⟨hs, hy⟩⟩
  have uniq : ∀ y : ℂ, ∀ m n : ℤ, (∀ᶠ s in atBot, (ℓ (s, y)).im = (Psi e 1 y - e.tipLog s).arg + m * (2 * π)) →
      (∀ᶠ s in atBot, (ℓ (s, y)).im = (Psi e 1 y - e.tipLog s).arg + n * (2 * π)) → m = n := fun y m n h h' => by
    obtain ⟨s, a, b⟩ := (h.and h').exists
    have : (m : ℝ) = n := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  choose! m hm using loc
  have hc : ContinuousOn m H := fun y₁ hy₁ => by
    refine (tendsto_const_nhds.congr' ?_ : Tendsto m (𝓝[H] y₁) (𝓝 (m y₁)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hm y₁ hy₁), self_mem_nhdsWithin] with y hy hyH
    exact uniq y _ _ hy (hm y hyH).self_of_nhds
  refine ⟨ℓ, m I, h1, h3, fun y hy => ?_⟩
  rw [convex_H.isPreconnected.constant hc (show I ∈ H from by change 0 < I.im; simp) hy]
  exact (hm y hy).self_of_nhds

theorem I_mul_diff (a b : ℂ) : -I * a - -I * b = -I * (a - b) := by ring

/-- The argument of the secants, from those of `gl` and from the cover map. -/
theorem quot_arg (he : Fine e) {y v : ℂ} (hv : v ≠ y) (hp : (y, v) ∈ Tp e 1) {x : ℝ} (hx : ArgOf x (-I * y - -I * v)) :
    ArgOf (x + (Lam e 1 (y, v) + π / 2)) (Psi e 1 y - Psi e 1 v) := by
  have h1 := (Lam_spec he.gen 1).arg _ hp
  simp only at h1
  rw [dslope_of_ne _ hv, slope_def_field] at h1
  have h2 : ArgOf (π / 2) I := by simpa using argOf_principal Complex.I_ne_zero
  have h3 := argOf_product hx (argOf_product h1 h2)
  have h4 : v - y ≠ 0 := sub_ne_zero.2 hv
  convert h3 using 1
  field_simp
  linear_combination (Psi e 1 y - Psi e 1 v) * (v - y) * (1 + I ^ 2) * 0 + (Psi e 1 v - Psi e 1 y) * (y - v) * (Complex.I_sq)

/-- **A point and its image have the same side, up to a fixed number of turns.** -/
theorem side_const (he : Fine e) : ∃ N : ℤ, ∀ y ∈ H, ∀ j j' : ℤ, LineArg e.tipLog (Psi e 1 y) j → LineArg (gl e) (-I * y) j' → j = j' + N := by
  obtain ⟨ℓ, m, h1, h2, h3⟩ := exists_start he
  have hpi := Real.pi_pos
  have hL := Lam_spec he.gen 1
  set x₀ : ℂ := ((-e.U 1 : ℝ) : ℂ) with hx₀
  have hv0 := vis_tip he.gen he.ne 1
  have hP0 := Psi_tip e 1
  have hT0 : ∀ y ∈ H, (y, x₀) ∈ Tp e 1 := fun y hy => Or.inr ⟨vis_of_pos he.gen 1 hy, hv0, by
    simp only; rw [hP0]; exact off_stub he hy le_rfl⟩
  have hre0 : ∀ y ∈ H, 0 < (-I * y - -I * x₀).re := fun y hy => by
    have : (0 : ℝ) < y.im := hy
    simpa [hx₀] using this
  obtain ⟨n, hn⟩ := arg_const convex_H.isPreconnected (x := fun y => (ℓ (1, y)).im) (y := fun y => (-I * y - -I * x₀).arg + (Lam e 1 (y, x₀) + π / 2))
    (z := fun y => Psi e 1 y - Psi e 1 x₀)
    (Complex.continuous_im.comp_continuousOn (h1.comp (f := fun y : ℂ => ((1 : ℝ), y)) (by fun_prop) fun y hy => ⟨mem_univ _, hy⟩))
    ((ContinuousOn.add (fun y hy => ContinuousAt.comp_continuousWithinAt (f := fun y : ℂ => -I * y - -I * x₀)
      (Complex.continuousAt_arg (Or.inl (hre0 y hy))) (by fun_prop))
      ((hL.cont.comp (f := fun y : ℂ => (y, x₀)) (by fun_prop) hT0).add continuousOn_const)))
    (fun y hy => by rw [hP0]; exact h2 1 le_rfl y hy)
    (fun y hy => quot_arg he (fun h => by have h5 : (0 : ℝ) < y.im := hy; rw [← h, hx₀, Complex.ofReal_im] at h5; exact lt_irrefl _ h5) (hT0 y hy)
      (argOf_principal fun h0 => by have := hre0 y hy; rw [h0] at this; simp at this))
  refine ⟨n - m, fun y hy j j' ⟨α, a1, a2, a3, a4⟩ ⟨β, b1, b2, b3, b4⟩ => ?_⟩
  have hyi : (0 : ℝ) < y.im := hy
  -- on the stub
  obtain ⟨k₁, hk₁⟩ := arg_const (isPreconnected_Iic (a := (1 : ℝ))) a1.continuousOn (y := fun s => (ℓ (s, y)).im)
    (Complex.continuous_im.comp_continuousOn (h1.comp (f := fun s : ℝ => (s, y)) (by fun_prop) fun s _ => ⟨mem_univ _, hy⟩))
    (fun s _ => a2 s) (fun s hs => h2 s hs y hy)
  have e1 : (k₁ : ℝ) = -m := by
    obtain ⟨s, ⟨c1, c2⟩, c3⟩ := ((a3.and (h3 y hy)).and (eventually_le_atBot 1)).exists
    have := hk₁ s c3
    nlinarith
  have hreg : ∀ s ≤ 1, 0 < (-I * y - gl e s).re := fun s hs => by rw [gl_low he hs]; simp; linarith
  obtain ⟨k₂, hk₂⟩ := arg_const (isPreconnected_Iic (a := (1 : ℝ))) b1.continuousOn (y := fun s => (-I * y - gl e s).arg)
    (fun s hs => ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ => -I * y - gl e s) (Complex.continuousAt_arg (Or.inl (hreg s hs)))
      (continuous_const.sub (gl_cont he)).continuousWithinAt)
    (fun s _ => b2 s) (fun s hs => argOf_principal fun h0 => by have := hreg s hs; rw [h0] at this; simp at this)
  have e2 : (k₂ : ℝ) = 0 := by
    obtain ⟨s, c1, c3⟩ := (b3.and (eventually_le_atBot 1)).exists
    have := hk₂ s c3
    nlinarith
  -- after the stub
  have hT : ∀ s ∈ Ici (1 : ℝ), (y, om e 1 (aft s)) ∈ Tp e 1 ∧ om e 1 (aft s) ≠ y := fun s hs => by
    have h5 : Psi e 1 y ≠ Psi e 1 (om e 1 (aft s)) := by
      rw [Psi_om he.gen he.ne, aft_of hs]; exact sub_ne_zero.1 (a2 s).1
    exact ⟨Or.inr ⟨vis_of_pos he.gen 1 hy, vis_om he.gen he.ne 1 _, h5⟩, fun h0 => h5 (by rw [h0])⟩
  obtain ⟨k, hk⟩ := arg_const (isPreconnected_Ici (a := (1 : ℝ))) a1.continuousOn (y := fun s => β s + (Lam e 1 (y, om e 1 (aft s)) + π / 2))
    (b1.continuousOn.add ((hL.cont.comp (f := fun s : ℝ => (y, om e 1 (aft s))) (continuous_const.prodMk ((om_cont he.gen 1).comp aft_cont)).continuousOn
      fun s hs => (hT s hs).1).add continuousOn_const))
    (fun s _ => a2 s) (fun s hs => by
      have h5 := quot_arg he (hT s hs).2 (hT s hs).1 (x := β s) (by rw [← gl_high hs]; exact b2 s)
      rwa [Psi_om he.gen he.ne, aft_of hs] at h5)
  have e3 : k = j - j' := by
    obtain ⟨R, hR⟩ := hL.norm y (vis_of_pos he.gen 1 hy)
    have t1 := he.line.hi.eventually (eventually_gt_atTop (Psi e 1 y).re)
    have t2 := (gl_line he).hi.eventually (eventually_gt_atTop (max R y.im))
    obtain ⟨s, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := (((a4.and b4).and t1).and t2).and (eventually_ge_atTop 1) |>.exists
    have h5 := hk s c5
    simp only [Function.comp_apply] at c3 c4
    have g1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (e.tipLog s - Psi e 1 y).re by rw [Complex.sub_re]; linarith)))
    have c6 : gl e s = -I * om e 1 (aft s) := gl_high c5
    have c7 : (om e 1 (aft s)).im = (gl e s).re := by rw [c6]; simp
    have g2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (gl e s - -I * y).re by
      rw [Complex.sub_re]; have := (le_max_right R y.im).trans_lt c4; simp; linarith)))
    have g3 := abs_lt.1 (hR (om e 1 (aft s)) (by rw [c7]; exact ((le_max_left _ _).trans_lt c4).le))
    rw [c1, c2] at h5
    unfold fullTurn at h5
    have g4 : |((k - (j - j') : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt]
      constructor
      · nlinarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]
      · nlinarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]
    have g5 := Int.abs_lt_one_iff.1 (by exact_mod_cast g4 : |k - (j - j')| < 1)
    omega
  have f1 := hk₁ 1 self_mem_Iic
  have f2 := hk₂ 1 self_mem_Iic
  have f3 := hk 1 self_mem_Ici
  have f4 := hn y hy
  rw [show gl e 1 = -I * x₀ by rw [gl_low he le_rfl]; simp [hx₀]] at f2
  rw [show om e 1 (aft 1) = x₀ by rw [aft_zero le_rfl, om_zero he.gen]] at f3
  have f5 : (k : ℝ) = n - m := by rw [e1] at f1; rw [e2] at f2; nlinarith
  have f6 : k = n - m := by exact_mod_cast f5
  omega

end IGBlueprint.Lib.N79_1Fcv
