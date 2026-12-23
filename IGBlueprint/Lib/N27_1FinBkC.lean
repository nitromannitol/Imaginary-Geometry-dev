import IGBlueprint.Lib.N27_1FinIdxB

/-!
# Node 27.1: the orientation of a chart at the bank

`orient`: let `ψ` be a map of the half disc which is real and strictly monotone on the real axis, stays on one
side of the real axis inside, and has a continuous symmetric argument of its divided differences. If it is
increasing on the real axis the half disc goes to the upper half-plane, if it is decreasing to the lower one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The half disc with its real points. -/
def hdk (r : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ < r}

theorem half_hdk {r : ℝ} {w : ℂ} (h : w ∈ halfDisk r) : w ∈ hdk r :=
  ⟨(show 0 < w.im from h.1).le, mem_ball_zero_iff.1 h.2⟩

theorem real_hdk {r x : ℝ} (h : x ∈ Ioo (-r) r) : (x : ℂ) ∈ hdk r :=
  ⟨by simp, by rw [Complex.norm_real]; exact abs_lt.2 h⟩

theorem convex_hdk (r : ℝ) : Convex ℝ (hdk r) := by
  have : hdk r = {w : ℂ | 0 ≤ w.im} ∩ ball 0 r := by ext w; simp [hdk]
  rw [this]
  exact (convex_halfSpace_im_ge 0).inter (convex_ball _ _)

variable {r : ℝ} {ψ : ℂ → ℂ} {Θ : ℂ → ℂ → ℝ}

/-- Two arguments of one number along a path differ by a constant. -/
theorem lift_const {S : Set ℝ} (hS : IsPreconnected S) {a b : ℝ → ℝ} {w : ℝ → ℂ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (ea : ∀ x ∈ S, ArgOf (a x) (w x)) (eb : ∀ x ∈ S, ArgOf (b x) (w x)) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) : a x - b x = a y - b y := by
  obtain ⟨n, hn⟩ := argOf_diff (ea x hx) (eb x hx)
  have hfull : ∀ v, cis (v + n * fullTurn) = cis v := fun v => by
    unfold cis fullTurn
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩
  have := lift_unique (b := fun t => b t + n * fullTurn) hS ha (hb.add continuousOn_const) ea
    (fun t ht => ⟨(eb t ht).1, by rw [hfull]; exact (eb t ht).2⟩) hx (by linarith) y hy
  linarith

theorem orient_aux (hr : 0 < r) (hc : ContinuousOn ψ (hdk r))
    (hΘ : ContinuousOn (Function.uncurry Θ) {p | p.1 ∈ hdk r ∧ p.2 ∈ hdk r ∧ p.1 ≠ p.2})
    (ha : ∀ z ∈ hdk r, ∀ w ∈ hdk r, z ≠ w → ArgOf (Θ z w) ((ψ w - ψ z) / (w - z)))
    (hs : ∀ z ∈ hdk r, ∀ w ∈ hdk r, z ≠ w → Θ z w = Θ w z)
    (hreal : ∀ x ∈ Ioo (-r) r, (ψ (x : ℂ)).im = 0) (hside : ∀ w ∈ halfDisk r, (ψ w).im < 0)
    (hm : StrictMonoOn (fun x : ℝ => (ψ (x : ℂ)).re) (Ioo (-r) r)) : False := by
  have m0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have m1 : (r / 2 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have m2 : (-(r / 2) : ℝ) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have n0 := real_hdk m0
  -- the half circle
  let c : ℝ → ℂ := fun t => ((r / 2 : ℝ) : ℂ) * cexp ((π * t : ℝ) * I)
  have hcc : Continuous c := by fun_prop
  have hcn : ∀ t, ‖c t‖ = r / 2 := fun t => by
    simp only [c]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      mul_one]
  have hcim : ∀ t, (c t).im = r / 2 * Real.sin (π * t) := fun t => by
    simp only [c]
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hsin : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (π * t) := fun t ht =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1) (by nlinarith [Real.pi_pos, ht.2])
  have hcm : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ hdk r := fun t ht =>
    ⟨by rw [hcim]; exact mul_nonneg (by linarith) (hsin t ht), by rw [hcn]; linarith⟩
  have hc0 : ∀ t, c t ≠ 0 := fun t h => by have := hcn t; rw [h, norm_zero] at this; linarith
  have e0 : c 0 = ((r / 2 : ℝ) : ℂ) := by simp [c]
  have e1 : c 1 = ((-(r / 2) : ℝ) : ℂ) := by simp [c, Complex.exp_pi_mul_I]
  -- the increment of ψ along the half circle
  let g : ℝ → ℂ := fun t => ψ (c t) - ψ ((0 : ℝ) : ℂ)
  have him : ∀ t ∈ Icc (0 : ℝ) 1, (g t).im ≤ 0 ∧ ((g t).im = 0 → g t ≠ 0) := fun t ht => by
    have e : (g t).im = (ψ (c t)).im := by simp only [g, Complex.sub_im, hreal 0 m0, sub_zero]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h] at e ⊢
      rw [e0, hreal _ m1] at e
      refine ⟨e.le, fun _ h' => ?_⟩
      have := hm m0 m1 (by linarith)
      have h2 := congrArg Complex.re h'
      simp only [g, e0, Complex.sub_re, Complex.zero_re] at h2 this
      linarith
    · rcases ht.2.eq_or_lt with h' | h'
      · rw [h'] at e ⊢
        rw [e1, hreal _ m2] at e
        refine ⟨e.le, fun _ h' => ?_⟩
        have := hm m2 m0 (by linarith)
        have h2 := congrArg Complex.re h'
        simp only [g, e1, Complex.sub_re, Complex.zero_re] at h2 this
        linarith
      · have h3 : 0 < (c t).im := by
          rw [hcim]
          exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h)
            (by nlinarith [Real.pi_pos]))
        have h4 := hside (c t) ⟨h3, mem_ball_zero_iff.2 (by rw [hcn]; linarith)⟩
        rw [e]
        exact ⟨h4.le, fun h5 => (h4.ne h5).elim⟩
  have hgc : ContinuousOn g (Icc 0 1) :=
    (hc.comp hcc.continuousOn hcm).sub continuousOn_const
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, g t * I ∈ Complex.slitPlane := fun t ht => by
    obtain ⟨h1, h2⟩ := him t ht
    rw [Complex.mem_slitPlane_iff]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, add_zero]
    rcases h1.lt_or_eq with h3 | h3
    · left; linarith
    · right; exact fun h4 => h2 h3 (Complex.ext h4 h3)
  let β : ℝ → ℝ := fun t => (g t * I).arg - π / 2 - π * t
  have hβc : ContinuousOn β (Icc 0 1) :=
    ((Complex.continuousOn_arg.comp (hgc.mul continuousOn_const) hslit).sub continuousOn_const).sub (by fun_prop)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht h => by
    have := hslit t ht; rw [h, zero_mul] at this; simp at this
  have hβa : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (β t) ((ψ (c t) - ψ ((0 : ℝ) : ℂ)) / (c t - ((0 : ℝ) : ℂ))) := fun t ht => by
    have h1 : ArgOf ((g t * I).arg) (g t * I) := argOf_arg (mul_ne_zero (hne t ht) I_ne_zero)
    have h2 : ArgOf (π / 2) I := by
      refine ⟨I_ne_zero, ?_⟩
      unfold cis
      rw [Complex.norm_I]; push_cast; rw [Complex.exp_pi_div_two_mul_I]; simp
    have h3 : ArgOf (π * t) (c t) := by
      refine ⟨hc0 t, ?_⟩
      rw [hcn]; rfl
    have h4 := argOf_div (argOf_div h1 h2 I_ne_zero) h3 (hc0 t)
    rw [mul_div_cancel_right₀ _ I_ne_zero] at h4
    rw [show c t - ((0 : ℝ) : ℂ) = c t by simp]
    exact h4
  have hAc : ContinuousOn (fun t => Θ ((0 : ℝ) : ℂ) (c t)) (Icc 0 1) :=
    hΘ.comp (f := fun t => (((0 : ℝ) : ℂ), c t)) (by fun_prop) fun t ht =>
      ⟨n0, hcm t ht, by simpa using (hc0 t).symm⟩
  have k1 := lift_const isPreconnected_Icc hAc hβc
    (fun t ht => ha _ n0 _ (hcm t ht) (by simpa using (hc0 t).symm)) hβa
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have b0 : β 0 = 0 := by
    have h1 : g 0 * I = (((ψ ((r / 2 : ℝ) : ℂ)).re - (ψ ((0 : ℝ) : ℂ)).re : ℝ) : ℂ) * I := by
      congr 1
      exact Complex.ext (by simp [g, e0]) (by simp only [g, e0, Complex.sub_im, hreal _ m0, hreal _ m1]; simp)
    have h2 := hm m0 m1 (by linarith)
    simp only [β]
    rw [h1, Complex.arg_real_mul _ (by simpa using h2), Complex.arg_I]; ring
  have b1 : β 1 = -(2 * π) := by
    have h1 : g 1 * I = (((ψ ((0 : ℝ) : ℂ)).re - (ψ ((-(r / 2) : ℝ) : ℂ)).re : ℝ) : ℂ) * -I := by
      have : g 1 = -(((ψ ((0 : ℝ) : ℂ)).re - (ψ ((-(r / 2) : ℝ) : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext (by simp [g, e1]) (by simp only [g, e1, Complex.sub_im, hreal _ m0, hreal _ m2]; simp)
      rw [this]; ring
    have h2 := hm m2 m0 (by linarith)
    simp only [β]
    rw [h1, Complex.arg_real_mul _ (by simpa using h2), Complex.arg_neg_I]; ring
  -- real pairs
  let p : ℝ → ℂ × ℂ := fun t => (((-(r / 2) * t : ℝ) : ℂ), ((r / 2 * (1 - t) : ℝ) : ℂ))
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, (-(r / 2) * t ∈ Ioo (-r) r) ∧ (r / 2 * (1 - t) ∈ Ioo (-r) r) := fun t ht => by
    obtain ⟨h1, h2⟩ := ht
    constructor <;> constructor <;> nlinarith
  have hpne : ∀ t : ℝ, ((-(r / 2) * t : ℝ) : ℂ) ≠ ((r / 2 * (1 - t) : ℝ) : ℂ) := fun t h => by
    have := Complex.ofReal_injective h; nlinarith
  have hPc : ContinuousOn (fun t => Function.uncurry Θ (p t)) (Icc 0 1) :=
    hΘ.comp (f := p) (by fun_prop) fun t ht =>
      ⟨real_hdk (hp t ht).1, real_hdk (hp t ht).2, hpne t⟩
  have k2 := lift_const (b := fun _ => 0) isPreconnected_Icc hPc continuousOn_const
    (fun t ht => ha _ (real_hdk (hp t ht).1) _ (real_hdk (hp t ht).2) (hpne t))
    (fun t ht => by
      have h1 := hm (hp t ht).1 (hp t ht).2 (by nlinarith)
      have h2 : (ψ ((r / 2 * (1 - t) : ℝ) : ℂ) - ψ ((-(r / 2) * t : ℝ) : ℂ)) /
          (((r / 2 * (1 - t) : ℝ) : ℂ) - ((-(r / 2) * t : ℝ) : ℂ)) =
          ((((ψ ((r / 2 * (1 - t) : ℝ) : ℂ)).re - (ψ ((-(r / 2) * t : ℝ) : ℂ)).re) / (r / 2) : ℝ) : ℂ) := by
        rw [show ((r / 2 * (1 - t) : ℝ) : ℂ) - ((-(r / 2) * t : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) by push_cast; ring]
        refine Eq.trans ?_ (Complex.ofReal_div _ _).symm
        refine congrArg (· / ((r / 2 : ℝ) : ℂ)) ?_
        exact Complex.ext (by rw [Complex.sub_re, Complex.ofReal_re]) (by
          rw [Complex.sub_im, hreal _ (hp t ht).1, hreal _ (hp t ht).2, Complex.ofReal_im, sub_zero])
      rw [h2]
      have h3 : 0 < ((ψ ((r / 2 * (1 - t) : ℝ) : ℂ)).re - (ψ ((-(r / 2) * t : ℝ) : ℂ)).re) / (r / 2) :=
        div_pos (by simpa using h1) (by linarith)
      refine ⟨by exact_mod_cast h3.ne', ?_⟩
      unfold cis
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3]; simp)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have q0 : Function.uncurry Θ (p 0) = Θ ((0 : ℝ) : ℂ) ((r / 2 : ℝ) : ℂ) := by simp [p]
  have q1 : Function.uncurry Θ (p 1) = Θ ((-(r / 2) : ℝ) : ℂ) ((0 : ℝ) : ℂ) := by simp [p]
  have k3 := hs _ (real_hdk m2) _ n0 (by
    intro h; have := Complex.ofReal_injective h; linarith)
  simp only [q0, q1] at k2
  simp only [e0, e1, b0, b1] at k1
  have := Real.pi_pos
  linarith

/-- **The orientation.** -/
theorem orient (hr : 0 < r) (hc : ContinuousOn ψ (hdk r))
    (hΘ : ContinuousOn (Function.uncurry Θ) {p | p.1 ∈ hdk r ∧ p.2 ∈ hdk r ∧ p.1 ≠ p.2})
    (ha : ∀ z ∈ hdk r, ∀ w ∈ hdk r, z ≠ w → ArgOf (Θ z w) ((ψ w - ψ z) / (w - z)))
    (hs : ∀ z ∈ hdk r, ∀ w ∈ hdk r, z ≠ w → Θ z w = Θ w z)
    (hreal : ∀ x ∈ Ioo (-r) r, (ψ (x : ℂ)).im = 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ w ∈ halfDisk r, 0 < σ * (ψ w).im) {d : Side}
    (hm : d.select (StrictMonoOn (fun x : ℝ => (ψ (x : ℂ)).re) (Ioo (-r) r))
      (StrictAntiOn (fun x : ℝ => (ψ (x : ℂ)).re) (Ioo (-r) r))) :
    ∀ w ∈ halfDisk r, d.sign * (ψ w).im < 0 := by
  intro w hw
  have h0 := hside w hw
  cases d
  · simp only [Side.select, ite_true] at hm
    simp only [Side.sign]
    rcases hσ with rfl | rfl
    · linarith
    · exact (orient_aux hr hc hΘ ha hs hreal (fun w hw => by have := hside w hw; linarith) hm).elim
  · simp only [Side.select, reduceCtorEq, ite_false] at hm
    simp only [Side.sign]
    rcases hσ with rfl | rfl
    · refine (orient_aux (ψ := fun w => -ψ w) (Θ := fun z w => Θ z w + π) hr hc.neg (hΘ.add continuousOn_const) ?_
        (fun z hz w hw h => by rw [hs z hz w hw h]) (fun x hx => by simp [hreal x hx])
        (fun w hw => by have := hside w hw; simp only [Complex.neg_im]; linarith)
        (fun x hx y hy hxy => by have := hm hx hy hxy; simpa using this)).elim
      intro z hz w hw h
      obtain ⟨h1, h2⟩ := ha z hz w hw h
      have h3 : (-ψ w - -ψ z) / (w - z) = -((ψ w - ψ z) / (w - z)) := by ring
      rw [h3]
      refine ⟨neg_ne_zero.2 h1, ?_⟩
      rw [norm_neg]
      nth_rewrite 1 [h2]
      unfold cis
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    · linarith

end IGBlueprint.Lib.N27_1Fin
