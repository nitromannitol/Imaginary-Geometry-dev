import IGBlueprint.Lib.N53_3FinRlH

/-!
# Node 53.3: the heights on the flank, seen from the target

`to_target`: the height at a point of the flank passes to the coordinate of the target; the turn of the argument lowers it by one period.
`fl_left`, `fl_right`: the heights at the two new sides of the cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Fk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Ba IGBlueprint.Lib.N53_3Fin.Ch
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt)
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N53_2Fin (CCut Om Cell Fl lo up lift_psi)
open IGBlueprint.Lib.N46_3Fin.RdX (Et)
open IGBlueprint.Lib.N40_4Fin (LineP)
open IGBlueprint.Lib.N59_2Fin (RH)

variable {U : Window} {s : ℝ} {f : SphereMap} {c : ThinCut} {G : HGraph} {T : Set ℂ} {l h : ℝ} {a : ℝ → ℝ} {σ₁ τ₁ β : ℝ} {F : PlaneField}

/-- The inverse of a real conformal germ. -/
theorem inv_germ {κ : ℂ → ℂ} {x R y : ℝ} (hR : 0 < R) (hκ : RH κ x R) (hup : ∀ z ∈ ball (x : ℂ) R ∩ H, 0 < (κ z).im)
    (hlo : ∀ z ∈ ball (x : ℂ) R, z.im < 0 → (κ z).im < 0) (hre : ∀ z ∈ ball (x : ℂ) R, 0 < (deriv κ z).re) (hy : κ x = y) :
    ∃ Ψ r, 0 < r ∧ RH Ψ y r ∧ (∀ w ∈ ball (y : ℂ) r, Ψ w ∈ ball (x : ℂ) R ∧ κ (Ψ w) = w) ∧ (∀ w ∈ ball (y : ℂ) r ∩ H, 0 < (Ψ w).im) ∧
      (∀ w ∈ ball (y : ℂ) r, w.im < 0 → (Ψ w).im < 0) ∧ 0 < (deriv Ψ y).re ∧ Ψ y = x := by
  obtain ⟨Ψ, r₁, ρ, hr₁, hr₁R, g⟩ := N59_2Fin.exists_germ (G := κ) (p := x) hR hκ hlo hre
  rw [hy, Complex.ofReal_re] at g
  have hρ : 0 < ρ := dist_nonneg.trans_lt (mem_ball.1 (g.maps (mem_ball_self hr₁)))
  have hx1 : Ψ y = x := by have := g.left x (mem_ball_self hr₁); rwa [hy] at this
  have hc : ContinuousAt Ψ y := g.rhΨ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  obtain ⟨r, hr, h1⟩ : ∃ r > 0, ∀ w ∈ ball (y : ℂ) r, Ψ w ∈ ball (x : ℂ) r₁ := by
    have := hc.tendsto
    rw [hx1] at this
    exact Metric.eventually_nhds_iff_ball.1 (this.eventually (ball_mem_nhds _ hr₁))
  have hs : ball (y : ℂ) (min r ρ) ⊆ ball (y : ℂ) ρ := ball_subset_ball (min_le_right _ _)
  have h2 : ∀ w ∈ ball (y : ℂ) (min r ρ), Ψ w ∈ ball (x : ℂ) r₁ := fun w hw => h1 w (ball_subset_ball (min_le_left _ _) hw)
  have h3 : ∀ w ∈ ball (y : ℂ) (min r ρ), κ (Ψ w) = w := fun w hw => g.right (hs hw) (h2 w hw)
  have hsR := ball_subset_ball (x := (x : ℂ)) hr₁R
  have hreal : ∀ w ∈ ball (y : ℂ) (min r ρ), (Ψ w).im = 0 → w.im = 0 := fun w hw h0 => by
    have e : Ψ w = ((Ψ w).re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have := hκ.real (Ψ w).re (by rw [← e]; exact hsR (h2 w hw))
    rwa [← e, h3 w hw] at this
  refine ⟨Ψ, min r ρ, lt_min hr hρ, ⟨g.rhΨ.diff.mono hs, fun t ht => g.rhΨ.real t (hs ht)⟩, fun w hw => ⟨hsR (h2 w hw), h3 w hw⟩, fun w hw => ?_, fun w hw h0 => ?_, ?_, hx1⟩
  · have h0 : 0 < w.im := hw.2
    rcases lt_trichotomy (Ψ w).im 0 with h4 | h4 | h4
    · have := hlo _ (hsR (h2 w hw.1)) h4
      rw [h3 w hw.1] at this; linarith
    · linarith [hreal w hw.1 h4]
    · exact h4
  · rcases lt_trichotomy (Ψ w).im 0 with h4 | h4 | h4
    · exact h4
    · linarith [hreal w hw h4]
    · have := hup _ ⟨hsR (h2 w hw), h4⟩
      rw [h3 w hw] at this; linarith
  · have hxR : (x : ℂ) ∈ ball (x : ℂ) R := mem_ball_self hR
    have k1 : HasDerivAt κ (deriv κ x) (Ψ y) := by rw [hx1]; exact (hκ.diff.differentiableAt (isOpen_ball.mem_nhds hxR)).hasDerivAt
    have k2 : HasDerivAt Ψ (deriv Ψ y) y := (g.rhΨ.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).hasDerivAt
    have k3 := k1.comp (y : ℂ) k2
    have k4 : deriv κ x * deriv Ψ y = 1 := by
      refine k3.unique ((hasDerivAt_id (y : ℂ)).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (lt_min hr hρ))] with w hw using h3 w hw
    have k5 := hκ.deriv.real x hxR
    have k6 := hre x hxR
    have k7 := congrArg Complex.re k4
    rw [Complex.mul_re, k5, zero_mul, sub_zero, Complex.one_re] at k7
    exact pos_of_mul_pos_of_pos_left' k6 (by rw [k7]; exact one_pos)
where
  pos_of_mul_pos_of_pos_left' {u v : ℝ} (hu : 0 < u) (h : 0 < u * v) : 0 < v := (mul_pos_iff_of_pos_left hu).1 h

/-- **The height at a point of the flank in the coordinate of the target.** -/
theorem to_target (hv : N53_1Fin.valid G c) (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) (hb : LineP (wallLines c.p c.d).2) {x v : ℝ}
    (hx : x ∈ Ioo (c.newEdge .left) (c.newEdge .right)) (hR : RdAt F (Complex.exp ∘ Fl c.l c.cut) (Et c.p (thF c.l c.cut) (Fl c.l c.cut)) x v) :
    RdAt F (Complex.exp ∘ lift f s) (Et c.p (thE f s) (lift f s)) (a x) (v - 2 * π * c.p.σ) := by
  obtain ⟨κ, R, g⟩ := flank_germ hv C t hb hx
  have hy : κ x = (a x : ℝ) := by rw [← g.val x (mem_ball_self g.pos) (by simp), gb_R]
  obtain ⟨Ψ, r, h1, h2, h3, h4, h5, h6, h7⟩ := inv_germ g.pos g.rh g.up g.low g.re hy
  have hkc : ContinuousOn (fun w => (deriv κ (Ψ w)).arg) (ball ((a x : ℝ) : ℂ) r) := fun w hw => by
    have m1 : ContinuousAt (deriv κ) (Ψ w) := (g.rh.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (h3 w hw).1)
    have m2 : ContinuousAt Ψ w := h2.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)
    have m3 : ContinuousAt Complex.arg (deriv κ (Ψ w)) := Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (g.re _ (h3 w hw).1)))
    exact (ContinuousAt.comp (g := Complex.arg) (f := fun w => deriv κ (Ψ w)) m3 (ContinuousAt.comp (g := deriv κ) (f := Ψ) m1 m2)).continuousWithinAt
  have hg := hR.germ (x := a x) (κ := Ψ) (R := r) (γ := fun w => c.p.σ * ((deriv κ (Ψ w)).arg - 2 * π)) (c := -(2 * π * c.p.σ)) h1 h2 h4 h5 h6 h7
    ((continuousOn_const.mul (hkc.sub continuousOn_const)).mono inter_subset_left) (fun q hq => by
      have e : Ψ q = ((Ψ q).re : ℂ) := Complex.ext (by simp) (by simp [h2.real q hq])
      have k1 := g.rh.deriv.real (Ψ q).re (by rw [← e]; exact (h3 q hq).1)
      rw [← e] at k1
      rw [Complex.arg_eq_zero_iff.2 ⟨(g.re _ (h3 q hq).1).le, k1⟩]; ring)
  rw [← sub_eq_add_neg] at hg
  have hE : ∀ w ∈ ball ((a x : ℝ) : ℂ) r ∩ H, lift f s w = Fl c.l c.cut (Ψ w) := fun w hw => by
    obtain ⟨k1, k2⟩ := h3 w hw.1
    have k3 : Ψ w ∈ H := h4 w hw
    have k4 := g.val _ k1 (le_of_lt k3)
    rw [gb_H k3, k2] at k4
    have k5 := lift_psi t.ch (C.flank.dom _ k3)
    rwa [k4] at k5
  refine hg.congr h1 (fun w hw => ?_) fun w hw => ?_
  · show Complex.exp (lift f s w) = Complex.exp (Fl c.l c.cut (Ψ w)); rw [hE w hw]
  · obtain ⟨k1, k2⟩ := h3 w hw.1
    have k5 := g.arg _ ⟨k1, h4 w hw⟩
    rw [k2] at k5
    unfold N46_3Fin.RdX.Et
    dsimp only
    rw [hE w hw, k5]; ring

theorem fl_inj (C : Cell c U T l h) : InjOn (Complex.exp ∘ Fl c.l c.cut) H := by
  have hi := N40_4Fin.gap_injOn (a := (wallLines c.p c.d).1) (c := (wallLines c.p c.d).2) C.raw.hA C.raw.AP C.raw.PB
  exact hi.comp C.flank.inj fun z hz => ⟨C.flank.up z hz, C.flank.down z hz⟩

theorem lens_inj (hv : N53_1Fin.valid G c) (C : Cell c U T l h) : InjOn c.l.project H := by
  have hi := N40_4Fin.gap_injOn (a := (wallLines c.p c.d).1) (c := (wallLines c.p c.d).2) C.raw.hA C.raw.AP C.raw.PB
  have := (N40_4Fin.project_conf hv.1.1 hi).2.1
  exact this

/-- The critical heights in terms of the dual parameter. -/
theorem lam_shift {K : ℝ} {p : Seed} (hK : narrow K) (hp : p.sector K) : lam K = lam p.q - π / 2 * p.σ ∧ chi K = -chi p.q := by
  obtain ⟨h0, -, -, h1, h2, -⟩ := ext_const hK hp
  have h3 : lam K = π / Real.sqrt K := rfl
  have h4 : chi K = 2 / Real.sqrt K - Real.sqrt K / 2 := rfl
  have h5 : chi p.q = p.σ := rfl
  constructor
  · rw [h1, h2, h3]; field_simp; ring
  · rw [h5, h2, h4]; ring

/-- **The heights at the two new sides, seen from the target.** -/
theorem fl_left (hK : narrow c.K) (hp : c.p.sector c.K) (hv : N53_1Fin.valid G c) (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β)
    (hb : LineP (wallLines c.p c.d).2) (hS : Sides c.K (c.l.signedGap c.p c.h) c.cut (N53_2Fin.driver c)) {x : ℝ}
    (hx : x ∈ Ioo (c.newEdge .left) (N53_2Fin.driver c)) :
    RdAt c.h (Complex.exp ∘ lift f s) (Et c.p (thE f s) (lift f s)) (a x) (lam c.p.q - 5 * π / 2 * c.p.σ) := by
  obtain ⟨h1, h2⟩ := lam_shift hK hp
  have h3 : c.cut.endImage .left = c.newEdge .left := rfl
  have := to_target hv C t hb ⟨hx.1, hx.2.trans_le C.cut.drv.2⟩ (rd_of_moved (w := N53_2Fin.driver c) (u₀ := c.newEdge .left) (u₁ := N53_2Fin.driver c) hv.1.1.1 (lens_inj hv C) C.cut h2 (fl_inj C)
    (by rw [sub_self]; exact hS.1) hx)
  convert this using 1
  rw [h1]; ring

theorem fl_right (hK : narrow c.K) (hp : c.p.sector c.K) (hv : N53_1Fin.valid G c) (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β)
    (hb : LineP (wallLines c.p c.d).2) (hS : Sides c.K (c.l.signedGap c.p c.h) c.cut (N53_2Fin.driver c)) {x : ℝ}
    (hx : x ∈ Ioo (N53_2Fin.driver c) (c.newEdge .right)) :
    RdAt c.h (Complex.exp ∘ lift f s) (Et c.p (thE f s) (lift f s)) (a x) (-lam c.p.q - 3 * π / 2 * c.p.σ) := by
  obtain ⟨h1, h2⟩ := lam_shift hK hp
  have := to_target hv C t hb ⟨C.cut.drv.1.trans_lt hx.1, hx.2⟩ (rd_of_moved (w := N53_2Fin.driver c) (u₀ := N53_2Fin.driver c) (u₁ := c.newEdge .right) hv.1.1.1 (lens_inj hv C) C.cut h2 (fl_inj C)
    (by rw [sub_self]; exact hS.2) hx)
  convert this using 1
  rw [h1]; ring

end IGBlueprint.Lib.N53_3Fin.Fk
