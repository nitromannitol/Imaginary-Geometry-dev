import IGBlueprint.Lib.N53_3FinRlF

/-!
# Node 53.3: the change of coordinates at a point of the flank

`flank_germ`: near each point of the open flank the change of coordinates is a real conformal germ `κ`, and the arguments of the flank and of the target differ by
the principal argument of `κ'` and exactly one turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Fk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Ba IGBlueprint.Lib.N53_3Fin.Ch
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N48_2Fin (Fc Ac)
open IGBlueprint.Lib.N53_2Fin (CCut Om Cell Fl lo up psi)
open IGBlueprint.Lib.N40_4Fin (LineP)
open IGBlueprint.Lib.N59_2Fin (RH)

variable {U : Window} {s : ℝ} {f : SphereMap} {c : ThinCut} {G : HGraph} {T : Set ℂ} {l h : ℝ} {a : ℝ → ℝ} {σ₁ τ₁ β : ℝ}

theorem hb_convex (x R : ℝ) : Convex ℝ (ball (x : ℂ) R ∩ H) := (convex_ball _ _).inter convex_H

/-- The argument near a free point of the flank. -/
theorem free_arg (hv : N53_1Fin.valid G c) (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) (hb : LineP (wallLines c.p c.d).2) {x : ℝ}
    (hx : x ∈ Ioo (c.newEdge .left) (c.newEdge .right)) (hf : Fl c.l c.cut x ∉ range (up c)) {κ : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hκ : RH κ x R)
    (hd : 0 < (deriv κ x).re) (hG : ∀ z ∈ ball (x : ℂ) R, 0 ≤ z.im → gb f s c a z = κ z) :
    ∀ᶠ z in 𝓝[H] (x : ℂ), thG (thE f s) (thF c.l c.cut) (gb f s c a) z = -(2 * π) + (deriv κ z).arg := by
  obtain ⟨hA, S, hS, hS0⟩ := turn_two hv C t hb ⟨hx.1.le, hx.2⟩ hf
  have hI : ∀ w ∈ Ioc x (c.newEdge .right), w ∈ Icc (c.newEdge .left) (c.newEdge .right) := fun w hw => ⟨(hx.1.trans hw.1).le, hw.2⟩
  have hM := gb_mid C t (Ioo_subset_Icc_self hx)
  have := real_sec hA hS (I := Ioc x (c.newEdge .right)) (convex_Ioc _ _) (by simp) ⟨hx.2, le_rfl⟩
    (by rw [closure_Ioc hx.2.ne]; exact ⟨le_rfl, hx.2.le⟩)
    ((gb_cont C t).mono (by
      rintro z (hz | ⟨w, hw, rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨w, hI w hw, rfl⟩))
    (fun w _ => by rw [gb_R]; simp)
    (fun w hw e => by
      rw [gb_R, gb_R] at e
      exact hw.1.ne' (t.bd.mono.injOn (hI w hw) (Ioo_subset_Icc_self hx) (Complex.ofReal_injective e)))
    (fun w _ z hz e => by rw [gb_R] at e; exact real_notMem _ (e ▸ hM.maps hz)) hR hκ hd hG
  rwa [hS0] at this

/-- The change of coordinates at a point of the flank. -/
structure Fg (f : SphereMap) (s : ℝ) (c : ThinCut) (a : ℝ → ℝ) (κ : ℂ → ℂ) (x R : ℝ) : Prop where
  pos : 0 < R
  rh : RH κ x R
  up : ∀ z ∈ ball (x : ℂ) R ∩ H, 0 < (κ z).im
  low : ∀ z ∈ ball (x : ℂ) R, z.im < 0 → (κ z).im < 0
  inj : InjOn κ (ball (x : ℂ) R)
  re : ∀ z ∈ ball (x : ℂ) R, 0 < (deriv κ z).re
  val : ∀ z ∈ ball (x : ℂ) R, 0 ≤ z.im → gb f s c a z = κ z
  arg : ∀ z ∈ ball (x : ℂ) R ∩ H, thF c.l c.cut z = thE f s (κ z) + (deriv κ z).arg - 2 * π

theorem flank_germ (hv : N53_1Fin.valid G c) (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) (hb : LineP (wallLines c.p c.d).2) {x : ℝ}
    (hx : x ∈ Ioo (c.newEdge .left) (c.newEdge .right)) : ∃ κ R, Fg f s c a κ x R := by
  have hM := gb_mid C t (Ioo_subset_Icc_self hx)
  obtain ⟨R₀, hR₀, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
  have hbx : ∀ {r y : ℝ}, (y : ℂ) ∈ ball (x : ℂ) r → y ∈ ball x r := fun {r y} hy => by
    rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at hy
  obtain ⟨κ, R, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := germ_at (G := gb f s c a) hR₀ ((gb_cont C t).mono (by
      rintro z ⟨hz, h0⟩
      rcases (show 0 ≤ z.im from h0).eq_or_lt with h | h
      · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
        exact Or.inr ⟨z.re, Ioo_subset_Icc_self (hsub (hbx (by rw [← e]; exact hz))), e.symm⟩
      · exact Or.inl h)) (hM.diff.mono inter_subset_right) (hM.inj.mono inter_subset_right) (fun z hz => hM.maps hz.2) (fun y _ => by rw [gb_R]; simp)
  obtain ⟨δ, hδ, hδR, hre⟩ : ∃ δ > 0, δ ≤ R ∧ ∀ z ∈ ball (x : ℂ) δ, 0 < (deriv κ z).re := by
    have k1 : ContinuousAt (fun z => (deriv κ z).re) x := Complex.continuous_re.continuousAt.comp
      ((h3.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h1)))
    obtain ⟨δ, hδ, k3⟩ := Metric.eventually_nhds_iff_ball.1 (k1.eventually (lt_mem_nhds h7))
    exact ⟨min δ R, lt_min hδ h1, min_le_right _ _, fun z hz => k3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hs := ball_subset_ball (x := (x : ℂ)) hδR
  -- a free point
  have hlt : x - δ < x + δ := by linarith
  have hIs : Ioo (x - δ) (x + δ) ⊆ Ioo (c.newEdge .left) (c.newEdge .right) := by rw [← Real.ball_eq_Ioo]; exact (ball_subset_ball (hδR.trans h2)).trans hsub
  have hcl := closure_mono hIs
  rw [closure_Ioo hlt.ne, closure_Ioo C.flank.lt.ne] at hcl
  obtain ⟨y, hy, hyH⟩ := flank_free C.cut hlt (hcl (left_mem_Icc.2 hlt.le)).1 (hcl (right_mem_Icc.2 hlt.le)).2
  have hyf : Fl c.l c.cut y ∉ range (up c) := by
    rintro ⟨q, e⟩
    exact (N29_5Fin.range_notMem_sides C.raw.hP q).2 (e ▸ (off_wall C hv hyH).2)
  have hyb : (y : ℂ) ∈ ball (x : ℂ) δ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball _ hyb
  have k1 := free_arg hv C t hb (hIs hy) hyf hr ⟨h3.diff.mono (hrs.trans hs), fun q hq => h3.real q (hs (hrs hq))⟩ (hre _ hyb)
    (fun z hz h0 => h9 z (hs (hrs hz)) h0)
  have := N29_3R.neBot y
  have k0 : ∀ᶠ z in 𝓝[H] (y : ℂ), z ∈ ball (x : ℂ) δ := mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyb)
  have k0' : ∀ᶠ z in 𝓝[H] (y : ℂ), z ∈ H := self_mem_nhdsWithin
  obtain ⟨z₁, k2, k3, k4⟩ := (k1.and (k0.and k0')).exists
  -- everywhere
  have hA := (turn_two hv C t hb ⟨(hIs hy).1.le, (hIs hy).2⟩ hyf).1
  have hdc : ContinuousOn (fun z => thG (thE f s) (thF c.l c.cut) (gb f s c a) z - (deriv κ z).arg) (ball (x : ℂ) δ ∩ H) := by
    refine (hA.lift.1.mono inter_subset_right).sub fun z hz => ?_
    have m1 : ContinuousAt (deriv κ) z := (h3.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (hs hz.1))
    exact ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre z hz.1)))).comp m1).continuousWithinAt
  have hint : ∀ z ∈ ball (x : ℂ) δ ∩ H, ∃ n : ℤ, thG (thE f s) (thF c.l c.cut) (gb f s c a) z - (deriv κ z).arg = n * fullTurn := fun z hz => by
    have m1 := hA.lift.2 z hz.2
    have m2 : deriv (gb f s c a) z = deriv κ z := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_ball.mem_nhds (hs hz.1), isOpen_H.mem_nhds hz.2] with w hw hw' using h9 w hw (le_of_lt hw')
    rw [m2] at m1
    exact N27_1Fin.argOf_diff m1 (N27_4Fin.argOf_arg m1.1)
  refine ⟨κ, δ, hδ, ⟨h3.diff.mono hs, fun q hq => h3.real q (hs hq)⟩, fun z hz => h4 z ⟨hs hz.1, hz.2⟩, fun z hz => h5 z (hs hz), h6.mono hs, hre, fun z hz => h9 z (hs hz), fun z hz => ?_⟩
  have k5 := N29_1.connected_turn_constant (hb_convex x δ).isPreconnected hdc hint hz (⟨k3, k4⟩ : z₁ ∈ ball (x : ℂ) δ ∩ H)
  have k6 : thF c.l c.cut z - thE f s (gb f s c a z) - (deriv κ z).arg = thG (thE f s) (thF c.l c.cut) (gb f s c a) z₁ - (deriv κ z₁).arg := k5
  rw [k2, h9 z (hs hz.1) (le_of_lt hz.2)] at k6
  linarith

end IGBlueprint.Lib.N53_3Fin.Fk
