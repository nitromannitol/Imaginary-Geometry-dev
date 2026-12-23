import IGBlueprint.Lib.N72_6FinWlkJnt
import IGBlueprint.Lib.N47_2FinLawEsc

/-!
# Node 72.7, `AbvTurn`: the angles of a lifted chart

`Cov F θ`: a map of the half-plane at a bounded distance from the identity, whose derivative tends to `1` at `i ∞`, with the argument `θ` of the derivative
which tends to `0` there. `jfar`: the joint lift of its increments also tends to `0`. `kap`: the argument of `-1/F s - -1/F w`; `kap_far`: its limit at `i ∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_ne dd_nz dd_cont dd_same up_sub conv_H conv_Hbar)
open IGBlueprint.Lib.N47_2FinLaw (near ar0 ar0_argOf ar0_mem ar0_cont argMul argDiv argInv)
open QuantumZipper (Hbar)

/-- **A lifted chart.** -/
structure Cov (F : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  plate : Plate F θ
  near : ∃ C, 0 ≤ C ∧ ∀ z ∈ Hbar, ‖F z - z‖ ≤ C
  flat : ∃ R, 0 ≤ R ∧ ∀ w : ℂ, R < w.im → ‖deriv F w - 1‖ ≤ 1 / 2
  small : ∃ R, ∀ w : ℂ, R < w.im → |θ w| < 1

theorem re_pos {d : ℂ} (h : ‖d - 1‖ < 1) : 0 < d.re := by
  have h1 := (Complex.abs_re_le_norm (d - 1)).trans_lt h
  rw [Complex.sub_re, Complex.one_re] at h1
  linarith [(abs_lt.1 h1).1]

theorem arg_one {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ d : ℂ, ‖d - 1‖ < δ → 0 < d.re ∧ |d.arg| < ε := by
  have h1 : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun d hd => ⟨re_pos (hd.trans_le (min_le_right _ _)), ?_⟩⟩
  have := h2 (x := d) (by rw [dist_eq_norm]; exact hd.trans_le (min_le_left _ _))
  rwa [Real.dist_eq, Complex.arg_one, sub_zero] at this

variable {F : ℂ → ℂ} {θ : ℂ → ℝ} {J : ℂ → ℂ → ℝ}

/-- Far apart the quotient is close to one. -/
theorem dd_far {C : ℝ} (hC : ∀ z ∈ Hbar, ‖F z - z‖ ≤ C) {z w : ℂ} (hz : z ∈ Hbar) (hw : w ∈ Hbar) (h : z.im < w.im) :
    ‖dd F z w - 1‖ ≤ 2 * C / (w.im - z.im) := by
  have hne : w - z ≠ 0 := fun e => by
    have := congrArg Complex.im e
    rw [Complex.sub_im, Complex.zero_im] at this; linarith
  have h1 : dd F z w - 1 = ((F w - w) - (F z - z)) / (w - z) := by
    rw [dd_ne (sub_ne_zero.1 hne).symm, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
  have h2 : w.im - z.im ≤ ‖w - z‖ := by rw [← Complex.sub_im]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h3 : ‖(F w - w) - (F z - z)‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [hC z hz, hC w hw])
  have h0 : 0 < w.im - z.im := sub_pos.2 h
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z hz)
  rw [h1, norm_div]
  exact div_le_div₀ (by linarith) h3 h0 h2

/-- High up the quotient is close to one. -/
theorem dd_high (h : Plate F θ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ w : ℂ, R < w.im → ‖deriv F w - 1‖ ≤ 1 / 2) {z w : ℂ} (hz : R < z.im) (hw : R < w.im) :
    ‖dd F z w - 1‖ ≤ 1 / 2 := by
  by_cases e : z = w
  · rw [e, dd_same]; exact hR w hw
  have hc : Convex ℝ {z : ℂ | R < z.im} := convex_halfSpace_im_gt R
  have hd : ∀ u ∈ {z : ℂ | R < z.im}, HasDerivWithinAt (fun u => F u - u) (deriv F u - 1) {z : ℂ | R < z.im} u := fun u hu =>
    (((h.hol.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds (show 0 < u.im from hR0.trans_lt hu))).hasDerivAt).sub (hasDerivAt_id u)).hasDerivWithinAt
  have h1 := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun u hu => hR u hu) hz hw
  have hne : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm e)
  have h2 : dd F z w - 1 = ((F w - w) - (F z - z)) / (w - z) := by
    rw [dd_ne e, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
  rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]; exact h1

/-- **The joint lift at `i ∞`.** -/
theorem jfar (h : Cov F θ) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H)) (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w))
    (j3 : ∀ w ∈ H, J w w = θ w) {z : ℂ} (hz : z ∈ Hbar) {ε : ℝ} (hε : 0 < ε) : ∃ R, 0 ≤ R ∧ ∀ w : ℂ, R < w.im → |J z w| < ε := by
  obtain ⟨C, hC0, hC⟩ := h.near
  obtain ⟨R, hR0, hR⟩ := h.flat
  obtain ⟨R', hR'⟩ := h.small
  have hpi := Real.pi_gt_three
  -- the high part
  set B : Set (ℂ × ℂ) := {z : ℂ | R < z.im} ×ˢ {z : ℂ | R < z.im} with hB
  have hBs : B ⊆ Hbar ×ˢ H := fun p hp => ⟨(hR0.trans_lt hp.1).le, show 0 < p.2.im from hR0.trans_lt hp.2⟩
  have hBc : IsPreconnected B := ((convex_halfSpace_im_gt R).prod (convex_halfSpace_im_gt R)).isPreconnected
  set u : ℂ := ((max R R' + 1 : ℝ) : ℂ) * Complex.I with hu
  have hui : u.im = max R R' + 1 := by rw [hu, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hu1 : R < u.im := by rw [hui]; linarith [le_max_left R R']
  have hu2 : R' < u.im := by rw [hui]; linarith [le_max_right R R']
  have b1 : ∀ p ∈ B, J p.1 p.2 = (dd F p.1 p.2).arg := near hBc (j1.mono hBs) ((dd_cont h.plate).mono hBs)
    (fun p hp => j2 _ (hBs hp).1 _ (hBs hp).2) (fun p hp => re_pos ((dd_high h.plate hR0 hR hp.1 hp.2).trans_lt (by norm_num)))
    (x₀ := (u, u)) ⟨hu1, hu1⟩ (by
      show |J u u| < _
      rw [j3 u (show 0 < u.im from hR0.trans_lt hu1)]; linarith [hR' u hu2])
  -- the far part
  set A : Set (ℂ × ℂ) := {p | 0 ≤ p.1.im ∧ 4 * C + 1 < p.2.im - p.1.im} with hA
  have hAs : A ⊆ Hbar ×ˢ H := fun p hp => ⟨hp.1, show 0 < p.2.im by linarith [hp.1, hp.2]⟩
  have hAc : IsPreconnected A := by
    refine Convex.isPreconnected ?_
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · show 0 ≤ (a • p.1 + b • q.1).im
      simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)
    · show 4 * C + 1 < (a • p.2 + b • q.2).im - (a • p.1 + b • q.1).im
      simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      have h1 := hp.2
      have h2 := hq.2
      rcases ha.eq_or_lt with h0 | h0
      · have : b = 1 := by linarith
        rw [← h0, this]; linarith
      · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left h2.le hb]
  have dA : ∀ p ∈ A, ‖dd F p.1 p.2 - 1‖ < 1 := fun p hp => by
    have h1 : 0 < p.2.im - p.1.im := by linarith [hp.2]
    refine (dd_far hC (hAs hp).1 (up_sub (hAs hp).2) (sub_pos.1 h1)).trans_lt ?_
    rw [div_lt_one h1]; linarith [hp.2]
  set w₀ : ℂ := ((max R R' + 1 + (4 * C + 2) : ℝ) : ℂ) * Complex.I with hw₀
  have hwi : w₀.im = max R R' + 1 + (4 * C + 2) := by rw [hw₀, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have a1 : ∀ p ∈ A, J p.1 p.2 = (dd F p.1 p.2).arg := near hAc (j1.mono hAs) ((dd_cont h.plate).mono hAs)
    (fun p hp => j2 _ (hAs hp).1 _ (hAs hp).2) (fun p hp => re_pos (dA p hp))
    (x₀ := (u, w₀)) ⟨(hR0.trans_lt hu1).le, by show _ < w₀.im - u.im; rw [hui, hwi]; linarith⟩ (by
      show |J u w₀| < _
      have hw : R < w₀.im := by rw [hwi]; linarith [le_max_left R R']
      rw [b1 (u, w₀) ⟨hu1, hw⟩]
      have h1 := re_pos ((dd_high h.plate hR0 hR hu1 hw).trans_lt (by norm_num))
      have h2 : |(dd F u w₀).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)
      show |(dd F u w₀).arg| < _
      linarith)
  -- the limit
  obtain ⟨δ, hδ, h1⟩ := arg_one hε
  have hz0 : 0 ≤ z.im := hz
  refine ⟨z.im + (4 * C + 1) + 2 * C / δ, by positivity, fun w hw => ?_⟩
  have h2 : 0 ≤ 2 * C / δ := by positivity
  have h3 : (z, w) ∈ A := ⟨hz, by show _ < w.im - z.im; linarith⟩
  rw [a1 (z, w) h3]
  refine (h1 _ ((dd_far hC hz (up_sub (hAs h3).2) (by linarith)).trans_lt ?_)).2
  have h4 : 0 < w.im - z.im := by linarith
  rw [div_lt_iff₀ h4]
  have h5 : 2 * C / δ < w.im - z.im := by linarith
  rw [div_lt_iff₀ hδ] at h5; linarith

/-- The arguments of two near points high up. -/
theorem ar_near {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) : ∃ R, 0 ≤ R ∧ ∀ u v : ℂ, R < u.im → 0 < v.im → ‖v - u‖ ≤ C → |ar0 v - ar0 u| < ε := by
  obtain ⟨δ, hδ, h1⟩ := arg_one hε
  refine ⟨C / δ, by positivity, fun u v hu hv h => ?_⟩
  have hu0 : 0 < u.im := lt_of_le_of_lt (by positivity) hu
  have u0 : u ≠ 0 := fun e => by rw [e] at hu0; exact lt_irrefl _ hu0
  have v0 : v ≠ 0 := fun e => by rw [e] at hv; exact lt_irrefl _ hv
  have h2 : ‖v / u - 1‖ < δ := by
    rw [show v / u - 1 = (v - u) / u by field_simp, norm_div, div_lt_iff₀ (norm_pos_iff.2 u0)]
    have h3 : u.im ≤ ‖u‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    rw [div_lt_iff₀ hδ] at hu
    nlinarith
  obtain ⟨h4, h5⟩ := h1 _ h2
  have h6 := argDiv (ar0_argOf v0) (ar0_argOf u0)
  have h7 : ar0 v - ar0 u = (v / u).arg := N29_1.arg_close_eq h6 (N27_1Fin.argOf_arg h6.1) (by
    have hp := Real.pi_pos
    have h8 : |(v / u).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h4)
    have h9 := abs_lt.1 h8
    have m1 := ar0_mem hv.le
    have m2 := ar0_mem hu0.le
    unfold fullTurn
    rw [abs_lt]; constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, h9.1, h9.2])
  rw [h7]; exact h5

/-! ### The argument of the increments of `-1/F` -/

theorem arg_neg {x : ℝ} {w : ℂ} (h : ArgOf x w) : ArgOf (x + π) (-w) := by
  have h1 := argMul h (N27_1Fin.argOf_arg (w := -1) (neg_ne_zero.2 one_ne_zero))
  rwa [Complex.arg_neg_one, mul_neg_one] at h1

/-- The argument of `-1/F s - -1/F w`. -/
def kap (F : ℂ → ℂ) (J : ℂ → ℂ → ℝ) (s w : ℂ) : ℝ := J s w - ar0 (F s) - ar0 (F w) + ar0 (w - s) + π

theorem kap_lift (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w)) {s w : ℂ} (hs : s ∈ Hbar) (hw : w ∈ H) (hsw : s ≠ w)
    (h1 : F s ≠ 0) (h2 : F w ≠ 0) : ArgOf (kap F J s w) (-(F s)⁻¹ - -(F w)⁻¹) := by
  have e1 := argMul (argDiv (argDiv (j2 s hs w hw) (ar0_argOf h1)) (ar0_argOf h2)) (ar0_argOf (sub_ne_zero.2 hsw.symm))
  have e2 := arg_neg e1
  unfold kap
  convert e2 using 1
  rw [dd_ne hsw]
  have := sub_ne_zero.2 hsw.symm
  field_simp; ring

theorem inv_arg {v : ℂ} (hv : 0 < v.im) : ArgOf (π - ar0 v) (-(v)⁻¹) := by
  have v0 : v ≠ 0 := fun e => by rw [e] at hv; exact lt_irrefl _ hv
  have := arg_neg (argInv (ar0_argOf v0))
  rwa [show -ar0 v + π = π - ar0 v by ring] at this

/-- **The limit at `i ∞`.** -/
theorem kap_far (h : Cov F θ) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H)) (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w))
    (j3 : ∀ w ∈ H, J w w = θ w) {s : ℂ} (hs : s ∈ Hbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, 0 ≤ R ∧ ∀ w : ℂ, R < w.im → |kap F J s w - (π - ar0 (F s))| < ε := by
  obtain ⟨C, hC0, hC⟩ := h.near
  obtain ⟨R₁, h1, r1⟩ := jfar h j1 j2 j3 hs (half_pos hε)
  obtain ⟨R₂, h2, r2⟩ := ar_near (C := C + ‖s‖) (by positivity) (half_pos hε)
  have hs0 : 0 ≤ s.im := hs
  refine ⟨R₁ + R₂ + s.im, by positivity, fun w hw => ?_⟩
  have hw0 : w ∈ H := show 0 < w.im by linarith
  have a1 := r1 w (by linarith)
  have a2 := r2 (w - s) (F w) (by rw [Complex.sub_im]; linarith) (h.plate.up hw0) (by
    rw [show F w - (w - s) = (F w - w) + s by ring]
    exact (norm_add_le _ _).trans (by linarith [hC w (up_sub hw0)]))
  have e : kap F J s w - (π - ar0 (F s)) = J s w - (ar0 (F w) - ar0 (w - s)) := by unfold kap; ring
  rw [e]
  rw [abs_lt] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end IGBlueprint.Lib.N72_7Fin.Abt
