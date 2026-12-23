import IGBlueprint.Lib.N50_2FinGbf
import IGBlueprint.Lib.N62_8FinBkRead
import IGBlueprint.Lib.N67_1FinOpn
import IGBlueprint.Lib.N7_3FinFld
import IGBlueprint.Lib.N59_2FinCovA

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the multiple of the period from boundary values

`bv_int`: one field is the other in a coordinate which is real near `x`, and both have the same boundary value there. Then the argument in the change
of coordinates vanishes at `x`. `cov_lim`: the argument of the cover vanishes at the real points outside `[-1,1]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (cl_iff isOpen_H convex_H)
open IGBlueprint.Lib.N59_2Fin (RH LocalRead Germ exists_germ transfer_aux points_half boundaryValue_unique isOpen_uh)
open IGBlueprint.Lib.N62_8Fin (local_read bv_restrict win_le hWin_pts)

theorem plate_id : IGBlueprint.Lib.N27_4Fin.Plate (fun z => z) (fun _ => 0) where
  cont := continuousOn_id
  hol := differentiableOn_id
  inj := injOn_id _
  up := fun _ h => h
  far := (tendsto_norm_cobounded_atTop (E := ℂ)).mono_left inf_le_left
  lift := ⟨continuousOn_const, fun z _ => by
    have h : deriv (fun z : ℂ => z) z = 1 := (hasDerivAt_id z).deriv
    rw [h]
    exact ⟨one_ne_zero, by unfold cis; simp⟩⟩

/-- **The argument vanishes where the boundary values agree.** -/
theorem bv_int {m : ℂ → ℂ} {A : ℂ → ℝ} {χ v x r : ℝ} {h h' : HField} (hχ : χ ≠ 0) (e : h' = coordField hWin m A χ h) (hi : InjOn m H)
    (hm : MapsTo m H H) (hA : Lift H m A) {G : ℂ → ℂ} (hr : 0 < r) (hG : RH G x r) (hGe : ∀ z ∈ ball (x : ℂ) r ∩ H, G z = m z)
    (hGl : ∀ z ∈ ball (x : ℂ) r, z.im < 0 → (G z).im < 0) (hGre : ∀ z ∈ ball (x : ℂ) r, 0 < (deriv G z).re) {I J : Set ℝ}
    (hI : IsOpen I) (hxI : x ∈ I) (hJ : IsOpen J) (hxJ : (G x).re ∈ J) (hb : boundaryValue h J v) (hb' : boundaryValue h' I v) :
    Tendsto A (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨Ψ, r', ρ, hr', hrr, g⟩ := exists_germ hr hG hGl hGre
  have hρ : 0 < ρ := (dist_nonneg).trans_lt (mem_ball.1 (g.maps (mem_ball_self hr')))
  have hbs : ball (x : ℂ) r' ⊆ ball (x : ℂ) r := ball_subset_ball hrr
  set q : ℝ := (G x).re with hq
  -- the multiple of the period
  have hUc : IsPreconnected (ball (x : ℂ) r' ∩ H) := ((convex_ball _ _).inter convex_H).isPreconnected
  have hUo : IsOpen (ball (x : ℂ) r' ∩ H) := isOpen_ball.inter isOpen_H
  have hderiv : ∀ z ∈ ball (x : ℂ) r' ∩ H, deriv G z = deriv m z := fun z hz =>
    (EqOn.eventuallyEq_of_mem (fun w hw => hGe w ⟨hbs hw.1, hw.2⟩) (hUo.mem_nhds hz)).deriv_eq
  have hac := N59_2Fin.continuousOn_arg_deriv g.rhG g.re
  have hint : ∀ z ∈ ball (x : ℂ) r' ∩ H, ∃ j : ℤ, A z - Complex.arg (deriv G z) = j * fullTurn := fun z hz => by
    have k1 := hA.2 z hz.2
    rw [← hderiv z hz] at k1
    exact N27_1Fin.argOf_diff k1 (N25_6Fin.argOf_arg k1.1)
  have hmid : ((x : ℂ) + (r' / 2 : ℝ) * Complex.I) ∈ ball (x : ℂ) r' ∩ H := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · show 0 < ((x : ℂ) + (r' / 2 : ℝ) * Complex.I).im
      simp; linarith
  obtain ⟨n, hn⟩ := hint _ hmid
  have hcon : ∀ z ∈ ball (x : ℂ) r' ∩ H, A z = Complex.arg (deriv G z) + n * (2 * π) := fun z hz => by
    have k := N29_1.connected_turn_constant hUc ((hA.1.mono inter_subset_right).sub (hac.mono inter_subset_left)) hint hz hmid
    have k' : A z - Complex.arg (deriv G z) = n * (2 * π) := k.trans hn
    linarith
  -- the scales
  obtain ⟨ε₁, hε₁, hJ1⟩ := Metric.isOpen_iff.1 hJ q hxJ
  set ε' := min ε₁ (ρ / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε₁ (by linarith)
  have hGc : ContinuousAt G x := hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hGx : G x = (q : ℂ) := g.val
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.continuousAt_iff.1 hGc ε' hε'0
  obtain ⟨ε₃, hε₃, hI1⟩ := Metric.isOpen_iff.1 hI x hxI
  set ε := min r' (min ε₂ ε₃) with hε
  have hε0 : 0 < ε := lt_min hr' (lt_min hε₂ hε₃)
  have hball : ∀ {y c δ : ℝ}, y ∈ Ioo (c - δ) (c + δ) → y ∈ ball c δ := fun {y c δ} hy => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have L₁ := local_read plate_id (χ := χ) (q := q) (ε := ε') (h := h) (J := J) (v := v) (by rw [N67_1Fin.self_field]; exact hb)
    fun y hy => hJ1 (ball_subset_ball (min_le_left _ _) (hball hy))
  obtain ⟨t1, t2, t3, t4⟩ := transfer_aux L₁ g (ε := ε) (min_le_left _ _) ((min_le_right _ _).trans_lt (by linarith)) (fun z hz => by
      rw [mem_ball, ← hGx]; exact h2 ((mem_ball.1 hz).trans_le ((min_le_right _ _).trans (min_le_left _ _)))) n (F' := m) (L' := A)
    (fun z hz => (hGe z ⟨hbs (ball_subset_ball (min_le_left _ _) hz.1), hz.2⟩).symm)
    (fun z hz => by rw [zero_add]; exact hcon z ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩)
  have h5 := t4 Side.right
  set U := win (ball (x : ℂ) ε ∩ H) with hU
  have hUp : points U = _ := points_half x ε
  have h7 : restrictField U h' = coordField U m A χ h := by
    rw [e]
    exact N21_2.restrictField_pullAdd (win_le x ε) (by
      rw [hWin_pts]
      exact fun z hz => (differentiableAt_of_deriv_ne_zero (hA.2 z hz).1).differentiableWithinAt) (by rw [hWin_pts]; exact hi)
      (by rw [hWin_pts]; exact hm) (by rw [hWin_pts]; exact continuousOn_const.mul hA.1) h
  have hset : ∀ y : ℝ, Side.right.sign * (y - x) ∈ Ioo 0 ε → y ∈ Ioo (x - ε) (x + ε) := fun y hy => by
    simp only [Side.sign] at hy; constructor <;> linarith [hy.1, hy.2]
  have h6 := bv_restrict (win_le x ε) (I := {y | Side.right.sign * (y - x) ∈ Ioo 0 ε}) hUp hb' (fun y hy =>
    hI1 (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hball (hset y hy)))) hset
  rw [h7] at h6
  have hop : IsOpen {y : ℝ | Side.right.sign * (y - x) ∈ Ioo 0 ε} :=
    isOpen_Ioo.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have h8 := boundaryValue_unique hop ⟨x + ε / 2, by
    show Side.right.sign * (x + ε / 2 - x) ∈ Ioo 0 ε
    simp only [Side.sign]; constructor <;> linarith⟩ h6 h5
  have h9 : (n : ℝ) * (2 * π) = 0 := by
    have : χ * (n * (2 * π)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hχ
  have hx' : (x : ℂ) ∈ ball (x : ℂ) r' := mem_ball_self hr'
  have h10 := (hac.continuousAt (isOpen_ball.mem_nhds hx')).tendsto
  rw [N59_2Fin.arg_deriv_real g.rhG g.re x hx'] at h10
  refine (h10.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx')] with z hz hz'
  rw [hcon z ⟨hz', hz⟩, h9, add_zero]

/-! ### The argument of the cover at real points -/

theorem cov_neg {z : ℂ} (hz : z ∈ H) : coverArgument (-(starRingEnd ℂ) z) = -coverArgument z := by
  have h0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0:ℝ) hz
  have hz' : 0 < z.im := hz
  have h1 : coverTurn (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (coverTurn z) := by
    unfold coverTurn
    rw [map_div₀, map_neg, Complex.conj_I, neg_neg, div_neg, neg_div]
    rw [neg_neg]
  have h2 : (-(starRingEnd ℂ) z).arg = π - z.arg := by
    have h3 : ((starRingEnd ℂ) z).arg = -z.arg := by
      rw [Complex.arg_conj, ite_eq_right]
      intro e
      exact absurd (Complex.arg_lt_pi_iff.2 (Or.inr hz'.ne')) (by rw [e]; exact lt_irrefl _)
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rw [Complex.conj_im]; linarith), h3]; ring
  have h4 : (1 - Complex.exp (coverTurn (-(starRingEnd ℂ) z))).arg = -(1 - Complex.exp (coverTurn z)).arg := by
    have h5 : 1 - Complex.exp (coverTurn (-(starRingEnd ℂ) z)) = (starRingEnd ℂ) (1 - Complex.exp (coverTurn z)) := by
      rw [h1, map_sub, map_one, Complex.exp_conj]
    rw [h5, Complex.arg_conj, ite_eq_right]
    intro e
    have h6 := N59_2Fin.re_one_sub_pos (N59_2Fin.norm_ec_lt hz')
    have h7 := Complex.arg_eq_pi_iff.1 e
    exact absurd h7.1 (not_lt.2 h6.le)
  unfold coverArgument
  rw [h2, h4, h1, Complex.conj_im]; ring

/-- **The argument of the cover vanishes at the real points outside `[-1,1]`.** -/
theorem cov_lim {s : Side} {v : ℝ} (hv : 1 < s.sign * v) : Tendsto coverArgument (𝓝[H] (v : ℂ)) (𝓝 0) := by
  cases s
  · have hv' : 1 < -v := by have : 1 < (-1:ℝ) * v := hv; linarith
    have h1 := N59_2Fin.tendsto_coverArgument hv'
    have h2 : Tendsto (fun z : ℂ => -(starRingEnd ℂ) z) (𝓝 (v : ℂ)) (𝓝 ((-v : ℝ) : ℂ)) := by
      have h3 : Continuous fun z : ℂ => -(starRingEnd ℂ) z := Complex.continuous_conj.neg
      have := h3.tendsto (v : ℂ)
      rwa [Complex.conj_ofReal, ← Complex.ofReal_neg] at this
    have h4 := ((h1.comp h2).neg).mono_left (nhdsWithin_le_nhds (s := H))
    rw [neg_zero] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    show -coverArgument (-(starRingEnd ℂ) z) = _
    rw [cov_neg hz, neg_neg]
  · have hv' : 1 < v := by have : 1 < (1:ℝ) * v := hv; linarith
    exact (N59_2Fin.tendsto_coverArgument hv').mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N50_2Fin
