import IGBlueprint.Lib.N57_2FinSec
import IGBlueprint.Lib.N45_1FinBound

/-!
# `ChartStep`: the argument of the derivative of the inverse radial map at a real arc

`dp_edge`: where the lifted inverse map `ph` is real near the real point `y` and continues to a univalent map with positive derivative at `y`, the
argument `dp` of its derivative tends to 0 at `y`. The secants from `y` have the argument `arg (ph w - ph y) - arg (w - y)`, which is in `(-π, π)`.
`log_edge`: the same for the two logarithms at the time `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Cha

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog radialCoverLog_spec)
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N47_2FinLaw (near argMul argInv argDiv isOpen_H convex_H)
open IGBlueprint.Lib.N57_2Fin

variable {W : Angle} {T : ℝ≥0}

theorem arg_up {z : ℂ} (h : 0 < z.im) : 0 < z.arg ∧ z.arg < π := by
  refine ⟨(Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun e => ?_, (Complex.arg_le_pi z).lt_of_ne fun e => ?_⟩
  · exact h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  · exact h.ne' (Complex.arg_eq_pi_iff.1 e).2

/-- **The argument of the derivative vanishes at a real arc.** -/
theorem dp_edge (hA : AllGen W) {y ρ : ℝ} (hρ : 0 < ρ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball (y : ℂ) ρ))
    (hE : ∀ z ∈ ball (y : ℂ) ρ, 0 ≤ z.im → G z = ph W T z) (hr : (ph W T y).im = 0) (hp : 0 < (deriv G y).re) (hi : (deriv G y).im = 0) :
    Tendsto (dp W T) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  obtain ⟨S, s1, s2, s3, R, s4⟩ := exists_sig hA (T := T)
  have hyb : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  -- pairs with the first point `y`
  have hEy : ∀ w ∈ H, ((y : ℂ), w) ∈ Ep W T := fun w hw => by
    have hw' : 0 < w.im := hw
    refine ⟨by simp, hw'.le, Or.inr ⟨fun e => ?_, fun e => ?_⟩⟩
    · have e' : (y : ℂ) = w := e
      rw [← e'] at hw'; simp at hw'
    · have e' : ph W T y = ph W T w := e
      have := ph_pos hA (T := T) hw'
      rw [← e', hr] at this; exact lt_irrefl _ this
  have hq : ∀ w ∈ H, dslope (ph W T) y w = (ph W T w - ph W T y) / (w - y) := fun w hw => by
    have hne : w ≠ (y : ℂ) := fun e => by
      have hw' : 0 < w.im := hw
      rw [e] at hw'; simp at hw'
    rw [dslope_of_ne _ hne, slope_def_field]
  have i1 : ∀ w ∈ H, 0 < (ph W T w - ph W T y).im := fun w hw => by
    rw [Complex.sub_im, hr, sub_zero]; exact ph_pos hA hw
  have i2 : ∀ w ∈ H, 0 < (w - y).im := fun w hw => by
    have hw' : 0 < w.im := hw
    simpa using hw'
  have key : ∀ w ∈ H, S (y, w) = (ph W T w - ph W T y).arg - (w - y).arg := by
    have hc : ContinuousOn (fun w => S (y, w) - ((ph W T w - ph W T y).arg - (w - y).arg)) H := by
      refine (s1.comp (by fun_prop) fun w hw => hEy w hw).sub (ContinuousOn.sub (fun w hw => ?_) fun w hw => ?_)
      · exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun w => ph W T w - ph W T y)
          (Complex.continuousAt_arg (Or.inr (i1 w hw).ne')) ((((ph_diff hA).continuousOn) w hw).sub_const _)
      · exact (ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => w - y)
          (Complex.continuousAt_arg (Or.inr (i2 w hw).ne')) (by fun_prop)).continuousWithinAt
    have hz : ∀ w ∈ H, ∃ n : ℤ, S (y, w) - ((ph W T w - ph W T y).arg - (w - y).arg) = n * fullTurn := fun w hw => by
      have a1 := s2 _ (hEy w hw)
      simp only at a1
      rw [hq w hw] at a1
      exact N27_1Fin.argOf_diff a1 (argDiv (N27_1Fin.argOf_arg fun e => (i1 w hw).ne' (by rw [e]; rfl))
        (N27_1Fin.argOf_arg fun e => (i2 w hw).ne' (by rw [e]; rfl)))
    intro w hw
    -- a distant point
    set v : ℂ := y + (|R| + 1 : ℝ) * Complex.I with hv
    have hvH : v ∈ H := by
      show 0 < v.im
      have : v.im = |R| + 1 := by simp [hv]
      rw [this]; positivity
    have h1 : |S (y, v)| ≤ π / 2 := s4 _ (hEy v hvH) (by
      show R < ‖(y : ℂ) - v‖
      have : (y : ℂ) - v = -((|R| + 1 : ℝ) * Complex.I) := by rw [hv]; ring
      rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [le_abs_self R])
    obtain ⟨n, hn⟩ := hz v hvH
    have hn0 : n = 0 := by
      obtain ⟨b1, b2⟩ := arg_up (i1 v hvH)
      obtain ⟨b3, b4⟩ := arg_up (i2 v hvH)
      obtain ⟨b5, b6⟩ := abs_le.1 h1
      have hp := Real.pi_pos
      unfold fullTurn at hn
      have c1 : (n : ℝ) < 1 := by nlinarith
      have c2 : (-1 : ℝ) < n := by nlinarith
      have c1' : n < 1 := by exact_mod_cast c1
      have c2' : -1 < n := by exact_mod_cast c2
      omega
    have h2 := N29_1.connected_turn_constant convex_H.isPreconnected hc hz hw hvH
    rw [hn, hn0] at h2
    simpa [sub_eq_zero] using h2
  -- near `y` all secants are in the right half-plane
  have hcG := (N29_5Fin.continuousOn_dslope isOpen_ball hG).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds (show ((y : ℂ), (y : ℂ)) ∈ ball (y : ℂ) ρ ×ˢ ball (y : ℂ) ρ from ⟨hyb, hyb⟩))
  have hpos : ∀ᶠ x : ℂ × ℂ in 𝓝 ((y : ℂ), (y : ℂ)), 0 < (dslope G x.1 x.2).re := by
    refine hcG.eventually (p := fun q : ℂ => 0 < q.re) ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_)
    show 0 < (dslope G y y).re
    rwa [dslope_same]
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  have hηρ : 0 < min η ρ := lt_min hη hρ
  set r := min η ρ with hrd
  let B : Set ℂ := H ∩ ball (y : ℂ) r
  let C : Set (ℂ × ℂ) := (insert (y : ℂ) B) ×ˢ B
  have hBb : ∀ w ∈ insert (y : ℂ) B, w ∈ ball (y : ℂ) r ∧ 0 ≤ w.im := by
    rintro w (rfl | hw)
    · exact ⟨mem_ball_self hηρ, by simp⟩
    · exact ⟨hw.2, le_of_lt hw.1⟩
  have hCE : C ⊆ Ep W T := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rcases hz with e | hz
    · have e' : z = y := e
      rw [e']; exact hEy w hw.1
    · exact ⟨le_of_lt hz.1, le_of_lt hw.1, Or.inl ⟨hz.1, hw.1⟩⟩
  have hdG : ∀ x ∈ C, dslope (ph W T) x.1 x.2 = dslope G x.1 x.2 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hz' := hBb z hz
    have hw' := hBb w (Or.inr hw)
    have hbρ : ball (y : ℂ) r ⊆ ball (y : ℂ) ρ := ball_subset_ball (min_le_right _ _)
    show dslope (ph W T) z w = dslope G z w
    by_cases hzw : w = z
    · subst hzw
      rw [dslope_same, dslope_same]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(isOpen_H.inter isOpen_ball).mem_nhds hw] with u hu
      exact (hE u (hbρ hu.2) (le_of_lt hu.1)).symm
    · rw [dslope_of_ne _ hzw, dslope_of_ne _ hzw, slope_def_field, slope_def_field, hE z (hbρ hz'.1) hz'.2, hE w (hbρ hw'.1) hw'.2]
  have hBc : Convex ℝ B := convex_H.inter (convex_ball _ _)
  have hins : IsPreconnected (insert (y : ℂ) B) := by
    refine hBc.isPreconnected.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨y + (min ε r / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · have hm : 0 < min ε r := lt_min hε hηρ
      refine ⟨show 0 < (_ : ℂ).im by simp; exact ⟨hε, hηρ⟩, ?_⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [min_le_right ε r]
    · have hm : 0 < min ε r := lt_min hε hηρ
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [min_le_left ε r]
  have hCp : IsPreconnected C := hins.prod hBc.isPreconnected
  have hre : ∀ x ∈ C, 0 < (dslope (ph W T) x.1 x.2).re := fun x hx => by
    rw [hdG x hx]
    refine hb x ?_
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) (hBb _ hx.1).1, ball_subset_ball (min_le_left _ _) (hBb _ (Or.inr hx.2)).1⟩
  set b : ℂ := y + (r / 2 : ℝ) * Complex.I with hbd
  have hbB : b ∈ B := by
    refine ⟨show 0 < b.im by simp [hbd]; exact hηρ, ?_⟩
    rw [mem_ball_iff_norm, hbd, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hb0 : ((y : ℂ), b) ∈ C := ⟨mem_insert _ _, hbB⟩
  have hsmall : |S (y, b)| < 3 * π / 2 := by
    rw [key b hbB.1]
    obtain ⟨b1, b2⟩ := arg_up (i1 b hbB.1)
    obtain ⟨b3, b4⟩ := arg_up (i2 b hbB.1)
    rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  have hn := near hCp (s1.mono hCE) ((q_cont hA).mono hCE) (fun x hx => s2 x (hCE hx)) hre hb0 hsmall
  -- the diagonal
  have hdiag : ∀ w ∈ B, dp W T w = (dslope G w w).arg := fun w hw => by
    rw [← s3 w hw.1, hn (w, w) ⟨Or.inr hw, hw⟩, hdG (w, w) ⟨Or.inr hw, hw⟩]
  have hlim : Tendsto (fun w : ℂ => (dslope G w w).arg) (𝓝 (y : ℂ)) (𝓝 0) := by
    have h1 : ContinuousAt (fun w : ℂ => dslope G w w) (y : ℂ) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => dslope G p.1 p.2) (f := fun w : ℂ => (w, w)) hcG (by fun_prop)
    have h0 : (dslope G (y : ℂ) y).arg = 0 := by rw [dslope_same]; exact Complex.arg_eq_zero_iff.2 ⟨hp.le, hi⟩
    have h2 := (Complex.continuousAt_arg (x := dslope G (y : ℂ) y) (Or.inl (by rw [dslope_same]; exact hp))).comp (f := fun w : ℂ => dslope G w w) h1
    have h3 := h2.tendsto
    simp only [Function.comp] at h3
    rwa [h0] at h3
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (y : ℂ) hηρ)] with w hw
  exact (hdiag w hw).symm

/-- `dp` is the difference of the two logarithms. -/
theorem dp_logs (u : ℂ) : dp W T (u - W T) =
    (logDeriv D (radialInv W T) (-(T : ℝ)) (Complex.exp (Complex.I * u))).im - (radialCoverInv W T u - u).re := by
  unfold dp ph
  rw [sub_add_cancel]
  simp; ring

/-- **The two logarithms agree at a real arc.** -/
theorem log_edge (hA : AllGen W) {t ρ : ℝ} (hρ : 0 < ρ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball (t : ℂ) ρ))
    (hE : ∀ z ∈ ball (t : ℂ) ρ, 0 ≤ z.im → G z = radialCoverInv W T z) (hr : (radialCoverInv W T t).im = 0) (hp : 0 < (deriv G t).re)
    (hi : (deriv G t).im = 0) :
    Tendsto (fun u : ℂ => (logDeriv D (radialInv W T) (-(T : ℝ)) (Complex.exp (Complex.I * u))).im - (radialCoverInv W T u - u).re)
      (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hm : ∀ z ∈ ball ((t - W T : ℝ) : ℂ) ρ, z + W T ∈ ball (t : ℂ) ρ := fun z hz => by
    rw [mem_ball_iff_norm] at hz ⊢
    rwa [show z + W T - t = z - ((t - W T : ℝ) : ℂ) by push_cast; ring]
  have hd : ∀ z ∈ ball ((t - W T : ℝ) : ℂ) ρ, HasDerivAt (fun z => G (z + W T) - W 0) (deriv G (z + W T)) z := fun z hz =>
    (HasDerivAt.comp_add_const z (W T : ℂ) (hG.differentiableAt (isOpen_ball.mem_nhds (hm z hz))).hasDerivAt).sub_const _
  have e0 : ((t - W T : ℝ) : ℂ) + W T = t := by push_cast; ring
  have hd0 := (hd _ (mem_ball_self hρ)).deriv
  rw [e0] at hd0
  have h := dp_edge hA (T := T) (y := t - W T) hρ (G := fun z => G (z + W T) - W 0) (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz h0 => by
      show _ = radialCoverInv W T (z + W T) - W 0
      rw [hE _ (hm z hz) (by simpa using h0)])
    (by show (radialCoverInv W T (_ + W T) - W 0).im = 0; rw [e0]; simp [hr]) (by rw [hd0]; exact hp) (by rw [hd0]; exact hi)
  have hs : Tendsto (fun u : ℂ => u - W T) (𝓝[H] (t : ℂ)) (𝓝[H] ((t - W T : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => ?_⟩
    · have : Continuous fun u : ℂ => u - W T := by fun_prop
      have h1 := this.tendsto (t : ℂ)
      rw [show (t : ℂ) - W T = ((t - W T : ℝ) : ℂ) by push_cast; ring] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · have hu' : 0 < u.im := hu
      show 0 < (u - W T).im
      simpa using hu'
  refine (h.comp hs).congr' (Eventually.of_forall fun u => dp_logs u)

end IGBlueprint.Lib.N79_1Fed.Cha
