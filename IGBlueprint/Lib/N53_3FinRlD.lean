import IGBlueprint.Lib.N53_3FinRlA
import IGBlueprint.Lib.N53_3FinRlB
import IGBlueprint.Lib.N53_1FinHBnk
import IGBlueprint.Lib.N53_2FinStr
import IGBlueprint.Lib.N50_2FinYSec

/-!
# Node 53.3: the argument of the flank on the right bank

`germ_at`: a chart with real values near a real point is a real conformal germ there. `thF`: an argument of the derivative of the flank `Fl l A`.
`bank_sec`: the secants of the flank from a point `y` on the right bank to the new right end have the turn of the cell as argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ba

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)
open IGBlueprint.Lib.N59_2Fin (RH)
open IGBlueprint.Lib.N48_2Fin (Cut Fc Ac)
open IGBlueprint.Lib.N53_2Fin (CCut Fl Fl_H Fl_diff exch_H)

theorem germ_at {G : ℂ → ℂ} {x R₀ : ℝ} (hR₀ : 0 < R₀) (hc : ContinuousOn G (ball (x : ℂ) R₀ ∩ {z | 0 ≤ z.im})) (hd : DifferentiableOn ℂ G (ball (x : ℂ) R₀ ∩ H))
    (hi : InjOn G (ball (x : ℂ) R₀ ∩ H)) (hm : ∀ z ∈ ball (x : ℂ) R₀ ∩ H, 0 < (G z).im) (hr : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) R₀ → (G t).im = 0) :
    ∃ κ R, 0 < R ∧ R ≤ R₀ ∧ RH κ x R ∧ (∀ z ∈ ball (x : ℂ) R ∩ H, 0 < (κ z).im) ∧ (∀ z ∈ ball (x : ℂ) R, z.im < 0 → (κ z).im < 0) ∧
      InjOn κ (ball (x : ℂ) R) ∧ 0 < (deriv κ x).re ∧ (deriv κ x).im = 0 ∧ ∀ z ∈ ball (x : ℂ) R, 0 ≤ z.im → G z = κ z := by
  have hsh : ∀ {z : ℂ} {r : ℝ}, z ∈ ball (0 : ℂ) r → (x : ℂ) + z ∈ ball (x : ℂ) r := fun {z r} hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hz
  have hsh' : ∀ {z : ℂ} {r : ℝ}, z ∈ ball (x : ℂ) r → z - x ∈ ball (0 : ℂ) r := fun {z r} hz => by
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  have him : ∀ z : ℂ, ((x : ℂ) + z).im = z.im := fun z => by simp
  have hhd : ∀ {z : ℂ}, z ∈ halfDisk R₀ → (x : ℂ) + z ∈ ball (x : ℂ) R₀ ∩ H := fun {z} hz => ⟨hsh hz.2, by
    show 0 < ((x : ℂ) + z).im; rw [him]; exact hz.1⟩
  have hx0 : (G x).im = 0 := hr x (mem_ball_self hR₀)
  obtain ⟨K, δ, hδ, g, hK⟩ := N53_1Fin.real_germ (Φ := fun z => G (x + z) - G x) hR₀
    ((hc.comp (f := fun z : ℂ => (x : ℂ) + z) (by fun_prop) fun z hz => ⟨hsh hz.1, by show 0 ≤ ((x : ℂ) + z).im; rw [him]; exact hz.2⟩).sub continuousOn_const)
    ((hd.comp (f := fun z : ℂ => (x : ℂ) + z) (by fun_prop) fun z hz => hhd hz).sub_const _)
    (fun z hz w hw e => add_left_cancel (hi (hhd hz) (hhd hw) (sub_left_injective e)))
    (fun z hz => by show 0 < (G (x + z) - G x).im; rw [Complex.sub_im, hx0, sub_zero]; exact hm _ (hhd hz))
    (fun z hz h0 => by
      have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
      have h1 := hr (x + z.re) (by push_cast; rw [← e]; exact hsh hz)
      push_cast at h1
      rw [← e] at h1
      rw [Complex.sub_im, h1, hx0, sub_zero]) (by simp)
  have hdK : ∀ w ∈ ball (x : ℂ) δ, HasDerivAt (fun w => G x + K (w - x)) (deriv K (w - x)) w := fun w hw => by
    have h1 := ((g.diff.differentiableAt (isOpen_ball.mem_nhds (hsh' hw))).hasDerivAt.comp w ((hasDerivAt_id w).sub_const (x : ℂ))).const_add (G x)
    simpa using h1
  have hKr : ∀ t : ℝ, |t| < δ → (K t).im = 0 := fun t ht => (g.real t ht).1
  have hd0 : deriv (fun w => G x + K (w - x)) (x : ℂ) = deriv K ((0 : ℝ) : ℂ) := by rw [(hdK x (mem_ball_self g.pos)).deriv, sub_self]; simp
  have h00 := (g.real 0 (by simpa using g.pos)).2
  refine ⟨fun w => G x + K (w - x), δ, g.pos, hδ, ⟨fun w hw => (hdK w hw).differentiableAt.differentiableWithinAt, fun t ht => ?_⟩, fun z hz => ?_, fun z hz h0 => ?_,
    fun z hz w hw e => ?_, by rw [hd0]; exact h00.2, by rw [hd0]; exact h00.1, fun z hz h0 => ?_⟩
  · have h1 := hsh' ht
    rw [← Complex.ofReal_sub, mem_ball_zero_iff, Complex.norm_real] at h1
    rw [Complex.add_im, hx0, ← Complex.ofReal_sub, hKr _ h1, add_zero]
  · rw [Complex.add_im, hx0, zero_add]
    exact g.up ⟨by show 0 < (z - x).im; simpa using (show 0 < z.im from hz.2), hsh' hz.1⟩
  · rw [Complex.add_im, hx0, zero_add]
    exact g.low _ (hsh' hz) (by simpa using h0)
  · exact sub_left_injective (g.inj (hsh' hz) (hsh' hw) (add_left_cancel e))
  · have h1 := hK _ (hsh' hz) (by simpa using h0)
    show G z = G x + K (z - x)
    rw [h1]; simp

variable {l : Lens} {A : Curve} {W : ℝ}

/-- An argument of the derivative of the flank. -/
def thF (l : Lens) (A : Curve) (z : ℂ) : ℝ := l.argument (-(Fc A z)⁻¹) + (-(Fc A z).arg - (Fc A z).arg) + Ac A z

theorem argOf_inv {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : ArgOf (-u.arg - v.arg) (u * v)⁻¹ := by
  have h1 := argOf_neg_inv hu
  have h2 := argOf_neg_inv hv
  have := N4_1.argOf_mul' h1 h2
  rw [← mul_inv] at this; rwa [sub_eq_add_neg]
where
  argOf_neg_inv {u : ℂ} (hu : u ≠ 0) : ArgOf (-u.arg) u⁻¹ := by
    refine ⟨inv_ne_zero hu, ?_⟩
    have h1 := (N27_4Fin.argOf_arg hu).2
    rw [norm_inv, Complex.ofReal_inv]
    conv_lhs => rw [h1]
    rw [mul_inv]; congr 1
    unfold cis; rw [← Complex.exp_neg]; push_cast; ring_nf

/-- The slope of the inversion. -/
theorem slope_inv {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : u ≠ v) : (-v⁻¹ - -u⁻¹) / (v - u) = (u * v)⁻¹ := by
  have : v - u ≠ 0 := sub_ne_zero.2 h.symm
  field_simp; ring

theorem argc_cont {S : Set ℂ} (h1 : ∀ z ∈ S, 0 ≤ z.im) (h2 : ∀ z ∈ S, z ≠ 0) : ContinuousOn Complex.arg S := fun z hz => by
  by_cases h3 : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg h3).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h3
    have h4 : z.re < 0 := lt_of_le_of_ne h3.1 fun e => h2 z hz (Complex.ext e h3.2)
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h4 h3.2).mono h1

theorem Fc_ne (C : CCut A W) {z : ℂ} (hz : z ∈ H) : Fc A z ≠ 0 := N43_5Fin.ne_zero_of_H (N48_2Fin.Fc_mem C.cut hz)

theorem thF_lift (hv : l.valid) (C : CCut A W) : Lift H (Fl l A) (thF l A) := by
  obtain ⟨a1, a2⟩ := N34_5FinDsk.arg_lens hv
  obtain ⟨b1, b2⟩ := C.cut.lift
  have hd := C.cut.conf.1
  have hm : ∀ z ∈ H, -(Fc A z)⁻¹ ∈ H := fun z hz => (exch_H (N48_2Fin.Fc_mem C.cut hz)).2
  have hi : ContinuousOn (fun z => -(Fc A z)⁻¹) H := (hd.continuousOn.inv₀ fun z hz => Fc_ne C hz).neg
  have hg : ContinuousOn (fun z => (Fc A z).arg) H :=
    (argc_cont (S := H) (fun z hz => le_of_lt hz) fun z hz => N43_5Fin.ne_zero_of_H hz).comp hd.continuousOn fun z hz => N48_2Fin.Fc_mem C.cut hz
  refine ⟨((a1.comp hi hm).add (hg.neg.sub hg)).add b1, fun z hz => ?_⟩
  have h0 := Fc_ne C hz
  have hF : HasDerivAt (Fc A) (deriv (Fc A) z) z := (hd.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt
  have hj : HasDerivAt (fun z => -(Fc A z)⁻¹) ((Fc A z * Fc A z)⁻¹ * deriv (Fc A) z) z := by
    have h1 := (hF.inv h0).neg
    have h2 : -(-deriv (Fc A) z / Fc A z ^ 2) = (Fc A z * Fc A z)⁻¹ * deriv (Fc A) z := by
      rw [neg_div, neg_neg, sq, div_eq_mul_inv, mul_comm]
    rw [h2] at h1; exact h1
  have hl := (((N34_5FinDsk.lift_conf hv).1.differentiableAt (isOpen_H.mem_nhds (hm z hz))).hasDerivAt.comp z hj)
  have he : deriv (Fl l A) z = deriv l.liftMap (-(Fc A z)⁻¹) * ((Fc A z * Fc A z)⁻¹ * deriv (Fc A) z) := by
    rw [← hl.deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_H.mem_nhds hz] with w hw using (Fl_H hv C hw).2.1
  rw [he, ← mul_assoc]
  exact N4_1.argOf_mul' (N4_1.argOf_mul' (a2 _ (hm z hz)) (argOf_inv h0 h0)) (b2 z hz)

end IGBlueprint.Lib.N53_3Fin.Ba
