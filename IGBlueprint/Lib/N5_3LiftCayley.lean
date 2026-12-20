import IGBlueprint.Lib.N5_3LiftComposition
import IGBlueprint.Lib.N5_3LiftEdge
import IGBlueprint.Lib.N4_5X
import QuantumZipper.Proofs.Complex.BasicsCayley

/-! The round-disk normalization has an explicit divided-difference argument on the
closed half-plane. Directed real rays are mapped to principal forward secants. -/

set_option autoImplicit false

noncomputable section

open Set Complex Topology
open scoped Real

namespace IGBlueprint.Lib.N5_3LiftCayley

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftDivide IGBlueprint.Lib.N5_3LiftEdge
open QuantumZipper.CA (cayley cayleyInv)

/-- The algebraic divided difference of the Cayley map includes its diagonal derivative. -/
theorem dd_cayley {z w : ℂ} (hz : z + I ≠ 0) (hw : w + I ≠ 0) :
    dd cayley z w = 2*I / ((z+I)*(w+I)) := by
  by_cases h : z = w
  · subst w
    rw [dd, if_pos rfl]
    have hd := (((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I) hz).deriv
    change deriv (fun z : ℂ => (z-I)/(z+I)) z = _
    change deriv (fun z : ℂ => (z-I)/(z+I)) z = (1*(z+I)-(z-I)*1)/(z+I)^2 at hd
    rw [hd]
    field_simp [hz]
    ring
  · rw [dd, if_neg h]
    unfold cayley
    field_simp [hz,hw,sub_ne_zero.2 h]
    ring

/-- The explicit half-plane argument of the round-disk divided difference. -/
theorem argOf_dd_cayley {z w : ℂ} (hz : z + I ≠ 0) (hw : w + I ≠ 0) :
    ArgOf (π/2 - arg (z+I) - arg (w+I)) (dd cayley z w) := by
  have hI : ArgOf (π/2) I := by
    refine ⟨I_ne_zero, ?_⟩
    simp [cis, Complex.exp_pi_div_two_mul_I]
  have h2 : ArgOf (π/2) (2*I) := by
    simpa using N4_5X.argOf_mul (N4_5X.argOf_pos (show (0 : ℝ) < 2 by norm_num)) hI
  rw [dd_cayley hz hw]
  convert argOf_quotient h2 (N4_5X.argOf_mul (argOf_arg hz) (argOf_arg hw)) using 1 <;> ring

/-- The explicit lift is continuous on the product of the closed upper half-plane. -/
theorem continuous_cayley_dd_argument :
    ContinuousOn (fun p : ℂ × ℂ => π/2 - arg (p.1+I) - arg (p.2+I))
      ({z : ℂ | 0 ≤ z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) := by
  have hm (z : ℂ) (hz : 0 ≤ z.im) : z+I ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inr ?_)
    simp only [add_im, I_im]
    linarith
  have h1 : ContinuousOn (fun p : ℂ × ℂ => arg (p.1+I))
      ({z : ℂ | 0 ≤ z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) :=
    continuousOn_arg.comp (continuous_fst.add continuous_const).continuousOn fun p hp => hm p.1 hp.1
  have h2 : ContinuousOn (fun p : ℂ × ℂ => arg (p.2+I))
      ({z : ℂ | 0 ≤ z.im} ×ˢ {z : ℂ | 0 ≤ z.im}) :=
    continuousOn_arg.comp (continuous_snd.add continuous_const).continuousOn fun p hp => hm p.2 hp.2
  exact (continuousOn_const.sub h1).sub h2

private theorem real_add_I_ne (x : ℝ) : (x : ℂ)+I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

/-- On the positive real ray directed from zero towards infinity the round secant has
principal argument equal to the explicit divided-difference lift. -/
theorem principal_cayley_positive_ray {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    arg (cayley (y : ℂ) - cayley (x : ℂ)) = π/2 - arg ((x : ℂ)+I) - arg ((y : ℂ)+I) := by
  have hn : (y : ℂ) ≠ (x : ℂ) := fun h => hxy.ne (Complex.ofReal_injective h).symm
  have hd := argOf_dd_cayley (real_add_I_ne y) (real_add_I_ne x)
  rw [dd, if_neg hn] at hd
  have hpos : ArgOf 0 ((y : ℂ)-(x : ℂ)) := by
    rw [← ofReal_sub]
    exact N4_5X.argOf_pos (sub_pos.2 hxy)
  have h := N4_5X.argOf_mul hd hpos
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 hn), add_zero] at h
  have ha : 0 ≤ arg ((x : ℂ)+I) := arg_nonneg_iff.2 (by simp)
  have hb : 0 ≤ arg ((y : ℂ)+I) := arg_nonneg_iff.2 (by simp)
  have ha' : arg ((x : ℂ)+I) ≤ π/2 := arg_le_pi_div_two_iff.2 (Or.inl (by simpa using hx))
  have hb' : arg ((y : ℂ)+I) ≤ π/2 := arg_le_pi_div_two_iff.2 (Or.inl (by simpa using hx.trans hxy.le))
  have h' : ArgOf (π/2 - arg ((x : ℂ)+I) - arg ((y : ℂ)+I))
      (cayley (y : ℂ) - cayley (x : ℂ)) := by convert h using 1 <;> ring
  apply eq_of_argOf_of_abs_sub_lt (argOf_arg h'.1) h'
  refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith [neg_pi_lt_arg (cayley (y : ℂ) - cayley (x : ℂ)),
    arg_le_pi (cayley (y : ℂ) - cayley (x : ℂ)), Real.pi_pos]

/-- On the negative real ray directed from zero towards infinity the initial real secant
has argument π, and adding the Cayley lift again gives its principal round secant. -/
theorem principal_cayley_negative_ray {x y : ℝ} (hx : x ≤ 0) (hxy : y < x) :
    arg (cayley (y : ℂ) - cayley (x : ℂ)) = π + (π/2 - arg ((x : ℂ)+I) - arg ((y : ℂ)+I)) := by
  have hn : (y : ℂ) ≠ (x : ℂ) := fun h => hxy.ne (Complex.ofReal_injective h)
  have hd := argOf_dd_cayley (real_add_I_ne y) (real_add_I_ne x)
  rw [dd, if_neg hn] at hd
  have hneg : ArgOf π ((y : ℂ)-(x : ℂ)) := by
    have h : ArgOf (arg ((y : ℂ)-(x : ℂ))) ((y : ℂ)-(x : ℂ)) := argOf_arg (sub_ne_zero.2 hn)
    rw [← ofReal_sub, arg_ofReal_of_neg (sub_neg.2 hxy)] at h
    simpa only [ofReal_sub] using h
  have h := N4_5X.argOf_mul hd hneg
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 hn)] at h
  have ha : π/2 ≤ arg ((x : ℂ)+I) := le_of_not_gt fun h => by
    rcases arg_lt_pi_div_two_iff.1 h with h | h | h
    · exact (not_lt_of_ge hx) (by simpa using h)
    · norm_num at h
    · exact real_add_I_ne x h
  have hb : π/2 ≤ arg ((y : ℂ)+I) := le_of_not_gt fun h => by
    rcases arg_lt_pi_div_two_iff.1 h with h | h | h
    · exact (not_lt_of_ge (hxy.le.trans hx)) (by simpa using h)
    · norm_num at h
    · exact real_add_I_ne y h
  have h' : ArgOf (π + (π/2 - arg ((x : ℂ)+I) - arg ((y : ℂ)+I)))
      (cayley (y : ℂ) - cayley (x : ℂ)) := by convert h using 1 <;> ring
  apply eq_of_argOf_of_abs_sub_lt (argOf_arg h'.1) h'
  refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith [arg_le_pi ((x : ℂ)+I), arg_le_pi ((y : ℂ)+I),
    neg_pi_lt_arg (cayley (y : ℂ) - cayley (x : ℂ)), arg_le_pi (cayley (y : ℂ) - cayley (x : ℂ)), Real.pi_pos]

/-- Positive rescaling leaves the argument of each forward secant unchanged. -/
theorem argOf_pos_rescale {a : ℝ} {z : ℂ} (ha : ArgOf a z) {r : ℝ} (hr : 0 < r) :
    ArgOf a ((r : ℂ)*z) := by
  simpa only [zero_add] using N4_5X.argOf_mul (N4_5X.argOf_pos hr) ha

/-- The round-disk coordinate of a half-plane chart inherits its divided-difference
argument by adding the target Cayley correction and subtracting the source correction. -/
theorem conjugate_cayley_dd_argument {f : ℂ → ℂ} {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) (hf : DifferentiableAt ℂ f w)
    (hfm : MapsTo f {v : ℂ | 0 < v.im} {v : ℂ | 0 < v.im})
    (hfi : InjOn f {v : ℂ | 0 < v.im}) {a : ℝ} (ha : ArgOf a (dd f z w)) :
    ArgOf ((π/2 - arg (f z+I) - arg (f w+I)) + a - (π/2 - arg (z+I) - arg (w+I)))
      (dd (cayley ∘ f ∘ cayleyInv) (cayley z) (cayley w)) := by
  let D := {v : ℂ | 0 < v.im}
  have ho : IsOpen D := isOpen_lt continuous_const continuous_im
  have hn {v : ℂ} (hv : v ∈ D) : v+I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hv.le
  have hi : InjOn cayley D := fun x hx y hy e => by
    rw [← QuantumZipper.CA.cayleyInv_cayley (hn hx), e, QuantumZipper.CA.cayleyInv_cayley (hn hy)]
  have hci := QuantumZipper.CA.differentiableAt_cayleyInv (QuantumZipper.CA.cayley_ne_one (hn hw))
  have hc := QuantumZipper.CA.differentiableAt_cayley (hn hw)
  have hc' := QuantumZipper.CA.differentiableAt_cayley (hn (hfm hw))
  have hF : DifferentiableAt ℂ (cayley ∘ f ∘ cayleyInv) (cayley w) := by
    have h₁ : DifferentiableAt ℂ (f ∘ cayleyInv) (cayley w) :=
      (show DifferentiableAt ℂ f (cayleyInv (cayley w)) by rwa [QuantumZipper.CA.cayleyInv_cayley (hn hw)]).comp _ hci
    exact (show DifferentiableAt ℂ cayley ((f ∘ cayleyInv) (cayley w)) by
      simpa only [Function.comp_apply, QuantumZipper.CA.cayleyInv_cayley (hn hw)] using hc').comp _ h₁
  have he : EqOn ((cayley ∘ f ∘ cayleyInv) ∘ cayley) (cayley ∘ f) D := by
    intro v hv
    simp only [Function.comp_apply, QuantumZipper.CA.cayleyInv_cayley (hn hv)]
  exact IGBlueprint.Lib.N5_3LiftComposition.coordinate_dd_arg ho hz hw hf hc hc' hF hfi hi he
    (argOf_dd_cayley (hn hz) (hn hw)) ha (argOf_dd_cayley (hn (hfm hz)) (hn (hfm hw)))

end IGBlueprint.Lib.N5_3LiftCayley
