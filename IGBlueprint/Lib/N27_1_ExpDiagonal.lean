import IGBlueprint.Arrivals
import IGBlueprint.Traversals
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: the exponential turn near the diagonal. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ExpDiagonal (v : ℂ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (v,v),
      ContinuousAt (fun z : ℂ × ℂ => expTurn z.1 z.2) p ∧
      ArgOf (expTurn p.1 p.2) (dd Complex.exp p.1 p.2) := by
  set F : ℂ → ℂ := fun d => dd Complex.exp d 0 with hF
  have hFc : Continuous F := by
    have h := continuousOn_dd (g := Complex.exp) isOpen_univ
      Complex.differentiable_exp.differentiableOn
    rw [univ_prod_univ, continuousOn_univ] at h
    exact h.comp (continuous_id.prodMk continuous_const)
  have hF0 : F 0 = 1 := by
    show dd Complex.exp 0 0 = 1
    rw [show dd Complex.exp 0 0 = deriv Complex.exp 0 from if_pos rfl, Complex.deriv_exp,
      Complex.exp_zero]
  have hFne : ∀ d : ℂ, d ≠ 0 → F d = (Complex.exp d - 1) / d := by
    intro d hd
    show dd Complex.exp d 0 = _
    rw [show dd Complex.exp d 0 = (Complex.exp d - Complex.exp 0) / (d - 0) from if_neg hd,
      Complex.exp_zero, sub_zero]
  have hturn : ∀ u w : ℂ, expTurn u w = u.im + (F (w - u)).arg := by
    intro u w
    unfold expTurn
    by_cases h : u = w
    · rw [if_pos h, h, sub_self, hF0, Complex.arg_one]
    · rw [if_neg h, hFne _ (sub_ne_zero.2 (Ne.symm h))]
  have hdd : ∀ u w : ℂ, dd Complex.exp u w = Complex.exp u * F (w - u) := by
    intro u w
    by_cases h : u = w
    · rw [h, sub_self, hF0, mul_one,
        show dd Complex.exp w w = deriv Complex.exp w from if_pos rfl, Complex.deriv_exp]
    · have h1 : w - u ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      have e : Complex.exp w = Complex.exp u * Complex.exp (w - u) := by
        rw [← Complex.exp_add, add_sub_cancel]
      rw [show dd Complex.exp u w = (Complex.exp u - Complex.exp w) / (u - w) from if_neg h,
        hFne _ h1, e, mul_div_assoc', div_eq_div_iff (sub_ne_zero.2 h) h1]
      ring
  have hG : Continuous (fun p : ℂ × ℂ => F (p.2 - p.1)) :=
    hFc.comp (continuous_snd.sub continuous_fst)
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (v, v), 0 < (F (p.2 - p.1)).re := by
    refine (isOpen_lt continuous_const (Complex.continuous_re.comp hG)).mem_nhds ?_
    show 0 < (F (v - v)).re
    rw [sub_self, hF0]
    simp
  refine hev.mono fun p hp => ?_
  have hne : F (p.2 - p.1) ≠ 0 := fun e => by
    rw [e] at hp
    simp at hp
  refine ⟨?_, ?_⟩
  · have e : (fun z : ℂ × ℂ => expTurn z.1 z.2) = fun z => z.1.im + (F (z.2 - z.1)).arg :=
      funext fun z => hturn z.1 z.2
    rw [e]
    have h1 : ContinuousAt (fun z : ℂ × ℂ => (F (z.2 - z.1)).arg) p :=
      (Complex.continuousAt_arg (Or.inl hp)).tendsto.comp hG.continuousAt
    exact (Complex.continuous_im.comp continuous_fst).continuousAt.add h1
  · rw [hturn, hdd]
    exact N4_5X.argOf_mul (N4_5X.argOf_exp p.1) (argOf_arg hne)

end IGBlueprint.Lib.N27_1
