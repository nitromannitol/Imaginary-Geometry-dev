import IGBlueprint.Lib.N28_2ClosureExteriorLog
import IGBlueprint.Lib.N28_2PeriodicPairLift

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior

/-- The analytic exterior log and its absolute derivative phase use
exactly the same branch under any full imaginary deck translation. -/
theorem closure_exterior_period {a : PlaneRay} {s : ℝ} (n : ℤ) :
    let c : ℂ := (n:ℂ)*(2*Real.pi*Complex.I)
    (MapsTo (fun z=>z+c) RightHalf RightHalf) ∧
      (∀ z, Psi a s (z+c)=Psi a s z+c) ∧
      ∀ z,phase a s (z+c)=phase a s z := by
  let c : ℂ := (n:ℂ)*(2*Real.pi*Complex.I)
  have hc : c.re=0 := by simp [c,Complex.mul_re]
  have he : Complex.exp c=1 := Complex.exp_int_mul_two_pi_mul_I n
  have hE (z : ℂ) : Complex.exp (-(z+c))=Complex.exp (-z) := by
    rw [neg_add,Complex.exp_add,Complex.exp_neg,he,inv_one,mul_one]
  have hP (z : ℂ) : Psi a s (z+c)=Psi a s z+c := by
    unfold Psi
    rw [hE]
    ring
  refine ⟨fun z hz=>?_,hP,fun z=>?_⟩
  · change 0<(z+c).re
    rw [Complex.add_re,hc,add_zero]
    exact hz
  · unfold phase
    rw [hP,Complex.exp_add,he,mul_one]

/-- The fully normalized pair phase, on the actual exterior, is
invariant under simultaneous integer deck translation. -/
theorem closure_exterior_pair_period {a : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (a.trace s) s (a.inv s)) (n : ℤ)
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi a s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢRightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase a s z) :
    let c : ℂ := (n:ℂ)*(2*Real.pi*Complex.I)
    ∀ z∈RightHalf,∀ w∈RightHalf,L (z+c) (w+c)=L z w := by
  let c : ℂ := (n:ℂ)*(2*Real.pi*Complex.I)
  obtain ⟨hShift,hP,hPhase⟩ := closure_exterior_period (a := a) (s := s) n
  have hd (z : ℂ) (hz : z∈RightHalf) :
      deriv (Psi a s) (z+c)=deriv (Psi a s) z := by
    have he : Complex.exp (Psi a s (z+c))=Complex.exp (Psi a s z) := by
      rw [hP,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    rw [deriv_Psi_exp hf (hShift hz),deriv_Psi_exp hf hz,he]
  have hA (p : ℂ×ℂ) (hp : p∈RightHalf×ˢRightHalf) :
      ArgOf (Function.uncurry L p) (N4_2.dd (Psi a s) p.1 p.2) := by
    by_cases h : p.1=p.2
    · rw [N4_2.dd,if_pos h]
      change ArgOf (L p.1 p.2) _
      rw [h,hDiag _ hp.2]
      exact (phase_lift hf).2 _ hp.2
    · have harg := (hL.2 p.1 hp.1 p.2 hp.2 h).1
      rw [N4_2.dd,if_neg h]
      have he : (Psi a s p.1-Psi a s p.2)/(p.1-p.2)=
          (Psi a s p.2-Psi a s p.1)/(p.2-p.1) := by
        rw [←neg_sub (Psi a s p.2),←neg_sub p.2,neg_div_neg_eq]
      rw [he]
      exact harg
  have h1 : (1:ℂ)∈RightHalf := by change 0<(1:ℂ).re;norm_num
  exact periodic_full_pair_lift convex_rightHalf h1 hShift
    (fun z _=>hP z) hd hLc hA (by
      change L (1+c) (1+c)=L 1 1
      rw [hDiag _ (hShift h1),hDiag _ h1,hPhase])

end IGBlueprint.Lib.N28_2
