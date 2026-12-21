import IGBlueprint.Lib.N28_2InitialSecants
import Mathlib.Analysis.Complex.CoveringMap

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

def deckStep : ℂ := (fullTurn:ℂ)*I

theorem deckStep_ne : deckStep≠0 := by
  unfold deckStep fullTurn
  exact mul_ne_zero (by exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero)) I_ne_zero

theorem exp_deckStep (n : ℤ) : cexp ((n:ℂ)*deckStep)=1 := by
  unfold deckStep fullTurn
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_int_mul_two_pi_mul_I n

/-- A continuous complex logarithm of a periodic nonzero function
has a single integral deck increment on a connected parameter space. -/
theorem periodic_log_increment {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {A : X→ℂ} {B : X→ℂ} (hA : Continuous A) (hB : Continuous B)
    (hExp : ∀ x,cexp (A x)=cexp (B x)) :
    ∃ d : ℤ,∀ x,A x=B x+(d:ℂ)*deckStep := by
  have hInt (x : X) : ∃ d : ℤ,A x=B x+(d:ℂ)*deckStep := by
    obtain ⟨d,hd⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hExp x)
    refine ⟨d,?_⟩
    simpa [deckStep,fullTurn,mul_assoc,mul_left_comm,mul_comm] using hd
  obtain ⟨x₀⟩ := (show Nonempty X from inferInstance)
  obtain ⟨d,hd⟩ := hInt x₀
  have hIm (x : X) : ∃ j : ℤ,(A x-B x).im=j*fullTurn := by
    obtain ⟨j,hj⟩ := hInt x
    refine ⟨j,?_⟩
    rw [hj];simp [deckStep,Complex.mul_im]
  have hConst := N29_1.connected_turn_constant (U:=(univ:Set X)) isPreconnected_univ
    (Complex.continuous_im.comp (hA.sub hB)).continuousOn (fun x _=>hIm x)
  refine ⟨d,fun x=>?_⟩
  obtain ⟨j,hj⟩ := hInt x
  have he := hConst (mem_univ x) (mem_univ x₀)
  rw [hj,hd] at he
  simp [deckStep,Complex.mul_im] at he
  have hturn : fullTurn≠0 := by unfold fullTurn;positivity
  have hjd : j=d := by exact_mod_cast (mul_right_cancel₀ hturn he)
  rw [hjd] at hj
  exact hj

/-- A homeomorphism of the punctured plane has an integral logarithm
lift, with deck increment ±1. The inverse lift forces the two integral
increments to multiply to one. -/
theorem homeo_increment_sign (F : ℂ ≃ₜ ℂ) (A B : ℂ→ℂ)
    (hA : Continuous A) (hB : Continuous B)
    (hExpA : ∀ z,cexp (A z)=F (cexp z)-F 0)
    (hExpB : ∀ z,cexp (B z)=F.symm (cexp z+F 0)) :
    ∃ d : ℤ,(d=1∨d=-1) ∧ ∀ z,A (z+deckStep)=A z+(d:ℂ)*deckStep := by
  have hExp (z : ℂ) : cexp (z+deckStep)=cexp z := by rw [Complex.exp_add,show deckStep=(1:ℂ)*deckStep by simp,exp_deckStep 1,mul_one]
  obtain ⟨d,hd⟩ := periodic_log_increment (hA.comp (continuous_id.add continuous_const)) hA
    (fun z=>by rw [hExpA,hExpA,hExp])
  obtain ⟨e,he⟩ := periodic_log_increment (hB.comp (continuous_id.add continuous_const)) hB
    (fun z=>by rw [hExpB,hExpB,hExp])
  have hBint (k : ℤ) : ∀ z,B (z+(k:ℂ)*deckStep)=B z+((k*e:ℤ):ℂ)*deckStep := by
    induction k using Int.induction_on with
    | zero => intro z; simp
    | succ k hk =>
      intro z
      rw [show z+((k+1:ℤ):ℂ)*deckStep=(z+(k:ℂ)*deckStep)+deckStep by push_cast;ring,he,hk]
      push_cast;ring
    | pred k hk =>
      intro z
      have h := he (z+((k-1:ℤ):ℂ)*deckStep)
      rw [show z+((k-1:ℤ):ℂ)*deckStep+deckStep=z+(k:ℂ)*deckStep by push_cast;ring,hk] at h
      push_cast at h ⊢
      linear_combination -h
  obtain ⟨j,hj⟩ := periodic_log_increment (hB.comp hA) continuous_id (fun z=>by
    dsimp;rw [hExpB,hExpA,sub_add_cancel,F.symm_apply_apply])
  have h := hj deckStep
  have h₀ := hj 0
  rw [show A deckStep=A 0+(d:ℂ)*deckStep by simpa using hd 0,hBint,h₀] at h
  have hprod : ((d*e:ℤ):ℂ)*deckStep=deckStep := by
    push_cast at h ⊢
    linear_combination h
  have hde : d*e=1 := by exact_mod_cast (mul_right_cancel₀ deckStep_ne (hprod.trans (one_mul _).symm))
  have hdunit : IsUnit d := IsUnit.of_mul_eq_one e hde
  exact ⟨d,Int.isUnit_iff.1 hdunit,hd⟩

end IGBlueprint.Lib.N28_2
