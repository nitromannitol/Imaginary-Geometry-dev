import IGBlueprint.Lib.N30_1Disk
import InteractingSLE.Spec.Sec7.Lemma71FBdry
import InteractingSLE.Spec.Sec7.Prop74BOrient

/-! On a conformally parametrized Jordan boundary, a pole chosen
on the counterclockwise arc from the receiving point back to the
launch makes the receiving coordinate strictly positive. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex
open scoped ComplexConjugate
open QuantumZipper.CA (cayleyInv)
open InteractingSLE.Sec7.Lemma71E (bdryMob)
open InteractingSLE.Sec7.Prop74B (cayleyInv_of_norm_eq_one)

namespace IGBlueprint.Lib.N5_4

open N30_1Disk

private theorem one_sub_cos_pos {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    0 < 1 - Real.cos t := by
  have hn : Real.cos t ≠ 1 := fun he =>
    ht.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.pi_pos,ht.1]) ht.2).1 he)
  exact sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) hn)

theorem strictMono_cayley_circle :
    StrictMonoOn (fun t : ℝ => (cayleyInv (e t)).re) (Ioo 0 (2*Real.pi)) := by
  let f (t : ℝ) := -Real.sin t / (1-Real.cos t)
  have hmono : StrictMonoOn f (Ioo 0 (2*Real.pi)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact Real.continuous_sin.neg.continuousOn.div
        (continuous_const.sub Real.continuous_cos).continuousOn
        (fun t ht => (one_sub_cos_pos ht).ne')
    · intro t ht
      rw [isOpen_Ioo.interior_eq] at ht
      have hp := one_sub_cos_pos ht
      have hd := ((Real.hasDerivAt_sin t).neg.div
        ((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)) hp.ne').deriv
      change 0 < deriv f t
      rw [show deriv f t = _ from hd]
      apply div_pos _ (sq_pos_of_pos hp)
      change 0 < -Real.cos t * (1-Real.cos t) - (-Real.sin t) * (0 - -Real.sin t)
      nlinarith [Real.sin_sq_add_cos_sq t]
  refine hmono.congr ?_
  intro t ht
  have hn : e t ≠ 1 := by
    intro he
    have hcos := congrArg Complex.re he
    rw [e,Complex.exp_ofReal_mul_I_re,Complex.one_re] at hcos
    exact (one_sub_cos_pos ht).ne' (sub_eq_zero.2 hcos.symm)
  change f t = (cayleyInv (e t)).re
  rw [cayleyInv_of_norm_eq_one (norm_e t) hn,Complex.ofReal_re]
  simp [f,e,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]

private theorem conj_e_mul_e (a b : ℝ) : conj (e a) * e b = e (b-a) := by
  unfold e
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The boundary Möbius map sends the receiving point to a positive
real number if its pole is on the complementary oriented arc. -/
theorem bdryMob_receiving_pos {α L β : ℝ} (hL : 0 < L)
    (hβ : α+L < β) (hβ' : β < α+2*Real.pi) :
    0 < (bdryMob (e α) (e β) (e (α+L))).re := by
  have h₁ : α+2*Real.pi-β ∈ Ioo 0 (2*Real.pi) := ⟨by linarith,by linarith⟩
  have h₂ : α+L+2*Real.pi-β ∈ Ioo 0 (2*Real.pi) := ⟨by linarith,by linarith⟩
  have h := strictMono_cayley_circle h₁ h₂ (by linarith)
  have he₁ : e (α+2*Real.pi-β) = e (α-β) := by
    rw [show α+2*Real.pi-β = α-β+(1:ℤ)*(2*Real.pi) by push_cast; ring, e_add_int]
  have he₂ : e (α+L+2*Real.pi-β) = e (α+L-β) := by
    rw [show α+L+2*Real.pi-β = α+L-β+(1:ℤ)*(2*Real.pi) by push_cast; ring,e_add_int]
  change (cayleyInv (e (α+2*Real.pi-β))).re <
    (cayleyInv (e (α+L+2*Real.pi-β))).re at h
  rw [he₁,he₂] at h
  simpa only [bdryMob,Complex.sub_re,Complex.ofReal_re,conj_e_mul_e,sub_pos] using h

end IGBlueprint.Lib.N5_4
