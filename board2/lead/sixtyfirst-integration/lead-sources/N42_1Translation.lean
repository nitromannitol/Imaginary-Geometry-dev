import IGBlueprint.Boundary
import InteractingSLE.Spec.Exist.FlowField

/-! The frozen connector field is the ordinary translated field, including
its constant height change, as used in the upstream staged flow-line law. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open InteractingSLE
open scoped Classical

namespace IGBlueprint.Lib.N42_1Translation

/-- The half plane is invariant under translation in the real direction. -/
theorem translation_image (x : ℝ) : (fun z : ℂ => z + x) '' H = H := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact Exist.add_real_mem_H hu x
  · intro hz
    refine ⟨z-x,?_,sub_add_cancel _ _⟩
    change z-x ∈ QuantumZipper.H
    simpa only [sub_eq_add_neg,Complex.ofReal_neg] using Exist.add_real_mem_H hz (-x)

/-- Exact agreement of the frozen distribution pull-back with the
translation map in the upstream flow-line law. -/
theorem pullAdd_translate (x c : ℝ) (h : HField) :
    pullAdd hWin (fun z => z+x) (fun _ => c) h = Exist.flowField x c h := by
  have hD (z : ℂ) : deriv (fun w : ℂ => w+x) z = 1 := by
    rw [deriv_add_const,deriv_id'']
  have hP : PullAdd (fun z : ℂ => z+x) (fun _ => c) h (Exist.flowField x c h) := by
    intro φ
    let ψ : HTest := Chart.pushTest (Exist.isConformal_shiftChart x) φ
    refine ⟨ψ,?_,?_,?_⟩
    · change tsupport (ψ : ℂ → ℝ) ⊆ (fun z : ℂ => z+x) '' H
      rw [translation_image]
      exact ψ.tsupport_subset
    · intro z hz
      rw [hD, norm_one, one_pow, mul_one]
      exact (Exist.pushTest_shiftChart_apply x φ (z+x)).trans (by rw [add_sub_cancel_right])
    · rw [Exist.flowField_apply,integral_const_mul]
  have hQ : PullAdd (fun z : ℂ => z+x) (fun _ => c) h
      (pullAdd hWin (fun z => z+x) (fun _ => c) h) := Classical.epsilon_spec ⟨_,hP⟩
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨ψ,hψ,hread,he⟩ := hQ φ
  let ψ₀ : HTest := Chart.pushTest (Exist.isConformal_shiftChart x) φ
  have hEq : ψ = ψ₀ := by
    ext z
    by_cases hz : z ∈ H
    · have hz' : z-x ∈ H := by
        change z-x ∈ QuantumZipper.H
        simpa only [sub_eq_add_neg,Complex.ofReal_neg] using Exist.add_real_mem_H hz (-x)
      have hr := hread (z-x) hz'
      rw [hD,norm_one,one_pow,mul_one] at hr
      change ψ (z-x+x) = φ (z-x) at hr
      rw [sub_add_cancel] at hr
      exact hr.trans (Exist.pushTest_shiftChart_apply x φ z).symm
    · exact (ψ.zero_on_compl hz).trans (ψ₀.zero_on_compl hz).symm
  calc (pullAdd hWin (fun z => z+x) (fun _ => c) h) φ = h ψ + ∫ z,c*φ z := he
    _ = h ψ₀ + c * ∫ z,φ z := by rw [hEq,integral_const_mul]
    _ = Exist.flowField x c h φ := (Exist.flowField_apply x c h φ).symm

end IGBlueprint.Lib.N42_1Translation

#print axioms IGBlueprint.Lib.N42_1Translation.translation_image
#print axioms IGBlueprint.Lib.N42_1Translation.pullAdd_translate
