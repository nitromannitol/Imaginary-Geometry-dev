import IGBlueprint.Lib.N4_1MappedFilling
import InteractingSLE.Spec.Sec7.ContinuityTargetChange

/-! Passive re-targeting maps the filling of every finite protected
trace to the filling of its actual Möbius image. Subsequent
obstacle removal therefore acts on the generating trace itself. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

theorem targetChange_filling {a : ℝ} (ha : 0<a) {Γ : Set ℂ}
    (hΓ : IsCompact Γ) (hΓH : ∀ z∈Γ, 0≤z.im) (hne : (a:ℂ)∉Γ)
    (hA : IsHPHull (fillH Γ)) (hφA : IsHPHull (Sec7.targetChange a '' fillH Γ)) :
    fillH (Sec7.targetChange a '' Γ)=Sec7.targetChange a '' fillH Γ := by
  have hhol : DifferentiableOn ℂ (Sec7.targetChange a) H := by
    unfold Sec7.targetChange
    exact differentiableOn_id.div ((differentiableOn_const (a:ℂ)).sub differentiableOn_id)
      (fun z hz => sub_ne_zero.2 (Sec7.ne_ofReal_of_mem_H hz a).symm)
  have hφ : IsConformalBijection (Sec7.targetChange a) H H := ⟨hhol,Sec7.bijOn_targetChange_H ha⟩
  have hc : ContinuousOn (Sec7.targetChange a) Γ := by
    unfold Sec7.targetChange
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun z hz => sub_ne_zero.2 (fun e => hne (e ▸ hz)))
  exact mapped_filling_of_chart hΓ hΓH hA isOpen_H subset_rfl hA.1 hφ hφA hc
    (fun _ _ _ => rfl) (fun z hz hzi => by rw [Sec7.im_targetChange,hzi,mul_zero,zero_div])

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.targetChange_filling
