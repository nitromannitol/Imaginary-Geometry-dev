import IGBlueprint.Lib.N4_1Meas

/-! A test compactly supported in a conformal comparison chart has an
actual push to the reference field, with the exact pairing identity. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem ambient_test_push {J : Set ℂ} (hJ : IsOpen J) {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ J) (hi : InjOn ψ J) (hH : MapsTo ψ J H)
    (hd : ∀ z∈J, deriv ψ z≠0) (ξ : HTest) (hξ : tsupport ξ⊆J) :
    ∃ ξ' : HTest, tsupport ξ'⊆ψ '' J ∧ ∀ f, against f ξ'=against (f ∘ ψ) ξ := by
  let V : Window := ⟨J,hJ⟩
  let ξ₀ : Test V := {
    toFun := ξ
    contDiff' := ξ.contDiff
    hasCompactSupport' := ξ.hasCompactSupport
    tsupport_subset' := hξ }
  obtain ⟨P,hP,_,hpair,_⟩ := pullAdd_eq (V:=V) hψ hi hH hd
    (continuousOn_const (c:=(0:ℝ)))
  refine ⟨P ξ₀,hP ξ₀,fun f => ?_⟩
  exact hpair f ξ₀

end IGBlueprint.Lib.N4_1
