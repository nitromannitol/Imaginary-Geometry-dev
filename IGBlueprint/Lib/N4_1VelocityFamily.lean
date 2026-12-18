import IGBlueprint.Lib.N4_1ChartVelocity

/-! Joint continuity of the nonsingular chart velocity on a common
reflected disk, also when the moving observation meets the driver. -/

set_option autoImplicit false
noncomputable section
open Set Metric
namespace IGBlueprint.Lib.N4_1

theorem continuous_chartVelocity {X : Type} [TopologicalSpace X] {O : Set ℂ}
    {w v : X → ℂ} {f : X → ℂ → ℂ}
    (ho : IsOpen O) (hc : Convex ℝ O) (hw : Continuous w) (hv : Continuous v)
    (hwO : ∀ x, w x ∈ O) (hvO : ∀ x, v x ∈ O)
    (hf : ∀ x, DifferentiableOn ℂ (f x) O)
    (hi : ∀ x, InjOn (f x) O) (ha : ∀ x, deriv (f x) (w x) ≠ 0)
    (h₁ : ContinuousOn (fun p : X × ℂ => deriv (f p.1) p.2) (univ ×ˢ O))
    (h₂ : ContinuousOn (fun p : X × ℂ => deriv (deriv (f p.1)) p.2) (univ ×ˢ O)) :
    Continuous fun x => chartVelocity (f x) (w x) (v x) := by
  have hd : Continuous (fun x => deriv (f x) (w x)) :=
    h₁.comp_continuous (continuous_id.prodMk hw) (fun x => ⟨mem_univ _,hwO x⟩)
  have hs := continuous_dslope_family (f := fun x => deriv (f x))
    ho hc hw hv hwO hvO (fun x => (hf x).deriv ho) h₂
  exact continuous_const.mul ((hd.mul
    (continuous_correction ho hc hw hv hwO hvO hf hi ha h₁ h₂)).add hs)

end IGBlueprint.Lib.N4_1
