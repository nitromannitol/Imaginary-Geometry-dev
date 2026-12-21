import IGBlueprint.Lib.N3_2CombinedProtectedBox
import IGBlueprint.Lib.N3_2ImageAdapted
import InteractingSLE.Spec.ZhanGT4.DualSeedLimitVersions

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4

/-- The actual time-dependent Möbius normalization is adapted on
every protected alive event. Its integral rates use only stopped
continuous accessible chart records, including at the seed. -/
theorem combined_retarget_adapted {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {S : Ω→ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω=>(S ω:WithTop ℝ≥0))
    {A J O : Ω→ℝ→ℝ}
    (hA : ∀ ω,ContinuousOn (A ω) (Icc 0 (S ω)))
    (hJ : ∀ ω,ContinuousOn (J ω) (Icc 0 (S ω)))
    (hO : ∀ ω,ContinuousOn (O ω) (Icc 0 (S ω)))
    (hAm : ∀ u : ℝ≥0,Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>A ω u))
    (hJm : ∀ u : ℝ≥0,Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>J ω u))
    (hOm : ∀ u : ℝ≥0,Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>O ω u))
    (hgap : ∀ ω t,t∈Icc 0 (S ω)→A ω t<O ω t) :
    let α ω := combinedRetargetAlpha (A ω) (J ω) (O ω)
    let β ω := combinedRetargetBeta (A ω) (J ω) (O ω)
    ∀ u : ℝ≥0,Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>α ω u) ∧
      Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>β ω u) := by
  intro α β
  let A₀ (u : ℝ≥0) (ω : Ω) := A ω (min u (S ω):ℝ≥0)
  let J₀ (u : ℝ≥0) (ω : Ω) := J ω (min u (S ω):ℝ≥0)
  let O₀ (u : ℝ≥0) (ω : Ω) := O ω (min u (S ω):ℝ≥0)
  have hAp : IsStronglyProgressive 𝓕 A₀ :=
    (fun u=>(measurable_stopped_of_indicator hS hAm hA u).stronglyMeasurable : StronglyAdapted 𝓕 A₀).isStronglyProgressive_of_continuous
      (continuous_stopped_of_continuousOn hA)
  have hJp : IsStronglyProgressive 𝓕 J₀ :=
    (fun u=>(measurable_stopped_of_indicator hS hJm hJ u).stronglyMeasurable : StronglyAdapted 𝓕 J₀).isStronglyProgressive_of_continuous
      (continuous_stopped_of_continuousOn hJ)
  have hOp : IsStronglyProgressive 𝓕 O₀ :=
    (fun u=>(measurable_stopped_of_indicator hS hOm hO u).stronglyMeasurable : StronglyAdapted 𝓕 O₀).isStronglyProgressive_of_continuous
      (continuous_stopped_of_continuousOn hO)
  let f (u : ℝ≥0) (ω : Ω) := J₀ u ω^2/(O₀ u ω-A₀ u ω)^2
  have hf : IsStronglyProgressive 𝓕 f := fun u=>
    (((hJp u).measurable.pow_const 2).div (((hOp u).measurable.sub (hAp u).measurable).pow_const 2)).stronglyMeasurable
  have h0 (u : ℝ≥0) : Measurable[𝓕 u] (fun ω=>O ω 0-A ω 0) := by
    have h := ((hOp.stronglyAdapted 0).measurable.sub (hAp.stronglyAdapted 0).measurable).mono (𝓕.le 0 u bot_le) le_rfl
    simpa [O₀,A₀] using h
  have hα (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>α ω u) := by
    have h := ((h0 u).mul (Real.measurable_exp.comp ((A1Asm.measurable_integral_of_progressive hf u).const_mul (-2)))).indicator
      (A1Common.measurableSet_le_stop hS u)
    apply A1Common.measurable_mask_congr _ h
    intro ω hω
    dsimp [α,combinedRetargetAlpha]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le u.coe_nonneg] at hs
    have hs' : s.toNNReal≤S ω := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans hω
    simp [f,J₀,O₀,A₀,min_eq_left hs',Real.coe_toNNReal _ hs.1]
  have hαc (ω : Ω) : ContinuousOn (α ω) (Icc 0 (S ω)) :=
    (combined_retarget_coefficients (S ω).coe_nonneg (hA ω) (hJ ω) (hO ω) (hgap ω)).2.1
  let α₀ (u : ℝ≥0) (ω : Ω) := α ω (min u (S ω):ℝ≥0)
  have hαp : IsStronglyProgressive 𝓕 α₀ :=
    (fun u=>(measurable_stopped_of_indicator hS hα hαc u).stronglyMeasurable : StronglyAdapted 𝓕 α₀).isStronglyProgressive_of_continuous
      (continuous_stopped_of_continuousOn hαc)
  let g (u : ℝ≥0) (ω : Ω) := α₀ u ω*J₀ u ω^2/(O₀ u ω-A₀ u ω)^3
  have hg : IsStronglyProgressive 𝓕 g := fun u=>
    (((hαp u).measurable.mul ((hJp u).measurable.pow_const 2)).div
      (((hOp u).measurable.sub (hAp u).measurable).pow_const 3)).stronglyMeasurable
  refine fun u=>⟨hα u,?_⟩
  have h := (measurable_const.sub ((A1Asm.measurable_integral_of_progressive hg u).const_mul 2)).indicator
    (A1Common.measurableSet_le_stop hS u)
  apply A1Common.measurable_mask_congr _ h
  intro ω hω
  dsimp [β,combinedRetargetBeta]
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le u.coe_nonneg] at hs
  have hs' : s.toNNReal≤S ω := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans hω
  simp [g,α₀,J₀,O₀,A₀,α,min_eq_left hs',Real.coe_toNNReal _ hs.1]

end IGBlueprint.Lib.N3_2
