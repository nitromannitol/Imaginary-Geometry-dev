import IGBlueprint.Lib.N3_2CombinedRetargetField
import InteractingSLE.Spec.ZhanGT4.DualSeedPath

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4

/-- The target normalization coefficients in the original own
capacity clock. This composes the two conformal changes before
applying Itô, so only one stochastic time change is needed. -/
def combinedRetargetAlpha (A J O : ℝ→ℝ) (t : ℝ) : ℝ :=
  (O 0-A 0)*Real.exp (-2*∫ s in (0:ℝ)..t,J s^2/(O s-A s)^2)

def combinedRetargetBeta (A J O : ℝ→ℝ) (t : ℝ) : ℝ :=
  -1-2*∫ s in (0:ℝ)..t,combinedRetargetAlpha A J O s*J s^2/(O s-A s)^3

/-- Actual time derivatives of the coefficients, using only true
continuous own-chart tip, first derivative, and target records. -/
theorem combined_retarget_coefficients {A J O : ℝ→ℝ} {T : ℝ} (hT : 0≤T)
    (hA : ContinuousOn A (Icc 0 T)) (hJ : ContinuousOn J (Icc 0 T))
    (hO : ContinuousOn O (Icc 0 T)) (hgap : ∀ t∈Icc 0 T,A t<O t) :
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    let α' t := -2*α t*J t^2/(O t-A t)^2
    let β' t := -2*α t*J t^2/(O t-A t)^3
    (∀ t,0<α t) ∧ ContinuousOn α (Icc 0 T) ∧ ContinuousOn β (Icc 0 T) ∧
    ContinuousOn α' (Icc 0 T) ∧ ContinuousOn β' (Icc 0 T) ∧
    (∀ t∈Icc 0 T,HasDerivWithinAt α (α' t) (Icc 0 T) t) ∧
    (∀ t∈Icc 0 T,HasDerivWithinAt β (β' t) (Icc 0 T) t) := by
  intro α β α' β'
  let f t := J t^2/(O t-A t)^2
  have hg : ∀ t∈Icc 0 T,O t-A t≠0 := fun t ht=>(sub_pos.2 (hgap t ht)).ne'
  have hf : ContinuousOn f (Icc 0 T) := (hJ.pow 2).div ((hO.sub hA).pow 2) fun t ht=>pow_ne_zero 2 (hg t ht)
  have hf' (t : ℝ) (ht : t∈Icc 0 T) := hasDerivWithinAt_integral_base_real hf ht
  have hαd (t : ℝ) (ht : t∈Icc 0 T) : HasDerivWithinAt α (α' t) (Icc 0 T) t := by
    have h := (((hf' t ht).const_mul (-2)).exp).const_mul (O 0-A 0)
    apply h.congr_deriv
    dsimp [f,α,α',combinedRetargetAlpha];ring
  have hαc : ContinuousOn α (Icc 0 T) := fun t ht=>(hαd t ht).continuousWithinAt
  let q t := α t*J t^2/(O t-A t)^3
  have hq : ContinuousOn q (Icc 0 T) := (hαc.mul (hJ.pow 2)).div ((hO.sub hA).pow 3)
    fun t ht=>pow_ne_zero 3 (hg t ht)
  have hβd (t : ℝ) (ht : t∈Icc 0 T) : HasDerivWithinAt β (β' t) (Icc 0 T) t := by
    have h := (hasDerivWithinAt_const t (Icc 0 T) (-1:ℝ)).sub
      ((hasDerivWithinAt_integral_base_real hq ht).const_mul 2)
    apply h.congr_deriv
    dsimp [β,β',q,combinedRetargetBeta];ring
  refine ⟨fun t=>mul_pos (sub_pos.2 (hgap 0 ⟨le_rfl,hT⟩)) (Real.exp_pos _),hαc,
    fun t ht=>(hβd t ht).continuousWithinAt,?_,?_,hαd,hβd⟩
  · exact ((continuousOn_const.mul hαc).mul (hJ.pow 2)).div ((hO.sub hA).pow 2)
      fun t ht=>pow_ne_zero 2 (hg t ht)
  · exact ((continuousOn_const.mul hαc).mul (hJ.pow 2)).div ((hO.sub hA).pow 3)
      fun t ht=>pow_ne_zero 3 (hg t ht)

/-- The transferred mark follows the exact composed Loewner flow.
The formula includes the moving normalization and the own-capacity
speed, and works for either of the two actual seed marks. -/
theorem combined_mark_derivative {A O V α J : ℝ} (hAV : A≠V) (hAO : A≠O)
    (hVO : V≠O) (hα : α≠0) :
    let H := α/(O-A)-1
    let M := α/(O-V)-1
    let speed := (α*J/(O-A)^2)^2
    -2*α*J^2/(O-A)^3+(-2*α*J^2/(O-A)^2)/(O-V)-
      α*(2*J^2/(O-A)-2*J^2/(V-A))/(O-V)^2=2*speed/(M-H) := by
  intro H M speed
  have hOA := sub_ne_zero.2 hAO.symm
  have hOV := sub_ne_zero.2 hVO.symm
  have hVA := sub_ne_zero.2 hAV.symm
  have hMH : M-H=α*(V-A)/((O-V)*(O-A)) := by
    dsimp [M,H];field_simp [hOA,hOV];ring
  rw [hMH]
  dsimp [speed]
  field_simp [hOA,hOV,hVA,hα]
  ring

end IGBlueprint.Lib.N3_2
