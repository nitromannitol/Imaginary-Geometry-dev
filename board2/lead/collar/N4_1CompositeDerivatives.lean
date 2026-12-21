import IGBlueprint.Lib.N4_1PassiveChart
import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow

/-! The first two derivatives of the complete chart are explicit
functions of the passive Möbius coefficients and the first two
reflected map-out derivatives. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem mobC_deriv_hasDerivAt {a t : ℝ} {w vk : ℝ≥0 → ℝ} {z : ℂ}
    (hz : z ≠ (vk t.toNNReal : ℂ)) :
    HasDerivAt (deriv (mobC a w vk t)) (2 * (alpha a w vk t : ℂ) / ((vk t.toNNReal : ℂ)-z)^3) z := by
  have h := ZhanGT4.hasDerivAt_const_div_pow (alpha a w vk t : ℂ) 1
    ((hasDerivAt_const z (vk t.toNNReal : ℂ)).sub (hasDerivAt_id' z)) (sub_ne_zero.2 hz.symm)
  have he : deriv (mobC a w vk t) =ᶠ[𝓝 z] (fun q => (alpha a w vk t : ℂ) / ((vk t.toNNReal : ℂ)-q)^2) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({(vk t.toNNReal : ℂ)}ᶜ) from hz)] with q hq
    exact (mobC_hasDerivAt hq).deriv
  apply (h.congr_of_eventuallyEq he).congr_deriv
  simp only [Pi.sub_apply,zero_sub,mul_neg,neg_neg,Nat.cast_one]
  ring

theorem composite_spatial_derivatives {a t : ℝ} {w vk : ℝ≥0 → ℝ} {z : ℂ}
    (hz : z ≠ (vk t.toNNReal : ℂ)) {D : Set ℂ} (hD : IsOpen D) {R : ℂ → ℂ}
    (hR : DifferentiableOn ℂ R D) (hm : mobC a w vk t z ∈ D) :
    let M := mobC a w vk t
    let F := R ∘ M
    let b := (alpha a w vk t : ℂ)/((vk t.toNNReal : ℂ)-z)^2
    let c := 2*(alpha a w vk t : ℂ)/((vk t.toNNReal : ℂ)-z)^3
    deriv F z = deriv R (M z)*b ∧
    deriv (deriv F) z = deriv (deriv R) (M z)*b^2+deriv R (M z)*c := by
  intro M F b c
  have hM : HasDerivAt M b z := mobC_hasDerivAt hz
  have hM' : HasDerivAt (deriv M) c z := mobC_deriv_hasDerivAt hz
  have hRd := (hR.differentiableAt (hD.mem_nhds hm)).hasDerivAt
  have hRdd := ((hR.deriv hD).differentiableAt (hD.mem_nhds hm)).hasDerivAt
  have heq : deriv F =ᶠ[𝓝 z] (fun q => deriv R (M q)*deriv M q) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({(vk t.toNNReal : ℂ)}ᶜ) from hz),
      hM.continuousAt.tendsto.eventually (hD.mem_nhds hm)] with q hq hMq
    exact ((hR.differentiableAt (hD.mem_nhds hMq)).hasDerivAt.comp q (mobC_hasDerivAt hq)).deriv.trans
      (congrArg (fun x => deriv R (M q)*x) (mobC_hasDerivAt hq).deriv.symm)
  refine ⟨(hRd.comp z hM).deriv,?_⟩
  have h := ((hRdd.comp z hM).mul hM').congr_of_eventuallyEq heq
  rw [h.deriv,hM.deriv]
  simp only [Function.comp_apply]
  change deriv (deriv R) (M z) * b * b + deriv R (M z) * c = _
  ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mobC_deriv_hasDerivAt
#print axioms IGBlueprint.Lib.N4_1.composite_spatial_derivatives
