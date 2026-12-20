import IGBlueprint.Lib.N14_2Slit

/-! Antiholomorphic change on both sides of a slit chart. Interior
points map to finite nonzero values by exclusion of the two ends. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2

theorem slit_value {f : SphereMap} {U : Region} (hf : ChordChart f U (pt 0) pole)
    (hu : pt 0 ∉ U ∧ pole ∉ U) {w : ℂ} (hw : w ∈ H) :
    f (pt w) = pt (localCoord f w) ∧ localCoord f w ≠ 0 ∧ f (pt w) ≠ pole := by
  have hv : f (pt w) ∈ U := hf.1.1.2.2.1.1 (N6_6.pt_mem_half hw)
  have hp : f (pt w) ≠ pole := fun h => hu.2 (h ▸ hv)
  obtain ⟨v,he⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have hl : localCoord f w = v := by
    change value (f (pt w)) = _
    rw [← he];rfl
  rw [hl]
  refine ⟨he.symm,fun h => hu.1 ?_,hp⟩
  have hv' : pt v ∈ U := by
    change (v : Sph) ∈ U
    rw [he]
    exact hv
  simpa only [h] using hv'

theorem inversion_deriv {f : SphereMap} {U : Region} (hf : ChordChart f U (pt 0) pole)
    (hu : pt 0 ∉ U ∧ pole ∉ U) {z : ℂ} (hz : z ∈ H) :
    DifferentiableAt ℂ (localCoord (antiExchange ∘ f ∘ antiExchange)) z := by
  have ha := anti_upper hz
  have hv := slit_value hf hu ha
  have hd := hf.1.1.2.2.2.2 _ (N6_6.pt_mem_half ha) hv.2.2
  have hd' : DifferentiableAt ℂ (conj ∘ localCoord f ∘ conj) z⁻¹ :=
    differentiableAt_conj_conj_iff.2 hd
  have he : DifferentiableAt ℂ (fun w => (conj (localCoord f (conj (w⁻¹))))⁻¹) z :=
    (hd'.comp z (differentiableAt_id.inv (upper_ne_zero hz))).inv (by simpa using hv.2.1)
  apply he.congr_of_eventuallyEq
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [ho.mem_nhds hz] with w hw
  have hy := slit_value hf hu (anti_upper hw)
  change value (antiExchange (f (antiExchange (pt w)))) = _
  rw [anti_pt (upper_ne_zero hw),hy.1,anti_pt hy.2.1]
  change conj ((localCoord f (conj (w⁻¹)))⁻¹) = _
  rw [map_inv₀]

theorem inverted_chart {f : SphereMap} {U : Region} (hf : ChordChart f U (pt 0) pole)
    (hu : pt 0 ∉ U ∧ pole ∉ U) :
    ChordChart (antiExchange ∘ f ∘ antiExchange) (antiExchange '' U) (pt 0) pole := by
  have hH : BijOn antiExchange half half := by
    refine ⟨anti_half,anti_invol.injective.injOn,fun z hz => ?_⟩
    exact ⟨_,anti_half hz,anti_invol z⟩
  have hU : BijOn antiExchange U (antiExchange '' U) :=
    anti_invol.injective.injOn.bijOn_image
  have hc := continuous_antiExchange.comp_continuousOn
    (hf.1.2.comp continuous_antiExchange.continuousOn mapsTo_antiExchange)
  refine ⟨⟨⟨hf.1.1.1,region_image inversionHomeo hf.1.1.2.1,
    hU.comp (hf.1.1.2.2.1.comp hH),hc.mono subset_closure,
    fun _ hz _ => inversion_deriv hf hu (N6_6.mem_of_pt_mem_half hz)⟩,hc⟩,?_,?_⟩
  · simp only [Function.comp_apply,anti_zero,hf.2.2,anti_pole]
  · simp only [Function.comp_apply,anti_pole,hf.2.1,anti_zero]

end IGBlueprint.Lib.N14_2
