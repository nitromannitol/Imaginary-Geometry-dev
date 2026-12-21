import IGBlueprint.Lib.N14_2Traversal

/-! Dilation and reciprocal reflection send complementary components
of the trace to the corresponding components of the transformed slit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2

def dilationHomeo {a : ℝ} (ha : 0 < a) : Sph ≃ₜ Sph where
  toFun := dilation a
  invFun := dilation a⁻¹
  left_inv x := congrFun (N61_1.dil_inv_comp ha.ne') x
  right_inv x := by
    have h := N61_1.dil_inv_comp (inv_ne_zero ha.ne')
    rw [inv_inv] at h
    exact congrFun h x
  continuous_toFun := N17_2Rev.continuous_dilation ha
  continuous_invFun := N17_2Rev.continuous_dilation (inv_pos.mpr ha)

def inversionHomeo : Sph ≃ₜ Sph :=
  ⟨anti_invol.toPerm,continuous_antiExchange,continuous_antiExchange⟩

theorem component_image {A U : Region} (h : IsComp Aᶜ U) (e : Sph ≃ₜ Sph) :
    IsComp (e '' A)ᶜ (e '' U) := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [← image_compl_eq e.bijective]
  exact ⟨e x,mem_image_of_mem e hx,e.image_connectedComponentIn hx⟩

theorem region_image {U : Region} (e : Sph ≃ₜ Sph) (h : IsRegion U) :
    IsRegion (e '' U) := ⟨e.isOpenMap _ h.1,h.2.image e e.continuous.continuousOn⟩

theorem slit_excludes {c : Curve} {U : Region} (h : IsComp c.traceᶜ U)
    (h₀ : c.start = pt 0) (h₁ : c.finish = pole) : pt 0 ∉ U ∧ pole ∉ U := by
  obtain ⟨x,_,rfl⟩ := h
  exact ⟨fun he => connectedComponentIn_subset _ _ he ⟨0,⟨le_rfl,zero_le_one⟩,h₀⟩,
    fun he => connectedComponentIn_subset _ _ he ⟨1,⟨zero_le_one,le_rfl⟩,h₁⟩⟩

theorem dilation_coord (a : ℝ) (f : SphereMap) :
    localCoord (dilation a ∘ f) = fun z => (a : ℂ) * localCoord f z := by
  funext z
  change value (dilation a (f (pt z))) = (a : ℂ) * value (f (pt z))
  cases f (pt z) using OnePoint.rec with
  | infty => exact (mul_zero _).symm
  | coe w => rfl

theorem dilation_chart {a : ℝ} (ha : 0 < a) {f : SphereMap} {U : Region}
    (hf : ChordChart f U (pt 0) pole) :
    ChordChart (dilation a ∘ f) (dilation a '' U) (pt 0) pole := by
  obtain ⟨⟨⟨hH,hU,hb,hc,hd⟩,hcl⟩,h₀,h₁⟩ := hf
  let e := dilationHomeo ha
  have he : BijOn e U (e '' U) := e.injective.injOn.bijOn_image
  refine ⟨⟨⟨hH,region_image e hU,he.comp hb,e.continuous.comp_continuousOn hc,?_⟩,
      e.continuous.comp_continuousOn hcl⟩,?_,?_⟩
  · intro z hz hn
    rw [dilation_coord]
    exact (hd z hz fun h => hn (by rw [Function.comp_apply,h];rfl)).const_mul (a : ℂ)
  · rw [Function.comp_apply,h₀]
    change pt ((a : ℂ)*0) = pt 0
    rw [mul_zero]
  · rw [Function.comp_apply,h₁];rfl

end IGBlueprint.Lib.N14_2
