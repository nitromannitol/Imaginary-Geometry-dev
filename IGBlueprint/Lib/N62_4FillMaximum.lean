import IGBlueprint.Lib.N62_4SymmetricFill

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open InteractingSLE
open QuantumZipper (H Hbar)

/-- A closed planar filling with no new real points inherits every
upper-side holomorphic ball bound on its original compact boundary.
This is the maximum principle on each bounded complementary component. -/
theorem fill_upper_ball_bound {A : Set ℂ} (hA : IsCompact A)
    (hreal : ∀ x : ℝ,(x:ℂ)∈fillHoles A → (x:ℂ)∈A)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hc : ContinuousOn F Hbar)
    {p : ℂ} {R : ℝ} (hb : ∀ z∈A∩Hbar,‖F z-p‖≤R) :
    ∀ z∈fillHoles A∩Hbar,‖F z-p‖≤R := by
  intro z hz
  by_cases hzA : z∈A
  · exact hb z ⟨hzA,hz.2⟩
  have hzH : z∈H := by
    refine lt_of_le_of_ne (show 0≤z.im from hz.2) ?_
    intro he
    have hz' : z=(z.re:ℂ) := Complex.ext rfl (by simp [he.symm])
    exact hzA (hz'.symm ▸ hreal z.re (hz' ▸ hz.1))
  let C := connectedComponentIn Aᶜ z
  have hzC : z∈C := mem_connectedComponentIn hzA
  have hCb : Bornology.IsBounded C := hz.1
  have hCfill : C⊆fillHoles A := fun w hw=>by
    change Bornology.IsBounded (connectedComponentIn Aᶜ w)
    rw [←connectedComponentIn_eq hw]
    exact hCb
  have hn (w : ℂ) (hw : w∈C) : w.im≠0 := by
    intro he
    have he' : w=(w.re:ℂ) := Complex.ext rfl (by simp [he])
    exact (connectedComponentIn_subset _ _ hw) (he'.symm ▸ hreal w.re (he' ▸ hCfill hw))
  have hCH : C⊆H := by
    intro w hw
    by_contra hnot
    have hpw : w.im≤0 := le_of_not_gt hnot
    obtain ⟨u,hu,he⟩ := isPreconnected_connectedComponentIn.intermediate_value hw hzC
      continuous_im.continuousOn ⟨hpw,(show 0<z.im from hzH).le⟩
    exact hn u hu he
  have hcl : closure C⊆Hbar := closure_minimal (fun w hw=>(show 0<w.im from hCH hw).le)
    (isClosed_le continuous_const continuous_im)
  have hbc : ∀ w∈frontier C,‖F w-p‖≤R :=
    fun w hw=>hb w ⟨frontier_component_subset hA.isClosed z hw,hcl hw.1⟩
  have hD : DiffContOnCl ℂ (fun z=>F z-p) C :=
    ⟨(hd.mono hCH).sub_const _,(hc.mono hcl).sub continuousOn_const⟩
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hCb hD hbc (subset_closure hzC)

end IGBlueprint.Lib.N62_4
