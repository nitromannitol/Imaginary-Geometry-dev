import IGBlueprint.Lib.N11_4AwtTip
import IGBlueprint.Lib.N11_4TffGat

/-! # Node 11.4, `ExitStep`: a way which starts at the tip lies in the domain

Near its end a simple arc does not separate (`N11_4Awt.tip_local`). So if near the tip the set `F` which is cut out is one simple arc, there is one component of
`half \ F` only, and a way from the tip off `F` begins in it. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **The way from the tip lies in the domain which has the tip on its boundary.** -/
theorem tip_region {F U O : Set Sph} {c γ : ℝ → Sph} {T : ℝ} (hU : IsComp (half \ F) U) (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1))
    (hcF : c '' Icc 0 1 ⊆ F) (hO : IsOpen O) (hOh : O ⊆ half) (h0 : c 0 ∈ O) (hOF : ∀ p ∈ O, p ∈ F → p ∈ c '' Icc 0 1) (hcl : c 0 ∈ closure U)
    (hT : 0 < T) (hγ : ContinuousOn γ (Icc 0 T)) (γ0 : γ 0 = c 0) (hoff : MapsTo γ (Ioo 0 T) (half \ F)) : MapsTo γ (Ioo 0 T) U := by
  obtain ⟨z₀, -, hz⟩ := hOh h0
  obtain ⟨O', hO', hj⟩ := N11_4Awt.tip_local hc hi hz.symm hO h0
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.1 hcl O' hO'
  obtain ⟨z, -, e⟩ := hU
  have hUs : U ⊆ half \ F := e ▸ connectedComponentIn_subset _ _
  have h1 : c 0 ∈ closure (γ '' Ioo 0 T) := by
    have := ((hγ 0 ⟨le_rfl, hT.le⟩).mono Ioo_subset_Icc_self).mem_closure_image (by rw [closure_Ioo hT.ne]; exact ⟨le_rfl, hT.le⟩)
    rwa [γ0] at this
  obtain ⟨_, hm, r, hr, rfl⟩ := mem_closure_iff_nhds.1 h1 O' hO'
  obtain ⟨E, e1, e2, e3, e4, e5⟩ := hj y hy (γ r) hm (fun k => (hUs hyU).2 (hcF k)) fun k => (hoff hr).2 (hcF k)
  have hE : E ⊆ half \ F := fun q hq => ⟨hOh (e4 hq), fun k => disjoint_left.1 e5 hq (hOF q (e4 hq) k)⟩
  have h2 : IsPreconnected (E ∪ γ '' Ioo 0 T) := e1.union _ e3 ⟨r, hr, rfl⟩ (isPreconnected_Ioo.image _ (hγ.mono Ioo_subset_Icc_self))
  have h3 : E ∪ γ '' Ioo 0 T ⊆ half \ F := union_subset hE hoff.image_subset
  intro t ht
  rw [e] at hyU ⊢
  rw [connectedComponentIn_eq hyU]
  exact h2.subset_connectedComponentIn (Or.inl e2) h3 (Or.inr ⟨t, ht, rfl⟩)

end IGBlueprint.Lib.N11_4Tgi
