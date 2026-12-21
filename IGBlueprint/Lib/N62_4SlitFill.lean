import InteractingSLE.Spec.Sec7.Lemma77Sep
import IGBlueprint.Lib.N62_4DoublePiece

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE HalfPlaneSep
open QuantumZipper (H)

/-- A fresh simple slit after the last real contact contributes its
own points to the old filling and creates no additional pockets.
The attaching point may be real. -/
theorem fillH_append_interior_slit {η : ℝ≥0 → ℂ} {s t : ℝ≥0}
    (hst : s<t) (hc : Continuous η) (hi : InjOn η (Icc 0 t))
    (hreal : (η s).im=0) (hH : ∀ u∈Ioc s t,0<(η u).im) :
    fillH (η '' Icc 0 t) ⊆ fillH (η '' Icc 0 s) ∪ η '' Icc s t := by
  let F := η '' Icc 0 s
  let S := η '' Icc s t
  have hF : IsCompact F := isCompact_Icc.image hc
  have hS : IsCompact S := isCompact_Icc.image hc
  have hScomp : IsPreconnected Sᶜ :=
    Sec7.isPreconnected_compl_image_Icc hst hc.continuousOn
      (hi.mono (Icc_subset_Icc_left (by positivity)))
  obtain ⟨R,hR,hRsub⟩ := (hF.union hS).isBounded.subset_ball_lt 0 0
  have hFs : F⊆ball 0 R := subset_union_left.trans hRsub
  have hSs : S⊆ball 0 R := subset_union_right.trans hRsub
  have hinter : (F∪lowerDisc R)∩S={η s} := by
    ext z
    constructor
    · rintro ⟨hz,⟨u,hu,rfl⟩⟩
      have hus : u=s := by
        rcases hz with ⟨v,hv,he⟩|hlow
        · have huv : v=u := hi ⟨hv.1,hv.2.trans hst.le⟩ ⟨by positivity,hu.2⟩ he
          exact le_antisymm (huv ▸ hv.2) hu.1
        · by_contra hn
          have h := hH u ⟨lt_of_le_of_ne hu.1 (Ne.symm hn),hu.2⟩
          exact (notMem_lowerDisc_of_mem_H h) hlow
      rw [hus]
      exact mem_singleton _
    · rintro rfl
      exact ⟨Or.inl ⟨s,⟨by positivity,le_rfl⟩,rfl⟩,⟨s,⟨le_rfl,hst.le⟩,rfl⟩⟩
  have hUnion : η '' Icc 0 t=F∪S := by
    rw [←image_union,Icc_union_Icc_eq_Icc (by positivity) hst.le]
  intro z hz
  by_contra hn
  have hnotF : z∉fillH F := fun h=>hn (Or.inl h)
  have hnotS : z∉S := fun h=>hn (Or.inr h)
  have hJordan : z∈WangWu.jordanOut S := by
    refine ⟨hnotS,?_⟩
    rw [hScomp.connectedComponentIn (show z∈Sᶜ from hnotS)]
    intro hb
    exact NormedSpace.unbounded_univ ℝ ℂ (by rw [←union_compl_self S]; exact hS.isBounded.union hb)
  have hLive := Sec7.mem_H_diff_fillH_union_of_mem_jordanOut hF hS hR hFs hSs
    (by rw [hinter]; exact isPreconnected_singleton) ⟨hz.1,hnotF⟩ hJordan
  exact hLive.2 (hUnion ▸ hz)

end IGBlueprint.Lib.N62_4
