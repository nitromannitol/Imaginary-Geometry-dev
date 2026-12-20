import IGBlueprint.Lib.N5_2PocketBuffer

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L
open QuantumZipper (Hbar)

/-- The countable physical family contains a suitable buffer for every
compact prefix in any eligible pocket, with no dependence of the
family itself on that holder. -/
theorem select_pocket_buffer {Fset : Set {N : Nest // N.valid}}
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    {p : Pocket} {c : Curve} (hp : p.ofChord c) {x y : ℝ} (hx : x∈p.side.ray)
    (h0 : p.chart (realPt x)=realPt y) {K : Set ℂ} (hK : IsCompact K) (hKH : K⊆Hbar)
    (hbase : ∀ z∈K,z.im=0 → z.re+x∈p.side.ray) :
    let F := embedAt p.chart x y
    ∃ N∈Fset,F '' (pt '' K)⊆closure (onSphere N.val.inner.inside)\N.val.inner.edge.trace ∧
      MapsTo (translate (y:ℂ)) (closure (onSphere N.val.outer.inside)) (onSphere p.dom∪p.base) := by
  intro F
  obtain ⟨D,hD,hKD,hSafe⟩ := exists_physical_buffer hp hx h0 hK hKH hbase
  let L := F '' (pt '' K)
  let V : Set (closure half) := {z|translate (y:ℂ) z.val∈onSphere p.dom∪p.base}
  let J : Set (closure half) := Subtype.val ⁻¹' L
  have hKhalf : pt '' K⊆closure half := by
    rintro _ ⟨z,hz,rfl⟩
    exact N4_5.pt_mem_closure_half (hKH hz)
  have hFc : ContinuousOn F (closure half) :=
    (N5_2.continuous_translate (-(y:ℂ))).comp_continuousOn ((pocket_chart hp).1.comp
      (N5_2.continuous_translate (x:ℂ)).continuousOn (translate_closure (by simp)))
  have hL : IsCompact L := (hK.image OnePoint.continuous_coe).image_of_continuousOn (hFc.mono hKhalf)
  haveI : CompactSpace (closure half : Set Sph) := isCompact_iff_compactSpace.1 (isClosed_closure.isCompact)
  have hJ : IsCompact J := (hL.isClosed.preimage continuous_subtype_val).isCompact
  have hV : IsOpen V := translated_safe_open hp y
  have hD' : closure (onSphere D.inner.inside)⊆closure half := closure_mono (fun z hz=>by
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,inside_le_hWin hD.1 hw,rfl⟩)
  have hI : J⊆innerRelative D := fun z hz=>innerRelative_of_mem hD (hKD hz).1 (hKD hz).2
  have hO : outerRelative D⊆V := fun z hz=>hSafe hz
  obtain ⟨N,hN,hJN,hNV⟩ := hF ⟨D,hD⟩ J V hJ hV hI hO
  refine ⟨N,hN,?_,?_⟩
  · intro z hz
    have hzh : z∈closure half := hD' (hKD hz).1
    have he := hJN (show (⟨z,hzh⟩:closure half)∈J from hz)
    have h : (⟨z,hzh⟩:closure half)∈Subtype.val ⁻¹' closure (onSphere N.val.inner.inside) := interior_subset he.1
    exact ⟨h,he.2⟩
  · intro z hz
    have hzh : z∈closure half := closure_mono (fun z hz=>by
      obtain ⟨w,hw,rfl⟩ := hz
      exact ⟨w,inside_le_hWin N.property.2.2.1 hw,rfl⟩) hz
    exact hNV (show (⟨z,hzh⟩:closure half)∈outerRelative N.val from hz)

end IGBlueprint.Lib.N5_2
