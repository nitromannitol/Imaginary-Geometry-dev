import IGBlueprint.Lib.N15_4PhysicalBuffer
import IGBlueprint.Lib.N5_2PhysicalCapFamily

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 N4_1
open QuantumZipper (Hbar)

/-- Once a compact physical prefix has one buffered nest, a fixed countable
family supplies a nest inside the same relative open safe region. -/
theorem select_physical_buffer {Fset : Set {N : Nest // N.valid}}
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    {L : Set Sph} (hL : IsCompact L) {V : Set (closure half)} (hV : IsOpen V)
    {D : Nest} (hD : D.valid)
    (hKD : L⊆closure (onSphere D.inner.inside)\D.inner.edge.trace) (hDV : outerRelative D⊆V) :
    ∃ N∈Fset,L⊆closure (onSphere N.val.inner.inside)\N.val.inner.edge.trace ∧ outerRelative N.val⊆V := by
  let J : Set (closure half) := Subtype.val ⁻¹' L
  haveI : CompactSpace (closure half : Set Sph) := isCompact_iff_compactSpace.1 (isClosed_closure.isCompact)
  have hJ : IsCompact J := (hL.isClosed.preimage continuous_subtype_val).isCompact
  have hD' : closure (onSphere D.inner.inside)⊆closure half := closure_mono (fun z hz=>by
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,inside_le_hWin hD.1 hw,rfl⟩)
  have hI : J⊆innerRelative D := fun z hz=>innerRelative_of_mem hD (hKD hz).1 (hKD hz).2
  obtain ⟨N,hN,hJN,hNV⟩ := hF ⟨D,hD⟩ J V hJ hV hI hDV
  refine ⟨N,hN,?_,hNV⟩
  intro z hz
  have hzh : z∈closure half := hD' (hKD hz).1
  have he := hJN (show (⟨z,hzh⟩:closure half)∈J from hz)
  exact ⟨(show (⟨z,hzh⟩ : closure half)∈Subtype.val ⁻¹' closure (onSphere N.val.inner.inside) from interior_subset he.1),he.2⟩

end IGBlueprint.Lib.N15_4
