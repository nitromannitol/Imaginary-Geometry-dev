import IGBlueprint.Lib.N30_1Component

/-! A finite cover by nondegenerate connected sets forces each face to have finitely many
nondegenerate complementary continua. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N30_1FiniteComponents

variable {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  [CompactSpace X]

/-- The complement of a face has finitely many components, each containing one full member of
the given cover. The compactness and nondegeneracy are the inputs for circular uniformization
on the sphere. -/
theorem finite_complementary_components {O A : Set X} {ι : Type*} [Finite ι]
    (hO : IsOpen O) (hA : IsComp O A) (K : ι → Set X)
    (hK : ∀ i, IsConnected (K i) ∧ (K i).Nontrivial) (hcover : Oᶜ = ⋃ i, K i) :
    (componentsOf Aᶜ).Finite ∧ ∀ C ∈ componentsOf Aᶜ,
      IsCompact C ∧ IsConnected C ∧ C.Nontrivial := by
  choose p hp using fun i => (hK i).1.nonempty
  obtain ⟨hEq, hsub⟩ := N30_1Component.componentsOf_compl_eq_range hO hA K p hp
    (fun i => (hK i).1.isPreconnected) hcover
  have hclosed : IsClosed Aᶜ := (SphereTopology.isRegion_of_isComp hO hA).1.isClosed_compl
  refine ⟨hEq ▸ finite_range _, fun C hC => ?_⟩
  obtain ⟨i, hi⟩ := hsub C hC
  have hnt := (hK i).2.mono hi
  obtain ⟨z, hz, rfl⟩ := hC
  have hcl : closure (connectedComponentIn Aᶜ z) ⊆ Aᶜ :=
    closure_minimal (connectedComponentIn_subset _ _) hclosed
  have hc := isConnected_connectedComponentIn_iff.mpr hz
  have hCc : IsClosed (connectedComponentIn Aᶜ z) :=
    closure_subset_iff_isClosed.mp
      (hc.closure.isPreconnected.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hz)) hcl)
  exact ⟨hCc.isCompact, hc, hnt⟩

end IGBlueprint.Lib.N30_1FiniteComponents
