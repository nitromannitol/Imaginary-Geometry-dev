import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N30_1Puncture

/-! A finite preconnected cover of a punctured boundary makes every corresponding fiber
in a disk chart finite. This is the topological counting step for a disk in a collar. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N30_1DiskFiber

/-- An open connected set is a complementary component of any closed set containing its
frontier and missing its interior. -/
theorem isComp_compl_of_frontier_subset {U F : Region} (hU : IsRegion U)
    (hdis : Disjoint U F) (hfr : frontier U ⊆ F) : IsComp Fᶜ U := by
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hUF : U ⊆ Fᶜ := disjoint_left.mp hdis
  refine ⟨x, hUF hx, subset_antisymm (hU.2.isPreconnected.subset_connectedComponentIn hx hUF) ?_⟩
  have hcover : Fᶜ ⊆ U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact Or.inl hyU
    · exact Or.inr fun hyC => hy (hfr (hU.1.frontier_eq.symm ▸ ⟨hyC, hyU⟩))
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU.1
    isClosed_closure.isOpen_compl (disjoint_left.mpr fun _ hu hc => hc (subset_closure hu))
    ((connectedComponentIn_subset _ _).trans hcover) ⟨x, mem_connectedComponentIn (hUF hx), hx⟩

/-- Every component of a finite union of preconnected sets contains one of the pieces. -/
theorem finite_componentsOf_of_cover {X : Type} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {S : Set X} (E : ι → Set X) (hE : ∀ i, IsPreconnected (E i)) (hS : S = ⋃ i, E i) :
    (componentsOf S).Finite := by
  classical
  let J := {i : ι // (E i).Nonempty}
  let p : J → X := fun i => i.2.choose
  refine (finite_range (fun i : J => connectedComponentIn S (p i))).subset ?_
  intro T hT
  obtain ⟨x, hx, rfl⟩ := hT
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hS ▸ hx)
  have hES : E i ⊆ S := fun _ hy => hS.symm ▸ mem_iUnion.mpr ⟨i, hy⟩
  let j : J := ⟨i, x, hi⟩
  have hpC := (hE i).subset_connectedComponentIn hi hES j.2.choose_spec
  exact ⟨j, (connectedComponentIn_eq hpC).symm⟩

/-- A point has a finite fiber on the source circle of an extended disk chart if a closed
set covering the target frontier minus that point has a finite preconnected cover. -/
theorem finite_accesses_of_cover {f : SphereMap} {U F : Region} (hf : Extended f disc U)
    (hF : IsClosed F) (hdis : Disjoint U F) (hfr : frontier U ⊆ F)
    {ι : Type*} [Finite ι] (p : Sph) (E : ι → Set Sph)
    (hE : ∀ i, IsPreconnected (E i)) (hcover : F \ {p} = ⋃ i, E i) :
    (accesses f p).Finite := by
  have hc := finite_componentsOf_of_cover E hE hcover
  have hb := SectorSeparation.accesses_le hF
    (isComp_compl_of_frontier_subset hf.1.2.1 hdis hfr) hf p hc
  exact encard_lt_top_iff.mp (hb.trans_lt hc.encard_lt_top)

end IGBlueprint.Lib.N30_1DiskFiber
