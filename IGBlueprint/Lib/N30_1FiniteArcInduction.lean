import IGBlueprint.Lib.N30_1RegularCut
import IGBlueprint.Lib.N30_1WindowFibers

/-! Induction over finitely many actual simple recorded curves. The
remaining geometric input is the finite visit-time frontier and the
retained-side test at regular contacts. Finite fibers of every chosen
circular chart are proved from smoothness and the finite simple
recorded arcs, not assumed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_1FiniteArcInduction

/-- A component after a further cut belongs to an old component and
is also a component of that old component with the new cut removed. -/
theorem exists_old_component {X : Type} [TopologicalSpace X] {U K B : Set X}
    (hB : IsComp (U \ K) B) :
    ∃ A : Set X, IsComp U A ∧ IsComp (A \ K) B := by
  obtain ⟨z,hz,rfl⟩ := hB
  let A := connectedComponentIn U z
  let B := connectedComponentIn (U \ K) z
  have hBA : B ⊆ A := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hz) ((connectedComponentIn_subset _ _).trans sdiff_subset)
  have hBcut : B ⊆ A \ K := fun x hx => ⟨hBA hx,(connectedComponentIn_subset _ _ hx).2⟩
  have hz' : z ∈ A \ K := ⟨mem_connectedComponentIn hz.1,hz.2⟩
  refine ⟨A,⟨z,hz.1,rfl⟩,z,hz',subset_antisymm ?_ ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) hBcut
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz') ((connectedComponentIn_subset _ _).trans
        (fun x hx => ⟨connectedComponentIn_subset _ _ hx.1,hx.2⟩))

/-- The finite-arc argument conditional on circular uniformization and
the local contact classification. It applies to all subsets of the
actual recorded simple curves in a smooth bounded window. -/
theorem finiteExceptions_finite_simple_records {m : ℕ} {V : Window}
    (hV : smoothBoundary V) (hVc : IsCompact (closure (points V)))
    (c : Fin m → Curve) (hSimple : ∀ i, (c i).Simple)
    (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    (hUniform : ∀ (S : Finset (Fin m)) (A : Set ℂ),
      IsComp (points V \ ⋃ i ∈ S, (c i).finiteTrace) A →
      ∃ (O : Set ℂ) (F : SphereMap), circularDomain O ∧ Extended F (pt '' O) (pt '' A))
    (hContacts : ∀ (S : Finset (Fin m)) (i : Fin m), i ∉ S →
      ∀ (A O : Set ℂ) (F : SphereMap),
      IsComp (points V \ ⋃ j ∈ S, (c j).finiteTrace) A →
      circularDomain O → Extended F (pt '' O) (pt '' A) →
      {x ∈ frontier O | localCoord F x ∉ frontier (points V) ∧
        ¬∃ j, oneSidedAccess (c j) A O (localCoord F) x}.Finite →
      ∃ E : Set ℝ, E.Finite ∧
        frontier (closure (Ioo 0 1 ∩ (value ∘ (c i).run) ⁻¹' A)) ⊆ E ∧
        ∀ τ ∈ Ioo 0 1 ∩ closure (Ioo 0 1 ∩ (value ∘ (c i).run) ⁻¹' A),
          τ ∉ E → value ((c i).run τ) ∉ A →
          ∃ x ∈ frontier O, localCoord F x = value ((c i).run τ) ∧
            ∃ H₀ : ℂ ≃ₜ ℂ, H₀ 0 = localCoord F x ∧ H₀ '' (H ∩ D) ⊆ A ∧
              (∀ᶠ z in 𝓝[O] x, localCoord F z ∈ H₀ '' (H ∩ D)) ∧
              ∀ᶠ v in 𝓝[Ioo 0 1 ∩ (value ∘ (c i).run) ⁻¹' A] τ,
                value ((c i).run v) ∈ H₀ '' (H ∩ D)) :
    ∀ (S : Finset (Fin m)) (A : Set ℂ), IsComp (points V \ ⋃ i ∈ S, (c i).finiteTrace) A →
      finiteExceptions c V A := by
  have hAc (S : Finset (Fin m)) (A : Set ℂ)
      (hA : IsComp (points V \ ⋃ i ∈ S, (c i).finiteTrace) A) : IsCompact (closure A) :=
    hVc.of_isClosed_subset isClosed_closure
      (closure_mono ((SphereTopology.isComp_subset hA).trans sdiff_subset))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro A hA
    obtain ⟨O,F,hO,hF⟩ := hUniform ∅ A hA
    have hA' : IsComp (points V) A := by simpa using hA
    have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
    have hAo := OnePoint.isOpen_image_coe.1 hF.1.2.1.1
    have hfr : frontier A ⊆ frontier (points V) := by
      intro p hp
      refine V.isOpen.frontier_eq.symm ▸
        ⟨closure_mono (SphereTopology.isComp_subset hA') (frontier_subset_closure hp),?_⟩
      exact SphereTopology.frontier_subset_compl_of_isComp V.isOpen hA' hp
    refine ⟨O,F,hO,hF,finite_empty.subset ?_⟩
    rintro x ⟨hx,hn,hbad⟩
    exact (hn (hfr (N30_1Chart.mapsTo_frontier hF hOo hAo (hAc ∅ A hA) hx))).elim
  | @insert i S hi IH =>
    intro B hB
    have hEq : points V \ ⋃ j ∈ insert i S, (c j).finiteTrace =
        (points V \ ⋃ j ∈ S, (c j).finiteTrace) \ (c i).finiteTrace := by
      rw [Finset.set_biUnion_insert]
      ext z
      simp only [Set.mem_sdiff,mem_union]
      tauto
    obtain ⟨A,hA,hBA⟩ := exists_old_component (hEq ▸ hB)
    obtain ⟨O,F,hO,hF,hOld⟩ := IH A hA
    obtain ⟨P,G,hP,hG⟩ := hUniform (insert i S) B hB
    obtain ⟨E,hE,hfront,hreg⟩ := hContacts S i hi A O F hA hO hF hOld
    have hAcompact := hAc S A hA
    have hBcompact := hAc (insert i S) B hB
    have hfinOld : ∀ p ∈ frontier A, (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite :=
      fun p _ => N30_1WindowFibers.finite_fiber_of_record_subset hV c hSimple hfin S hA
        hAcompact hO hF p
    have hfinNew : ∀ p ∈ frontier B, (frontier P ∩ (localCoord G) ⁻¹' {p}).Finite :=
      fun p _ => N30_1WindowFibers.finite_fiber_of_record_subset hV c hSimple hfin (insert i S) hB
        hBcompact hP hG p
    obtain ⟨l,a,R,hR,hdis,hOeq⟩ := hO
    exact N30_1RegularCut.finiteExceptions_after_regular_cut a R hR hdis hOeq hP hF hG
      hAcompact hBcompact hOld hfinOld hfinNew hfin i (hSimple i) hE hfront hreg hBA

end IGBlueprint.Lib.N30_1FiniteArcInduction
