import IGBlueprint.Lib.N30_1ContactClassification

/-! Induction with an explicit invariant that every regular bank
belongs to an already observed record. Finite pairwise exceptional
values and the local side/coincidence tests then imply the visit-time
hypotheses of the actual geometric cut argument. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Classical

namespace IGBlueprint.Lib.N30_1LocalSideInduction

/-- A finite simple-record network has the finite-exception property
provided each actual face has a circular chart and each pair satisfies
the stated local side/coincidence tests off finitely many physical
values. The witnesses belong to the observed subset itself. -/
theorem finiteExceptions_of_pairwise_side_tests {m : ℕ} {V : Window}
    (hV : smoothBoundary V) (hVc : IsCompact (closure (points V)))
    (c : Fin m → Curve) (hSimple : ∀ i, (c i).Simple)
    (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    (hVtrace : ∀ i, (c i).finiteTrace ⊆ points V)
    (hUniform : ∀ (S : Finset (Fin m)) (A : Set ℂ),
      IsComp (points V \ ⋃ i ∈ S, (c i).finiteTrace) A →
      ∃ (O : Set ℂ) (F : SphereMap), circularDomain O ∧ Extended F (pt '' O) (pt '' A))
    (hTests : ∀ i j : Fin m, i ≠ j → ∃ Bad : Set ℂ, Bad.Finite ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, value ((c i).run τ) ∉ Bad →
        ∀ (E : ℂ ≃ₜ ℂ) (s t : ℝ), 0 ≤ s → s < t → t ≤ 1 →
          ((c j).part s t).Simple → E 0 = value ((c i).run τ) →
          E '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' ((c j).part s t).openTrace →
          (∀ᶠ z in 𝓝 τ, value ((c i).run z) ∈ (c j).finiteTrace) ∨
          ((∀ᶠ z in 𝓝 τ, z ∈ closure {v | value ((c i).run v) ∉ (c j).finiteTrace}) ∧
            ((∀ᶠ z in 𝓝 τ, 0 ≤ (E.symm (value ((c i).run z))).im) ∨
              ∀ᶠ z in 𝓝 τ, (E.symm (value ((c i).run z))).im ≤ 0))) :
    ∀ (S : Finset (Fin m)) (A : Set ℂ), IsComp (points V \ ⋃ i ∈ S, (c i).finiteTrace) A →
      ∃ (O : Set ℂ) (F : SphereMap), circularDomain O ∧ Extended F (pt '' O) (pt '' A) ∧
        {x ∈ frontier O | localCoord F x ∉ frontier (points V) ∧
          ¬∃ i ∈ S, oneSidedAccess (c i) A O (localCoord F) x}.Finite := by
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
    obtain ⟨A,hA,hBA⟩ := N30_1FiniteArcInduction.exists_old_component (hEq ▸ hB)
    obtain ⟨O,F,hO,hF,hOld⟩ := IH A hA
    obtain ⟨P,G,hP,hG⟩ := hUniform (insert i S) B hB
    have hAcompact := hAc S A hA
    have hBcompact := hAc (insert i S) B hB
    have hOc : IsCompact (closure O) := by
      obtain ⟨l,a,R,hR,hdis,hOeq⟩ := hO
      rw [hOeq]
      exact (isBounded_ball.subset sdiff_subset).isCompact_closure
    let w := value ∘ (c i).run
    obtain ⟨-,hwc,hwi,-,hwTrace,-⟩ := N30_1DiskExceptions.planar_record_data (hSimple i) (hfin i)
    have hwV : InteractingSLE.Foundations.ThetaCurve.arc w ⊆ points V := hwTrace.symm ▸ hVtrace i
    have hTests' (j : S) := hTests i j.1 (fun h => hi (h.symm ▸ j.2))
    choose Bad hBad htest using hTests'
    let Bad' := ⋃ j : S, Bad j
    have hBad' : Bad'.Finite := Set.finite_iUnion hBad
    obtain ⟨E,hE,hfront,hreg⟩ := N30_1ContactClassification.exists_visit_contact_data
      hF hAcompact hOc hA hOld hwc hwi hwV hBad' (by
        intro τ hτ hτBad j hj
        let j' : S := ⟨j,hj⟩
        exact htest j' τ hτ (fun h => hτBad (mem_iUnion.2 ⟨j',h⟩)))
    let S' := insert i S
    let e := Fintype.equivFin (↥S' : Type)
    let c' (j : Fin (Fintype.card (↥S' : Type))) := c (e.symm j).1
    let i' := e ⟨i,Finset.mem_insert_self i S⟩
    have hi' : c' i' = c i := by dsimp [c',i']; rw [e.symm_apply_apply]
    have hOld' : {x ∈ frontier O | localCoord F x ∉ frontier (points V) ∧
      ¬∃ j, oneSidedAccess (c' j) A O (localCoord F) x}.Finite := by
      refine hOld.subset ?_
      rintro x ⟨hx,hfr,hbad⟩
      refine ⟨hx,hfr,?_⟩
      rintro ⟨j,hj,h⟩
      let j' := e ⟨j,Finset.mem_insert_of_mem hj⟩
      have he : c' j' = c j := by dsimp [c',j']; rw [e.symm_apply_apply]
      exact hbad ⟨j',he.symm ▸ h⟩
    have hfinOld : ∀ p ∈ frontier A, (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite :=
      fun p _ => N30_1WindowFibers.finite_fiber_of_record_subset hV c hSimple hfin S hA
        hAcompact hO hF p
    have hfinNew : ∀ p ∈ frontier B, (frontier P ∩ (localCoord G) ⁻¹' {p}).Finite :=
      fun p _ => N30_1WindowFibers.finite_fiber_of_record_subset hV c hSimple hfin S' hB
        hBcompact hP hG p
    obtain ⟨l,a,R,hR,hdis,hOeq⟩ := hO
    have hnew := N30_1RegularCut.finiteExceptions_after_regular_cut (c := c') a R hR hdis hOeq hP hF hG
      hAcompact hBcompact hOld' hfinOld hfinNew (fun j => hfin (e.symm j).1) i' (hi'.symm ▸ hSimple i)
      hE (by rw [hi']; exact hfront) (by rw [hi']; exact hreg) (hi'.symm ▸ hBA)
    obtain ⟨P',G',hP',hG',hE'⟩ := hnew
    refine ⟨P',G',hP',hG',hE'.subset ?_⟩
    rintro x ⟨hx,hfr,hbad⟩
    refine ⟨hx,hfr,?_⟩
    rintro ⟨j,hj⟩
    exact hbad ⟨(e.symm j).1,(e.symm j).2,hj⟩

end IGBlueprint.Lib.N30_1LocalSideInduction
