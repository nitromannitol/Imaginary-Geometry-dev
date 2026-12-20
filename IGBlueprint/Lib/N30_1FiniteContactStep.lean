import IGBlueprint.Lib.N30_1RetainedBank
import IGBlueprint.Lib.N30_1LocalBank

/-! The geometric induction step for a simple new arc with finitely many
physical contacts with the old frontier. At an inherited bank, lift
the new approach to an old access, shrink inside its clear incident
side, and retain the original record. At a new interior bank, use its
local straightening. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1FiniteContactStep

/-- A cut by a simple recorded arc with finite old-frontier contacts
preserves the finite-exception conclusion, whenever the old and new
circular charts have finite boundary fibers. -/
theorem finiteExceptions_after_arc {m : ℕ} {c : Fin m → Curve} {V : Window}
    {A B O P : Set ℂ} {F G : SphereMap} (hO : circularDomain O)
    (hP : circularDomain P) (hF : Extended F (pt '' O) (pt '' A))
    (hG : Extended G (pt '' P) (pt '' B))
    (hAc : IsCompact (closure A)) (hBc : IsCompact (closure B))
    (hOld : {x ∈ frontier O | localCoord F x ∉ frontier (points V) ∧
      ¬∃ i, oneSidedAccess (c i) A O (localCoord F) x}.Finite)
    (hfinOld : ∀ p ∈ frontier A, (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite)
    (hfinNew : ∀ p ∈ frontier B, (frontier P ∩ (localCoord G) ⁻¹' {p}).Finite)
    (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (i : Fin m)
    (hrecord : ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
      ((c i).part s t).Simple ∧
      pt ⁻¹' ((c i).part s t).openTrace = arcInt (N30_1Disk.sub w s t))
    (hcontact : (frontier A ∩ arc w).Finite) (hB : IsComp (A \ arc w) B) :
    finiteExceptions c V B := by
  let f := localCoord F
  let g := localCoord G
  let E := {y ∈ frontier O | f y ∉ frontier (points V) ∧
    ¬∃ i, oneSidedAccess (c i) A O f y}
  let Bad := f '' E ∪ (frontier A ∩ arc w) ∪ {w 0,w 1}
  have hBad : Bad.Finite := ((hOld.image f).union hcontact).union (finite_insert.mpr (finite_singleton _))
  have hAo : IsOpen A := OnePoint.isOpen_image_coe.1 hF.1.2.1.1
  have hBo : IsOpen B := OnePoint.isOpen_image_coe.1 hG.1.2.1.1
  have hPo : IsOpen P := OnePoint.isOpen_image_coe.1 hG.1.1.1
  have hK : IsClosed (arc w) := (isCompact_Icc.image_of_continuousOn hwc).isClosed
  have hBA : B ⊆ A := (SphereTopology.isComp_subset hB).trans sdiff_subset
  have hfrB : frontier B ⊆ frontier A ∪ arc w := by
    intro p hp
    have hcl := closure_mono hBA (frontier_subset_closure hp)
    by_cases hpk : p ∈ arc w
    · exact Or.inr hpk
    · left
      refine hAo.frontier_eq.symm ▸ ⟨hcl,?_⟩
      intro hpA
      exact SphereTopology.frontier_subset_compl_of_isComp (hAo.sdiff hK) hB hp ⟨hpA,hpk⟩
  have hfiber (p : ℂ) : (frontier P ∩ g ⁻¹' {p}).Finite := by
    by_cases hp : p ∈ frontier B
    · exact hfinNew p hp
    · refine finite_empty.subset ?_
      rintro x ⟨hx,hxp⟩
      exact (hp (mem_singleton_iff.1 hxp ▸ N30_1Chart.mapsTo_frontier hG hPo hBo hBc hx)).elim
  have hbadfin : {x ∈ frontier P | g x ∈ Bad}.Finite := by
    refine (hBad.biUnion (fun p _ => hfiber p)).subset ?_
    rintro x ⟨hx,hxp⟩
    exact mem_iUnion₂.2 ⟨g x,hxp,hx,mem_singleton _⟩
  refine ⟨P,G,hP,hG,hbadfin.subset ?_⟩
  rintro x ⟨hx,hxV,hbad⟩
  refine ⟨hx,?_⟩
  by_contra hxBad
  have hpB : g x ∈ frontier B := N30_1Chart.mapsTo_frontier hG hPo hBo hBc hx
  obtain ⟨-,hgc,hgb,-⟩ := N30_1Chart.coordinate_data hG hBc
  have hgx : ContinuousWithinAt g P x := (hgc x (frontier_subset_closure hx)).mono subset_closure
  by_cases hpA : g x ∈ frontier A
  · have hclear : g x ∉ arc w := fun he => hxBad (Or.inl (Or.inr ⟨hpA,he⟩))
    obtain ⟨v,-,hvm,hvEq,y,hy,hyEq,hyLim⟩ :=
      N30_1ChartLift.exists_old_boundary_lift hO hP hF hG hAc hBc hBA hx hpA (hfinOld _ hpA)
    have hyE : y ∉ E := fun he => hxBad (Or.inl (Or.inl ⟨y,he,hyEq⟩))
    have hgood : ∃ j, oneSidedAccess (c j) A O f y := by
      by_contra hn
      exact hyE ⟨hy,fun he => hxV (hyEq ▸ he),hn⟩
    obtain ⟨j,hj⟩ := hgood
    exact hbad ⟨j,N30_1RetainedBank.oneSidedAccess_of_clearance hB hK hx hgx hgb.mapsTo
      hvm hvEq hyLim hyEq hclear (hfin j) hj⟩
  · have hpw := (hfrB hpB).resolve_left hpA
    have hpA' : g x ∈ A := by
      by_contra hn
      exact hpA (hAo.frontier_eq.symm ▸ ⟨closure_mono hBA (frontier_subset_closure hpB),hn⟩)
    have hnot0 : g x ≠ w 0 := fun he => hxBad (Or.inr (Or.inl he))
    have hnot1 : g x ≠ w 1 := fun he => hxBad (Or.inr (Or.inr he))
    have hw : IsArcFrom w (w 0) (w 1) := ⟨hwc,hwi,rfl,rfl⟩
    have hpInt := (hw.mem_arc hpw).resolve_right (fun he => he.elim hnot0 hnot1)
    exact hbad ⟨i,N30_1LocalBank.oneSidedAccess_of_isolated_bank hB hP hx (hgc.mono subset_closure)
      hgx hgb.mapsTo hwc hwi hpInt hAo hpA' subset_rfl (fun _ _ => Iff.rfl) hrecord⟩

end IGBlueprint.Lib.N30_1FiniteContactStep
