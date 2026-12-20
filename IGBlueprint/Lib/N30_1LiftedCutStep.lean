import IGBlueprint.Lib.N30_1CircularBlockGeometry
import IGBlueprint.Lib.N30_1PhysicalLiftFace
import IGBlueprint.Lib.N30_1HiddenBank

/-! The geometric induction through a finite family of simple
lifted one-circle blocks. Both newly exposed banks and inherited
banks are transported to actual parts of their original records.
Clearance of inherited banks is tested at the old prime end. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open scoped Classical

namespace IGBlueprint.Lib.N30_1LiftedCutStep

/-- The exact finite-exception property survives a further physical
cut represented by finitely many simple lifted one-circle blocks.
The block parametrizations are genuine canonical simple parts of
the original observed records. -/
theorem finiteExceptions_after_lifted_blocks {m n l : ℕ} {c : Fin m → Curve} {V : Window}
    {A B O P K : Set ℂ} {F G : SphereMap}
    (a : Fin l → ℂ) (R : Fin l → ℝ) (hR : ∀ j, 0 < R j ∧ closedBall (a j) (R j) ⊆ D)
    (hO : O = D \ ⋃ j, closedBall (a j) (R j))
    (hP : circularDomain P) (hF : Extended F (pt '' O) (pt '' A))
    (hG : Extended G (pt '' P) (pt '' B))
    (hAc : IsCompact (closure A)) (hBc : IsCompact (closure B))
    (hOld : {x ∈ frontier O | localCoord F x ∉ frontier (points V) ∧
      ¬∃ i, oneSidedAccess (c i) A O (localCoord F) x}.Finite)
    (hfinOld : ∀ p ∈ frontier A, (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite)
    (hfinNew : ∀ p ∈ frontier B, (frontier P ∩ (localCoord G) ⁻¹' {p}).Finite)
    (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    (u : Fin n → ℝ → ℂ) (huc : ∀ i, ContinuousOn (u i) (Icc 0 1))
    (hui : ∀ i, InjOn (u i) (Icc 0 1))
    (huO : ∀ i, arc (u i) ⊆ closure O)
    (hblock : ∀ i, (∀ j, Disjoint (arc (u i)) (sphere (a j) (R j))) ∨
      ∃ j, Disjoint (arc (u i)) (sphere (0 : ℂ) 1) ∧
        ∀ k, k ≠ j → Disjoint (arc (u i)) (sphere (a k) (R k)))
    (hpair : ∀ i j, i ≠ j → (arc (u i) ∩ arc (u j)).Finite)
    (label : Fin n → Fin m) (s t : Fin n → ℝ)
    (hpart : ∀ i, 0 ≤ s i ∧ s i < t i ∧ t i ≤ 1 ∧ ((c (label i)).part (s i) (t i)).Simple)
    (hproj : ∀ i, EqOn ((localCoord F) ∘ u i) (value ∘ ((c (label i)).part (s i) (t i)).run) (Icc 0 1))
    (hcut : ∀ z ∈ O, localCoord F z ∈ K ↔ z ∈ ⋃ i, arc (u i))
    (hB : IsComp (A \ K) B) :
    finiteExceptions c V B := by
  let f := localCoord F
  let v := localCoord G
  let L := ⋃ i, arc (u i)
  let OldBad := {y ∈ frontier O | f y ∉ frontier (points V) ∧
    ¬∃ i, oneSidedAccess (c i) A O f y}
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  have hPo := OnePoint.isOpen_image_coe.1 hG.1.1.1
  have hAo := OnePoint.isOpen_image_coe.1 hF.1.2.1.1
  have hBo := OnePoint.isOpen_image_coe.1 hG.1.2.1.1
  have hOc : IsCompact (closure O) := by
    rw [hO]
    exact (isBounded_ball.subset sdiff_subset).isCompact_closure
  have hL : IsClosed L := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn (huc i)).isClosed
  have hBA := (SphereTopology.isComp_subset hB).trans sdiff_subset
  obtain ⟨g,hgc,hgO,hfg,hgf,B',hB',hgB,hfB⟩ :=
    N30_1PhysicalLiftFace.exists_lifted_face hF hAc hcut hB
  have hB'o := (SphereTopology.isRegion_of_isComp (hOo.sdiff hL) hB').1
  have hB'O := (SphereTopology.isComp_subset hB').trans sdiff_subset
  have huO' : ∀ i, arc (u i) ⊆ closure (D \ ⋃ j, closedBall (a j) (R j)) := by
    rw [← hO]
    exact huO
  have hB'' : IsComp ((D \ ⋃ j, closedBall (a j) (R j)) \ L) B' := hO ▸ hB'
  obtain ⟨E,hE,hbanks⟩ := N30_1CircularBlockGeometry.exists_regular_circular_banks
    a R hR u huc hui huO' hblock hpair hB''
  let Bad := f '' OldBad ∪ f '' E
  have hBad : Bad.Finite := (hOld.image f).union (hE.image f)
  have hfiber (p : ℂ) : (frontier P ∩ v ⁻¹' {p}).Finite := by
    by_cases hp : p ∈ frontier B
    · exact hfinNew p hp
    · refine finite_empty.subset ?_
      rintro x ⟨hx,hxp⟩
      exact (hp (mem_singleton_iff.1 hxp ▸ N30_1Chart.mapsTo_frontier hG hPo hBo hBc hx)).elim
  have hbadfin : {x ∈ frontier P | v x ∈ Bad}.Finite :=
    (hBad.biUnion fun p _ => hfiber p).subset
      (fun x hx => mem_iUnion₂.2 ⟨v x,hx.2,hx.1,mem_singleton _⟩)
  refine ⟨P,G,hP,hG,hbadfin.subset ?_⟩
  rintro x ⟨hx,hxV,hbad⟩
  refine ⟨hx,?_⟩
  by_contra hpBad
  have hpB : v x ∈ frontier B := N30_1Chart.mapsTo_frontier hG hPo hBo hBc hx
  have hpA : v x ∈ closure A := closure_mono hBA (frontier_subset_closure hpB)
  obtain ⟨-,hfc,hfb,-⟩ := N30_1Chart.coordinate_data hF hAc
  obtain ⟨-,hvc,hvb,-⟩ := N30_1Chart.coordinate_data hG hBc
  have hvx : ContinuousWithinAt v P x := (hvc x (frontier_subset_closure hx)).mono subset_closure
  have hgvc : ContinuousOn (g ∘ v) P := hgc.comp (hvc.mono subset_closure)
    (hvb.mapsTo.mono_right hBA)
  have hgvm : MapsTo (g ∘ v) P B' := hgB.comp hvb.mapsTo
  have hfgEq : EqOn (f ∘ (g ∘ v)) v P := fun z hz => hfg (hBA (hvb.mapsTo hz))
  have hlim : Tendsto (f ∘ (g ∘ v)) (𝓝[P] x) (𝓝 (v x)) :=
    hvx.tendsto.congr' (Filter.EventuallyEq.symm (mem_of_superset self_mem_nhdsWithin hfgEq))
  obtain ⟨y,hy,hyEq,hyLim⟩ := N30_1ChartLift.tendsto_lift_of_circular_approach hP hx hOc
    (hgvm.mono_right (hB'O.trans subset_closure)) hgvc hfc hlim
    (N30_1BankChartExtension.finite_closed_fiber hF hAc hfinOld hpA)
  have : NeBot (𝓝[P] x) := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hx)
  have hyCl : y ∈ closure B' := mem_closure_of_tendsto hyLim (mem_of_superset self_mem_nhdsWithin hgvm)
  have hyFr : y ∈ frontier B' := by
    refine hB'o.frontier_eq.symm ▸ ⟨hyCl,?_⟩
    intro hyB
    exact hpB.2 (hBo.interior_eq.symm ▸ hyEq ▸ hfB hyB)
  have hyOld (hyO : y ∈ frontier O) : ∃ i, oneSidedAccess (c i) A O f y := by
    by_contra hn
    have hnV : f y ∉ frontier (points V) := by
      intro h
      have h' : v x ∈ frontier (points V) := hyEq ▸ h
      exact hxV h'
    exact hpBad (Or.inl ⟨y,⟨hyO,hnV,hn⟩,hyEq⟩)
  by_cases hyL : y ∈ L
  · have hyE : y ∉ E := fun h => hpBad (Or.inr ⟨y,h,hyEq⟩)
    let q : ℂ → ℂ := fun z => if z = x then y else g (v z)
    have hqEq : EqOn q (g ∘ v) P := by
      intro z hz
      have hz' : z ≠ x := fun he => hx.2 (hPo.interior_eq.symm ▸ (he ▸ hz))
      exact ite_eq_right hz'
    have hq0 : q x = y := ite_eq_left rfl
    have hqc : ContinuousOn q P := hgvc.congr hqEq
    have hqm : MapsTo q P B' := fun z hz => (hqEq hz).symm ▸ hgvm hz
    have hql : Tendsto q (𝓝[P] x) (𝓝 y) :=
      hyLim.congr' (Filter.EventuallyEq.symm (mem_of_superset self_mem_nhdsWithin hqEq))
    have hqx : ContinuousWithinAt q P x := by
      change Tendsto q (𝓝[P] x) (𝓝 (q x))
      rw [hq0]
      exact hql
    have hqproj : EqOn (f ∘ q) v P := fun z hz =>
      (congrArg f (hqEq hz)).trans (hfgEq hz)
    obtain ⟨i,J,hJ0,hJd,hJs,hJapp⟩ := hbanks y ⟨hyFr,hyL⟩ hyE hP hx hqc hqx hqm hq0
    have hEbank : J '' (Complex.ofReal '' Ioo (-1) 1) ⊆ arcInt (u i) := by
      rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
      exact hJd (Ioo_subset_Icc_self hs)
    have hW : ∃ W : ℂ ≃ₜ ℂ, ∃ r > 0, EqOn W f (ball y r ∩ closure O) ∧ W y = f y := by
      by_cases hyO : y ∈ O
      · exact N30_1PhysicalLiftFace.exists_local_extension_interior hF hAc hyO
      · have hyfr : y ∈ frontier O := hOo.frontier_eq.symm ▸ ⟨hy,hyO⟩
        obtain ⟨j,hj⟩ := hyOld hyfr
        exact N30_1BankChartExtension.exists_local_extension_at_access hF hAc hOc hfinOld hyfr hj
    obtain ⟨W,r,hr,hW,hW0⟩ := hW
    obtain ⟨hs,hst,ht,hsimple⟩ := hpart i
    let d := (c (label i)).part (s i) (t i)
    have hdFin : d.trace ⊆ pt '' (univ : Set ℂ) :=
      (N30_1Subparts.trace_part_subset hs hst.le ht).trans (hfin (label i))
    obtain ⟨-,hwc,hwi,-,-,hrecord⟩ := N30_1DiskExceptions.planar_record_data hsimple hdFin
    have hnew := N30_1ChartBankTransport.oneSidedAccess_of_lifted_bank hB'O hfB (huO i)
      (hproj i) hwc hwi hrecord hr hW (hW0.trans hyEq) J hJ0 hEbank hJs hql hqproj hJapp hvx
    exact hbad ⟨label i,N30_1Subparts.oneSidedAccess_of_part hs hst ht hsimple hnew⟩
  · have hyfr : y ∈ frontier O := by
      refine hOo.frontier_eq.symm ▸ ⟨hy,?_⟩
      intro hyO
      exact SphereTopology.frontier_subset_compl_of_isComp (hOo.sdiff hL) hB' hyFr ⟨hyO,hyL⟩
    obtain ⟨i,hi⟩ := hyOld hyfr
    exact hbad ⟨i,N30_1HiddenBank.oneSidedAccess_of_lift_clearance hF hAc hOc hfinOld hB hL hcut
      hx hyfr hyL hvx hvb.mapsTo (hgvm.mono_right hB'O) hfgEq hyLim hyEq (hfin i) hi⟩

end IGBlueprint.Lib.N30_1LiftedCutStep
