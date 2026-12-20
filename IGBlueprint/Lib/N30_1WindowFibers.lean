import IGBlueprint.Lib.N30_1WindowCover
import IGBlueprint.Lib.N30_1CircularFiber
import IGBlueprint.Lib.N30_1Component
import IGBlueprint.Lib.N30_1DiskExceptions

/-! Every circular chart of a face of finitely many simple recorded
curves in a smooth window has finite boundary fibers. This supplies
the chart-independent fiber hypotheses used in the induction. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1WindowFibers

/-- Finite physical frontier fibers of an arbitrary extended circular
chart of a smooth window cut by finitely many simple arcs. -/
theorem finite_fiber_of_window_arcs {n : ℕ} {V : Window} (hV : smoothBoundary V)
    (w : Fin n → ℝ → ℂ) (hwc : ∀ i, ContinuousOn (w i) (Icc 0 1))
    (hwi : ∀ i, InjOn (w i) (Icc 0 1))
    {A O : Set ℂ} {F : SphereMap} (hA : IsComp (points V \ ⋃ i, arc (w i)) A)
    (hAc : IsCompact (closure A)) (hO : circularDomain O) (hF : Extended F (pt '' O) (pt '' A))
    (p : ℂ) : (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite := by
  let K := ⋃ i, arc (w i)
  let L := pt '' (frontier (points V) ∪ K)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn (hwc i)).isClosed
  have hA' := N30_1Component.isComp_compl_frontier_union V.isOpen hK hA
  have hLcl : IsClosed (frontier (points V) ∪ K) := isClosed_frontier.union hK
  have hAo := (SphereTopology.isRegion_of_isComp hLcl.isOpen_compl hA').1
  have hfr : frontier A ⊆ frontier (points V) ∪ K := by
    simpa only [compl_compl] using SphereTopology.frontier_subset_compl_of_isComp hLcl.isOpen_compl hA'
  have hLfr : pt '' frontier A ⊆ L := image_mono hfr
  have hLd : Disjoint (pt '' A) L := by
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
    exact SphereTopology.isComp_subset hA' hz (OnePoint.coe_injective he ▸ hy)
  have hLid : L = pt '' frontier (points V) ∪ ⋃ i, (pt ∘ w i) '' Icc 0 1 := by
    unfold L K
    rw [image_union,image_iUnion]
    congr 1
    ext z
    simp only [mem_iUnion,image_image]
    rfl
  obtain ⟨hLc,hCover⟩ := N30_1WindowCover.closed_punctured_window_cover hV (fun i => pt ∘ w i)
    (fun i => OnePoint.continuous_coe.comp_continuousOn (hwc i))
    (fun i => OnePoint.coe_injective.comp_injOn (hwi i))
  rw [← hLid] at hLc hCover
  obtain ⟨T,hT,hpre,he⟩ := hCover (pt p)
  letI := hT.fintype
  obtain ⟨l,a,r,hpos,hdis,hOeq⟩ := hO
  have hF' := hF
  rw [hOeq] at hF'
  have hfiber := N30_1CircularFiber.finite_fiber_of_circular_chart a r hpos hdis
    hF' hAo hAc hLc hLfr hLd (pt p) (fun C : T => C.1) (fun C => hpre C C.2)
    (he.trans sUnion_eq_iUnion)
  rw [← hOeq] at hfiber
  refine hfiber.subset ?_
  rintro x ⟨hx,hxp⟩
  have hFx : pt (localCoord F x) = F (pt x) := by
    have hmap := hF.1.2.2.1.mapsTo.closure_of_continuousOn hF.2
    rw [N30_1Chart.closure_pt_image hAc] at hmap
    obtain ⟨y,hy,he⟩ := hmap (image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨x,frontier_subset_closure hx,rfl⟩)
    change pt (value (F (pt x))) = F (pt x)
    change pt y = F (pt x) at he
    calc
      pt (value (F (pt x))) = pt (value (pt y)) := congrArg (pt ∘ value) he.symm
      _ = F (pt x) := he
  exact ⟨hx,hFx.symm.trans (congrArg pt (mem_singleton_iff.1 hxp))⟩

/-- If the observed simple curves are indexed by a finite subset of
the records, every circular chart of a remaining face has finite
boundary fibers. -/
theorem finite_fiber_of_record_subset {m : ℕ} {V : Window} (hV : smoothBoundary V)
    (c : Fin m → Curve) (hSimple : ∀ i, (c i).Simple)
    (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    (S : Finset (Fin m)) {A O : Set ℂ} {F : SphereMap}
    (hA : IsComp (points V \ ⋃ i ∈ S, (c i).finiteTrace) A)
    (hAc : IsCompact (closure A)) (hO : circularDomain O) (hF : Extended F (pt '' O) (pt '' A))
    (p : ℂ) : (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite := by
  let e := Fintype.equivFin (↥S : Type)
  let w (j : Fin (Fintype.card (↥S : Type))) := value ∘ (c (e.symm j).1).run
  have hdata (j : Fin (Fintype.card (↥S : Type))) :=
    N30_1DiskExceptions.planar_record_data (hSimple (e.symm j).1) (hfin (e.symm j).1)
  have hEq : (⋃ i ∈ S, (c i).finiteTrace) = ⋃ j, arc (w j) := by
    ext z
    constructor
    · rintro hz
      obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.1 hz
      let j := e ⟨i,hi⟩
      refine mem_iUnion.2 ⟨j,?_⟩
      rw [(hdata j).2.2.2.2.1]
      change z ∈ (c (e.symm (e ⟨i,hi⟩)).1).finiteTrace
      rwa [e.symm_apply_apply]
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨(e.symm j).1,(e.symm j).2,(hdata j).2.2.2.2.1 ▸ hj⟩
  exact finite_fiber_of_window_arcs hV w (fun i => (hdata i).2.1) (fun i => (hdata i).2.2.1)
    (hEq ▸ hA) hAc hO hF p

end IGBlueprint.Lib.N30_1WindowFibers
