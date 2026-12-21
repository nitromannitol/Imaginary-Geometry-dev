import IGBlueprint.Lib.N4_5ZQ
import IGBlueprint.Lib.N2_3Obs
import Mathlib.MeasureTheory.Function.FactorsThrough
import InteractingSLE.Foundations.Complex.Kernel

/-! A normalized Riemann chart of the actual bounded remaining
component has a globally Borel reader on all good records. The
geometry condition need not itself be Borel: measurable functions
on its subtype factor through the inclusion into the ambient record
space. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
open SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N27_5MeasurableUniformization
open N4_5ZQ

/-- A compact set is inside the component of a fixed point iff it is
contained in one of the countable connected rational-ball unions
inside the original open set (except the empty compact). -/
theorem measurable_compact_component {Ω : Type} [MeasurableSpace Ω]
    {W : Ω→Window} (hW : Measurable W) (a : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {x | K⊆connectedComponentIn (points (W x)) a} := by
  rcases K.eq_empty_or_nonempty with rfl|⟨w,hw⟩
  · simp
  have he : {x | K⊆connectedComponentIn (points (W x)) a}=
    ⋃ s : Finset (ℚ×ℚ×ℚ),{x | K⊆Kc s ∧ a∈Kc s ∧ IsPreconnected (Kc s) ∧ Kc s⊆points (W x)} := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · intro h
      have ha : a∈points (W x) := connectedComponentIn_nonempty_iff.1 ⟨w,h hw⟩
      obtain ⟨s,hs,hInside,hConn,hsA⟩ := exists_Kc (W x).isOpen.connectedComponentIn
        isPreconnected_connectedComponentIn (mem_connectedComponentIn ha) hK h
      exact ⟨s,hs,hsA,hConn,hInside.trans (connectedComponentIn_subset _ _)⟩
    · rintro ⟨s,hs,ha,hc,hsub⟩
      exact hs.trans (hc.subset_connectedComponentIn ha hsub)
  rw [he]
  exact MeasurableSet.iUnion fun s=>(MeasurableSet.const (K⊆Kc s)).inter
    ((MeasurableSet.const (a∈Kc s)).inter
      ((MeasurableSet.const (IsPreconnected (Kc s))).inter
        (hW (N2_3.measurableSet_subset_window (isCompact_Kc s)))))

/-- The underlying normalized conformal map is a Borel function of
the actual observed open survivor. The arbitrary good-domain
predicate may be restricted to a subtype while constructing the
map, and is not used to define a nonmeasurable branch. -/
theorem exists_chart_reader {Ω : Type} [mΩ : MeasurableSpace Ω]
    (W : Ω→Window) (hW : Measurable W) (a : ℂ) :
    ∃ F : Ω→ℂ→ℂ,Measurable F ∧ Measurable (fun p : Ω×ℂ=>F p.1 p.2) ∧
      ∀ x,a∈points (W x)→
        IsSimplyConnected (connectedComponentIn (points (W x)) a)→
        connectedComponentIn (points (W x)) a≠univ→
        IsConformalBijection (F x) D (connectedComponentIn (points (W x)) a) ∧
        F x 0=a ∧ 0<deriv (F x) 0 := by
  let S (x : Ω) := connectedComponentIn (points (W x)) a
  let Good := {x : Ω | a∈points (W x) ∧ IsSimplyConnected (S x) ∧ S x≠univ}
  obtain ⟨G,hG,_,hGm⟩ := InteractingSLE.exists_measurable_normalizedRiemannMap
    (Ω:=Good) (U:=fun x=>S x) (a:=a)
    (fun x=>(W x).isOpen.connectedComponentIn)
    (fun x=>isConnected_connectedComponentIn_iff.2 x.2.1)
    (fun x=>x.2.2.1) (fun x=>x.2.2.2) (fun x=>mem_connectedComponentIn x.2.1)
    (fun c r=> (measurable_compact_component hW a (isCompact_closedBall c r)).preimage measurable_subtype_coe)
  let J : Good×D→Ω×ℂ := Prod.map Subtype.val Subtype.val
  have hJ : Measurable[(inferInstance : MeasurableSpace (Ω×ℂ)).comap J]
      (fun p : Good×D=>G p.1 p.2) := by
    unfold J
    rw [MeasurableSpace.comap_prodMap]
    exact hGm
  obtain ⟨F,hF,hEq⟩ := hJ.exists_eq_measurable_comp
  let H (x : Ω) (z : ℂ) := F (x,z)
  refine ⟨H,Measurable.of_eval fun z=>hF.comp (measurable_id.prodMk measurable_const),hF,?_⟩
  intro x hx hsc hne
  let y : Good := ⟨x,hx,hsc,hne⟩
  have hAgree : EqOn (G y) (H x) D := by
    intro z hz
    exact congrFun hEq (y,⟨z,hz⟩)
  obtain ⟨hBij,h0,hd⟩ := hG y
  refine ⟨⟨hBij.1.congr hAgree.symm,hBij.2.congr hAgree⟩,?_,?_⟩
  · rw [←hAgree (mem_ball_self one_pos)]
    exact h0
  · rw [←hAgree.deriv (show IsOpen D from isOpen_ball) (mem_ball_self one_pos)]
    exact hd

end IGBlueprint.Lib.N27_5MeasurableUniformization

#print axioms IGBlueprint.Lib.N27_5MeasurableUniformization.measurable_compact_component
#print axioms IGBlueprint.Lib.N27_5MeasurableUniformization.exists_chart_reader
