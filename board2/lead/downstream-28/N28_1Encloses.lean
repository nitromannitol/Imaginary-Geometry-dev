import IGBlueprint.Lib.N21_3Kern
import IGBlueprint.Lib.SphereRiemann
import InteractingSLE.Foundations.OrientationWinding

/-! A repeated physical visit with distinct logarithmic lifts encloses
the seed. This is the winding argument in the opening and succeeding
loop construction. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Bornology
open InteractingSLE.Orientation

namespace IGBlueprint.Lib.N28_1Encloses

/-- A bounded component of the complement of a compact plane set
cannot meet the spherical component of infinity. -/
theorem not_unbounded_of_bounded_component {K : Set ℂ} (hK : IsCompact K)
    {z : ℂ} (hz : z∉K) (hb : IsBounded (connectedComponentIn Kᶜ z)) :
    pt z∉unboundedComp K := by
  let B := connectedComponentIn Kᶜ z
  let V := pt '' B
  have hzB : z∈B := mem_connectedComponentIn hz
  have hB : IsOpen B := hK.isClosed.isOpen_compl.connectedComponentIn
  have hV : IsOpen V := OnePoint.isOpenMap_coe _ hB
  have hc : IsCompact (closure B) := hb.isCompact_closure
  have hcl : closure V⊆pt '' closure B :=
    closure_minimal (image_mono subset_closure) (hc.image OnePoint.continuous_coe).isClosed
  have hU : IsPreconnected (unboundedComp K) := isPreconnected_connectedComponentIn
  intro h
  have hUV : (unboundedComp K ∩ V).Nonempty := ⟨pt z,h,mem_image_of_mem pt hzB⟩
  have hInt : closure V ∩ unboundedComp K⊆V := by
    rintro x ⟨hxc,hxU⟩
    obtain ⟨y,hy,rfl⟩ := hcl hxc
    have hyK : y∉K := fun hyK=>
      (connectedComponentIn_subset _ _ hxU) (mem_image_of_mem pt hyK)
    have hp : IsPreconnected (insert y B) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hy subset_closure)
    have hm : insert y B⊆Kᶜ := insert_subset hyK (connectedComponentIn_subset _ _)
    have hyB : y∈B := hp.subset_connectedComponentIn
      (mem_insert_of_mem _ hzB) hm (mem_insert _ _)
    exact mem_image_of_mem pt hyB
  have hsub := hU.subset_of_closure_inter_subset hV hUV hInt
  obtain ⟨w,_,hw⟩ := hsub (N21_3.pole_mem_unboundedComp K)
  exact OnePoint.coe_ne_infty w hw

/-- The curve from one visit to the other lies off the seed and has
nonzero winding because its continuous lift has distinct endpoints. -/
theorem repeated_lift_encloses {η l : ℝ→ℂ} {u t : ℝ} (hut : u<t)
    (hη : ContinuousOn η (Icc u t)) (hl : ContinuousOn l (Icc u t))
    (hexp : ∀ v∈Icc u t,Complex.exp (l v)=η v)
    (hi : l u≠l t) (he : η u=η t) :
    0∉η '' Icc u t ∧ pt 0∉unboundedComp (η '' Icc u t) := by
  let a (v : ℝ) := u+v*(t-u)
  have ha : MapsTo a (Icc 0 1) (Icc u t) := by
    intro v hv
    dsimp [a]
    constructor <;> nlinarith [hv.1,hv.2,hut.le]
  have ha0 : a 0=u := by simp [a]
  have ha1 : a 1=t := by dsimp [a]; ring
  let γ := η∘a
  let L := l∘a
  let C := η '' Icc u t
  have hC : IsCompact C := isCompact_Icc.image_of_continuousOn hη
  have hzero : 0∉C := by
    rintro ⟨v,hv,hv0⟩
    exact Complex.exp_ne_zero (l v) ((hexp v hv).trans hv0)
  have hγc : ContinuousOn γ (Icc 0 1) := hη.comp (by fun_prop) ha
  have hLc : ContinuousOn L (Icc 0 1) := hl.comp (by fun_prop) ha
  have hγL : γ 0=γ 1 := by simpa only [γ,Function.comp_apply,ha0,ha1] using he
  have hγC : γ '' Icc 0 1⊆C := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨a v,ha hv,rfl⟩
  have hwind := windNum_spec hγc (w:=0)
    (fun v hv h=>hzero (hγC ⟨v,hv,h⟩)) hγL hLc
    (fun v hv=>by simpa [γ,L] using hexp (a v) (ha hv))
  have hnonzero : windNum γ 0≠0 := by
    intro h
    apply hi
    rw [h] at hwind
    simp only [L,Function.comp_apply,ha0,ha1,Int.cast_zero,zero_mul] at hwind
    exact (sub_eq_zero.1 hwind).symm
  have hb : IsBounded (connectedComponentIn Cᶜ (0:ℂ)) := by
    by_contra hnb
    apply hnonzero
    exact windNum_eq_zero_of_isPreconnected hγc hγL isPreconnected_connectedComponentIn hnb
      (disjoint_left.2 fun y hy hy' => (connectedComponentIn_subset _ _ hy) (hγC hy'))
      (mem_connectedComponentIn hzero)
  exact ⟨hzero,not_unbounded_of_bounded_component hC hzero hb⟩

end IGBlueprint.Lib.N28_1Encloses

#print axioms IGBlueprint.Lib.N28_1Encloses.not_unbounded_of_bounded_component
#print axioms IGBlueprint.Lib.N28_1Encloses.repeated_lift_encloses
