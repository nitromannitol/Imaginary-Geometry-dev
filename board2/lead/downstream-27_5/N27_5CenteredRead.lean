import IGBlueprint.Lib.N27_5OrdinaryRecruitment
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N21_2PullRestrict

/-! The varying seed read in the area integral is genuinely Borel
on its strict physical containment set. The read is the exact
centered restriction of the same full physical regular field. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Function
open LQGMetric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5CenteredRead
open N27_5OrdinaryRecruitment N27_5ExitList N27_5ProperFieldMove

/-- Total Borel version of a fixed centered local field read. -/
def centerRead {U D : Window} (i : PairIndex) (c : ℝ) (x : Fld U×ℂ) : Fld (outer i) :=
  if x.2∈eligibleSeed D i then pullAdd (outer i) (fun w=>w+x.2) (fun _=>c) x.1 else 0

theorem measurable_centerRead {U D : Window} (hDU : D≤U) (i : PairIndex) (c : ℝ) :
    Measurable (centerRead (U:=U) (D:=D) i c) := by
  let E := eligibleSeed D i
  have hE : MeasurableSet E := (isOpen_eligibleSeed D i).measurableSet
  let f (z : E) (w : ℂ) := w+(z:ℂ)
  let g (z : E) (w : ℂ) := w-(z:ℂ)
  have hd (z : E) : DifferentiableOn ℂ (f z) (points (outer i)) :=
    (differentiable_id.add_const _).differentiableOn
  have hi (z : E) : InjOn (f z) (points (outer i)) := fun u hu v hv h=>add_right_cancel h
  have hm (z : E) : MapsTo (f z) (points (outer i)) (points U) :=
    fun w hw=>hDU (z.2 ⟨w,subset_closure hw,rfl⟩)
  have hdom (w : ℂ) : MeasurableSet {z : E | w∈f z '' points (outer i)} := by
    rw [show {z : E | w∈f z '' points (outer i)}={z : E | w-(z:ℂ)∈points (outer i)} by
      ext z
      constructor
      · rintro ⟨q,hq,h⟩
        change q+(z:ℂ)=w at h
        rw [←h,add_sub_cancel_right]
        exact hq
      · intro h
        exact ⟨w-(z:ℂ),h,sub_add_cancel _ _⟩]
    exact (measurable_const.sub measurable_subtype_coe) (outer i).isOpen.measurableSet
  have hPull := N4_6FieldRandom.measurable_pullAdd_family hd hi hm
    (fun _=>continuousOn_const (c:=c)) (fun z w _=>add_sub_cancel_right _ _)
    hdom (fun w=>measurable_const.sub measurable_subtype_coe) measurable_const
  let B := {x : Fld U×ℂ | x.2∈E}
  have hB : MeasurableSet B := measurable_snd hE
  apply measurable_of_restrict_of_restrict_compl hB
  · have hParam : Measurable (fun x : B=>(⟨x.1.2,x.2⟩:E)) :=
      (measurable_snd.comp measurable_subtype_coe).subtype_mk
    have hF : Measurable (fun x : B=>x.1.1) := measurable_fst.comp measurable_subtype_coe
    have h := hPull.comp (hParam.prodMk hF)
    have hEq : (fun x : B=>centerRead (U:=U) (D:=D) i c x.1)=
        (fun x : E×Fld U=>pullAdd (outer i) (f x.1) (fun _=>c) x.2)∘
          (fun x=>(⟨x.1.2,x.2⟩,x.1.1)) := by
      funext x
      simp [centerRead,E,B,x.2,f]
    rw [hEq]
    exact h
  · have hEq : (fun x : Bᶜ=>centerRead (U:=U) (D:=D) i c x.1)=fun _=>0 := by
      funext x
      exact if_neg x.2
    rw [hEq]
    exact measurable_const

/-- The fixed centered outer window lies within the centered ambient
window whenever the physical eligibility test succeeds. -/
theorem outer_le_around {U D : Window} (hU : U≠⊤) (hDU : D≤U)
    {i : PairIndex} {z : ℂ} (hz : z∈eligibleSeed D i) :
    outer i≤around U z := by
  intro w hw
  rw [points_around_eq hU z]
  exact hDU (hz ⟨w,subset_closure hw,rfl⟩)

/-- Exact equality of the variable-seed read and the restriction of
the centered original field, with its own angle insertion. -/
theorem centerRead_eq {U D : Window} (hU : U≠⊤) (hDU : D≤U)
    {i : PairIndex} {z : ℂ} (hz : z∈eligibleSeed D i) (c : ℝ) (H : Fld U) :
    centerRead (U:=U) (D:=D) i c (H,z)=restrictDist (outer i) (moveField (around U z) z c H) := by
  have hOW := outer_le_around hU hDU hz
  have hf := around_translate_bij hU z
  rw [centerRead,if_pos hz,←N25_2.restrictField_eq hOW,←N21_2.pullAdd_id_restrict hOW]
  unfold moveField
  rw [N4_6FieldCompose.pullAdd_comp hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const
    differentiableOn_id (injOn_id _) hOW continuousOn_const]
  simp

end IGBlueprint.Lib.N27_5CenteredRead

#print axioms IGBlueprint.Lib.N27_5CenteredRead.measurable_centerRead
#print axioms IGBlueprint.Lib.N27_5CenteredRead.outer_le_around
#print axioms IGBlueprint.Lib.N27_5CenteredRead.centerRead_eq
