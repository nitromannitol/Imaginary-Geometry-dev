import IGBlueprint.Lib.N28_2InverseFieldRead

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Joint evaluation has a total Borel version on every valid
continuous chart fiber, even if the analytic validity class has
only its induced measurable space. -/
theorem exists_joint_chart_evaluation {X Y : Type*} [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {V : Window}
    (F : X→ℂ→Y) (hf : ∀ z∈points V,Measurable fun x=>F x z) :
    ∃ G : X×ℂ→Y,Measurable G ∧
      ∀ x,ContinuousOn (F x) (points V) → ∀ z∈points V,G (x,z)=F x z := by
  let S := {x : X // ContinuousOn (F x) (points V)}
  let H (y : points V×S) := F y.2.1 y.1
  have hH : Measurable H := measurable_uncurry_of_continuous_of_measurable
    (fun x=>continuousOn_iff_continuous_restrict.1 x.2)
    (fun z=>(hf z z.2).comp measurable_subtype_coe)
  let A := {y : X×ℂ // ContinuousOn (F y.1.1) (points V) ∧ y.1.2∈points V}
  let J (y : A) : points V×S := (⟨y.1.2,y.2.2⟩,⟨y.1.1,y.2.1⟩)
  have hJ : Measurable J :=
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk)
  obtain ⟨G,hG,hEq⟩ := (hH.comp hJ).exists_eq_measurable_comp
    (f:=(Subtype.val : A→X×ℂ))
  refine ⟨G,hG,fun x hx z hz=>?_⟩
  exact (congrFun hEq (⟨(x,z),hx,hz⟩:A)).symm

/-- Inverse coordinates of a variable univalent chart are jointly
Borel on every fixed physical window lying in its image. -/
theorem exists_joint_inverse_chart_evaluation {X : Type*} [MeasurableSpace X]
    {V W : Window} (F : X→ℂ→ℂ) (hF : ∀ z∈points V,Measurable fun x=>F x z) :
    ∃ G : X×ℂ→ℂ,Measurable G ∧
      ∀ x,DifferentiableOn ℂ (F x) (points V) → InjOn (F x) (points V) →
        points W⊆F x '' points V → ∀ z∈points W,G (x,z)=Function.invFunOn (F x) (points V) z := by
  let S := {x : X // DifferentiableOn ℂ (F x) (points V) ∧ InjOn (F x) (points V) ∧
    points W⊆F x '' points V}
  let I (x : S) := Function.invFunOn (F x.1) (points V)
  have hId (x : S) : DifferentiableOn ℂ (I x) (points W) := by
    intro z hz
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen x.2.1 x.2.2.1
      (fun u hu=>x.2.2.1.leftInvOn_invFunOn hu) (x.2.2.2 hz)).differentiableAt.differentiableWithinAt
  have hIm (z : ℂ) : Measurable fun x : S=>I x z :=
    N29_2.measurable_invFunOn_chart (fun x=>x.2.1.continuousOn) (fun x=>x.2.2.1)
      (fun u hu=>(hF u hu).comp measurable_subtype_coe) z
  have hJoint : Measurable (fun y : points W×S=>I y.2 y.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x=>continuousOn_iff_continuous_restrict.1 (hId x).continuousOn)
      (fun z=>hIm z)
  let A := {y : X×ℂ // (DifferentiableOn ℂ (F y.1.1) (points V) ∧
    InjOn (F y.1.1) (points V) ∧ points W⊆F y.1.1 '' points V) ∧ y.1.2∈points W}
  let J (y : A) : points W×S := (⟨y.1.2,y.2.2⟩,⟨y.1.1,y.2.1⟩)
  have hJ : Measurable J :=
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk
      ((measurable_fst.comp measurable_subtype_coe).subtype_mk)
  obtain ⟨G,hG,hEq⟩ := (hJoint.comp hJ).exists_eq_measurable_comp
    (f:=(Subtype.val : A→X×ℂ))
  refine ⟨G,hG,fun x hd hi hm z hz=>?_⟩
  exact (congrFun hEq (⟨(x,z),⟨hd,hi,hm⟩,hz⟩:A)).symm

end IGBlueprint.Lib.N28_2
