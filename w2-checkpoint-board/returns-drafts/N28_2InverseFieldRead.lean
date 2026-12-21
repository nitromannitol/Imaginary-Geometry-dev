import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict
import Mathlib.MeasureTheory.Function.FactorsThrough
import LQGMetric.Field.StandardBorelDistOn

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- On any fixed physical observation window contained in the image
of a record chart, the inverse field read is Borel and recovers the
literal physical field restriction. The chart validity class may
be specified by its actual analytic properties. -/
theorem exists_inverse_field_read_full {X : Type*} [MeasurableSpace X] {V W : Window}
    (F : X→ℂ→ℂ) (b : X→ℂ→ℝ) (hF : Measurable F) (hb : Measurable b) :
    ∃ T : X×Fld V→Fld W, Measurable T ∧
      (∀ a, DifferentiableOn ℂ (F a) (points V) → InjOn (F a) (points V) →
        points W⊆F a '' points V → ContinuousOn (b a) (points V) →
        ∀ h : Fld V, T (a,h)=pullAdd W (Function.invFunOn (F a) (points V))
          (fun z=>-b a (Function.invFunOn (F a) (points V) z)) h) ∧
      ∀ a, DifferentiableOn ℂ (F a) (points V) → InjOn (F a) (points V) →
        points W⊆F a '' points V → ContinuousOn (b a) (points V) →
        ∀ {U : Window} (hWU : W≤U) (hFU : MapsTo (F a) (points V) (points U)) (H : Fld U),
          T (a,pullAdd V (F a) (b a) H)=restrictField W H := by
  let S := {a : X // DifferentiableOn ℂ (F a) (points V) ∧ InjOn (F a) (points V) ∧
    points W⊆F a '' points V ∧ ContinuousOn (b a) (points V)}
  let G (a : S) := Function.invFunOn (F a.1) (points V)
  have hG (a : S) : DifferentiableOn ℂ (G a) (points W) := by
    intro z hz
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen a.2.1 a.2.2.1
      (fun u hu=>a.2.2.1.leftInvOn_invFunOn hu) (a.2.2.2.1 hz)).differentiableAt.differentiableWithinAt
  have hGm (a : S) : MapsTo (G a) (points W) (points V) := fun _ hz=>Function.invFunOn_mem (a.2.2.2.1 hz)
  have hFG (a : S) : EqOn (F a.1∘G a) id (points W) := fun _ hz=>Function.invFunOn_eq (a.2.2.2.1 hz)
  have hGi (a : S) : InjOn (G a) (points W) := by
    intro u hu v hv h
    rw [←hFG a hu,←hFG a hv]
    exact congrArg (F a.1) h
  have hGmeas (z : ℂ) : Measurable fun a : S=>G a z := N29_2.measurable_invFunOn_chart
    (fun a=>a.2.1.continuousOn) (fun a=>a.2.2.1) (fun u _=>(measurable_pi_apply u).comp (hF.comp measurable_subtype_coe)) z
  let c (a : S) (z : ℂ) := -b a.1 (G a z)
  have hc (a : S) : ContinuousOn (c a) (points W) := (a.2.2.2.2.comp (hG a).continuousOn (hGm a)).neg
  have hbmeas : Measurable (fun y : points V×S=>b y.2.1 y.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun a=>continuousOn_iff_continuous_restrict.1 a.2.2.2.2)
      (fun u=>(measurable_pi_apply (u:ℂ)).comp (hb.comp measurable_subtype_coe))
  have hcmeas (z : ℂ) (hz : z∈points W) : Measurable fun a : S=>c a z :=
    (hbmeas.comp ((hGmeas z).subtype_mk.prodMk measurable_id)).neg
  have hPull := N29_2.measurable_pullAdd_chartFamily G c hG hGi hGm (fun z _=>hGmeas z) hc hcmeas
  let A := {y : X×Fld V // y.1.1 ∈ Set.range (Subtype.val : S→X)}
  have hGood (y : A) : DifferentiableOn ℂ (F y.1.1) (points V) ∧ InjOn (F y.1.1) (points V) ∧
      points W⊆F y.1.1 '' points V ∧ ContinuousOn (b y.1.1) (points V) := by
    obtain ⟨a,ha⟩ := y.2
    exact ha ▸ a.2
  let R (y : A) := pullAdd W (G ⟨y.1.1,hGood y⟩) (c ⟨y.1.1,hGood y⟩) y.1.2
  have hR : Measurable R := hPull.comp ((measurable_snd.comp measurable_subtype_coe).prodMk
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk))
  obtain ⟨T,hT,hExt⟩ := hR.exists_eq_measurable_comp (f:=(Subtype.val : A→X×Fld V))
  have hLiteral (a : X) (hd : DifferentiableOn ℂ (F a) (points V))
      (hi : InjOn (F a) (points V)) (hm : points W⊆F a '' points V)
      (hbc : ContinuousOn (b a) (points V)) (h : Fld V) :
      T (a,h)=pullAdd W (Function.invFunOn (F a) (points V))
        (fun z=>-b a (Function.invFunOn (F a) (points V) z)) h := by
    let A₀ : S := ⟨a,hd,hi,hm,hbc⟩
    let y : A := ⟨(a,h),⟨A₀,rfl⟩⟩
    exact (congrFun hExt y).symm
  refine ⟨T,hT,hLiteral,fun a hd hi hm hbc U hWU hFU H=>?_⟩
  let A₀ : S := ⟨a,hd,hi,hm,hbc⟩
  rw [hLiteral a hd hi hm hbc]
  change pullAdd W (G A₀) (c A₀) (pullAdd V (F a) (b a) H)=_
  rw [N4_6FieldCompose.pullAdd_comp hd hi hFU hbc (hG A₀) (hGi A₀) (hGm A₀) (hc A₀)]
  have he : EqOn (fun z=>b a (G A₀ z)+c A₀ z) (fun _=>0) (points W) := fun z _=>add_neg_cancel _
  rw [N4_6FieldRead.pullAdd_congr_on H (hFG A₀) he,N21_2.pullAdd_id_restrict hWU]

/-- Retain the original recovery interface of the inverse field read. -/
theorem exists_inverse_field_read {X : Type*} [MeasurableSpace X] {V W : Window}
    (F : X→ℂ→ℂ) (b : X→ℂ→ℝ) (hF : Measurable F) (hb : Measurable b) :
    ∃ T : X×Fld V→Fld W, Measurable T ∧
      ∀ a, DifferentiableOn ℂ (F a) (points V) → InjOn (F a) (points V) →
        points W⊆F a '' points V → ContinuousOn (b a) (points V) →
        ∀ {U : Window} (hWU : W≤U) (hFU : MapsTo (F a) (points V) (points U)) (H : Fld U),
          T (a,pullAdd V (F a) (b a) H)=restrictField W H := by
  obtain ⟨T,hT,_,hRead⟩ := exists_inverse_field_read_full (V:=V) (W:=W) F b hF hb
  exact ⟨T,hT,hRead⟩


end IGBlueprint.Lib.N28_2
