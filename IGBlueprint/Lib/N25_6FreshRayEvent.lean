import IGBlueprint.Lib.N25_6FreshMeas
import IGBlueprint.Lib.N22_1AbsoluteChartRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1 N21_3 N20_0
attribute [local instance] ncSigma ncBorel

/-- On the surviving fixed-cut law, the exact literal fresh-tail
condition is represented by a Borel event. The centered compact old
trace is read from the same absolute cut record. -/
theorem exists_fresh_ray_event {P : Measure Ray} (z : ℂ) (s : ℝ)
    (hc : ∀ᵐ γ∂P,∀ n,γ n∈planeCont)
    (hCon : ∀ᵐ γ∂P,Ray.consistent (exhauster (around hWin z)) γ)
    (hAd : ∀ᵐ γ∂P,∀ n,(γ n).admissibleTo (Ray.endTime (around hWin z) γ n))
    (hs : ∀ᵐ γ∂P,Ray.live (around hWin z) γ s)
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z))) :
    ∃ A : Set Ray,MeasurableSet A∧∀ᵐ γ∂P,
      γ∈A ↔ Ray.live (around hWin z) γ s ∧
        InjOn (Ray.atPoint hWin z γ) {t | s≤t∧Ray.live (around hWin z) γ t}∧
        ∀ t∈{t | s≤t∧Ray.live (around hWin z) γ t},s<t→
          Ray.atPoint hWin z γ t∉(Ray.front hWin z γ s).finiteTrace := by
  let f (γ:Ray) (u:ℝ):=physicalTailVersion hWin z 0 s γ u-z
  let e (γ:Ray):=tailRecordVersion (around hWin z) s γ
  let K (γ:Ray):=absoluteHullRead s (e γ)
  have hf (u:ℝ) : Measurable (fun γ=>f γ u) :=
    (measurable_physicalTailVersion hWin z 0 s u).sub_const z
  have hKm : Measurable K := (measurable_absoluteHullRead s).comp (measurable_tailRecordVersion _ _)
  have hTail : ∀ᵐ γ∂P, let E:=Ray.endTime (around hWin z) γ
      let p:=tailClock E s
      ContinuousOn p (Ico 0 1)∧StrictMonoOn p (Ico 0 1)∧p 0=s∧
      p '' Ico 0 1={t | s≤t∧Ray.live (around hWin z) γ t}∧
      (∀ u∈Ico 0 1,f γ u=Ray.atPoint hWin z γ (p u)-z) := by
    filter_upwards [hc,hCon,hAd,hs] with γ hγ hC hA hS
    have hE : StrictMono (Ray.endTime (around hWin z) γ) :=
      strictMono_nat_of_lt_succ fun n=>(adjacent_strict_record hEx hC hA n).1
    obtain ⟨hp,hpm,hp0,hpim⟩:=tailClock_spec hE hS
    exact ⟨hp,hpm,hp0,hpim,fun u hu=>by unfold f;rw [physicalTailVersion_eq hγ hE hS hu]⟩
  have hfc : ∀ᵐ γ∂P,ContinuousOn (f γ) (Ico 0 1) := by
    filter_upwards [hTail,hCon,hAd] with γ ⟨hp,_,_,hpim,hread⟩ hC hA
    have hl : MapsTo (tailClock (Ray.endTime (around hWin z) γ) s) (Ico 0 1)
        {t | Ray.live (around hWin z) γ t} := by
      intro u hu
      have h := mem_image_of_mem (tailClock (Ray.endTime (around hWin z) γ) s) hu
      rw [hpim] at h
      exact h.2
    exact (((continuousOn_live_cursor hEx hC hA).comp hp hl).sub continuousOn_const).congr hread
  obtain ⟨I,hI,hIe⟩:=exists_fresh_injective_event hf hfc
  obtain ⟨D,hD,hDe⟩:=exists_fresh_avoid_event hf hKm hfc
  refine ⟨I∩D,hI.inter hD,?_⟩
  filter_upwards [hc,hCon,hAd,hs,hIe,hDe,hTail] with γ hγ hC hA hS hi hd htail
  dsimp at htail
  obtain ⟨hp,hpm,hp0,hpim,hread⟩:=htail
  let p := tailClock (Ray.endTime (around hWin z) γ) s
  have hEq : e γ=Ray.atClock (around hWin z) γ s:=tailRecordVersion_eq hγ hS
  have hGeo : (e γ).geometricTo s:=hEq.symm ▸ atClock_geometric hA hS
  have hCont : e γ∈planeCont := ⟨⟨
    (planeContinuous_cont _).1.1.comp (continuous_const.min continuous_id),
    (planeContinuous_cont _).1.2.comp (continuous_const.min continuous_id)⟩,
    (planeContinuous_cont _).2.comp (continuous_const.min continuous_id)⟩
  have hKread : (K γ:Set ℂ)=(e γ).trace s:=
    absoluteHullRead_eq (prefixRegular_of_cont hCont hGeo.1) hGeo
  have hFront : (Ray.front hWin z γ s).finiteTrace=(fun u:ℂ=>u+z) '' (e γ).trace s := by
    rw [hEq,front_finiteTrace hEx hC hA hS]
    unfold PlaneRay.trace
    rw [Set.image_insert_eq,image_image,zero_add]
    congr 1
    exact (atPoint_past_eq hEx hC hA hS).image_eq.symm
  have him (u:ℝ) (hu:u∈Ico 0 1) : p u∈{t | s≤t∧Ray.live (around hWin z) γ t} :=
    hpim ▸ mem_image_of_mem p hu
  rw [mem_inter_iff,hi,hd]
  constructor
  · rintro ⟨hi',hd'⟩
    refine ⟨hS,?_,?_⟩
    · intro t ht t' ht' he
      have h1 : t∈{t | s≤t∧Ray.live (around hWin z) γ t} := ht
      have h2 : t'∈{t | s≤t∧Ray.live (around hWin z) γ t} := ht'
      rw [←hpim] at h1 h2
      obtain ⟨u,hu,rfl⟩:=h1
      obtain ⟨v,hv,rfl⟩:=h2
      exact congrArg p (hi' hu hv (by rw [hread u hu,hread v hv,he]))
    · intro t ht hst hbad
      have h1 : t∈{t | s≤t∧Ray.live (around hWin z) γ t} := ht
      rw [←hpim] at h1
      obtain ⟨u,hu,rfl⟩:=h1
      have hu0 : 0<u:=lt_of_le_of_ne hu.1 (fun he=>hst.ne (by rw [←he,hp0]))
      obtain ⟨v,hv,he⟩:=hFront ▸ hbad
      apply hd' u ⟨hu0,hu.2⟩
      rw [hKread,hread u hu,←he,add_sub_cancel_right]
      exact hv
  · rintro ⟨_,hi',hd'⟩
    refine ⟨?_,?_⟩
    · intro u hu v hv he
      have hEq := hi' (him u hu) (him v hv)
        (sub_left_inj.1 (by rwa [hread u hu,hread v hv] at he))
      exact hpm.injOn hu hv hEq
    · intro u hu hbad
      have hu' : u∈Ico (0:ℝ) 1:=⟨hu.1.le,hu.2⟩
      have hpu : s<p u:=hp0 ▸ hpm (by norm_num) hu' hu.1
      apply hd' (p u) (him u hu') hpu
      rw [hFront]
      refine ⟨f γ u,hKread ▸ hbad,?_⟩
      show f γ u+z=_
      rw [hread u hu',sub_add_cancel]

end IGBlueprint.Lib.N25_6
