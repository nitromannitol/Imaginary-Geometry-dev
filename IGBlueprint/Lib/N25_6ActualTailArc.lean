import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N25_6TailArc
import IGBlueprint.Lib.N25_6ExteriorTail
import IGBlueprint.Lib.N25_6ReciprocalTail
import IGBlueprint.Lib.N30_2AroundBase

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3 N22_1

/-- The centered window is the exact translated original domain. -/
theorem mem_centered_window {U : Window} {z w : ℂ} :
    w∈points (around U z) ↔ w+z∈points U := by
  by_cases hU : U=⊤
  · subst U
    simp [around,points]
  · rw [N30_2Around.points_around hU z]
    rfl

/-- At a live cut the physical old compact trace is strictly interior to
the original domain. Its centered half-plane location and compactness
are actual facts of the compact exit records. -/
theorem actual_front_clearance {z : ℂ} (hz : z∈H) {γ : Ray} {s : ℝ}
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    (hC : Ray.consistent (exhauster (around hWin z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around hWin z) γ n))
    (hc : ∀ n,γ n∈N20_0.planeCont) (hs : Ray.live (around hWin z) γ s) :
    let e := Ray.atClock (around hWin z) γ s
    IsCompact (e.trace s)∧∀ w∈e.trace s,-z.im<w.im := by
  intro e
  have hgeo := atClock_geometric hAd hs
  have hη : Continuous e.η :=
    (hc (sInf {n | s≤Ray.endTime (around hWin z) γ n})).1.2.comp (continuous_const.min continuous_id)
  have hKc := isClosed_trace e s hgeo.1 hgeo.2.2.1
  have hK := isCompact_closure_trace (e:=e) ⟨hη,hgeo.1⟩ s
  rw [hKc.closure_eq] at hK
  refine ⟨hK,?_⟩
  intro w hw
  rcases hw with rfl|⟨t,ht,rfl⟩
  · simpa using (show 0<z.im from hz)
  · have htLive : Ray.live (around hWin z) γ t := by
      obtain ⟨n,hn⟩:=hs;exact ⟨n,ht.trans hn⟩
    have hp := live_point_mem hEx hC hAd htLive
    have hp' := mem_centered_window.1 hp
    have he := atPoint_past_eq hEx hC hAd hs ht
    change (Ray.atClock (around hWin z) γ t).η t+z∈H at hp'
    change e.η t+z=(Ray.atClock (around hWin z) γ t).η t+z at he
    rw [←he] at hp'
    change 0<(e.η t+z).im at hp'
    rw [add_im] at hp'
    linarith

/-- The selected compact record at any later time gives the true
reciprocal read on the entire earlier fresh arc. At launch, its inward
tip continuity supplies the actual absolute marked access. -/
theorem actual_reciprocal_launch {z : ℂ} {γ : Ray} {s T : ℝ}
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    (hC : Ray.consistent (exhauster (around hWin z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around hWin z) γ n))
    (hc : ∀ n,γ n∈N20_0.planeCont) (hsT : s<T)
    (hT : Ray.live (around hWin z) γ T)
    (hExt : ∀ u∈Ioo s T,Ray.atPoint hWin z γ u-z∈
      (Ray.atClock (around hWin z) γ s).exterior s) :
    let e:=Ray.atClock (around hWin z) γ s
    Tendsto (fun u=>e.jCoord s (Ray.atPoint hWin z γ u-z)) (𝓝[>] s) (𝓝 (cis (e.w s))) := by
  intro e
  let b:=Ray.atClock (around hWin z) γ T
  have hEq : b.absolute s=e:=atClock_absolute_eq hEx hC hAd hsT.le hT
  have hTrace : e.trace s=b.trace s := by rw [←hEq,trace_absolute,min_self]
  have hInv : e.inv s=b.inv s := by unfold PlaneRay.inv;rw [hTrace]
  have hJ : e.jCoord s=b.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hInv]
  have hW : e.w s=b.w s := by rw [←hEq];simp [PlaneRay.w,PlaneRay.absolute]
  have hOut : e.exterior s=b.exterior s := by unfold PlaneRay.exterior PlaneRay.domain;rw [hTrace]
  have hU : Continuous b.U :=
    (hc (sInf {n | T≤Ray.endTime (around hWin z) γ n})).1.1.comp (continuous_const.min continuous_id)
  have hRead := atPoint_past_eq hEx hC hAd hT
  have hExt' : ∀ u∈Ioo s T,b.η u∈b.exterior s := by
    intro u hu
    have hh:=hExt u hu
    rw [hOut,←hRead hu.2.le,add_sub_cancel_right] at hh
    exact hh
  have hlim:=reciprocal_tip_launch_limit (atClock_geometric hAd hT) hU hsT hExt'
  rw [hW,hJ]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hsT] with u hu
  rw [←hRead hu.2.le,add_sub_cancel_right]
  rfl

/-- A fresh landing tail is a simple centered arc whose positive-time
points, including its receiving endpoint, lie in the old exterior.
The start is its actual marked disk access. -/
theorem actual_fresh_centered_arc {z : ℂ} (hz : z∈H) {γ : Ray} {s x : ℝ}
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    (hC : Ray.consistent (exhauster (around hWin z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around hWin z) γ n))
    (hc : ∀ n,γ n∈N20_0.planeCont) (hs : Ray.live (around hWin z) γ s)
    (hInj : InjOn (Ray.atPoint hWin z γ) {u | s≤u ∧ Ray.live (around hWin z) γ u})
    (hFresh : ∀ u∈{u | s≤u ∧ Ray.live (around hWin z) γ u},s<u→
      Ray.atPoint hWin z γ u∉(Ray.front hWin z γ s).finiteTrace)
    (hLand : ∀ ε : ℝ,0<ε→∃ i,∀ t,Ray.live (around hWin z) γ t→
      Ray.endTime (around hWin z) γ i<t→sdist (pt (Ray.atPoint hWin z γ t)) (realPt x)<ε) :
    let e:=Ray.atClock (around hWin z) γ s
    ∃ η : ℝ→ℂ,ContinuousOn η (Icc 0 1)∧InjOn η (Icc 0 1)∧
      η 0=e.η s∧η 1+z=(x:ℂ)∧MapsTo η (Ioc 0 1) (e.exterior s)∧
      (∀ t∈Ioo 0 1,-z.im<(η t).im)∧
      (∀ u∈Ico 0 1,η u+z=Ray.atPoint hWin z γ
        (tailClock (Ray.endTime (around hWin z) γ) s u))∧
      Tendsto (e.jCoord s∘η) (𝓝[>] (0:ℝ)) (𝓝 (cis (e.w s))) := by
  intro e
  let E := Ray.endTime (around hWin z) γ
  have hE : StrictMono E := strictMono_nat_of_lt_succ fun n=>(adjacent_strict_record hEx hC hAd n).1
  let f := tailClock E s
  obtain ⟨hfc,hfm,hf₀,hf⟩ := tailClock_spec hE hs
  have hl (u:ℝ) (hu:u∈Ico 0 1) : f u∈{t | s≤t∧Ray.live (around hWin z) γ t} := by
    exact hf ▸ mem_image_of_mem _ hu
  have hH (t:ℝ) (ht:Ray.live (around hWin z) γ t) : Ray.atPoint hWin z γ t∈H :=
    mem_centered_window.1 (live_point_mem hEx hC hAd ht)
  have hNo (t:ℝ) (ht:Ray.live (around hWin z) γ t) : Ray.atPoint hWin z γ t≠(x:ℂ) := by
    intro he
    have hh := hH t ht
    rw [he] at hh
    exact absurd (show 0<((x:ℂ)).im from hh) (by simp)
  obtain ⟨w,⟨hwc,hwi,hw₀,hw₁⟩,_,hw⟩ :=
    exists_landing_arc hEx hC hAd hs hInj hNo hLand
  let η (u:ℝ):=w u-z
  have hηc : ContinuousOn η (Icc 0 1) := hwc.sub continuousOn_const
  have hηi : InjOn η (Icc 0 1) := fun u hu v hv he=>hwi hu hv (sub_left_injective he)
  have hη₀ : η 0=e.η s := by
    rw [show η 0=w 0-z from rfl,hw₀]
    change e.η s+z-z=e.η s
    exact add_sub_cancel_right _ _
  have hη₁ : η 1+z=(x:ℂ) := by simp [η,hw₁]
  have hηRead (u:ℝ) (hu:u∈Ico 0 1) : η u+z=Ray.atPoint hWin z γ (f u) := by
    simp [η,hw u,hu.2]; try rfl
  have hηH (u:ℝ) (hu:u∈Ioo 0 1) : -z.im<(η u).im := by
    have h := hH (f u) (hl u ⟨hu.1.le,hu.2⟩).2
    rw [←hηRead u ⟨hu.1.le,hu.2⟩] at h
    change 0<(η u+z).im at h
    rw [add_im] at h;linarith
  obtain ⟨hK,hFront⟩ := actual_front_clearance hz hEx hC hAd hc hs
  have hFrontEq : (Ray.front hWin z γ s).finiteTrace=(fun a:ℂ=>a+z) '' e.trace s := by
    rw [front_finiteTrace hEx hC hAd hs]
    unfold PlaneRay.trace
    rw [image_insert_eq,image_image]
    simp only [zero_add]
    congr 1
    exact (atPoint_past_eq hEx hC hAd hs).image_eq.symm
  have hDis : Disjoint (η '' Ioc 0 1) (e.trace s) := Set.disjoint_left.2 (by
    rintro y ⟨u,hu,rfl⟩ hy
    rcases hu.2.lt_or_eq with hlt|rfl
    · have huI : u∈Ico 0 1:=⟨hu.1.le,hlt⟩
      have hsu : s<f u := hf₀ ▸ hfm (by norm_num) huI hu.1
      have hbad:=hFresh (f u) (hl u huI) hsu
      rw [←hηRead u huI,hFrontEq] at hbad
      exact hbad ⟨η u,hy,rfl⟩
    · have hh:=hFront _ hy
      have h:=congrArg Complex.im hη₁
      simp at h;linarith)
  have hξ : (η 1).im= -z.im:=by have h:=congrArg Complex.im hη₁;simp at h;linarith
  have hOut := exterior_of_connected_near_receiver hFront
    ((convex_Ioc (0:ℝ) 1).isPreconnected.image η (hηc.mono Ioc_subset_Icc_self)) hDis
    (show η 1∈η '' Ioc (0:ℝ) 1 from ⟨1,by norm_num,rfl⟩) hξ.le
  have hηExt : MapsTo η (Ioc 0 1) (e.exterior s) :=
    fun u hu=>hOut ⟨η u,⟨u,hu,rfl⟩,rfl⟩
  obtain ⟨n,hn⟩:=hs
  let T:=E (n+1)
  have hsT : s<T:=hn.trans_lt (hE (Nat.lt_succ_self n))
  have hT : Ray.live (around hWin z) γ T:=⟨n+1,le_rfl⟩
  have hExt (t:ℝ) (ht:t∈Ioo s T) : Ray.atPoint hWin z γ t-z∈e.exterior s := by
    have htLive : Ray.live (around hWin z) γ t:=⟨n+1,ht.2.le⟩
    have ht' : t∈f '' Ico 0 1:=by rw [hf];exact ⟨ht.1.le,htLive⟩
    obtain ⟨u,hu,he⟩:=ht'
    have hu₀ : 0<u:=lt_of_le_of_ne hu.1 (fun hh=>ht.1.ne (by rw [←he,←hh]; exact hf₀.symm))
    have h := hηExt ⟨hu₀,hu.2.le⟩
    have hRead:=hηRead u hu
    rw [he] at hRead
    rwa [←hRead,add_sub_cancel_right]
  have hlim := actual_reciprocal_launch hEx hC hAd hc hsT hT hExt
  have hft : Tendsto f (𝓝[>] (0:ℝ)) (𝓝[>] s) := by
    apply tendsto_nhdsWithin_iff.2
    have hsub : 𝓝[>] (0:ℝ)≤𝓝[Ico (0:ℝ) 1] 0 :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset
        (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Ico_self))
    refine ⟨hf₀ ▸ (hfc 0 (by norm_num)).tendsto.mono_left hsub,?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    exact hf₀ ▸ hfm (by norm_num) ⟨hu.1.le,hu.2⟩ hu.1
  refine ⟨η,hηc,hηi,hη₀,hη₁,hηExt,hηH,hηRead,?_⟩
  refine (hlim.comp hft).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  have hh:=hηRead u ⟨hu.1.le,hu.2⟩
  change e.jCoord s (Ray.atPoint hWin z γ (f u)-z)=e.jCoord s (η u)
  rw [←hh,add_sub_cancel_right]

end IGBlueprint.Lib.N25_6
