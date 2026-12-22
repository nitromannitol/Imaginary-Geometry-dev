import IGBlueprint.Lib.N24_3MarkedPathRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N21_3 N20_0 N22_1
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

theorem planeCont_absolute {e : PlaneRay} (hc : e∈planeCont) (s : ℝ) :
    e.absolute s∈planeCont :=
  ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),hc.1.2.comp (continuous_const.min continuous_id)⟩,
    hc.2.comp (continuous_const.min continuous_id)⟩

/-- Actual raw mark read at a past time is independent of all
coordinates of the ray after the retained cut. -/
theorem markedImageRead_absolute {W : ℂ≃ₜℂ}
    {A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ} {e : PlaneRay}
    (hc : e∈planeCont) (hg : GoodCond e) {s r : ℝ} (hs : s≤ r) :
    markedImageRead W A (e.absolute r,s)=markedImageRead W A (e,s) := by
  have ha := planeCont_absolute hc r
  have hga := goodCond_absolute hg r
  have hK : jointHullRead (e.absolute r,s)=jointHullRead (e,s) := by
    simp only [jointHullRead_eq hc hg,jointHullRead_eq ha hga,hullNC_absolute hg,min_eq_right hs]
  have hU : (e.absolute r).U s=e.U s := by simp [PlaneRay.absolute,min_eq_right hs]
  have hX : (e.absolute r).X s=e.X s := by simp [PlaneRay.absolute,min_eq_right hs]
  simp only [markedImageRead,hK,planeContinuous,if_pos ha,if_pos hc,hU,hX]

/-- Recover a continuous inverse by the pointwise Borel rational read.
The extended clock therefore gives a continuous capped source time. -/
theorem cutSourceTime_continuous {θ : PlaneRay×ℝ→ℝ} {e : PlaneRay} {T : ℝ}
    (hm : StrictMono (fun s=>cutImageClock θ ((e,T),s)))
    (hs : Function.Surjective (fun s=>cutImageClock θ ((e,T),s))) :
    Continuous (cutSourceTime θ (e,T)) := by
  let E : ℝ≃oℝ := OrderIso.ofSurjective
    (OrderEmbedding.ofStrictMono (fun s=>cutImageClock θ ((e,T),s)) hm) hs
  have he (t : ℝ) : inverseClockRead (cutImageClock θ) ((e,T),t)=E.symm t := by
    have h := inverseClockRead_eq hm (E.symm t)
    change inverseClockRead (cutImageClock θ) ((e,T),E (E.symm t))=E.symm t at h
    rwa [E.apply_symm_apply] at h
  have hEq : cutSourceTime θ (e,T)=fun t=>min T (E.symm t) := by
    funext t;exact congrArg (min T) (he t)
  rw [hEq]
  exact continuous_const.min E.symm.continuous

theorem cutSourceTime_apply_clock {θ : PlaneRay×ℝ→ℝ} {e : PlaneRay} {T : ℝ}
    (hm : StrictMono (fun s=>cutImageClock θ ((e,T),s))) (s : ℝ) :
    cutSourceTime θ (e,T) (cutImageClock θ ((e,T),s))=min T s := by
  rw [cutSourceTime,inverseClockRead_eq hm]

/-- Before the lesser of two physical cuts the two capacity reads
coincide. Once it is passed both clipped histories are constant. -/
theorem cut_sourceTime_agree {θ θ' : PlaneRay×ℝ→ℝ} {e e' : PlaneRay} {T r : ℝ}
    (hm : StrictMono (fun s=>cutImageClock θ ((e,T),s)))
    (hm' : StrictMono (fun s=>cutImageClock θ' ((e',min r T),s)))
    (hSurj : Function.Surjective (fun s=>cutImageClock θ ((e,T),s)))
    (hEq : ∀ s≤ min r T,θ (e,s)=θ' (e',s))
    {q : ℝ} (hq : q≤ cutImageClock θ ((e,T),r)) :
    cutSourceTime θ (e,T) q=cutSourceTime θ' (e',min r T) q := by
  obtain ⟨s,hs⟩ := hSurj q
  have hsr : s≤ r := hm.le_iff_le.1 (hs.trans_le hq)
  rw [←hs,cutSourceTime_apply_clock hm]
  by_cases hT : s≤T
  · have he : cutImageClock θ ((e,T),s)=cutImageClock θ' ((e',min r T),s) := by
      simp only [cutImageClock,min_eq_left hT,min_eq_left (le_min hsr hT),
        max_eq_left (sub_nonpos.2 hT),max_eq_left (sub_nonpos.2 (le_min hsr hT)),add_zero]
      exact hEq s (le_min hsr hT)
    dsimp only
    rw [he,cutSourceTime_apply_clock hm',min_eq_right hT,min_eq_right (le_min hsr hT)]
  · have hTs := le_of_not_ge hT
    have hrT : T≤ r := hTs.trans hsr
    have he : cutImageClock θ ((e,T),s)=cutImageClock θ' ((e',min r T),s) := by
      simp only [cutImageClock,min_eq_right hTs,min_eq_right hrT]
      rw [hEq T (le_min hrT le_rfl)]
    dsimp only
    rw [he,cutSourceTime_apply_clock hm',min_eq_left hTs,min_eq_right hrT,min_eq_left hTs]

/-- Continuous actual boundary marks and capacity clock imply the
continuous physical transport, including its constant post-cut tail. -/
theorem rawMarkedTransport_cont {W : ℂ≃ₜℂ} {θ : PlaneRay×ℝ→ℝ}
    {A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ}
    {e : PlaneRay} {T : ℝ} (hc : e∈planeCont)
    (hm : StrictMono (fun s=>cutImageClock θ ((e,T),s)))
    (hs : Function.Surjective (fun s=>cutImageClock θ ((e,T),s)))
    (hMark : ContinuousOn (fun s=>markedImageRead W A (e,s)) (Iic T)) :
    rawMarkedTransport W θ A (e,T)∈planeCont := by
  have htime := cutSourceTime_continuous hm hs
  have hmap : MapsTo (cutSourceTime θ (e,T)) univ (Iic T) :=
    fun t _=>show cutSourceTime θ (e,T) t≤T from min_le_left T (inverseClockRead (cutImageClock θ) ((e,T),t))
  have hmarks := continuousOn_univ.1 (hMark.comp htime.continuousOn hmap)
  refine ⟨⟨continuous_fst.comp hmarks,?_⟩,continuous_snd.comp hmarks⟩
  change Continuous (fun t=>W ((planeContinuous e).η (cutSourceTime θ (e,T) t)))
  rw [planeContinuous,if_pos hc]
  exact W.continuous.comp (hc.1.2.comp htime)

/-- Restricting the input first and then performing the Borel marked
transport yields the exact earlier target record. -/
theorem markedTransport_prefix_eq {W : ℂ≃ₜℂ} {θ : PlaneRay×ℝ→ℝ}
    {A : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ}
    {e : PlaneRay} {T r q : ℝ} (hc : e∈planeCont) (hg : GoodCond e)
    (hm : StrictMono (fun s=>cutImageClock θ ((e,T),s)))
    (hm' : StrictMono (fun s=>cutImageClock θ ((e.absolute r,min r T),s)))
    (hSurj : Function.Surjective (fun s=>cutImageClock θ ((e,T),s)))
    (hEq : ∀ s≤ min r T,θ (e,s)=θ (e.absolute r,s))
    (hCont : rawMarkedTransport W θ A (e,T)∈planeCont)
    (hCont' : rawMarkedTransport W θ A (e.absolute r,min r T)∈planeCont)
    (hq : q≤ cutImageClock θ ((e,T),r)) :
    (markedTransport W θ A (e,T)).absolute q=
      (markedTransport W θ A (e.absolute r,min r T)).absolute q := by
  rw [markedTransport_eq hCont,markedTransport_eq hCont']
  have htime (t : ℝ) :
      cutSourceTime θ (e,T) (min q t)=cutSourceTime θ (e.absolute r,min r T) (min q t) :=
    cut_sourceTime_agree hm hm' hSurj hEq ((min_le_left _ _).trans hq)
  have hcut (t : ℝ) : cutSourceTime θ (e.absolute r,min r T) (min q t)≤ r :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hmarks (t : ℝ) :
      markedImageRead W A (e,cutSourceTime θ (e,T) (min q t))=
      markedImageRead W A (e.absolute r,cutSourceTime θ (e.absolute r,min r T) (min q t)) := by
    rw [htime t]
    exact (markedImageRead_absolute hc hg (hcut t)).symm
  unfold PlaneRay.absolute rawMarkedTransport
  congr 1
  · funext t
    exact congrArg Prod.fst (hmarks t)
  · funext t
    exact congrArg Prod.snd (hmarks t)
  · funext t
    have hr : ({ U := e.U ∘ min r, X := e.X ∘ min r, η := e.η ∘ min r } : PlaneRay)∈planeCont := planeCont_absolute hc r
    simp only [Function.comp_apply,htime t,planeContinuous,if_pos hc]
    rw [if_pos hr]
    exact congrArg (fun a=>W (e.η a)) (min_eq_right (hcut t)).symm

end IGBlueprint.Lib.N24_3
