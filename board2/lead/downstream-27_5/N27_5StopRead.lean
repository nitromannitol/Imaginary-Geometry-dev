import IGBlueprint.Lib.N27_5CompactCover
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N21_2GoodCode

/-! Total measurable compact-exit curve read. On the original
continuous consistent proper record it is the exact directed
geometric Ray.stop observation at its original first exit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5StopRead
open N22_1 N20_0 N27_5LivePath N27_5MarkedLogLaw N27_5CompactCover

/-- The chosen exhaustion index of a fixed exit depends only on the
two deterministic windows. The Borel read agrees with the frozen
curve at all genuine input records. -/
def stopRead (U V : Window) (γ : Ray) : Curve :=
  let n := sInf {i | insideCompactly V (exhauster U i)}
  prefixRead ((planeContinuous (γ n)).exitTime V,γ n)

theorem measurable_stopRead (U V : Window) : Measurable (stopRead U V) := by
  unfold stopRead
  exact measurable_prefixRead.comp
    (((measurable_exitTime_version V).comp (measurable_pi_apply _)).prodMk (measurable_pi_apply _))

/-- Absolute clipping at s does not change the entire prefix curve
whose last capacity is s itself. -/
theorem prefixTo_absolute_eq (e : PlaneRay) (s : ℝ) :
    (e.absolute s).prefixTo s=e.prefixTo s := by
  unfold PlaneRay.prefixTo
  apply N1_2.ofFun_congr
  intro u hu
  by_cases h : u≤0
  · simp [h]
  · simp [h,PlaneRay.absolute,min_eq_right (show s+Real.log u≤s by
      linarith [Real.log_nonpos hu.1 hu.2])]

/-- Exact read at every chosen compact exit on the continuous
consistent source. -/
theorem stopRead_eq {U V : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hG : ∀ n,PrefixLogGood (γ n) (Ray.endTime U γ n)) (hC : ∀ n,γ n∈planeCont)
    (hV : exitWindow V U) :
    stopRead U V γ=(Ray.stop U V γ).exitPath V := by
  let n := sInf {n | insideCompactly V (exhauster U n)}
  have hn : insideCompactly V (exhauster U n) :=
    Nat.sInf_mem (exists_inside_exhaustion hEx hV.2.2)
  have hsub : points V⊆points (exhauster U n) := subset_closure.trans hn.2
  obtain ⟨_,hTime,_⟩ := stoppedAt_restrict hV.1 hsub (hCons n).1 (hG n).1 (hG n).2.1
  change prefixRead ((planeContinuous (γ n)).exitTime V,γ n)=((γ n).exitRay V).exitPath V
  rw [planeContinuous,if_pos (hC n),prefixRead_eq (prefixRegular_of_cont (hC n) (hG n).2.1)]
  unfold PlaneRay.exitPath
  rw [hTime]
  exact (prefixTo_absolute_eq (γ n) ((γ n).exitTime V)).symm

/-- The exact encoded compact marked read used by the universal
retained kernel, with a total Borel version. -/
def stopCodeRead (U V : Window) (γ : Ray) : N21_2.PlaneCode :=
  let n := sInf {i | insideCompactly V (exhauster U i)}
  N21_2.encodePlane ((planeContinuous (γ n)).exitRay V)

theorem measurable_stopCodeRead (U V : Window) : Measurable (stopCodeRead U V) :=
  N21_2.measurable_encodePlane.comp ((measurable_exitRay_version V).comp (measurable_pi_apply _))

theorem stopCodeRead_eq {U V : Window} {γ : Ray} (hC : ∀ n,γ n∈planeCont) :
    stopCodeRead U V γ=N21_2.encodePlane (Ray.stop U V γ) := by
  unfold stopCodeRead Ray.stop
  rw [planeContinuous,if_pos (hC _)]

/-- The canonical geometric exit from one full marked code. -/
def curveFromCode (V : Window) (c : N21_2.PlaneCode) : Curve :=
  let e := N21_2.decodePlane c
  prefixRead ((planeContinuous e).exitTime V,e)

theorem measurable_curveFromCode (V : Window) : Measurable (curveFromCode V) :=
  measurable_prefixRead.comp (((measurable_exitTime_version V).comp N21_2.measurable_decodePlane).prodMk
    N21_2.measurable_decodePlane)

/-- On the genuine full compact record the code decoder reads its
same stopped curve, including the absolute original capacity. -/
theorem curveFromCode_stopRead {U V : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hG : ∀ n,PrefixLogGood (γ n) (Ray.endTime U γ n)) (hC : ∀ n,γ n∈planeCont)
    (hV : exitWindow V U) :
    curveFromCode V (stopCodeRead U V γ)=stopRead U V γ := by
  let n := sInf {i | insideCompactly V (exhauster U i)}
  let e := Ray.stop U V γ
  have hCont : e∈planeCont := by
    change ((γ n).absolute ((γ n).exitTime V))∈planeCont
    have hc := hC n
    refine ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),hc.1.2.comp
      (continuous_const.min continuous_id)⟩,hc.2.comp (continuous_const.min continuous_id)⟩
  have h0 : Tendsto e.η atBot (𝓝 0) := by
    change Tendsto ((γ n).η∘min ((γ n).exitTime V)) atBot (𝓝 0)
    refine (hG n).2.1.congr' ?_
    filter_upwards [eventually_le_atBot ((γ n).exitTime V)] with r hr
    rw [Function.comp_apply,min_eq_right hr]
  rw [stopCodeRead_eq hC,curveFromCode,N21_2.decodePlane_encode hCont,
    planeContinuous,if_pos hCont,prefixRead_eq (prefixRegular_of_cont hCont h0)]
  exact (stopRead_eq hEx hCons hG hC hV).symm

end IGBlueprint.Lib.N27_5StopRead

#print axioms IGBlueprint.Lib.N27_5StopRead.measurable_stopRead
#print axioms IGBlueprint.Lib.N27_5StopRead.prefixTo_absolute_eq
#print axioms IGBlueprint.Lib.N27_5StopRead.stopRead_eq

#print axioms IGBlueprint.Lib.N27_5StopRead.measurable_stopCodeRead
#print axioms IGBlueprint.Lib.N27_5StopRead.measurable_curveFromCode
#print axioms IGBlueprint.Lib.N27_5StopRead.curveFromCode_stopRead
