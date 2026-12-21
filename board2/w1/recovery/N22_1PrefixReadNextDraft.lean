import IGBlueprint.Lib.N24_5G
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N17_2Chart

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N24_5 CurveBorel
attribute [local instance] sphMetric sph_secondCountable
attribute [local instance] N24_5.sph_borel'

/-- A Borel locus for the finite prefix of any continuous ray starting
at zero at negative infinite capacity. -/
def PrefixRegular : Set PlaneRay := planeCont ∩
  {e | ∀ k : ℕ,∃ N : ℕ,∀ q : ℚ,(q:ℝ)≤-(N:ℝ)→‖e.η q‖≤1/((k:ℝ)+1)}

theorem measurableSet_prefixRegular : MeasurableSet PrefixRegular := by
  refine measurableSet_planeCont.inter ?_
  simp only [setOf_forall,setOf_exists]
  exact MeasurableSet.iInter fun k=>MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun q=>
    MeasurableSet.iInter fun _=>measurableSet_le (measurable_rayη q).norm measurable_const

theorem prefixRegular_of_cont {e : PlaneRay} (hc : e∈planeCont) (h₀ : Tendsto e.η atBot (𝓝 0)) :
    e∈PrefixRegular := by
  refine ⟨hc,fun k=>?_⟩
  have hk : (0:ℝ)<1/((k:ℝ)+1) := by positivity
  obtain ⟨T,hT⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 h₀) _ hk)
  obtain ⟨N,hN⟩ := exists_nat_ge (-T)
  exact ⟨N,fun q hq=>by have h:=hT q (by linarith);rw [dist_zero_right] at h;exact h.le⟩

theorem prefixRegular_tendsto {e : PlaneRay} (he : e∈PrefixRegular) : Tendsto e.η atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := he.2 k
  rw [eventually_atBot]
  refine ⟨-(N:ℝ)-1,fun s hs=>?_⟩
  have h := closed_of_rat he.1.1.2.norm isOpen_Iio isClosed_Iic (I:=Iio (-(N:ℝ)))
    (K:=Iic (1/((k:ℝ)+1))) (fun q hq=>hN q (le_of_lt hq)) s (by show s < -(N:ℝ);linarith)
  rw [dist_zero_right]
  exact lt_of_le_of_lt h hk

def prefixFun (e : PlaneRay) (s t : ℝ) : Sph :=
  if t≤0 then pt 0 else pt (e.η (s+Real.log t))

theorem continuous_prefixFun {e : PlaneRay} (he : e∈PrefixRegular) (s : ℝ) :
    Continuous (prefixFun e s) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with h|rfl|h
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ=>pt 0) t).congr ?_
    filter_upwards [gt_mem_nhds h] with u hu
    simp [prefixFun,hu.le]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (continuousWithinAt_const (b:=pt 0)).congr (fun t ht=>?_) (by simp [prefixFun])
      simp [prefixFun,show t≤0 from ht]
    · rw [←continuousWithinAt_Ioi_iff_Ici]
      show Tendsto (prefixFun e s) (𝓝[>] 0) (𝓝 (prefixFun e s 0))
      rw [show prefixFun e s 0=pt 0 from by simp [prefixFun]]
      have hlog : Tendsto (fun t : ℝ=>s+Real.log t) (𝓝[>] 0) atBot :=
        tendsto_atBot_add_const_left _ s Real.tendsto_log_nhdsGT_zero
      refine ((OnePoint.continuous_coe.tendsto 0).comp ((prefixRegular_tendsto he).comp hlog)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [prefixFun,not_le.2 (show 0<t from ht),pt]
  · have heq : (fun u=>pt (e.η (s+Real.log u)))=ᶠ[𝓝 t] prefixFun e s := by
      filter_upwards [lt_mem_nhds h] with u hu
      simp [prefixFun,not_le.2 hu]
    exact (OnePoint.continuous_coe.continuousAt.comp
      (he.1.1.2.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne')))).congr heq

def rawPrefix (x : ℝ×PlaneRay) : RawCurve :=
  if he : x.2∈PrefixRegular then
    ⟨fun t=>prefixFun x.2 x.1 t,(continuous_prefixFun he x.1).comp continuous_subtype_val⟩
  else ⟨fun _=>pt 0,continuous_const⟩

theorem measurable_rawPrefix : Measurable rawPrefix := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have he : (fun x=>rawPrefix x t)=fun x : ℝ×PlaneRay=>
      if x.2∈PrefixRegular then prefixFun (planeContinuous x.2) x.1 t else pt 0 := by
    funext x
    by_cases h : x.2∈PrefixRegular
    · simp [rawPrefix,h,planeContinuous,h.1]
    · simp [rawPrefix,h]
  rw [he]
  refine Measurable.ite (measurableSet_prefixRegular.preimage measurable_snd) ?_ measurable_const
  unfold prefixFun
  split_ifs
  · exact measurable_const
  · exact OnePoint.continuous_coe.measurable.comp
      (measurable_planeEval (measurable_planeContinuous.comp measurable_snd)
        (fun _=>planeContinuous_cont _) (measurable_fst.add_const _)).2.2

def prefixRead (x : ℝ×PlaneRay) : Curve := Curve.ofRaw (rawPrefix x)

theorem measurable_prefixRead : Measurable prefixRead :=
  continuous_ofRaw.measurable.comp measurable_rawPrefix

theorem prefixRead_eq {e : PlaneRay} (he : e∈PrefixRegular) (s : ℝ) :
    prefixRead (s,e)=e.prefixTo s := by
  symm
  apply N17_2Chart.ofFun_eq
  intro t
  simp [prefixRead,rawPrefix,he,prefixFun,PlaneRay.prefixTo]

end IGBlueprint.Lib.N22_1
