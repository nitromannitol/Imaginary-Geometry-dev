import IGBlueprint.Lib.N24_3MarkedPathRead
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_1ClosedCurveMap
import Mathlib.Topology.Order.MonotoneContinuity

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint IGBlueprint.Lib N22_1

/-- Changing the actual absolute capacity clock preserves the directed
finite exit path, including its initial seed. The chart is needed only
on the physical compact prefix. -/
theorem prefix_chart_of_order_clock {e y : PlaneRay} {s t : ℝ}
    (he : e∈PrefixRegular) (hy : y∈PrefixRegular)
    (f : SphereMap) {K : Set Sph} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hFK : MapsTo (prefixFun e s) unitInterval K)
    (h0 : f (pt 0)=pt 0) (σ : ℝ≃oℝ) (hσt : σ t=s)
    (hη : ∀ v≤ t,pt (y.η v)=f (pt (e.η (σ v)))) :
    y.prefixTo t=(e.prefixTo s).map f := by
  let a : ℝ→ℝ := fun u=>if u≤0 then 0 else Real.exp (σ (t+Real.log u)-s)
  have ha0 : a 0=0 := by simp [a]
  have ha1 : a 1=1 := by simp [a,hσt]
  have haMono : Monotone a := by
    intro u v huv
    by_cases hu : u≤0
    · by_cases hv : v≤0
      · simp [a,hu,hv]
      · simp [a,hu,hv,(Real.exp_pos _).le]
    · have hu' : 0< u := lt_of_not_ge hu
      have hv : ¬v≤0 := not_le.2 (hu'.trans_le huv)
      simp only [a,if_neg hu,if_neg hv]
      exact Real.exp_le_exp.mpr (sub_le_sub_right (σ.monotone (add_le_add_right (Real.log_le_log hu' huv) t)) s)
  have haMap (u : ℝ) (hu : u∈unitInterval) : a u∈unitInterval := by
    change 0≤ a u∧a u≤ 1
    rw [←ha0,←ha1]
    exact ⟨haMono hu.1,haMono hu.2⟩
  have hac : ContinuousOn a unitInterval := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl|hu0
    · have hlog := tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero
      have hsub := tendsto_atBot_add_const_right _ (-s) (σ.tendsto_atBot.comp hlog)
      have hE := Real.tendsto_exp_atBot.comp hsub
      have hright : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0) := hE.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp [a,not_le.2 (show 0< z from hz),sub_eq_add_neg])
      have hl : ContinuousWithinAt a (Iic 0) 0 := by
        apply (continuousWithinAt_const (b:=(0:ℝ))).congr
        · intro z hz; simp [a,show z≤0 from hz]
        · exact ha0
      have hr : ContinuousWithinAt a (Ici 0) 0 := by
        rw [←continuousWithinAt_Ioi_iff_Ici]
        simpa only [ContinuousWithinAt,ha0] using hright
      exact (continuousAt_iff_continuous_left_right.2 ⟨hl,hr⟩).continuousWithinAt
    · have h1 : ContinuousAt (fun z : ℝ=>t+Real.log z) u := continuousAt_const.add (Real.continuousAt_log hu0.ne')
      have h2 : ContinuousAt (fun z : ℝ=>σ (t+Real.log z)) u := σ.continuous.continuousAt.comp h1
      have h : ContinuousAt (fun z : ℝ=>Real.exp (σ (t+Real.log z)-s)) u :=
        Real.continuous_exp.continuousAt.comp (h2.sub continuousAt_const)
      exact (h.congr (by filter_upwards [lt_mem_nhds hu0] with z hz;simp [a,not_le.2 hz])).continuousWithinAt
  have hFun : EqOn (prefixFun y t) ((f∘prefixFun e s)∘a) unitInterval := by
    intro u hu
    by_cases hu0 : u≤0
    · simp [prefixFun,a,hu0,h0]
    · have hp : 0< u := lt_of_not_ge hu0
      have hlog : Real.log u≤0 := Real.log_nonpos hp.le hu.2
      have htime : t+Real.log u≤ t := by linarith
      have hap : 0< a u := by simp [a,hu0,Real.exp_pos]
      simp only [prefixFun,if_neg hu0,Function.comp_apply,if_neg (not_le.2 hap)]
      rw [hη _ htime,show s+Real.log (a u)=σ (t+Real.log u) by simp [a,hu0,Real.log_exp]]
  change Curve.ofFun (prefixFun y t)=(Curve.ofFun (prefixFun e s)).map f
  rw [N4_1.map_ofFun_closed hK hf (continuous_prefixFun he s).continuousOn hFK,
    ←StrongMarkov.ofFun_comp' (hf.comp (continuous_prefixFun he s).continuousOn hFK) haMap hac (haMono.monotoneOn _) ha0 ha1]
  exact N1_2.ofFun_congr hFun

end IGBlueprint.Lib.N24_3
