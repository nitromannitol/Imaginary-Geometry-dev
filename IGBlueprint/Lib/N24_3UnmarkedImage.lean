import IGBlueprint.Lib.N24_3JointHullRead
import IGBlueprint.Lib.N24_3ClockEntrance
import IGBlueprint.Lib.N24_3PhysicalClock
import IGBlueprint.Lib.N24_3TraceKernelContinuity
import IGBlueprint.Lib.N30_1PastGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N23_1 N20_0

/-- The physical image path in its actual capacity clock is fixed
before its marked driver or force coordinate is constructed. The
normalization of its exterior charts depends only on this path. -/
theorem actual_unmarked_image {e : PlaneRay} {T : ℝ}
    (hc : e∈planeCont) (hgood : GoodCond e) (hgeo : e.geometricTo T)
    (W : ℂ≃ₜℂ) (hW : W 0=0) {θ : PlaneRay×ℝ→ℝ}
    (hθ : ∀ s≤T,θ (e,s)=hullCapacity ((hullNC e s).map W W.continuous)) :
    ∃ σ : ℝ≃oℝ, (∀ s≤T,σ s=θ (e,s)) ∧
      (∀ u,cutSourceTime θ (e,T) u=min T (σ.symm u)) ∧
      ∀ U X : ℝ→ℝ,
        let y : PlaneRay := ⟨U,X,fun u=>W (e.η (min T (σ.symm u)))⟩
        Continuous y.η ∧ Tendsto y.η atBot (𝓝 0) ∧
        (∀ s≤T,y.trace (σ s)=W '' e.trace s) ∧
        (∀ u≤σ T,reciprocalDisk (y.trace u) u (y.inv u)) := by
  have he := goodRay_of_goodCond hgood
  obtain ⟨hTc,hTm⟩ := image_clock_continuous_strict he hgeo W hW
  have hTb := image_clock_atBot he hgeo W hW
  have hθc : ContinuousOn (fun s=>θ (e,s)) (Iic T) := hTc.congr (fun s hs=>hθ s hs)
  have hθm : StrictMonoOn (fun s=>θ (e,s)) (Iic T) := by
    intro a ha b hb hab
    dsimp only
    rw [hθ a ha,hθ b hb]
    exact hTm ha hb hab
  have hθb : Tendsto (fun s=>θ (e,s)) atBot atBot :=
    hTb.congr' ((eventually_le_atBot T).mono fun s hs=>(hθ s hs).symm)
  obtain ⟨τ,-,hτ,hτall⟩ := cut_clock_orderIso hθc hθm hθb
  let σ := τ.symm
  have hσ (s : ℝ) (hs : s≤T) : σ s=θ (e,s) := by
    show τ.symm s=θ (e,s)
    rw [OrderIso.symm_apply_eq]
    exact (hτ s hs).symm
  refine ⟨σ,hσ,hτall,?_⟩
  intro U X y
  have hη : Continuous y.η :=
    W.continuous.comp (he.1.comp (continuous_const.min σ.symm.continuous))
  have hη₀ : Tendsto y.η atBot (𝓝 0) := by
    rw [←hW]
    exact W.continuous.continuousAt.tendsto.comp (he.2.comp
      (σ.symm.tendsto_atBot.congr' ((σ.symm.tendsto_atBot.eventually (eventually_le_atBot T)).mono
        fun u hu=>(min_eq_right hu).symm)))
  have htrace (s : ℝ) (hs : s≤T) : y.trace (σ s)=W '' e.trace s := by
    have h := trace_chart_of_order_clock W hW σ.symm (t:=σ s) (e:=e) (y:=y)
      (fun v hv=>by
        have hvs : σ.symm v≤ s := by
          rw [←σ.symm_apply_apply s];exact σ.symm.monotone hv
        change W (e.η (min T (σ.symm v)))=W (e.η (σ.symm v))
        rw [min_eq_right (hvs.trans hs)])
    simpa using h
  refine ⟨hη,hη₀,htrace,?_⟩
  intro u hu
  let s := σ.symm u
  have hs : s≤T := by change σ.symm u≤T;rw [←σ.symm_apply_apply T];exact σ.symm.monotone hu
  have hsu : σ s=u := σ.apply_symm_apply u
  have hExt := image_hull_exterior he (N30_1PastGeometry.geometricTo_mono hgeo hs) W hW
  let K := (hullNC e s).map W W.continuous
  have hrec := reciprocal_hullChart hExt
  have hK : (K:Set ℂ)=W '' e.trace s := by
    rw [TopologicalSpace.NonemptyCompacts.coe_map,coe_hullNC he,
      (compact_trace_of_continuous_prefix he.2 he.1.continuousOn hs).isClosed.closure_eq]
  have hKu : (K:Set ℂ)=y.trace u := by rw [hK,←htrace s hs,hsu]
  have hcap : hullCapacity K=u := by rw [←hθ s hs,←hσ s hs,hsu]
  rw [show y.inv u=hullChart K by simp only [PlaneRay.inv,hullChart,hKu,hcap]]
  rwa [hKu,hcap] at hrec

end IGBlueprint.Lib.N24_3
