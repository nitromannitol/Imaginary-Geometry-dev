import IGBlueprint.Lib.N21_2EarlyCutChar
import IGBlueprint.Lib.N21_2PlaneCut

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 N21_1Pair LQGMetric

theorem norm_cutChar_le_one {e : PlaneRay} {s : ℝ}
    (he : e.generated) (p : Seed) {V : Window} (hV : points V⊆e.exterior s) (φ : Test V) :
    ‖charGaussian (cutMean p e s φ) (cutCov e s φ)‖≤1 := by
  let a := e.initial p.ρ s
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have hm : MapsTo (e.jCoord s) (points V) D := fun z hz=>(jCoord_mem hf (hV hz)).1
  have hd := (differentiableOn_jCoord hf).mono hV
  have hi : InjOn (e.jCoord s) (points V) := by
    intro x hx y hy h
    rw [← chart_jCoord hf (hV hx),← chart_jCoord hf (hV hy),h]
  have hL := (extLog_L_spec hf).1.continuousOn.mono hV
  have hQ := (extLog_Q_spec hf).1.continuousOn.mono hV
  have hb : ContinuousOn (e.chartTerm p s) (points V) := by
    unfold PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  unfold cutMean cutCov
  rw [← disk_pull_char (a:=a) (q:=p.q) (C:=p.C) hd hi hm hb φ]
  letI : IsProbabilityMeasure (gffLaw dWin (a.harmonic p.q p.C)) :=
    N25_2.isProbabilityMeasure_gffLaw diskWin_admissible (locallyIntegrable_diskHarmonic a p.q p.C)
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_cis]
  simp

/-- The disk mixture characteristic converges to the characteristic
of the whole-plane free field modulo its height period. -/
theorem cutChar_integral_tendsto (p : Seed) (hp : p.good) {V : Window} (φ : Test V)
    (h0 : (0:ℂ)∉tsupport φ)
    (s : ℕ→ℝ) (hs : Tendsto s atTop atBot)
    (hV : ∀ (n : ℕ) (e : PlaneRay),e.generated→points V⊆e.exterior (s n))
    (hM : ∀ n,AEMeasurable (fun e=>charGaussian (cutMean p e (s n) φ) (cutCov e (s n) φ)) p.rayLaw) :
    Tendsto (fun n=>∫ e,charGaussian (cutMean p e (s n) φ) (cutCov e (s n) φ)∂p.rayLaw) atTop
      (𝓝 (if mass φ=0 then charGaussian 0 (planeCov (asTest ⊤ φ) (asTest ⊤ φ)) else 0)) := by
  have hPL := rayLaw_planeLaw p hp
  letI := hPL.1
  let C := if mass φ=0 then charGaussian 0 (planeCov (asTest ⊤ φ) (asTest ⊤ φ)) else 0
  have hLim : ∀ᵐ e∂p.rayLaw,Tendsto (fun n=>charGaussian (cutMean p e (s n) φ) (cutCov e (s n) φ)) atTop (𝓝 C) :=
    hPL.2.1.mono fun e he=>(cutChar_tendsto he.1 p φ h0).comp hs
  have hbound (n : ℕ) : ∀ᵐ e∂p.rayLaw,‖charGaussian (cutMean p e (s n) φ) (cutCov e (s n) φ)‖≤1 :=
    hPL.2.1.mono fun e he=>norm_cutChar_le_one he.1 p (hV n e he.1) φ
  have hlim := tendsto_integral_of_dominated_convergence (bound:=fun _ : PlaneRay=>(1:ℝ))
    (fun n=>(hM n).aestronglyMeasurable) (integrable_const 1) hbound hLim
  simpa [C] using hlim

end IGBlueprint.Lib.N21_2
