import IGBlueprint.Lib.N21_3VisibleRecord
import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

theorem visible_mean (p : Seed) (e : PlaneRay) (t : ℝ) :
    (visibleRay p e).mean p t=e.mean p t := by
  by_cases hr : p.ρ=0
  · have htrace (u : ℝ) : e.forget.trace u=e.trace u := rfl
    have hchart (u : ℝ) : e.forget.jCoord u=e.jCoord u := rfl
    have hterm (u : ℝ) : e.forget.chartTerm p u=e.chartTerm p u := rfl
    have hE (u : ℝ) : e.forget.extMean p u=e.extMean p u := by
      funext z
      simp only [PlaneRay.extMean,hchart,hterm,hr,PlaneRay.lifted,CircleWord.harmonic]
      simp [CircleWord.reciprocal,PlaneRay.forget,hr,CircleWord.ρ,CircleWord.v]
    funext z
    simp only [visibleRay,if_pos hr,PlaneRay.mean,hE]
    rfl
  · simp [visibleRay,hr]

theorem test_mean_repr_zero {p : Seed} {e : PlaneRay} {M : PlaneField} {t : ℝ}
    (he : e.admissible) (hB : e.hasBanks p t)
    {n : ℤ} (hM : Represents M (e.outside t) (fun z=>e.mean p t z+n*p.r))
    (f : PlaneTest) (hf : mass f=0) (hsupp : tsupport f⊆e.outside t) :
    M f=∫ z,(visibleRay p e).mean p t z*f z := by
  have hO : IsOpen (e.outside t) := (isClosed_trace_of_admissible he t).isOpen_compl
  let U : Window := ⟨e.outside t,hO⟩
  let ψ : Test U := ⟨f,f.contDiff,f.hasCompactSupport,hsupp⟩
  have hI : Integrable (fun z=>e.mean p t z*f z) :=
    N4_6FieldCompose.integrable_mul_test (hB.1.continuousOn) ψ
  have hIf : Integrable (fun z=>f z) volume := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  rw [hM f hsupp,visible_mean]
  simp_rw [add_mul]
  rw [integral_add hI (hIf.const_mul _),integral_const_mul,show (∫ z,f z)=0 from hf,mul_zero,add_zero]

theorem eventually_support_outside {e : PlaneRay} (he : e.generated) (f : PlaneTest)
    (hf : 0∉tsupport f) : ∀ᶠ s in atBot,tsupport f⊆e.outside s := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 (isClosed_tsupport (f:=f)).isOpen_compl 0 hf
  obtain ⟨a,ha⟩ := eventually_atBot.1 ((he 0).1.eventually (Metric.ball_mem_nhds (0:ℂ) hδ))
  refine eventually_atBot.2 ⟨a,fun s hs z hz hztr=>?_⟩
  have hzB : z∈Metric.ball (0:ℂ) δ := by
    rcases hztr with hztr|⟨u,hu,rfl⟩
    · rw [hztr]
      exact Metric.mem_ball_self hδ
    · exact ha u (hu.trans hs)
  exact hball hzB hz

end IGBlueprint.Lib.N21_3
