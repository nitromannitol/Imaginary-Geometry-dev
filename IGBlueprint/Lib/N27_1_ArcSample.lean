import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1_LiveLift
import IGBlueprint.Lib.N27_1_ProjectLocal

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The regularity of the arc of a sampled ray. -/
def liveSample (a : Passage) (z : ℂ) : Prop :=
  IsOpen a.I ∧ a.I.Nonempty ∧ (∀ t ∈ a.I, Iic t ⊆ a.I) ∧
  ContinuousOn a.pos a.I ∧ Tendsto a.pos atBot (𝓝 z) ∧
  ∀ t ∈ a.I, a.pos t ≠ z ∧ a.localArc t

theorem ArcSample {U : Window} {z : ℂ} {γ : Ray} (h : regularLog (around U z) γ)
    (k θ : ℝ) :
    liveSample (Passage.ray U z γ k θ) z ∧
    ∀ t ∈ (Passage.ray U z γ k θ).I, (Passage.ray U z γ k θ).pos t = Ray.atPoint U z γ t := by
  obtain ⟨ho, hn, hd, hc, hi, hlim, hexp⟩ := h
  set a := Passage.logLine (around U z) γ (.flow k 0 0) θ 0 with ha
  have hray : Passage.ray U z γ k θ = a.project z := rfl
  have hI : a.I = {t | Ray.live (around U z) γ t} := rfl
  have hv : a.pos = Ray.logPath (around U z) γ := by
    funext t
    show deck 0 (Ray.logPath (around U z) γ t) = _
    simp [deck]
  have harg : a.arg = logSecants a.I a.pos := rfl
  have hoa : IsOpen a.I := hI ▸ ho
  have hna : a.I.Nonempty := hI ▸ hn
  have hda : ∀ t ∈ a.I, Iic t ⊆ a.I := by rw [hI]; exact hd
  have hca : ContinuousOn a.pos a.I := by rw [hv, hI]; exact hc
  have hia : InjOn a.pos a.I := by rw [hv, hI]; exact hi
  have hla : Tendsto (Complex.re ∘ a.pos) atBot atBot := by rw [hv]; exact hlim
  have hlift : liftedSecants a.I a.pos a.arg := by
    rw [harg]
    exact (LiveLift hoa hna hda hca hia hla).1
  rw [hray]
  have hpos : (a.project z).pos = fun t => Complex.exp (a.pos t) + z := rfl
  refine ⟨⟨hoa, hna, hda, ?_, ?_, ?_⟩, ?_⟩
  · rw [hpos]
    exact (Complex.continuous_exp.comp_continuousOn hca).add continuousOn_const
  · have h0 : Tendsto (fun t => Complex.exp (a.pos t)) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [Complex.norm_exp]
      exact Real.tendsto_exp_atBot.comp hla
    rw [hpos]
    simpa using h0.add_const z
  · intro t ht
    refine ⟨?_, ProjectLocal hoa hca hia hlift z ht⟩
    intro h
    rw [hpos] at h
    exact Complex.exp_ne_zero _ (add_eq_right.1 h)
  · intro t ht
    rw [hpos]
    show Complex.exp (a.pos t) + z = (Ray.atClock (around U z) γ t).η t + z
    rw [hv, hexp t ht]

end IGBlueprint.Lib.N27_1
