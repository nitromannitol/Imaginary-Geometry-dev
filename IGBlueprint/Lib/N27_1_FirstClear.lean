import IGBlueprint.Lib.N25_1Replay
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def clearTail (a : PlaneRay) (s T : ℝ) : Prop :=
  ∀ t ∈ Icc s T, a.η t ≠ 0 ∧ ∀ v < t, a.η v ≠ a.η t

/-- IG 27.1 card 221: at a first exit the closed tail misses the whole earlier ray. -/
theorem FirstClear {a : PlaneRay} {T u : ℝ} (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0))
    (ht : ‖a.η T‖ = 1/2) (hfirst : ∀ t < T, ‖a.η t‖ < 1/2)
    (hu : u < T) (hi : InjOn a.η (Icc u T)) :
    ∀ᶠ s in 𝓝[<] T, clearTail a s T := by
  have hK := N25_1.isCompact_trace_of_cont hc h0 u
  have hn : a.η T ∉ a.trace u := by
    rintro (h | ⟨v, hv, h⟩)
    · rw [h, norm_zero] at ht
      norm_num at ht
    · have := hfirst v (lt_of_le_of_lt hv hu)
      rw [h, ht] at this
      exact lt_irrefl _ this
  have hev : ∀ᶠ t in 𝓝 T, a.η t ∉ a.trace u :=
    hc.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨d, hd, hdist⟩ := Metric.eventually_nhds_iff.1 hev
  have h2 : ∀ᶠ s in 𝓝[<] T, max u (T-d) < s :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (max_lt hu (by linarith)))
  filter_upwards [h2] with s hs
  intro t ht'
  have htn : a.η t ∉ a.trace u := hdist (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht'.1, ht'.2, le_max_right u (T-d)])
  have hut : u < t := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left u (T-d)) hs) ht'.1
  refine ⟨fun h => htn (Or.inl h), fun v hv heq => ?_⟩
  rcases le_or_gt v u with hvu | huv
  · exact htn (Or.inr ⟨v, hvu, heq⟩)
  · have := hi ⟨huv.le, (hv.trans_le ht'.2).le⟩ ⟨hut.le, ht'.2⟩ heq
    exact hv.ne this

end IGBlueprint.Lib.N27_1
