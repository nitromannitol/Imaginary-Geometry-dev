import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap

/-! 27.1: the late reading of the contact arc. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem EndReading {c b : Passage} {t x : ℝ} {e : Side} {L : ℂ → ℂ → ℝ}
    {k : ℝ} (hk : flowing k) (hc0 : c.offset = 0)
    (hw : c.wallGap k x (e.sign * lam k) e 0)
    {τ : ℝ → ℝ} (ht : Tendsto τ (𝓝[<] t) (late c.I))
    (hread : ∀ᶠ v in 𝓝[<] t, Tendsto (c.arg (τ v)) (late c.I)
      (𝓝 (b.arg v t - L (c.pos (τ v)) x))) :
    ∀ᶠ v in 𝓝[<] t, 0 < (c.pos (τ v)).im ∧
      b.arg v t = ((x : ℂ) - c.pos (τ v)).arg +
        (e.select (0 : ℤ) 1 : ℤ)*fullTurn + L (c.pos (τ v)) x := by

  have hti := (wallGap_iff hk hc0 x e).1 hw
  have : (late c.I).NeBot := ht.neBot
  filter_upwards [ht.eventually hti.2, hread] with v h1 h3
  obtain ⟨hH, hlim⟩ := h1
  refine ⟨hH, ?_⟩
  have h4 := tendsto_nhds_unique hlim h3
  linarith

end IGBlueprint.Lib.N27_1
