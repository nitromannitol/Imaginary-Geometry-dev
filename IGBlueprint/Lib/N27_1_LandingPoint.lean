import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem LandingPoint {c b : Passage} {τ : ℝ → ℝ} {t x : ℝ} {K : Set ℂ}
    {g : ℂ → ℂ} {e : Side} {k : ℝ}
    (hk : flowing k) (hc : c.offset = 0) (hw : c.wallGap k x (e.sign * lam k) e 0)
    (ht : Tendsto τ (𝓝[<] t) (late c.I)) (hx : (x : ℂ) ∈ K)
    (hp : ∀ᶠ v in 𝓝[<] t, c.pos (τ v) ∈ K ∧ g (c.pos (τ v)) = b.pos v)
    (hg : ContinuousOn g K) (hb : ContinuousOn b.pos (Iic t)) :
    g x = b.pos t := by
  obtain ⟨h1, -⟩ := (wallGap_iff hk hc x e).1 hw
  have h2 : Tendsto (fun v => c.pos (τ v)) (𝓝[<] t) (𝓝 (x : ℂ)) := h1.comp ht
  have h3 : Tendsto (fun v => c.pos (τ v)) (𝓝[<] t) (𝓝[K] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h2, hp.mono fun v hv => hv.1⟩
  have h4 : Tendsto (fun v => g (c.pos (τ v))) (𝓝[<] t) (𝓝 (g x)) := (hg x hx).tendsto.comp h3
  have h5 : Tendsto b.pos (𝓝[<] t) (𝓝 (g x)) := h4.congr' (hp.mono fun v hv => hv.2)
  have h6 : Tendsto b.pos (𝓝[<] t) (𝓝 (b.pos t)) :=
    (hb t self_mem_Iic).tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  exact tendsto_nhds_unique h5 h6

end IGBlueprint.Lib.N27_1
