import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1_SecantLimit
import IGBlueprint.Lib.N27_1_LiftLimit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem IncomingRead {c b : Passage} {τ : ℝ → ℝ} {t x : ℝ} {K : Set ℂ}
    {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {e : Side} {k : ℝ}
    (hk : flowing k) (hc : c.offset = 0) (hw : c.wallGap k x (e.sign * lam k) e 0)
    (ht : Tendsto τ (𝓝[<] t) (late c.I)) (hx : (x : ℂ) ∈ K)
    (hp : ∀ᶠ v in 𝓝[<] t, c.pos (τ v) ∈ K ∧ g (c.pos (τ v)) = b.pos v)
    (hl : PairLift K g L) (hb : b.localArc t)
    (hsec : ∀ᶠ v in 𝓝[<] t, ∀ᶠ u in 𝓝[<] t,
      b.arg v u = c.arg (τ v) (τ u) + L (c.pos (τ v)) (c.pos (τ u))) :
    ∀ᶠ v in 𝓝[<] t, Tendsto (c.arg (τ v)) (late c.I)
      (𝓝 (b.arg v t - L (c.pos (τ v)) x)) := by
  obtain ⟨h1, h2⟩ := (wallGap_iff hk hc x e).1 hw
  have hpos : Tendsto (fun v => c.pos (τ v)) (𝓝[<] t) (𝓝 (x : ℂ)) := h1.comp ht
  filter_upwards [SecantLimit hb, hp, hsec, ht.eventually h2] with v hv hpv hsv hwv
  obtain ⟨hH, hlim⟩ := hwv
  have hne : c.pos (τ v) ≠ (x : ℂ) := by
    intro h
    have h0 : 0 < (c.pos (τ v)).im := hH
    rw [h] at h0
    simp at h0
  have hL : Tendsto (fun u => L (c.pos (τ v)) (c.pos (τ u))) (𝓝[<] t)
      (𝓝 (L (c.pos (τ v)) x)) :=
    LiftLimit hl hpv.1 hx hne hpos (hp.mono fun u hu => hu.1)
  have hS := hv.sub hL
  have heq : (fun u => b.arg v u - L (c.pos (τ v)) (c.pos (τ u))) =ᶠ[𝓝[<] t]
      fun u => c.arg (τ v) (τ u) := by
    filter_upwards [hsv] with u hu
    rw [hu]
    ring
  have h := tendsto_nhds_unique (hS.congr' heq) (hlim.comp ht)
  rw [h]
  exact hlim

end IGBlueprint.Lib.N27_1
