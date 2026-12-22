import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_BankTransport
import IGBlueprint.Lib.N27_1_OldCalibrate
import IGBlueprint.Lib.N27_1_EndReading

/-! 27.1: the two branches carry the same number of turns. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem EqualBranches {K : Set ℂ} {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {f : Flattening}
    {a b : Passage} {s t x : ℝ} {e : Side}
    (hc : ContinuousOn g K) (hi : InjOn g K) (hl : PairLift K g L)
    (hcv : Convex ℝ K) (hx : (x : ℂ) ∈ K)
    (hside : ∀ z ∈ K, 0 < z.im → 0 < e.sign * (-f.F (g z)).im)
    (hf : f.straight a s) (ha : a.localArc s) (hg : g x = a.pos s)
    (hcal : ∀ᶠ u in 𝓝[>] s, ∃ r : ℝ, (r : ℂ) ∈ K ∧ 0 < e.sign * (x-r) ∧
      g r = a.pos u ∧ a.arg s u = e.select 0 π + L x r)
    (hb : g x = b.pos t)
    {c : Passage} {k : ℝ} (hk : flowing k) (hc0 : c.offset = 0)
    (hw : c.wallGap k x (e.sign * lam k) e 0)
    {τ : ℝ → ℝ} (ht : Tendsto τ (𝓝[<] t) (late c.I))
    (hpos : ∀ᶠ v in 𝓝[<] t, c.pos (τ v) ∈ K ∧ g (c.pos (τ v)) = b.pos v)
    (hread : ∀ᶠ v in 𝓝[<] t, Tendsto (c.arg (τ v)) (late c.I)
      (𝓝 (b.arg v t - L (c.pos (τ v)) x))) :
    (∀ᶠ v in 𝓝[<] t, 0 < f.height e b v) ∧
    ∃ m : ℤ, f.branches e a b s t m m := by

  obtain ⟨m, hm, r, hrK, hr, hr0, hr1, han⟩ :=
    OldCalibrate hc hi hl hcv hx hside hf ha hg hcal
  have hz : f.F (g x) = 0 := by
    rw [hg]
    exact hf.2.1
  have hall : ∀ᶠ v in 𝓝[<] t, 0 < f.height e b v ∧
      f.angle b v t = Flattening.halfArg e (-f.F (b.pos v)) + fullTurn*m := by
    filter_upwards [EndReading hk hc0 hw ht hread, hpos] with v h1 h2
    obtain ⟨him, harg⟩ := h1
    obtain ⟨hzK, hgz⟩ := h2
    constructor
    · have := hside _ hzK him
      rw [hgz, Complex.neg_im] at this
      show 0 < -e.sign * (f.F (b.pos v)).im
      linarith
    · have h3 := BankTransport hc hi hl hf.1 hx hz hr hr0 hr1 hcv hrK hside han hzK him
      unfold bankLift at h3
      rw [hgz, hb] at h3
      unfold Flattening.angle
      rw [harg]
      linarith
  exact ⟨hall.mono fun v h => h.1, m, hm, hall.mono fun v h => h.2⟩

end IGBlueprint.Lib.N27_1
