import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N27_1WallRoute
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N27_1_BaseEscape
import IGBlueprint.Lib.N27_1_WallLevels

/-! 27.1: endpoints near a receiver contact also land near it. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def nearLanding (f : ℂ → ℂ) (δ x : ℝ) : Prop :=
  ∃ u ∈ Ioo (-δ) δ, Tendsto (fun z => f z + Complex.I)
    (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 (u : ℂ))

theorem ReceiverBall {V : Window} {K : Set ℂ} (hv : points V = points WallU \ K)
    (hk : K ⊆ closedBall 0 (1/2)) {f : ℂ → ℂ} (hf : MapsTo f IGBlueprint.H (points V))
    {y δ : ℝ} (hd : 0 < δ) (he : realEscape V f y)
    (hy : Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (-Complex.I))) :
    ∀ᶠ t : ℝ in 𝓝 y, nearLanding f δ t := by
  have hε0 : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have h1 : ∀ᶠ z in 𝓝[IGBlueprint.H] (y : ℂ), ‖f z + Complex.I‖ < min (δ / 2) (1 / 4) :=
    (hy.add_const Complex.I).norm.eventually_lt_const (by simpa using hε0)
  obtain ⟨d, hd0, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  filter_upwards [he, Metric.ball_mem_nhds y hd0] with t ht htd
  obtain ⟨p, hpV, hp⟩ := ht
  have htb : (t : ℂ) ∈ ball (y : ℂ) d := by
    rw [mem_ball, Complex.isometry_ofReal.dist_eq]; exact htd
  have h4 : ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), ‖f z + Complex.I‖ ≤ min (δ / 2) (1 / 4) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)] with z hzH hzb
    exact le_of_lt (h2 ⟨hzb, hzH⟩)
  have : (𝓝[IGBlueprint.H] (t : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (ofReal_mem_closure_H t)
  have h5 : ‖p + Complex.I‖ ≤ min (δ / 2) (1 / 4) :=
    le_of_tendsto (hp.add_const Complex.I).norm h4
  have hpK : p ∉ K := fun h => by
    have h6 := mem_closedBall_zero_iff.1 (hk h)
    have h7 : ‖Complex.I‖ ≤ ‖p + Complex.I‖ + ‖p‖ := by
      simpa using norm_sub_le (p + Complex.I) p
    rw [Complex.norm_I] at h7
    have := min_le_right (δ / 2) (1 / 4 : ℝ)
    linarith
  have hpU : p ∉ points WallU := fun h => hpV (by rw [hv]; exact ⟨h, hpK⟩)
  have him : p.im ≤ -1 := not_lt.1 fun h => hpU (mem_aroundI.2 h)
  have him2 : -1 ≤ p.im := by
    have hc : ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), -1 ≤ (f z).im := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h8 := hf hz
      rw [hv] at h8
      exact (mem_aroundI.1 h8.1).le
    exact ge_of_tendsto ((Complex.continuous_im.tendsto p).comp hp) hc
  have hpim : p.im = -1 := le_antisymm him him2
  refine ⟨p.re, ?_, ?_⟩
  · have hre : |p.re| ≤ min (δ / 2) (1 / 4) := by
      have h9 := Complex.abs_re_le_norm (p + Complex.I)
      simp only [Complex.add_re, Complex.I_re, add_zero] at h9
      exact h9.trans h5
    have := min_le_left (δ / 2) (1 / 4 : ℝ)
    obtain ⟨a1, a2⟩ := abs_le.1 hre
    exact ⟨by linarith, by linarith⟩
  · have e : p + Complex.I = (p.re : ℂ) := by apply Complex.ext <;> simp [hpim]
    rw [← e]; exact hp.add_const Complex.I

end IGBlueprint.Lib.N27_1
