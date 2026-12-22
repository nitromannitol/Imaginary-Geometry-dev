import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_CapGap
import IGBlueprint.Lib.N27_1_LandingLive
import IGBlueprint.Lib.N27_1_LandingPoint
import IGBlueprint.Lib.N27_1_IncomingRead
import IGBlueprint.Lib.N27_1_FixBank

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def markedSuccess (b : Passage) (k : ℝ) (e : Side) (g : ℂ → ℂ) (L : ℂ → ℂ → ℝ) : Prop :=
  ∃ (c : Passage) (τ : ℝ → ℝ) (t x : ℝ), |x| < 2 ∧ c.offset = 0 ∧
    c.wallGap k x (e.sign * lam k) e 0 ∧ Tendsto τ (𝓝[<] t) (late c.I) ∧
    b.pos '' (b.I ∩ Iio t) ⊆ g '' trialDisk ∧
    (∀ᶠ v in 𝓝[<] t, c.pos (τ v) ∈ closure trialDisk ∧ g (c.pos (τ v)) = b.pos v) ∧
    ∀ᶠ v in 𝓝[<] t, ∀ᶠ u in 𝓝[<] t,
      b.arg v u = c.arg (τ v) (τ u) + L (c.pos (τ v)) (c.pos (τ u))

theorem SampleGap {a b : Passage} {k T : ℝ} {e : Side} {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {U : Window} {z : ℂ} (hk : flowing k) (hr : liveSample b z) (he : hitsOutside b U)
    (hc : ContinuousOn g (closure trialDisk)) (hi : InjOn g (closure trialDisk))
    (hu : MapsTo g (closure trialDisk) (points U))
    (hd : Disjoint (g '' trialDisk) (a.earlier T)) (hb : readyBank a T e g L)
    (hoff : b.offset = a.offset) (hs : markedSuccess b k e g L) :
    capContact a b k e T (g '' trialDisk) := by
  obtain ⟨c, τ, t, x, hx2, hc0, hw, hτ, hcap, hpos, hsec⟩ := hs
  have hcpt : IsCompact (g '' closure trialDisk) := TrialDisk.2.2.2.1.image_of_continuousOn hc
  obtain ⟨htI, harc, hIic, hbc, hlim, hne⟩ :=
    LandingLive hr he hcpt hu.image_subset (hcap.trans (image_mono subset_closure))
  obtain ⟨hl, hread⟩ := hb
  obtain ⟨u, F, huT, hiso, hstr, hgx, hside, hcal⟩ := hread x hx2
  have hxK : (x:ℂ) ∈ closure trialDisk := (TrialDisk.2.2.2.2 x).2
    ⟨by linarith [(abs_lt.1 hx2).1], by linarith [(abs_lt.1 hx2).2]⟩
  have hland : g x = b.pos t := LandingPoint hk hc0 hw hτ hxK hpos hc hbc
  have hin := IncomingRead hk hc0 hw hτ hxK hpos hl harc hsec
  exact CapGap (K := closure trialDisk) (C := g '' trialDisk) hc hi hl TrialDisk.2.1.closure hxK
    hside hstr hiso.1 hgx hcal hland hk hc0 hw hτ hpos hin huT hiso harc hIic hbc hlim hne hcap
    hd hoff

end IGBlueprint.Lib.N27_1
