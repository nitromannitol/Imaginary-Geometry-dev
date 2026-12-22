import IGBlueprint.Lib.N27_1_CalibratedLaunch
import IGBlueprint.Lib.N27_1LiftComp

/-!
The data at one start of the joint chart: a separated opening for the incoming ray and the
calibrated boundary lifts of the chart, translated to the start. Any argument lift of the chart
differs from the calibrated one by one integer number of turns.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6

/-- The argument of a lift of a chart and the calibrated lift differ by a whole number of
turns. -/
theorem exists_turns {f g : ℂ → ℂ} {a θ : ℂ → ℝ} (hfg : ∀ z ∈ IGBlueprint.H, deriv f z = deriv g z)
    (ha : Lift IGBlueprint.H f a) (hθ : Lift IGBlueprint.H g θ) :
    ∃ j : ℤ, ∀ z ∈ IGBlueprint.H, a z = θ z + fullTurn * j := by
  have hI : Complex.I ∈ IGBlueprint.H := by
    show 0 < Complex.I.im
    simp
  have hθ' : Lift IGBlueprint.H f θ :=
    ⟨hθ.1, fun z hz => by rw [hfg z hz]; exact hθ.2 z hz⟩
  have hconv : IsPreconnected IGBlueprint.H :=
    (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨j, hj⟩ : ∃ j : ℤ, a Complex.I - θ Complex.I = j * fullTurn := by
    have ha' := ha.2 _ hI
    have hb' := hθ'.2 _ hI
    have hn : (‖deriv f Complex.I‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha'.1
    have h : Complex.exp ((a Complex.I : ℂ) * Complex.I) =
        Complex.exp ((θ Complex.I : ℂ) * Complex.I) :=
      mul_left_cancel₀ hn (ha'.2.symm.trans hb'.2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp [fullTurn] at h2 ⊢
    linarith
  refine ⟨j, fun z hz => ?_⟩
  have h := N27_1.LiftComp.lift_sub_const hconv ha hθ' hI hz
  rw [hj] at h
  linarith

theorem start_flank {b : PlaneRay} {s T k : ℝ} (hk : flowing k) (hg : b.geometricTo T)
    (hU : Continuous b.U) (hs : s < T) (hX : b.X s ∈ Ioo 0 fullTurn) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hm : MapsTo f IGBlueprint.H (b.exterior s))
    (htip : ∀ᶠ t : ℝ in 𝓝 0, ∃ p ∈ b.trace s, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 p))
    (hext : ∀ t ∈ Ioo s T, b.η t ∈ b.exterior s) {v : ℝ → ℂ}
    (hv : Tendsto v (𝓝[>] s) (𝓝[IGBlueprint.H] (0 : ℂ)))
    (hv' : ∀ᶠ t in 𝓝[>] s, f (v t) = b.η t) :
    ∃ o : Opening, o.a = b.lifted (Seed.flow k 0 0).ρ s ∧ o.valid ∧ o.unforced ∧
      (∃ r > 0, ∀ t ∈ Ioo (-r) r, t ≠ 0 →
        t ∉ o.word.marks ∧ o.word.heights k t = if t < 0 then -lam k else lam k) ∧
      reciprocalDisk (b.trace s) s (b.inv s) ∧
      Tendsto (b.jCoord s ∘ f) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (cis o.a.w)) ∧
      ∃ δ θ : ℂ → ℝ, ContinuousOn δ IGBlueprint.H ∧
        (∀ z ∈ IGBlueprint.H, ArgOf (δ z) (b.jCoord s (f z))) ∧
        Tendsto δ (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (-(b.U s))) ∧
        Tendsto θ (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (-(b.U s) + π/2)) ∧
        Lift IGBlueprint.H f (fun z => exteriorPhase b s (f z) - 2 * δ z + θ z) ∧
        ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 →
          Tendsto (fun z => b.mean (Seed.flow k 0 0) s (f z) -
              chi k * (exteriorPhase b s (f z) - 2 * δ z + θ z))
            (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k)) := by
  obtain ⟨_, hbb⟩ := N27_1.InitialGeometry hg hs.le
  obtain ⟨o, ho, hov, hou, hmk⟩ :=
    N25_6.separated_opening_choice (e := b) (s := s) (k := k) hk hX
  have how : o.a.w = -(b.U s) := by
    rw [ho]
    rfl
  obtain ⟨r, hr, G, hG, hGe, hGn, l, hl, hder⟩ := N27_1.WallReflect hbb hd hi hm htip
  have hG0 : G 0 = cis (-(b.U s)) :=
    N27_1.DriverAccess (b := b) (s := s) (f := f) hg hU hs hext hv hv' hr hG.continuousOn hGe
  obtain ⟨ε, -, -, δ, θ, hδc, hδa, -, hδt, hθt, hlift, -, htail⟩ :=
    calibratedFlankData (b := b) (s := s) (f := f) hbb hd hi hm hk hr hl hder hG hGe hGn hG0 hX
  refine ⟨o, ho, hov, hou, hmk, hbb, ?_, δ, θ, hδc, hδa, hδt, hθt, hlift, htail⟩
  have hc : Tendsto G (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (cis o.a.w)) := by
    rw [how, ← hG0]
    exact (hG.continuousOn.continuousAt (ball_mem_nhds 0 hr)).mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr)]
    with z hz hzr
  exact hGe ⟨hzr, hz⟩

end IGBlueprint.Lib.N27_3
