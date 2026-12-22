import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N25_6ArbitraryAimedPhase
import IGBlueprint.Lib.N25_6TerminalMeanBound
import IGBlueprint.Lib.N25_6SeparatedBankLimit
import IGBlueprint.Lib.N25_6ReciprocalTail
import IGBlueprint.Lib.N25_6ExteriorTail
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N27_1_WallDisk
import IGBlueprint.Lib.N27_1_RoundLimit
import IGBlueprint.Lib.N27_1_FlankOrder

/-! Node 27.1, card 219: the calibrated flank of a launch. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem calibratedFlankData {b : PlaneRay} {s : ℝ} {f : ℂ → ℂ}
    (hb : reciprocalDisk (b.trace s) s (b.inv s))
    (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hm : MapsTo f IGBlueprint.H (b.exterior s)) {k : ℝ} (hk : flowing k)
    {G : ℂ → ℂ}
    {r d : ℝ} (hr : 0 < r) (hdp : 0 < d)
    (hder : deriv G 0 = (d : ℂ) * Complex.I * G 0)
    (hG : DifferentiableOn ℂ G (ball 0 r))
    (he : EqOn G (b.jCoord s ∘ f) (ball 0 r ∩ IGBlueprint.H))
    (hn : ∀ z ∈ ball 0 r, z.im = 0 → ‖G z‖ = 1)
    (h0 : G 0 = cis (-(b.U s))) (hx : b.X s ∈ Ioo 0 fullTurn) :
    ∃ ε > 0, ε ≤ r ∧ ∃ δ θ : ℂ → ℝ, ContinuousOn δ IGBlueprint.H ∧
      (∀ z ∈ IGBlueprint.H, ArgOf (δ z) (b.jCoord s (f z))) ∧
      Lift IGBlueprint.H (b.jCoord s ∘ f) θ ∧
      Tendsto δ (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (-(b.U s))) ∧
      Tendsto θ (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (-(b.U s) + π/2)) ∧
      Lift IGBlueprint.H f (fun z => exteriorPhase b s (f z) - 2 * δ z + θ z) ∧
      (∃ M : ℝ, ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ),
        |b.mean (Seed.flow k 0 0) s (f z) -
          chi k * (exteriorPhase b s (f z) - 2 * δ z + θ z)| ≤ M) ∧
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 →
        Tendsto (fun z => b.mean (Seed.flow k 0 0) s (f z) -
            chi k * (exteriorPhase b s (f z) - 2 * δ z + θ z))
          (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k)) := by
  obtain ⟨hgd, hgi, hgn, hgm⟩ := WallDisk hb hd hi hm
  obtain ⟨ε, hε, hεr, δ, θ, δ₀, θ₀, hδc, hδa, hθl, hδ₀c, hθ₀c, hδ0, hθ0, hδ₀a, hθ₀a,
    hδe, hθe, hθδ⟩ := N25_6.calibrated_launch_arguments (W := -(b.U s)) hr hgd hgi hgn hgm
      hG he hn h0
  set a : ℂ → ℝ := fun z => exteriorPhase b s (f z) - 2 * δ z + θ z with hadef
  have hsub : (fun w => f w - 0) = f := by
    funext w
    exact sub_zero _
  have hlift : Lift IGBlueprint.H f a := by
    have h := N25_6.exterior_chart_lift (e := b) (s := s) (F := f) (δ := δ) (θ := θ) (z := 0)
      hb hd (by rw [hsub]; exact hm) hδc (fun w hw => by rw [sub_zero]; exact hδa w hw)
      (by
        have e : (fun w => b.jCoord s (f w - 0)) = b.jCoord s ∘ f := by
          funext w
          rw [sub_zero]
          rfl
        rw [e]
        exact hθl)
    have e : (fun w => exteriorPhase b s (f w - 0) - 2 * δ w + θ w) = a := by
      funext w
      rw [sub_zero]
    rwa [e] at h
  have hlim : ∀ t : ℝ, |t| < ε →
      Tendsto δ (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (δ₀ t)) ∧
      Tendsto θ (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (θ₀ t)) := fun t ht =>
    ⟨roundLimit_at (G := δ₀) (g := δ) (r := ε) hδ₀c hδe.symm ht,
      roundLimit_at (G := θ₀) (g := θ) (r := ε) hθ₀c hθe.symm ht⟩
  have hk0 : 0 < k := hk.1
  have h00 := hlim 0 (by simpa using hε)
  rw [Complex.ofReal_zero] at h00
  obtain ⟨M, hM⟩ := N25_6.launch_corrected_bounded (k := k) hk0 (e := b) (s := s) (F := f)
    (z := 0) (α := a) (δ := δ) (θ := θ) (by rw [hsub]; exact hm)
    (fun w _ => by simp only [hadef, sub_zero]) h00.1 h00.2
  refine ⟨ε, hε, hεr, δ, θ, hδc, hδa, hθl, by rw [← hδ0]; exact h00.1,
    by rw [← hθ0]; exact h00.2, hlift, ⟨M, by simpa only [sub_zero] using hM⟩, ?_⟩
  change ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 →
    Tendsto (fun z => b.mean (Seed.flow k 0 0) s (f z) - chi k * a z)
      (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k))
  have hball : ball (0 : ℂ) ε ⊆ ball 0 r := ball_subset_ball hεr
  have hfl := FlankOrder (b := b) (s := s) (G := G) (r := ε) (d := d) hε hdp hder
    (hG.mono hball) (fun z hz => hn z (hball hz)) hx (δ := δ₀) (θ := θ₀) hδ₀c hδ0
    hδ₀a hθδ
  filter_upwards [hfl] with t ht ht0
  obtain ⟨htε, hGt, hθt, hside, hiff⟩ := ht ht0
  have htr : |t| < r := lt_of_lt_of_le htε hεr
  have hGl : Tendsto (b.jCoord s ∘ f) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (cis (δ₀ t))) := by
    have h := RoundLimit (G := G) (g := b.jCoord s ∘ f) (r := r) hr hG.continuousOn he htr
    rwa [hGt] at h
  have hlt := hlim t htε
  rw [hθt] at hlt
  have h := N25_6.separated_corrected_bank_limit (k := k) hk (e := b) (s := s) hx (F := f)
    (z := 0) (δ := δ) (θ := θ) (u := t) (b := δ₀ t) (p := 0) (by rw [hsub]; exact hm)
    (by simpa only [sub_zero, Function.comp_def] using hGl) hlt.1 hlt.2 hside
  simp only [sub_zero] at h
  have hval : (if 0 < δ₀ t + b.U s then lam k else -lam k) =
      (if t < 0 then -lam k else lam k) := by
    by_cases htn : t < 0
    · rw [if_neg (fun h' => absurd (hiff.1 h') (not_lt.2 htn.le)), if_pos htn]
    · have htp : 0 < t := lt_of_le_of_ne (not_lt.1 htn) (Ne.symm ht0)
      rw [if_pos (hiff.2 htp), if_neg htn]
  rw [hval] at h
  exact h

theorem CalibratedFlank {b : PlaneRay} {s : ℝ} {f : ℂ → ℂ}
    (hb : reciprocalDisk (b.trace s) s (b.inv s))
    (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hm : MapsTo f IGBlueprint.H (b.exterior s)) {k : ℝ} (hk : flowing k)
    {G : ℂ → ℂ}
    {r d : ℝ} (hr : 0 < r) (hdp : 0 < d)
    (hder : deriv G 0 = (d : ℂ) * Complex.I * G 0)
    (hG : DifferentiableOn ℂ G (ball 0 r))
    (he : EqOn G (b.jCoord s ∘ f) (ball 0 r ∩ IGBlueprint.H))
    (hn : ∀ z ∈ ball 0 r, z.im = 0 → ‖G z‖ = 1)
    (h0 : G 0 = cis (-(b.U s))) (hx : b.X s ∈ Ioo 0 fullTurn) :
    ∃ a : ℂ → ℝ, Lift IGBlueprint.H f a ∧
      (∃ M : ℝ, ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ),
        |b.mean (Seed.flow k 0 0) s (f z) - chi k * a z| ≤ M) ∧
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 →
        Tendsto (fun z => b.mean (Seed.flow k 0 0) s (f z) - chi k * a z)
          (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k)) := by
  obtain ⟨_, _, _, δ, θ, _, _, _, _, _, hl, hM, ht⟩ :=
    calibratedFlankData hb hd hi hm hk hr hdp hder hG he hn h0 hx
  exact ⟨_, hl, hM, ht⟩

end IGBlueprint.Lib.N27_1
