import IGBlueprint.Lib.N25_6CollarPhaseOrder

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6 N21_3

/-- The two flanks of the reflected tip have the two phase orders (27.1, card 218). -/
theorem FlankOrder {b : PlaneRay} {s : ℝ} {G : ℂ → ℂ}
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hder : deriv G 0 = (d : ℂ) * Complex.I * G 0)
    (hG : DifferentiableOn ℂ G (ball 0 r))
    (hn : ∀ z ∈ ball 0 r, z.im = 0 → ‖G z‖ = 1)
    (hx : b.X s ∈ Ioo 0 fullTurn)
    {δ θ : ℂ → ℝ} (hc : ContinuousOn δ (ball 0 r))
    (hδ : δ 0 = -(b.U s)) (ha : ∀ z ∈ ball 0 r, ArgOf (δ z) (G z))
    (hθ : ∀ t ∈ Ioo (-r) r, θ t = δ t + π/2) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 →
      let u := δ t + b.U s
      |t| < r ∧ G t = cis (δ t) ∧ θ t = δ t + π/2 ∧
      ((u ∈ Ioo 0 (fullTurn-b.X s) ∨ u ∈ Ioo (-(b.X s)) 0) ∧ (0 < u ↔ 0 < t)) := by
  obtain ⟨ε, hε, hεr, hpos, hneg⟩ :=
    N25_6.collar_phase_order hr hG hn hder hd hc hδ ha hx
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht ht0
  have htε : |t| < ε := by simpa [Real.dist_eq] using ht
  have htr : |t| < r := htε.trans_le hεr
  have hta : (t : ℂ) ∈ ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using htr
  intro u
  have hu : u = δ t - -(b.U s) := by simp [u]
  have hcis : G t = cis (δ t) := by
    have h := (ha _ hta).2
    rwa [hn _ hta (Complex.ofReal_im t), Complex.ofReal_one, one_mul] at h
  refine ⟨htr, hcis, hθ t (abs_lt.1 htr), ?_⟩
  rcases lt_or_gt_of_ne ht0 with h | h
  · have h' := hneg t ⟨(abs_lt.1 htε).1, h⟩
    rw [← hu] at h'
    exact ⟨Or.inr h', iff_of_false (not_lt.2 h'.2.le) (not_lt.2 h.le)⟩
  · have h' := hpos t ⟨h, (abs_lt.1 htε).2⟩
    rw [← hu] at h'
    exact ⟨Or.inl h', iff_of_true h'.1 h⟩

end IGBlueprint.Lib.N27_1
