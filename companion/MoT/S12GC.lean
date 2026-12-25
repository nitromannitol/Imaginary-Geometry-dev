import IGBlueprint.Lib.N15_7FinProb
import IGBlueprint.Lib.N14_2FinTest
import IGBlueprint.S05

/-!
# 12-G, part C: the almost sure inputs

* `ae_miss`: weight at least `k/2 - 2`: the ray is not touched (node 5.1).
* `ae_near`, `ae_far`: weight below `k/2 - 2`: contacts accumulate at `0` (node 6.2) and, by the
  reversal `z ↦ 1 / conj z` (node 3.2), at `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (good_adjacent cum_adjacent_side)

namespace MoT.S12G

variable {k l r : ℝ}

theorem ae_miss (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (s : Side)
    (hs : avoid k ≤ s.select l r) :
    ∀ᵐ c ∂adjLaw k l r, Disjoint c.trace s.physicalRay := by
  have hJ : OpenReading (Word.adjacent l r) s s.ray (s.select l r) := by
    refine ⟨N3_2.ray_open s, ⟨⟨s.sign, ?_⟩, (N5_3Fin.ray_convex s).isPreconnected⟩, subset_rfl,
      fun x _ => cum_adjacent_side _ _ _ (abs_nonneg x)⟩
    show 0 < s.sign * s.sign
    rw [N4_5G.sign_sq]; exact one_pos
  filter_upwards [n5_1 k (Word.adjacent l r) s s.ray _ ⟨hk.1, hk.2.le⟩ (N15_7Fin.ready_adj hl hr)
    hJ hs] with c hc
  refine disjoint_right.2 ?_
  rintro _ ⟨x, hx, rfl⟩ h
  exact disjoint_left.1 hc h hx

theorem ae_near (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (s : Side)
    (hs : s.select l r < avoid k) :
    ∀ᵐ c ∂adjLaw k l r, ∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have h := N6_2Germ.n6_2_full k (Word.adjacent l r) s ho (N15_7Fin.ready_adj hl hr) (by
    rw [cum_adjacent_side _ _ _ le_rfl]; exact hs)
  filter_upwards [h, good_adjacent ho hl hr] with c hc hg δ hδ
  have hcont : ContinuousAt c.run 0 := (N17_2Window.continuous_run c).continuousAt
  have hnb : pt '' Metric.ball (0 : ℂ) δ ∈ 𝓝 (c.run 0) := by
    rw [show c.run 0 = pt 0 from hg.2.1]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self hδ, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hcont hnb)
  obtain ⟨t, ht, x, hx, e⟩ := hc ε hε
  obtain ⟨z, hz, hze⟩ := hb (show t ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_right _ _))
  have hzx : z = (x : ℂ) := OnePoint.coe_injective (hze.trans e.symm)
  rw [hzx, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
  exact ⟨x, hx, hz, e ▸ N9_8.run_mem_trace c t⟩

theorem antiExchange_real {x : ℝ} (hx : x ≠ 0) : antiExchange (realPt x) = realPt x⁻¹ := by
  show mirror (exchange (pt (x : ℂ))) = _
  rw [N6_3.exchange_pt (Complex.ofReal_ne_zero.2 hx)]
  have e : ∀ y : ℝ, (y : ℂ) = (x : ℂ)⁻¹ → mirror (pt (-(x : ℂ)⁻¹)) = realPt y := fun y hy => by
    rw [← hy]
    have h := N5_4.mirror_realPt (-y)
    simpa [realPt] using h
  exact Eq.trans rfl (e x⁻¹ (by push_cast; rfl))

theorem ae_far (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (s : Side)
    (hs : s.select l r < avoid k) :
    ∀ᵐ c ∂adjLaw k l r, ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace := by
  have hrev := (N3_2.Closed.n3_2 k l r hk hl hr).2.2
  have hcont : Continuous antiExchange := N3_2.continuous_mirror.comp N17_2Rev.continuous_exchange
  have hme : Measurable fun c : Curve => c.map antiExchange := N61_1.measurable_cmap hcont
  have hmr : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  suffices h : ∀ n : ℕ, ∀ᵐ c ∂adjLaw k l r,
      ¬ Disjoint c.realTrace (s.ray ∩ {x | (n : ℝ) < |x|}) by
    filter_upwards [ae_all_iff.2 h] with c hc R
    obtain ⟨n, hn⟩ := exists_nat_ge R
    obtain ⟨x, hx, hxs, hxn⟩ := not_disjoint_iff.1 (hc n)
    exact ⟨x, hxs, hn.trans_lt hxn, hx⟩
  intro n
  have ho : IsOpen (s.ray ∩ {x : ℝ | (n : ℝ) < |x|}) :=
    (N3_2.ray_open s).inter (isOpen_lt continuous_const continuous_abs)
  have hN : MeasurableSet {c : Curve | Disjoint c.realTrace (s.ray ∩ {x | (n : ℝ) < |x|})} :=
    N5_1.measurableSet_disjoint ho
  rw [← hrev]
  refine (ae_map_iff hme.aemeasurable hN.compl).2 ?_
  refine (ae_map_iff hmr.aemeasurable (hme hN.compl)).2 ?_
  filter_upwards [ae_near hk hl hr s hs] with c hc
  obtain ⟨x, hx, hxn, hxt⟩ := hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : 0 < s.sign * 0 := hx
    simp at this
  have hxp : 0 < |x| := abs_pos.2 hx0
  refine not_disjoint_iff.2 ⟨x⁻¹, ?_, ?_, ?_⟩
  · show realPt x⁻¹ ∈ (c.rev.map antiExchange).trace
    rw [N6_3Fin.map_trace_of hcont, N14_1.trace_rev_eq]
    exact ⟨_, hxt, antiExchange_real hx0⟩
  · show 0 < s.sign * x⁻¹
    have h1 : 0 < s.sign * x := hx
    have : s.sign * x⁻¹ = (s.sign * x) * (x⁻¹ * x⁻¹) := by field_simp
    rw [this]
    exact mul_pos h1 (mul_self_pos.2 (inv_ne_zero hx0))
  · show (n : ℝ) < |x⁻¹|
    rw [abs_inv]
    have h1 : |x| * ((n : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hxn
    have h2 : |x|⁻¹ * |x| = 1 := inv_mul_cancel₀ hxp.ne'
    nlinarith

end MoT.S12G
