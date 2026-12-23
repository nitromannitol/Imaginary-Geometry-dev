import IGBlueprint.Lib.N59_1FinRst
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N62_8FinRdCar

/-!
# Node 59.1: the step for flow lines at real points

`flowStep`: Step 4. The carrier is the one of `N62_4` (the test for launches), with the heights of the field (`N62_8`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)

theorem exists_loaded {k : ℝ} (hk : 0 < k) : ∃ C : Set Sample, Carrier k C ∧ ∃ G Q E, Loaded k C G Q E := by
  obtain ⟨G, Q, E, U, h1, h2, h3, h4, h5⟩ := N62_4.exists_chart_uniform hk (N4_1Final.n4_1 k hk).1
  obtain ⟨S, h6, h7⟩ := N62_8Fin.exists_read_carrier hk
  refine ⟨U ∩ S, ⟨h1.inter h6.1, fun p hp => h2 p hp.1, fun w hw => ?_⟩, G, Q, E, fun p hp => h2 p hp.1, fun p hp => h7 p hp.2,
    fun p hp => h4 p hp.1, h5⟩
  filter_upwards [h3 w hw, h6.2.2 w hw] with z hz hz'
  exact ⟨hz, hz'⟩

/-- Points close to a point off a compact set. -/
theorem far_of {X : Set Sph} (hX : IsClosed X) {y : ℝ} (hy : realPt y ∉ X) : ∀ᶠ z in 𝓝 (y : ℂ), pt z ∉ X :=
  (OnePoint.continuous_coe.tendsto (y : ℂ)).eventually (hX.isOpen_compl.mem_nhds hy)

/-- **Step 4.** -/
theorem flowStep {k : ℝ} (hk : flowing k) : FlowStep k := by
  obtain ⟨C, hC, G, Q, E, hL⟩ := exists_loaded hk.1
  refine ⟨C, hC, fun b g r r' S S' A B hA hB t ht v hv hS hS' hm y hy σ hr hr' q hq p hp h => ?_⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, hm⟩ := hm
  have hy' : B.run v = realPt y := (arc_run hm).2 ▸ hy
  have hcl : ∀ (X : Curve) (w : ℝ), IsClosed (X.run '' Icc 0 w) := fun X w =>
    (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have n1 : realPt y ∉ A.run '' Icc 0 a₀ := by
    rintro ⟨s, hs, h1⟩
    have := hA ⟨hs.1, hs.2.trans (ha₀.2.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ (h1.trans hy.symm)
    linarith [hs.2, ha₀.2]
  have n2 : realPt y ∉ B.run '' Icc 0 b₀ := by
    rintro ⟨s, hs, h1⟩
    have := hB ⟨hs.1, hs.2.trans (hb₀.2.le.trans hv.2.le)⟩ ⟨hv.1.le, hv.2.le⟩ (h1.trans hy'.symm)
    linarith [hs.2, hb₀.2]
  have e1 := far_of (N4_1.isCompact_trace S).isClosed (hy ▸ hS)
  have e2 := far_of (N4_1.isCompact_trace S').isClosed (hy' ▸ hS')
  have e3 := far_of (hcl A a₀) n1
  have e4 := far_of (hcl B b₀) n2
  have e5 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), 0 < σ.sign * (z.re - r) ∧ 0 < σ.sign * (z.re - r') := by
    have c1 : ContinuousAt (fun z : ℂ => σ.sign * (z.re - r)) (y : ℂ) := by fun_prop
    have c2 : ContinuousAt (fun z : ℂ => σ.sign * (z.re - r')) (y : ℂ) := by fun_prop
    exact (c1.eventually (lt_mem_nhds hr)).and (c2.eventually (lt_mem_nhds hr'))
  have e6 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), z.re ∈ b.changes → z.re = y := by
    have h1 : ((b.changes : Set ℝ) \ {y})ᶜ ∈ 𝓝 y :=
      ((b.changes.finite_toSet.subset diff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
    have c1 : ContinuousAt (fun z : ℂ => z.re) (y : ℂ) := by fun_prop
    filter_upwards [c1.eventually h1] with z hz hz'
    by_contra hn
    exact hz ⟨hz', hn⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))
  -- times close to `t`
  have e7 : ∀ᶠ s in 𝓝 t, A.run s ∈ (fun z => pt z) '' ball (y : ℂ) ρ := by
    refine (N17_2Window.continuous_run A).continuousAt.eventually ?_
    rw [hy]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hρ))
  obtain ⟨δ, hδ, hb'⟩ := Metric.eventually_nhds_iff_ball.1 e7
  obtain ⟨u, hu, e, he, x, hue, hcase, RA, RB⟩ := h (max a₀ (t - δ)) (max_lt ha₀.2 (by linarith))
  refine common_go hk.1 hL hA hB ht hv ha₀ hb₀ hm hy (ρ := ρ) (fun z hz => ?_) (fun w hw => ?_) (fun w hw => ?_)
    ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩ he hue (fun s hs => ?_) hcase hq hp RA RB
  · obtain ⟨h1, h2, h3, h4, -⟩ := hb z hz
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  · obtain ⟨-, -, -, -, h5, -⟩ := hb w hw
    exact h5
  · obtain ⟨-, -, -, -, -, h6⟩ := hb w hw
    exact h6
  · obtain ⟨z, hz, h1⟩ := hb' s (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := (le_max_right a₀ (t - δ)).trans_lt hu.1
      constructor <;> linarith [hs.1, hs.2])
    exact ⟨z, hz, h1.symm⟩

end IGBlueprint.Lib.N59_1Fin
