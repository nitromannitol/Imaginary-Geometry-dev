import IGBlueprint.Lib.N15_5FinLaw
import IGBlueprint.Lib.N15_5FinContact
import IGBlueprint.Lib.N15_5FinSwap

/-!
# Node 15.5: the pair is symmetric under the reflection for one weight only

Let the right arm `c` have the weights `(-2-r;r)` and let the left arm be the reading, in the left pocket
of `c`, of a chord with the weights `(r;k-4)`. For `r < -k/2` the left arm visits `[1,2]` with positive
probability: in the pair of node 5.3 with left weights `(-k-r;r+k-2)` the left arm has crowded
visits of `[1,2]`, its reading has the weights `(-k-r;k-4)`, and `swap_hit` changes the
left weight to `r`. If the reflected pair were again of the same kind, with a weight `r'`, its second
arm, the reflected left arm, would avoid the left axis.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3Fin

/-- The real points of the chart's source over the interval `[1,2]`. -/
def overSet (f : SphereMap) : Set ℝ := {v | f (realPt v) ∈ realPt '' Icc 1 2}

variable {c y : Curve} {p : Pocket}

theorem over_spec (hc : Open .left c) (hp : N9_8.ispec c (Side.left).sign p) :
    IsCompact (overSet p.chart) ∧ ∀ v ∈ overSet p.chart, 0 < v := by
  have hs := spec_side hp
  have hcont : ContinuousOn p.chart (closure half) := hp.1.2.2.2.2.1.1.1.2
  obtain ⟨h0, h1⟩ := free_ends hc.2.2 hc.1 hc.2.1 hp.1 hs
  have hZ : IsCompact (Icc (1 : ℝ) 2) := isCompact_Icc
  obtain ⟨β₁, β₂, hβ, -, hb⟩ := N15_4Fin.band_of_chart hcont hZ (by
    rw [show p.chart (pt 0) = pt 0 from h0]
    rintro ⟨x, hx, he⟩
    have : (x : ℂ) = 0 := OnePoint.coe_injective he
    linarith [hx.1, Complex.ofReal_eq_zero.1 this]) h1
  have hcl : IsClosed (overSet p.chart) :=
    (hZ.image continuous_realPt').isClosed.preimage
      (hcont.comp_continuous continuous_realPt' N9_8.realPt_mem_closure_half)
  refine ⟨(N15_4Fin.isCompact_band β₁ β₂).of_isClosed_subset hcl hb, fun v hv => ?_⟩
  by_contra hn
  have hv0 : v ≠ 0 := fun h => by
    have := (hb v hv).1
    rw [h, abs_zero] at this
    linarith
  have hvl : v ∈ p.side.ray := by
    rw [hs]
    show 0 < (-1 : ℝ) * v
    have : v < 0 := lt_of_le_of_ne (not_lt.1 hn) hv0
    linarith
  obtain ⟨x, hx, hxe⟩ := hp.1.2.2.2.2.2.1 ⟨realPt v, ⟨v, hvl, rfl⟩, rfl⟩
  obtain ⟨x', hx', hxe'⟩ := hv
  have e : x = x' := realPt_inj (hxe.trans hxe'.symm)
  rw [hs] at hx
  have h2 : 0 < (-1 : ℝ) * x := hx
  linarith [hx'.1]

/-- Visits of `[1,2]` by the reading are visits of `overSet` by the path. -/
theorem visits_over (hc : Open .left c) (hp : N9_8.ispec c (Side.left).sign p) (hy : halfChord y)
    {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) (hxt : realPt x ∈ (join .left (c, y)).trace) :
    ∃ v ∈ overSet p.chart, realPt v ∈ y.trace ∧ p.chart (realPt v) = realPt x := by
  have hs := spec_side hp
  have hcont : ContinuousOn p.chart (closure half) := hp.1.2.2.2.2.1.1.1.2
  obtain ⟨h0, h1⟩ := free_ends hc.2.2 hc.1 hc.2.1 hp.1 hs
  rw [join_eq hp hy, N19_2.trace_map_eq hy.2.2 hcont] at hxt
  obtain ⟨z, hz, hze⟩ := hxt
  rcases N5_2Fin.closure_half_cases' (hy.2.2 hz) with h | rfl | ⟨v, rfl⟩
  · have := (N6_6Region.dom_in hp.1 (hp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo h)).1
    rw [hze] at this
    exact absurd this (N15_6P.realPt_not_half x)
  · rw [show p.chart pole = pole from h1] at hze
    exact absurd hze.symm (OnePoint.coe_ne_infty _)
  · exact ⟨v, ⟨x, hx, hze.symm⟩, hz, hze⟩

theorem crowd_over (hc : Open .left c) (hp : N9_8.ispec c (Side.left).sign p) (hy : halfChord y)
    (h : Crowd (join .left (c, y))) :
    {v : ℝ | v ∈ overSet p.chart ∧ realPt v ∈ y.trace}.Infinite := by
  intro hf
  refine h.infinite ((hf.image fun v => (value (p.chart (realPt v))).re).subset ?_)
  rintro x ⟨hx, hxt⟩
  obtain ⟨v, hv, hvy, hve⟩ := visits_over hc hp hy hx hxt
  refine ⟨v, ⟨hv, hvy⟩, ?_⟩
  show (value (p.chart (realPt v))).re = x
  rw [hve]
  rfl

theorem hit_of_over (hp : N9_8.ispec c (Side.left).sign p) (hy : halfChord y)
    {v : ℝ} (hv : v ∈ overSet p.chart) (hvy : realPt v ∈ y.trace) :
    ∃ x : ℝ, 0 < x ∧ realPt x ∈ (join .left (c, y)).trace := by
  have hcont : ContinuousOn p.chart (closure half) := hp.1.2.2.2.2.1.1.1.2
  obtain ⟨x, hx, hxe⟩ := hv
  refine ⟨x, by linarith [hx.1], ?_⟩
  rw [join_eq hp hy, N19_2.trace_map_eq hy.2.2 hcont, hxe]
  exact mem_image_of_mem _ hvy

theorem exchange_involutive : Function.Involutive exchangeArms := by
  have h : ∀ c : Curve, (c.map mirror).map mirror = c := fun c => by
    rw [N61_1.map_comp_curve continuous_mirror continuous_mirror,
      show mirror ∘ mirror = id from funext N1_1.mirror_mirror, N61_1.map_id_curve]
  intro z
  exact Prod.ext (h z.1) (h z.2)

theorem measurable_exchangeArms : Measurable exchangeArms :=
  ((N61_1.measurable_cmap continuous_mirror).comp measurable_snd).prodMk
    ((N61_1.measurable_cmap continuous_mirror).comp measurable_fst)

/-- **Rigidity.** -/
theorem rigid (hYu : YuStatement) {k r r' : ℝ} (hk : flowing k) (hk2 : 2 < k)
    (h32 : backwards (adjLaw k (k - 4) r) = inChart exchange (adjLaw k r (k - 4)))
    (hr : r ∈ Ioc (-2) (-k / 2)) (hr' : r' ∈ Ioc (-2) (-k / 2)) {μ : Measure Arms}
    (h : PlaneArms k r μ) (h' : PlaneArms k r' (μ.map exchangeArms)) : r = -k / 2 := by
  by_contra hne
  have hlt : r < -k / 2 := lt_of_le_of_ne hr.2 hne
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hk4 := hk.2
  have hr0 := hr.1
  have hl : -2 < -k - r := by linarith
  have hm : k - 4 ∈ Ioo (-2 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have p1 := prob_adj hk.1 (-2 - r) r
  have p2 := prob_adj hk.1 r (k - 4)
  have p3 := prob_adj hk.1 (-k - r) (k - 4)
  -- the left arm is off the positive axis
  have a1 : ∀ᵐ z ∂μ, ∀ x : ℝ, 0 < x → realPt x ∉ z.1.trace := by
    have h1 := open_ae hk hr'
    rw [← h'.2.1.2, Measure.map_map measurable_snd measurable_exchangeArms] at h1
    filter_upwards [ae_of_ae_map (measurable_snd.comp measurable_exchangeArms).aemeasurable h1]
      with z hz x hx hxt
    refine disjoint_left.1 hz.2.2 (?_ : realPt (-x) ∈ (z.1.map mirror).trace)
      (show 0 < (-1 : ℝ) * -x by linarith)
    rw [← N5_4.mirror_realPt, mirror_trace_iff]
    exact hxt
  have a2 : ∀ᵐ z ∂μ.map Prod.swap, ∀ x : ℝ, 0 < x → realPt x ∉ z.2.trace := by
    have e : (μ.map Prod.swap).map Prod.swap = μ := by
      rw [Measure.map_map measurable_swap measurable_swap]
      simp
    rw [← e] at a1
    exact ae_of_ae_map measurable_swap.aemeasurable a1
  rw [(plane_iff hk hk2 h32 hr).1 h] at a2
  have a3 := Measure.ae_ae_of_ae_prod (ae_of_ae_map (measurable_pair .left).aemeasurable a2)
  -- the pair of node 5.3 has a crowded left arm
  obtain ⟨J, j1, j2, -⟩ := exists_glued hYu (a := -k - r) (b := r) (m := k - 4) hk hl hr0 hm.1
    (by show k / 2 - 2 ≤ -k - r + (k - 4) + 2; linarith)
  rw [show -k - r + (k - 4) + 2 = -2 - r by ring] at j2
  have hq := crowd_pos hk hl (q := r + (k - 4) + 2) (by linarith)
    (by show r + (k - 4) + 2 < k / 2 - 2; linarith)
  have hcm := measurableSet_crowd
  have hsm : MeasurableSet {x : Curve × Curve | Crowd (join .left x)} := measurable_join .left hcm
  have b1 : 0 < ((adjLaw k (-2 - r) r).prod (adjLaw k (-k - r) (k - 4)))
      {x | Crowd (join .left x)} := by
    have e : (glued .left (adjLaw k (-2 - r) r) (adjLaw k (-k - r) (k - 4))).map Prod.snd =
        J.map Prod.fst := by
      rw [← j2, Measure.map_map measurable_snd measurable_swap]
      rfl
    rw [← j1, ← e, glued, Measure.map_map measurable_snd (measurable_pair .left),
      Measure.map_apply (measurable_snd.comp (measurable_pair .left)) hcm] at hq
    exact hq
  refine b1.ne' ((Measure.measure_prod_null hsm).2 ?_)
  filter_upwards [a3, open_ae hk hr] with c c1 c2
  by_contra hpos
  have hp := c2.spec
  obtain ⟨d1, d2⟩ := over_spec c2 hp
  have key := swap_hit hk hl hr0 hm d1 d2 (M := {y | Crowd (join .left (c, y))})
    (measurable_read .left c hcm) ?_ (pos_iff_ne_zero.2 hpos)
  · refine key.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [c1, good_adjacent ho hr0 hm.1] with y e1 e2 ⟨t, ht, v, hv, hvt⟩
    obtain ⟨x, hx, hxt⟩ := hit_of_over hp e2.2 hv ⟨t, ht, hvt.symm⟩
    exact e1 x hx hxt
  · filter_upwards [good_adjacent ho hl hm.1] with y e2 hy
    exact crowd_over c2 hp e2.2 hy

end IGBlueprint.Lib.N15_5Fin
