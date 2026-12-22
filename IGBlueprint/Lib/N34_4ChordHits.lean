import IGBlueprint.S03
import IGBlueprint.S06
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N30_2Trace

/-! A chord with equal weights `−κ/2`, `2 < κ < 4`, meets both boundary rays near both ends.
The early hits are node 6.2; the late hits follow by the reversibility of node 3.2. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_4

/-- A curve from the origin to infinity meets both boundary rays near both ends. -/
def HitsEnds (c : Curve) : Prop :=
  ∀ s : Side, pt 0 ∈ closure (c.trace ∩ s.physicalRay) ∧
    pole ∈ closure (c.trace ∩ s.physicalRay)

theorem exchange_mem_opp {s : Side} {y : Sph} (hy : y ∈ s.physicalRay) :
    exchange y ∈ s.opp.physicalRay := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Side.ray] at hx
  have e : exchange (realPt x) = realPt (-x⁻¹) := by
    show exchange (pt (x : ℂ)) = pt ((-x⁻¹ : ℝ) : ℂ)
    rw [N6_3.exchange_pt (Complex.ofReal_ne_zero.2 hx0)]
    push_cast
    rfl
  refine ⟨-x⁻¹, ?_, e.symm⟩
  cases s
  · simp only [Side.ray, Side.sign, Side.opp, mem_setOf_eq] at hx ⊢
    have : x < 0 := by linarith
    have := inv_lt_zero.2 this
    linarith
  · simp only [Side.ray, Side.sign, Side.opp, mem_setOf_eq] at hx ⊢
    have : 0 < x := by linarith
    have := inv_pos.2 this
    linarith

/-- Early boundary hits of the chord. -/
theorem ae_hits_start (k : ℝ) (hk : 2 < k) (hu : k < 4) :
    ∀ᵐ c ∂chordal k (Word.adjacent (-(k/2)) (-(k/2))),
      ∀ s : Side, pt 0 ∈ closure (c.trace ∩ s.physicalRay) := by
  have hk0 : 0 < k := by linarith
  have ha : (-2 : ℝ) < -(k/2) := by linarith
  have hready := N37_3.adjacent_ready ha ha
  have hcum : ∀ s : Side, (Word.adjacent (-(k/2)) (-(k/2))).cum s 0 < avoid k := by
    intro s
    rw [N3_2.cum_adjacent_side _ _ s le_rfl]
    have : s.select (-(k/2)) (-(k/2)) = -(k/2) := by cases s <;> rfl
    rw [this, avoid]
    linarith
  have h1 := n6_2 k _ .left ⟨hk0, hu.le⟩ hready (hcum .left)
  have h2 := n6_2 k _ .right ⟨hk0, hu.le⟩ hready (hcum .right)
  filter_upwards [h1, h2, N15_1.ae_start_ready hk0 hready] with c hl hr h0 s
  have hs : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay := by
    cases s
    · exact hl
    · exact hr
  have hc0 : c.run 0 = pt 0 := h0
  rw [← hc0, mem_closure_iff_nhds]
  intro U hU
  have hpre : c.run ⁻¹' U ∈ 𝓝 (0 : ℝ) := (N17_2Window.continuous_run c).continuousAt hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨t, ht, hm⟩ := hs ε hε
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have htε : t < ε := lt_of_lt_of_le ht.2 (min_le_right _ _)
  refine ⟨c.run t, hball ?_, ⟨t, ⟨ht.1.le, ht1.le⟩, rfl⟩, hm⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact htε

theorem chordHits (k : ℝ) (hk : 2 < k) (hu : k < 4) :
    ∀ᵐ c ∂chordal k (Word.adjacent (-(k/2)) (-(k/2))), HitsEnds c := by
  have hk0 : 0 < k := by linarith
  have ha : (-2 : ℝ) < -(k/2) := by linarith
  set μ := chordal k (Word.adjacent (-(k/2)) (-(k/2))) with hμ
  set g : Curve → Curve := fun c => c.map exchange with hg
  have hgm : Measurable g := by
    rw [hg, N1_1.map_eq_cmap' N6_3.iso_exchange]
    exact N1_1.measurable_cmap N6_3.iso_exchange
  have hrm : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hrev : μ.map Curve.rev = μ.map g :=
    (n3_2 k _ _ ⟨hk0, hu⟩ ha ha).1
  have hgg : g ∘ g = id := by
    funext c
    have h := N17_2Chart.map_map (c := c) (h := exchange) (g := exchange) isCompact_univ
      isCompact_univ (subset_univ _) N17_2Rev.continuous_exchange.continuousOn
      (mapsTo_univ _ _) N17_2Rev.continuous_exchange.continuousOn
    have e : exchange ∘ exchange = id := funext N3_2.exchange_exchange
    rw [e, N1_1.map_id] at h
    exact h
  have hstart := ae_hits_start k hk hu
  have hback : (μ.map g).map g = μ := by
    rw [Measure.map_map hgm hgm, hgg, Measure.map_id]
  have hend : ∀ᵐ c ∂μ, ∀ s : Side, pole ∈ closure (c.trace ∩ s.physicalRay) := by
    have h1 : ∀ᵐ c ∂(μ.map g).map g,
        ∀ s : Side, pole ∈ closure ((g c).trace ∩ s.physicalRay) := by
      rw [hback]
      filter_upwards [hstart] with c hc s
      have htr : (g c).trace = exchange '' c.trace :=
        N30_2Trace.trace_map c N17_2Rev.continuous_exchange
      have h := hc s.opp
      have h' : exchange (pt 0) ∈ closure (exchange '' (c.trace ∩ s.opp.physicalRay)) :=
        image_closure_subset_closure_image N17_2Rev.continuous_exchange ⟨_, h, rfl⟩
      have e0 : exchange (pt 0) = pole := by
        rw [← N6_3.exchange_pole, N3_2.exchange_exchange]
      rw [e0] at h'
      refine closure_mono ?_ h'
      rintro y ⟨x, ⟨hx, hxs⟩, rfl⟩
      refine ⟨htr ▸ ⟨x, hx, rfl⟩, ?_⟩
      have := exchange_mem_opp hxs
      have e : s.opp.opp = s := by cases s <;> rfl
      rwa [e] at this
    have h2 := ae_of_ae_map hgm.aemeasurable h1
    have h3 : ∀ᵐ d ∂μ.map g, ∀ s : Side, pole ∈ closure (d.trace ∩ s.physicalRay) := by
      filter_upwards [h2] with d hd
      have e : g (g d) = d := congrFun hgg d
      rwa [e] at hd
    rw [← hrev] at h3
    have h4 := ae_of_ae_map hrm.aemeasurable h3
    filter_upwards [h4] with c hc s
    have := hc s
    rwa [N7_3Base.curve_trace_rev] at this
  filter_upwards [hstart, hend] with c h0 h1 s
  exact ⟨h0 s, h1 s⟩

end IGBlueprint.Lib.N34_4
