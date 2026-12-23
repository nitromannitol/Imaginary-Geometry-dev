import IGBlueprint.Lib.N13_4FinTwo
import IGBlueprint.Lib.N13_1FinRat
import IGBlueprint.Lib.N10_9FinRev
import IGBlueprint.Lib.N7_4FinAM
import IGBlueprint.Lib.N42_1FinOrder

/-!
# Node 13.4: attaching small end segments to the middle piece

`attach_near`: for end segments below the level `-n` and above the level `n`, the attached path is uniformly close to
the middle piece with exchanged ends. `places_near`: the places of the marks move by a small amount.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N17_2Chart (mem_half pt_value pole_mem pt_zero_mem aff)
open IGBlueprint.Lib.N31_6 (finish_join start_rev finish_rev)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem exch_zero : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
theorem exch_pole : exchange pole = pt 0 := N17_2Ends.exchange_pole

theorem trace_low {n : ℝ} {e : StubPair} (he : e.inside half n) {q : Sph} (hq : q ∈ e.1.trace) :
    dist q (pt 0) ≤ Real.pi * Real.exp (-n) := by
  obtain ⟨-, -, -, -, -, -, i6, -, i8, -, -⟩ := he
  have h1 : ∀ p : Sph, p ≠ pole → ‖value p‖ ≤ Real.exp (-n) → dist p (pt 0) ≤ Real.pi * Real.exp (-n) :=
    fun p hp h => by
      have := N8_2Fin.dist_pt_le (value p) 0
      rw [pt_value hp, sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left h Real.pi_pos.le)
  obtain ⟨u, hu, rfl⟩ := hq
  rcases hu.2.eq_or_lt with h | h
  · rw [h]
    exact h1 _ (level_ne i6).2 (level_low i6)
  · have h2 := (i8 u ⟨hu.1, h⟩).1
    refine h1 _ ?_ (low_norm h2)
    rcases h2 with h3 | h3
    · rw [h3]; exact OnePoint.coe_ne_infty _
    · exact h3.1

theorem trace_high {n : ℝ} {e : StubPair} (he : e.inside half n) {q : Sph} (hq : q ∈ e.2.trace) :
    dist q pole ≤ Real.pi * Real.exp (-n) := by
  obtain ⟨-, -, -, -, -, -, -, i7, i8, -, -⟩ := he
  have h1 : ∀ p : Sph, p ≠ pole → Real.exp n ≤ ‖value p‖ → dist p pole ≤ Real.pi * Real.exp (-n) :=
    fun p hp h => by
      have h0 : value p ≠ 0 := norm_pos_iff.1 ((Real.exp_pos n).trans_le h)
      have h2 := N8_2Fin.dist_pt_le (-(value p)⁻¹) 0
      rw [← N6_3.exchange_pt h0, pt_value hp, ← exch_pole, N10_9Fin.dist_exch, sub_zero, norm_neg, norm_inv] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos n) h
  obtain ⟨u, hu, rfl⟩ := hq
  by_cases hp : e.2.run u = pole
  · rw [hp, dist_self]; positivity
  rcases hu.2.eq_or_lt with h | h
  · rw [h] at hp ⊢
    exact h1 _ hp (level_high i7)
  · exact h1 _ hp (high_norm (i8 u ⟨hu.1, h⟩).2 hp)

/-- The bound of the error. -/
def eK : ℝ := Real.pi / 2 * (Real.pi * 528)

/-- **The attached path is close to the middle piece with exchanged ends.** -/
theorem attach_near {n : ℝ} {e : StubPair} (he : e.inside half n) {a b : Curve} {h₁ h₂ : SphereMap}
    {r₁ r₂ : Side → ℝ → ℝ} (T : Two id e h₁ (h₁ ∘ exchange ∘ h₂) a b h₁ h₂ r₁ r₂)
    (n₁ : Nr h₁ (176 * Real.exp (-n))) (n₂ : Nr h₂ (352 * Real.exp (-n))) {C : Curve} (hC : Middle C) :
    dist (e.attach (C.map (h₁ ∘ exchange ∘ h₂))) (changeEnds C) ≤ eK * Real.exp (-n) := by
  have hpos := Real.exp_pos (-n)
  set B : SphereMap := h₁ ∘ exchange ∘ h₂ with hB
  have fex : ContinuousOn exchange (closure half) := Fine.exch.cont
  have hBc : ContinuousOn B (closure half) := T.fB.cont
  -- the charts
  have d1 : ∀ p ∈ closure half, dist (B p) (exchange p) ≤ Real.pi * 528 * Real.exp (-n) := fun p hp => by
    have f2 := T.s₂.fine T.sb
    have g1 := near_dist (by positivity) T.s₂.chart.2.2 n₂ hp
    have g2 := near_dist (by positivity) T.s₁.chart.2.2 n₁ (Fine.exch.maps (f2.maps hp))
    calc dist (B p) (exchange p) ≤ dist (B p) (exchange (h₂ p)) + dist (exchange (h₂ p)) (exchange p) :=
          dist_triangle _ _ _
      _ ≤ Real.pi * (176 * Real.exp (-n)) + Real.pi * (352 * Real.exp (-n)) := by
          rw [N10_9Fin.dist_exch]; exact add_le_add g2 g1
      _ = _ := by ring
  have d2 : dist (C.map B) (C.map exchange) ≤ eK * Real.exp (-n) := by
    refine (N8_2Fin.dist_map_le hBc fex hC.1.2.2 (by positivity) d1).trans (le_of_eq ?_)
    unfold eK; ring
  have hK : ∀ {c : Curve} {p : Sph}, (∀ q ∈ c.trace, dist q p ≤ Real.pi * Real.exp (-n)) →
      dist c (.const p) ≤ eK * Real.exp (-n) := fun h => by
    refine (N8_2Fin.dist_const_le (by positivity) h).trans ?_
    unfold eK
    have := Real.pi_pos
    have h1 : Real.pi / 2 * (Real.pi * Real.exp (-n)) = Real.pi / 2 * (Real.pi * 1) * Real.exp (-n) := by ring
    rw [h1]
    gcongr
    norm_num
  have d3 := hK fun q hq => trace_low he hq
  have d4 : dist e.2.rev (.const pole) ≤ eK * Real.exp (-n) := hK fun q hq => trace_high he (by rwa [N14_1.trace_rev_eq] at hq)
  -- the limit path in three pieces
  set z := C.map exchange with hz
  have z1 := map_facts hC.1.2.2 fex
  have zr : changeEnds C = z.rev := (N3_2.rev_map isClosed_closure.isCompact hC.1.2.2 fex).symm
  have zs : z.rev.start = pt 0 := by rw [start_rev, z1.2.1, hC.1.2.1, exch_pole]
  have zf : z.rev.finish = pole := by rw [finish_rev, z1.1, hC.1.1, exch_zero]
  have c1 : ∀ p : Sph, (Curve.const p).start = p := fun p => N42_1Fin.start_const p
  have c2 : ∀ p : Sph, (Curve.const p).finish = p := fun p => N42_1Fin.finish_const p
  have e1 : changeEnds C = ((Curve.const (pt 0)).join z.rev).join (Curve.const pole) := by
    rw [zr]
    conv_rhs => rw [← zs, N7_4Fin.const_join_all, ← zf, N42_1Fin.join_const]
  obtain ⟨q1, q2⟩ := T.finB hC
  rw [e1]
  refine (CurveMeas.dist_join_le ((finish_join q1).trans q2) ?_).trans (max_le
    ((CurveMeas.dist_join_le q1 ?_).trans (max_le d3 ?_)) ?_)
  · rw [finish_join (by rw [c2, zs]), zf, c1]
  · rw [c2, zs]
  · exact (N17_2Rev.dist_rev_le _ _).trans d2
  · exact d4

end IGBlueprint.Lib.N13_4Fin
