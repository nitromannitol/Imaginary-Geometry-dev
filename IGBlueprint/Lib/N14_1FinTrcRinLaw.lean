import IGBlueprint.Lib.N14_1FinTrcKerCht
import IGBlueprint.Lib.N14_1FinTrcDefs
import IGBlueprint.Lib.N14_1FinTstMea
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N10_3FinVal
import IGBlueprint.Lib.N11_1FinStaSep
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N14_1Avoid

/-!
# The step `RightIn`, first part: right curves

`ae_rgt`: given a left curve, the right curve is almost surely a simple chord which does not meet the left ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcRin
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {s : Side} {z : Curve} {Φ : SphereMap}

/-- A point of the closed half plane which the chart sends to the opposite ray is on the opposite ray. -/
theorem back_ray (h : Cfg s z Φ) {q : Sph} (hq : q ∈ closure half) (h1 : Φ q ∈ s.opp.physicalRay) :
    q ∈ s.opp.physicalRay := by
  have h2 := subset_closure h1
  rcases N11_1FinSta.closed_cases hq with h3 | rfl | ⟨x, rfl⟩
  · exact absurd h2 (half_closed_opp (h.up h3))
  · rw [h.pole] at h1
    obtain ⟨y, -, e⟩ := h1
    exact absurd e (OnePoint.coe_ne_infty _)
  · by_cases h0 : x = 0
    · rw [h0, show realPt 0 = pt 0 by simp [realPt], h.zero] at h1
      obtain ⟨y, hy, e⟩ := h1
      have : y = 0 := Complex.ofReal_injective (OnePoint.coe_injective e)
      rw [this] at hy
      exact absurd (show 0 < s.opp.sign * 0 from hy) (by simp)
    by_cases h4 : x ∈ s.ray
    · have h5 : Φ (realPt x) ∈ bank Φ s := ⟨_, ⟨x, h4, rfl⟩, rfl⟩
      rw [h.wall] at h5
      obtain ⟨y, hy, e⟩ := h5
      rw [← e] at h2
      exact absurd hy (real_closed_opp h2)
    · refine ⟨x, ?_, rfl⟩
      show 0 < s.opp.sign * x
      rw [N6_6.opp_sign]
      have h6 : ¬ 0 < s.sign * x := h4
      have h7 : s.sign * x ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) h0
      rw [neg_mul]
      linarith [lt_of_le_of_ne (not_lt.1 h6) h7]

theorem isConnected_ray (s : Side) : IsConnected s.ray := by
  cases s
  · have : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
    rw [this]; exact isConnected_Iio
  · have : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
    rw [this]; exact isConnected_Ioi

/-- The image of a simple chord off the opposite ray. -/
theorem image_good (h : Cfg s z Φ) {c : Curve} (hc : halfChord c) (hs : c.Simple) (ho : Disjoint c.realTrace s.opp.ray) :
    halfChord (c.map Φ) ∧ (c.map Φ).Simple ∧ Disjoint (c.map Φ).openTrace s.opp.physicalRay := by
  have hΦ := h.cont.mono hc.2.2
  have ht := N62_6Fin.trace_map' hΦ
  refine ⟨⟨?_, ?_, ?_⟩, N7_4Fin.simple_map' hs hΦ (h.inj.mono hc.2.2), ?_⟩
  · rw [N62_6Fin.start_map' hΦ, hc.1, h.zero]
  · rw [N62_6Fin.finish_map' hΦ, hc.2.1, h.pole]
  · rw [ht]
    rintro _ ⟨q, hq, rfl⟩
    exact h.up.closure_of_continuousOn h.cont (hc.2.2 hq)
  · rw [disjoint_left]
    rintro _ ⟨t, ht', rfl⟩ hp
    obtain ⟨q, hq, e⟩ := ht.le ⟨t, Ioo_subset_Icc_self ht', rfl⟩
    rw [← e] at hp
    obtain ⟨x, hx, rfl⟩ := back_ray h (hc.2.2 hq) hp
    exact disjoint_left.1 ho hq hx

/-- **Given a left curve, almost every curve of the shore law is a right curve.** -/
theorem ae_rgt {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) {x : Curve} (hx : Lft x) : ∀ᵐ y ∂lawR k w x, Rgt y := by
  have h := cfg_right hx
  set Φ := betweenChart x (alongRay .right) with hΦ
  obtain ⟨V, hV⟩ := h.strip
  obtain ⟨hl, -⟩ := sw_spec (s := .right) hV h.wall hw
  have h1 := N10_3Fin.ae_chord hk hl
  have h2 := N5_1Full.n5_1_full k (sw .right w Φ) .left Side.left.ray 0 hk (N5_2.ready_of_legal hl)
    ⟨N14_1.isOpen_ray _, isConnected_ray _, Subset.rfl, fun x _ => sw_opp .right w Φ |x|⟩ (N14_1.avoid_nonpos hk)
  have hfm : AEMeasurable (fun c : Curve => c.map Φ) (chordal k (sw .right w Φ)) :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact h.cont (h1.mono fun c h => h.1.2.2)
  rw [lawR_eq]
  refine (ae_map_iff hfm measurableSet_rgt).2 ?_
  filter_upwards [h1, h2] with c h3 h4
  obtain ⟨a, b, d⟩ := image_good h h3.1 h3.2 h4
  exact ⟨a, b, d⟩

end IGBlueprint.Lib.N14_1FinTrcRin
