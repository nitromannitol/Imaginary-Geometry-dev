import IGBlueprint.Lib.N4_5ZR

/-! The eligibility observations needed for Section 4.5 reduce to the components containing
the centers of rational balls. -/

set_option autoImplicit false

open MeasureTheory Set
open IGBlueprint

namespace IGBlueprint.Lib.N4_5SupportEvent

open IGBlueprint.Lib.N4_5ZR

local notation "BallCode" => ℚ × ℚ × ℚ

theorem cover_iff_centers (w : Word) (c : Curve) (s : Finset BallCode) :
    ob s ⊆ Vs w c ↔ ob s ⊆ H \ c.finiteTrace ∧
      ∀ q ∈ s, 0 < (q.2.2 : ℝ) → ctr q ∈ Vs w c := by
  constructor
  · intro h
    exact ⟨h.trans (Vs_sub w c), fun q hq hr =>
      h (mem_iUnion₂.2 ⟨q, hq, Metric.mem_ball_self hr⟩)⟩
  · rintro ⟨hA, hcent⟩ z hz
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    have hr := dist_nonneg.trans_lt (Metric.mem_ball.1 hzq)
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hcent q hq hr)
    obtain ⟨x, -, he⟩ := hp.1.2.2.2.1
    have hqA : ctr q ∈ connectedComponentIn (H \ c.finiteTrace) x := by rwa [← he]
    have hball : Metric.ball (ctr q) (q.2.2 : ℝ) ⊆ H \ c.finiteTrace :=
      fun _ hy => hA (mem_iUnion₂.2 ⟨q, hq, hy⟩)
    have hcomp := Metric.isPreconnected_ball.subset_connectedComponentIn
      (Metric.mem_ball_self hr) hball hzq
    apply mem_Vs hp
    rw [he, connectedComponentIn_eq hqA]
    exact hcomp

/-- It is enough to observe the eligibility of the component containing a fixed rational-ball
center. The part of the support event expressing trace avoidance is measurable. -/
theorem nullMeasurableSet_cover_of_centers {w : Word} {μ : Measure Curve}
    (hcent : ∀ q : BallCode, NullMeasurableSet {c : Curve | ctr q ∈ Vs w c} μ)
    (s : Finset BallCode) : NullMeasurableSet {c : Curve | ob s ⊆ Vs w c} μ := by
  have hA : MeasurableSet {c : Curve | ob s ⊆ H \ c.finiteTrace} := by
    have e : {c : Curve | ob s ⊆ H \ c.finiteTrace} =
        {c : Curve | ob s ⊆ H} ∩ {c : Curve | (c.finiteTrace ∩ ob s).Nonempty}ᶜ := by
      ext c
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
      exact ⟨fun h => ⟨fun _ hz => (h hz).1, fun ⟨z, hz, hzs⟩ => (h hzs).2 hz⟩,
        fun h _ hz => ⟨h.1 hz, fun hzc => h.2 ⟨_, hzc, hz⟩⟩⟩
    rw [e]
    exact (MeasurableSet.const (ob s ⊆ H)).inter (measurableSet_meet (isOpen_ob s)).compl
  have e : {c : Curve | ob s ⊆ Vs w c} =
      {c : Curve | ob s ⊆ H \ c.finiteTrace} ∩
        ⋂ q : BallCode, {c : Curve | q ∈ s → 0 < (q.2.2 : ℝ) → ctr q ∈ Vs w c} := by
    ext c
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, cover_iff_centers]
  rw [e]
  refine hA.nullMeasurableSet.inter (NullMeasurableSet.iInter fun q => ?_)
  by_cases hq : q ∈ s ∧ 0 < (q.2.2 : ℝ)
  · simpa only [hq.1, hq.2, true_implies] using hcent q
  · have he : {c : Curve | q ∈ s → 0 < (q.2.2 : ℝ) → ctr q ∈ Vs w c} = univ := by
      ext c
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact fun hs hr => (hq ⟨hs, hr⟩).elim
    rw [he]
    exact nullMeasurableSet_univ

end IGBlueprint.Lib.N4_5SupportEvent
