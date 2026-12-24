import IGBlueprint.Lib.N79_1FedRepEnd
import IGBlueprint.Lib.N79_1RulCalClk

/-!
# `follows_edge` of node 79.1: the edge lines of the reference, and the exact text of `JoinStep`

`edged_ref`: the lines of the edge from rational heights, and from the start, are lines of a half-plane field, for the field of the reference.
`join_of_repeat`: `RepeatStep` gives the exact text of `JoinStep`. `joinStep_of`: `JoinStep` from the finer parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeSteps_spec)
open IGBlueprint.Lib.N79_1RulCal (Edged Held Runs ae_held exists_runs)
open IGBlueprint.Lib.N79_1Clo (lineIn lineIn_spec ae_lineIn)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- **The lines of the edge under the reference law.** -/
theorem edged_ref {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x : ℝ}
    (hx : x ∈ Ioo 0 I.modulus) {L : CircleWord → Measure DiskPair} (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    {c ε : ℚ} {y : ℝ} (h0 : 0 < ε) (hε : 2 * (ε : ℝ) < min π I.modulus) (hεx : (ε : ℝ) < mid I x) (hy : |y - c| < ε)
    (hW : ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p false)).ready) :
    ∀ᵐ z ∂L (refWord p I), ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) z.2 →
      Edged p I false c ε y (I.edgeField p h c ε) := by
  refine edge_transfer_ref hp hI hs ht hx hL h0 hε hεx ?_
  filter_upwards [ae_held hp.1 (edgeSteps_spec p I c ε).1 hW, (lineIn_spec hp hy hW).2, ae_lineIn hp hy hW] with g ⟨Y, g1, g2⟩ g3 g4
  exact ⟨g, Y, rfl, g1, by rw [g3, g2], g4⟩

/-- The same for all rational data at once, and for the start. -/
theorem edged_all {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x : ℝ}
    (hx : x ∈ Ioo 0 I.modulus) {L : CircleWord → Measure DiskPair} (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ z ∂L (refWord p I), ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) z.2 →
      ∀ (c ε : ℚ) (y : ℝ), 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → |y - c| < ε → (y = I.driver ∨ ∃ x : ℚ, y = x) →
        ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p false)).ready → Edged p I false c ε y (I.edgeField p h c ε) := by
  have k1 : ∀ᵐ z ∂L (refWord p I), ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
      (|I.driver - c| < ε → ((I.edgeSteps p c ε).word p.q (-I.driver) (pathAngle p false)).ready →
        ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) z.2 → Edged p I false c ε I.driver (I.edgeField p h c ε)) ∧
      ∀ y : ℚ, |(y : ℝ) - c| < ε → ((I.edgeSteps p c ε).word p.q (-(y : ℝ)) (pathAngle p false)).ready →
        ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) z.2 → Edged p I false c ε y (I.edgeField p h c ε) := by
    simp only [ae_all_iff, eventually_and]
    intro c ε h1 h2 h3
    exact ⟨fun h4 h5 => edged_ref hp hI hs ht hx hL h1 h2 h3 h4 h5, fun y h4 h5 => edged_ref hp hI hs ht hx hL h1 h2 h3 h4 h5⟩
  filter_upwards [k1] with z hz h hh c ε y h1 h2 h3 h4 h5 h6
  rcases h5 with rfl | ⟨y', rfl⟩
  · exact (hz c ε h1 h2 h3).1 h4 h6 h hh
  · exact (hz c ε h1 h2 h3).2 y' h4 h6 h hh

/-- **The exact text of `JoinStep` from `RepeatStep`.** -/
theorem join_of_repeat (hR : RepeatStep) : JoinStep := by
  intro r hr p I hp hI hs ht x hx L hL
  have hmid : 0 < mid I x := by unfold mid; linarith [hx.1, hx.2]
  filter_upwards [hR p I hp hI hs ht x hx L hL (min r (mid I x)) (lt_min hr hmid), edged_all hp hI hs ht hx hL] with z k1 k2 A hA h hh t htt hb hf
  obtain ⟨c, ε, y, a, b, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := k1 A hA h hh t ⟨htt.1.le, htt.2⟩ hb ⟨htt.1, hf⟩
  rcases e5 with ⟨h0, -⟩ | ⟨ha, hat, y, rfl⟩
  · exact absurd h0 htt.1.ne'
  have hE := k2 h hh c ε y e1 e2 (e3.trans_le (min_le_right _ _)) e4 (.inr ⟨y, rfl⟩) e6
  obtain ⟨g, Y, κ, -, -, R⟩ := exists_runs hA.1 ha.le (hat.trans e7) e8 hE e9
  refine ⟨c, ε, y, a, (a + t) / 2, ⟨e1, e2, e3, e4, ?_⟩, ha, by linarith, by linarith, fun u hu => ?_,
    N63_1Fin.subarc_trans (N79_1Pos.part_subarc A le_rfl (by linarith) (by linarith) (hat.trans e7)) e9⟩
  · unfold AnnularCut.pathAngle at e6; exact e6
  · have huI : u ∈ Ico a b := ⟨hu.1, hu.2.trans_lt e7⟩
    have h1 := R.pos u huI
    have h2 := (R.near u huI).2
    have hu0 : 0 < u := ha.trans_le hu.1
    have hu1 : u ≤ 1 := (huI.2.trans e8).le
    have h3 : N79_1Cross.ext A u = value (A.run u) := by
      unfold N79_1Cross.ext; rw [ite_eq_right (not_lt.2 hu0.le), ite_eq_left hu1]
    rw [line_pt hA ⟨hu0.le, hu1⟩, ← h3, h1]
    refine mem_image_of_mem _ ?_
    rw [mem_ball_iff_norm]
    have e : -Complex.I * (value (Y.path.run (κ u)) + ((-(y : ℝ) : ℝ) : ℂ)) - (c : ℝ) * Complex.I =
        -Complex.I * (value (Y.path.run (κ u)) + ((-(y : ℝ) : ℝ) : ℂ) + (c : ℝ)) := by ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact h2

/-- **`JoinStep` from the finer parts.** -/
theorem joinStep_of (hZ : ZeroStep) (hF : FreshStep) (hT : TurnStep) (hM : MissStep) (hW : WeightStep) (hH : HitStep)
    (h1 : StayInStep) (h2 : StayFreshStep) (h3 : StayRepeatStep) : JoinStep :=
  join_of_repeat (repeat_of hZ hF hT hM hW hH h1 h2 h3)

end IGBlueprint.Lib.N79_1Fed
