import IGBlueprint.Updates
import IGBlueprint.S03Data
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.StageLaw

/-!
# Node 7.1: variance four

The corollary at `κ = 4` (IG.tex 2681-2698), reduced to the core reversal at `4`
(`reverseLaw (chordal 4 w) = chordal 4 w.check` for legal words with at most one mark per side):

* `reversalExponent_four`: the separated-point exponents vanish.
* `powers_four`, `reversalByPowers_of`: every power is `1`, so the core reversal is a tilt by `1`.
* `adjacentReversal_four`: the first conjunct, from the core reversal at `adjacent a b`
  (`check_adj`) and `N3_2.adjacentReversal_of`.
* `n7_1_of`: the three conjuncts from the core reversal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N7_1

open IGBlueprint IGBlueprint.Lib

/-! ### The exponents and the powers -/

theorem reversalExponent_four (b : ℝ) : reversalExponent 4 b = 0 := by
  unfold reversalExponent
  norm_num

theorem sideTilt_four (l : Marks) (c : Curve) : sideTilt 4 l c = 1 := by
  unfold sideTilt
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reversalExponent_four, Real.rpow_zero, ite_self]

theorem powers_four (w : Word) : powers 4 w = fun _ => 1 := by
  funext c
  unfold powers
  rw [sideTilt_four, sideTilt_four, mul_one]

/-- A probability measure is its own tilt by `1`. -/
theorem isTilt_one {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsTilt μ μ (fun _ => 1) := by
  refine ⟨integrable_const _, Eventually.of_forall fun _ => zero_le_one, ?_, ?_⟩
  · simp
  · unfold normalize weight
    simp only [ENNReal.ofReal_one]
    rw [show (fun _ : X => (1 : ENNReal)) = 1 from rfl, withDensity_one, measure_univ, inv_one,
      one_smul]

theorem reversalByPowers_of {w : Word} (hw : w.legal)
    (h : reverseLaw (chordal 4 w) = chordal 4 w.check) : ReversalByPowers 4 w := by
  have hP : IsProbabilityMeasure (chordal 4 w) :=
    StageLaw.isProbabilityMeasure_chordal (by norm_num) hw.1
  have hQ : IsProbabilityMeasure (chordal 4 w.check) := by
    rw [← h]
    exact ⟨by rw [reverseLaw, Measure.map_apply N17_2Rev.measurable_changeEnds MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  unfold ReversalByPowers
  rw [powers_four, h]
  exact isTilt_one _

/-! ### Adjacent words -/

theorem total_adj_left (a b : ℝ) : (Word.adjacent a b).total .left = a := by
  show (∑ i : Fin 1, ([((0 : ℝ), a)].get i).2) = a
  rw [Fin.sum_univ_one]
  rfl

theorem total_adj_right (a b : ℝ) : (Word.adjacent a b).total .right = b := by
  show (∑ i : Fin 1, ([((0 : ℝ), b)].get i).2) = b
  rw [Fin.sum_univ_one]
  rfl

theorem cum_adj_left (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) : (Word.adjacent a b).cum .left r = a := by
  show (∑ i : Fin 1, if |([((0 : ℝ), a)].get i).1| ≤ r then ([((0 : ℝ), a)].get i).2 else 0) = a
  rw [Fin.sum_univ_one]
  show (if |(0 : ℝ)| ≤ r then a else 0) = a
  rw [abs_zero, if_pos hr]

theorem cum_adj_right (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) : (Word.adjacent a b).cum .right r = b := by
  show (∑ i : Fin 1, if |([((0 : ℝ), b)].get i).1| ≤ r then ([((0 : ℝ), b)].get i).2 else 0) = b
  rw [Fin.sum_univ_one]
  show (if |(0 : ℝ)| ≤ r then b else 0) = b
  rw [abs_zero, if_pos hr]

theorem check_adj (a b : ℝ) : (Word.adjacent a b).check = Word.adjacent b a := by
  simp only [Word.check, Word.checkSide, total_adj_left, total_adj_right]
  simp [Word.adjacent, Word.atSide, Side.select]

theorem legal_adj {a b : ℝ} (ha : -2 < a) (hb : -2 < b) : (Word.adjacent a b).legal := by
  refine ⟨N3_2.ordered_adj a b, fun s r hr => ?_⟩
  cases s
  · rw [cum_adj_left a b hr]
    exact ha
  · rw [cum_adj_right a b hr]
    exact hb

theorem atMostOne_adj (a b : ℝ) : (Word.adjacent a b).atMostOne := by
  intro s x hx y _
  exfalso
  obtain ⟨⟨m, hm⟩, hx0⟩ := hx
  apply hx0
  cases s <;> simp [Word.atSide, Word.adjacent, Side.select] at hm <;> exact hm.1

/-- The reversed law is the image under `exchange` of the reversed paths. -/
theorem reverseLaw_eq (P : Measure Curve) :
    reverseLaw P = inChart exchange (P.map Curve.rev) :=
  (Measure.map_map (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable
    N17_2Rev.continuous_rev.measurable).symm

/-- **The first conjunct** at `adjacent a b`, from the core reversal there. -/
theorem adjacentReversal_four {a b : ℝ}
    (h : reverseLaw (adjLaw 4 a b) = adjLaw 4 b a) : AdjacentReversal 4 a b := by
  have hk : (0 : ℝ) < 4 := by norm_num
  have htr : ∀ᵐ c ∂(adjLaw 4 a b).map Curve.rev, c.trace ⊆ closure half := by
    refine (ae_map_iff N17_2Rev.continuous_rev.measurable.aemeasurable
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [N3_2.ae_trace hk (N3_2.ordered_adj a b)] with c hc
    exact N3_2.trace_rev_subset isClosed_closure hc
  have e : exchange ∘ exchange = id := funext N3_2.exchange_exchange
  have h1 : (adjLaw 4 a b).map Curve.rev = inChart exchange (adjLaw 4 b a) := by
    rw [← h, reverseLaw_eq, N17_2Comp.inChart_inChart htr N17_2Rev.continuous_exchange.continuousOn
      N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange, e, N1_1.inChart_id]
  exact N3_2.adjacentReversal_of hk h1

/-- **Node 7.1 from the core reversal at `κ = 4`.** -/
theorem n7_1_of
    (hcore : ∀ w : Word, w.legal → w.atMostOne → reverseLaw (chordal 4 w) = chordal 4 w.check) :
    (∀ a b : ℝ, -2 < a → -2 < b → AdjacentReversal 4 a b) ∧
    (∀ w : Word, w.legal → w.atMostOne →
      ReversalByPowers 4 w ∧ reverseLaw (chordal 4 w) = chordal 4 w.check) ∧
    ∀ b, reversalExponent 4 b = 0 := by
  refine ⟨fun a b ha hb => ?_, fun w hw h1 => ⟨reversalByPowers_of hw (hcore w hw h1),
    hcore w hw h1⟩, reversalExponent_four⟩
  have h := hcore _ (legal_adj ha hb) (atMostOne_adj a b)
  rw [check_adj] at h
  exact adjacentReversal_four h

end IGBlueprint.Lib.N7_1
