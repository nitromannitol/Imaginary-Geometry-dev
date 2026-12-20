import IGBlueprint.Lib.N10_1
import IGBlueprint.Lib.N9_2Flow
import IGBlueprint.Lib.N4_7Meas
import IGBlueprint.Lib.N15_1GrowAe

/-!
# Node 10.1: from the stage tail to `CapPower`

* `measurableSet_approaches`: the approach event is a measurable event of curves.
* `real_chordal_le_of_runs`: a bound for a measurable path event on every run bounds the chordal
  law of the event.
* `QExceeds x M a`: the 9.2 stage event, at some time before the lifetime with `x` unswallowed
  the forward-flow ratio `g'(x) / (g(x) - g(y))` exceeds `M` for every unswallowed `0 < y < x`.
* `KoebeCut`: the deterministic Koebe step with the cut-off of IG.tex 3643-3645 (an approach
  happens before `x` is swallowed); its `∀ y` part is `N9_2Flow.approach_Q`.
* `real_approaches_le`: given `KoebeCut`, the chordal probability of an approach within
  `|x|/(4u)` is at most the stage probability of `QExceeds x (koebeCovConst 4u/x)`.
* `capPower_of_stage_tail`: `KoebeCut` and the stage tail bound give `CapPower k B r m a (C' 4^a)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_1

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The approach event is measurable. -/
theorem measurableSet_approaches (x h : ℝ) : MeasurableSet (N9_2.approaches x h) := by
  have e : N9_2.approaches x h = ⋃ n : ℕ,
      {c : Curve | Metric.closedBall (x : ℂ) (h * |x| - 1 / ((n : ℝ) + 1)) ∩ c.finiteTrace ⊆
        ∅}ᶜ := by
    ext c
    rw [mem_iUnion]
    constructor
    · rintro ⟨z, hzT, hzB⟩
      rw [Metric.mem_ball] at hzB
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hzB)
      refine ⟨n, ?_⟩
      rw [mem_compl_iff, mem_setOf_eq]
      intro h0
      have hz : z ∈ Metric.closedBall (x : ℂ) (h * |x| - 1 / ((n : ℝ) + 1)) ∩ c.finiteTrace :=
        ⟨Metric.mem_closedBall.2 (by linarith), hzT⟩
      exact h0 hz
    · rintro ⟨n, hn⟩
      rw [mem_compl_iff, mem_setOf_eq] at hn
      have hne : (Metric.closedBall (x : ℂ) (h * |x| - 1 / ((n : ℝ) + 1)) ∩
          c.finiteTrace).Nonempty := by
        by_contra hne
        exact hn fun z hz => hne ⟨z, hz⟩
      obtain ⟨z, hzB, hzT⟩ := hne
      refine ⟨z, hzT, Metric.mem_ball.2 ?_⟩
      have h1 := Metric.mem_closedBall.1 hzB
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (N4_7Meas.measurableSet_sub (isCompact_closedBall _ _) isOpen_empty).compl

/-- A bound for a measurable path event on every run bounds the chordal law of the event. -/
theorem real_chordal_le_of_runs {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    {S : Set Curve} (hS : MeasurableSet S) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs K w e.law X →
      e.law {ω | (X ω).path ∈ S} ≤ ENNReal.ofReal b) :
    (chordal K w).real S ≤ b := by
  obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have e1 : stageLaw K w = e.law.map X := hmap.symm
  have hpath : AEMeasurable Stage.path (e.law.map X) := by
    rw [← e1]; exact PathMeasurable.aemeasurable_path hK hw
  have e2 : chordal K w = e.law.map (Stage.path ∘ X) := by
    show (stageLaw K w).map Stage.path = _
    rw [e1, AEMeasurable.map_map_of_aemeasurable hpath hX]
  rw [measureReal_def, e2, Measure.map_apply_of_aemeasurable (hpath.comp_aemeasurable hX) hS]
  exact ENNReal.toReal_le_of_le_ofReal hb (h e X hR)

/-- **The 9.2 stage event**: at some time before the lifetime at which `x` is still unswallowed,
the forward-flow ratio `g'(x) / (g(x) - g(y))` exceeds `M` for every unswallowed `0 < y < x`. -/
def QExceeds (x M : ℝ) (a : Stage) : Prop :=
  ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧
    (∃ vx : ℝ → ℂ, QuantumZipper.IsForwardSol a.realDriver (x : ℂ) t vx) ∧
    ∀ (y : ℝ) (vx vy : ℝ → ℂ), 0 < y → y < x →
      QuantumZipper.IsForwardSol a.realDriver (x : ℂ) t vx →
      QuantumZipper.IsForwardSol a.realDriver (y : ℂ) t vy →
      M < Real.exp (-∫ s in (0 : ℝ)..t, 2 / ((vx s).re) ^ 2) / ((vx t).re - (vy t).re)

/-- The deterministic Koebe step with the cut-off of IG.tex 3643-3645: an approach of the path
within `h x` of `x` happens at a time before `x` is swallowed, and there `Q > c₀/(h x)`. -/
def KoebeCut : Prop :=
  ∀ (a : Stage), a.generated → Continuous a.W → a.W 0 = 0 → ∀ {x h : ℝ}, 0 < x → 0 < h → h ≤ 1 →
    (a.path.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty →
    QExceeds x (QuantumZipper.CA.Koebe.koebeCovConst / (h * x)) a

/-- The `∀ y` part of `KoebeCut` is `N9_2Flow.approach_Q`; only the unswallowed `x` is new. -/
theorem approach_Q' {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {x h : ℝ} (hx : 0 < x) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hc : (a.path.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ ∀ (y : ℝ) (vx vy : ℝ → ℂ), 0 < y → y < x →
      QuantumZipper.IsForwardSol a.realDriver (x : ℂ) t vx →
      QuantumZipper.IsForwardSol a.realDriver (y : ℂ) t vy →
      QuantumZipper.CA.Koebe.koebeCovConst / (h * x) <
        Real.exp (-∫ s in (0 : ℝ)..t, 2 / ((vx s).re) ^ 2) / ((vx t).re - (vy t).re) :=
  N9_2Flow.approach_Q hg hW hW0 hx hh0 hh1 hc

/-- **The Koebe step**: given `KoebeCut`, the chordal probability of an approach within
`|x|/(4u)` is at most the stage probability that the flow ratio exceeds `koebeCovConst · 4u / x`
before `x` is swallowed. -/
theorem real_approaches_le (hcut : KoebeCut) {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ready)
    {x u b : ℝ} (hx : 0 < x) (hu : 2 < u) (hb : 0 ≤ b)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs K w e.law X →
      e.law {ω | QExceeds x (QuantumZipper.CA.Koebe.koebeCovConst / (1 / (4 * u) * x)) (X ω)} ≤
        ENNReal.ofReal b) :
    (chordal K w).real (N9_2.approaches x (1 / (4 * u))) ≤ b := by
  refine real_chordal_le_of_runs hK hw.1 (measurableSet_approaches _ _) hb fun e X hR => ?_
  refine le_trans (measure_mono_ae ?_) (h e X hR)
  have hh0 : (0 : ℝ) < 1 / (4 * u) := by
    have : (0 : ℝ) < u := by linarith
    positivity
  have hh1 : 1 / (4 * u) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  filter_upwards [N9_2Flow.ae_driver hR] with ω hd hω
  exact hcut (X ω) hd.1 hd.2.1 hd.2.2 hx hh0 hh1 hω

/-- **`CapPower` from the stage tail** (IG.tex 4136-4140 with the Koebe step of 9.2). -/
theorem capPower_of_stage_tail (hcut : KoebeCut) {k B r m a C' : ℝ} (hk : ordinary k)
    (ha : 0 < a) (hC' : 0 < C')
    (h : ∀ w : Word, w.ready → (∀ z, 0 ≤ z → w.cum .left z ≤ B) → ∀ x : ℝ, 0 < x →
      (∀ z ∈ Ico 0 (2 * x), r ≤ w.cum .right z) → (∀ z, 2 * x ≤ z → m ≤ w.cum .right z) →
      ∀ u : ℝ, 2 < u → ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
        e.law {ω | QExceeds x (QuantumZipper.CA.Koebe.koebeCovConst / (1 / (4 * u) * x))
          (X ω)} ≤ ENNReal.ofReal (C' * u ^ (-a))) :
    N9_2.CapPower k B r m a (C' * 4 ^ a) :=
  capPower_of_tail ha hC' fun w hw hL x hx hr hm u hu =>
    real_approaches_le hcut hk.1 hw hx hu
      (mul_nonneg hC'.le (Real.rpow_nonneg (by linarith) _)) (h w hw hL x hx hr hm u hu)

end IGBlueprint.Lib.N10_1
