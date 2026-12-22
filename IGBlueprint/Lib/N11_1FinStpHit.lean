import IGBlueprint.Lib.N11_1FinStpBase
import InteractingSLE.Spec.Supplement.LPTrace
import InteractingSLE.Spec.Sec7.ContinuityProb2Restart

/-! # Node 11.1, `Step`: the first landing on the record of the stop

* `eta_eq`: stages with the same driver have the same curve.
* `meas_at`: the event of a landing is measurable.
* `tau_eq`: the landing time is the stopping time of `Stopped`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpHit

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinStpDefs IGBlueprint.Lib.N11_1FinOne
open IGBlueprint.Lib.N11_1FinStpBase

variable {k : ℝ} {s : Twin} {t : Bool} {a b : Stage}

theorem eta_eq (ha : a ∈ N4_6Gen.Gen) (hb : b ∈ N4_6Gen.Gen) {τ : ℝ≥0} (h : SameTo τ a b)
    (hτa : (τ : ℝ≥0∞) ≤ a.life) (hτb : (τ : ℝ≥0∞) ≤ b.life) {u : ℝ≥0} (hu : u ≤ τ) : a.η u = b.η u := by
  have h1 := ha.2.1.mono_horizon hτa
  have h2 := InteractingSLE.Sec7.IsGeneratingTrace.congr_lt (w := a.W) (hb.2.1.mono_horizon hτb)
    fun v hv => h v (by exact_mod_cast hv.le)
  exact h1.eq_of_le h2 ha.1.1.1.continuousOn ha.1.2.1 (by exact_mod_cast hu)

theorem meas_at {Ω : Type} [MeasurableSpace Ω] {X : Ω → Stage} (hX : Measurable X) {T : Ω → ℝ≥0}
    (hT : Measurable T) {S : Set ℂ} (hS : MeasurableSet S) :
    MeasurableSet {ω | Continuous (X ω).η ∧ (T ω : ℝ≥0∞) < (X ω).life ∧ (X ω).η (T ω) ∈ S} := by
  obtain ⟨-, -, hl, -, he, hc⟩ := N4_6.measurable_stage_parts
  have h1 : MeasurableSet {ω | Continuous (X ω).η} := by
    have := (hc.comp hX) (measurableSet_singleton true)
    convert this using 1
    ext ω
    simp
  have h2 : MeasurableSet {ω | (T ω : ℝ≥0∞) < (X ω).life} :=
    measurableSet_lt hT.coe_nnreal_ennreal (hl.comp hX)
  classical
  let u : ℝ≥0 → Ω → ℂ := fun r ω => if Continuous (X ω).η then (X ω).η r else 0
  have h3 : Measurable (Function.uncurry u) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun r => ?_
    · by_cases hh : Continuous (X ω).η
      · simp only [u, hh, ite_true]
      · simp only [u, hh, ite_false, continuous_const]
    · exact Measurable.ite h1 ((measurable_pi_apply r).comp (he.comp hX)) measurable_const
  have h4 : MeasurableSet {ω | u (T ω) ω ∈ S} := (h3.comp (hT.prodMk measurable_id)) hS
  convert (h1.inter h2).inter h4 using 1
  ext ω
  constructor
  · rintro ⟨h5, h6, h7⟩
    exact ⟨⟨h5, h6⟩, by simpa only [u, mem_ofPred_eq, h5, ite_true] using h7⟩
  · rintro ⟨⟨h5, h6⟩, h7⟩
    exact ⟨h5, h6, by simpa only [u, mem_ofPred_eq, show Continuous (X ω).η from h5, ite_true] using h7⟩

theorem first_hit {F : Set ℂ} (hF : IsClosed F) (hc : Continuous a.η) (h0 : a.η 0 ∉ F) {T : ℝ≥0}
    (hT : a.η T ∈ F) : ∃ τ ≤ T, 0 < τ ∧ a.η τ ∈ F ∧ ∀ u < τ, a.η u ∉ F := by
  have h1 : IsClosed {u : ℝ≥0 | a.η u ∈ F} := hF.preimage hc
  have h2 := h1.csInf_mem ⟨T, hT⟩ (OrderBot.bddBelow _)
  refine ⟨sInf {u : ℝ≥0 | a.η u ∈ F}, csInf_le (OrderBot.bddBelow _) (show T ∈ {u : ℝ≥0 | a.η u ∈ F} from hT), ?_, h2, fun u hu hh =>
    absurd (csInf_le (OrderBot.bddBelow _) (show u ∈ {u : ℝ≥0 | a.η u ∈ F} from hh)) (not_le.2 hu)⟩
  refine pos_iff_ne_zero.2 fun hh => h0 ?_
  rw [← hh]
  exact h2

/-- The closed set of the first phase. -/
theorem exists_closed (h : s.Ok k) (t : Bool) : ∃ F : Set ℂ, IsClosed F ∧
    ∀ z : ℂ, 0 ≤ z.im → (z ∈ F ↔ z ∉ s.E t '' (first s).dom) := by
  obtain ⟨O, hO, hO'⟩ := exists_open (first_ok h) t
  exact ⟨Oᶜ, hO.isClosed_compl, fun z hz => not_congr (hO' z hz)⟩

section Stop

variable {w : Word} {F : Set ℂ} (h : s.Ok k) (hF : ∀ z : ℂ, 0 ≤ z.im → (z ∈ F ↔ z ∉ s.E t '' (first s).dom))
include h hF

theorem zero_notMem (ha : Nice k w a) : a.η 0 ∉ F := by
  rw [hF _ (ha.im 0), not_not, ha.zero]
  exact ⟨0, zero_mem (first_ok h), E_zero h⟩

/-- A landing is the first hit of the closed set. -/
theorem lands_first (ha : Nice k w a) {τ : ℝ≥0} {x : ℝ} (hl : Lands s t a τ x) :
    a.η τ ∈ F ∧ ∀ u < τ, a.η u ∉ F := by
  obtain ⟨-, h2, h3⟩ := hl.hits h
  exact ⟨(hF _ (ha.im τ)).2 h2, fun u hu hh => (hF _ (ha.im u)).1 hh (h3 u hu)⟩

theorem tau_eq (ha : Nice k w a) {τ T : ℝ≥0} {x : ℝ} (hl : Lands s t a τ x) (hT : a.η T ∈ F)
    (hT' : ∀ u < T, a.η u ∉ F) : τ = T := by
  obtain ⟨h1, h2⟩ := lands_first h hF ha hl
  rcases lt_trichotomy τ T with hh | hh | hh
  · exact absurd h1 (hT' τ hh)
  · exact hh
  · exact absurd hT (h2 T hh)

end Stop

/-- The histories. -/
theorem sameTo_iff (ha : Continuous a.W) (hb : Continuous b.W) {τ : ℝ≥0} :
    SameTo τ a b ↔ ∀ n, a.W (min (N4_6.tq n) τ) = b.W (min (N4_6.tq n) τ) := by
  refine ⟨fun h n => h _ (min_le_right _ _), fun h u hu => ?_⟩
  have := congrFun (N4_6.eq_of_dense (ha.comp (continuous_id.min continuous_const))
    (hb.comp (continuous_id.min continuous_const)) h) u
  simpa [min_eq_left hu] using this

theorem SameTo.symm {τ : ℝ≥0} (h : SameTo τ a b) : SameTo τ b a := fun u hu => (h u hu).symm

end IGBlueprint.Lib.N11_1FinStpHit
