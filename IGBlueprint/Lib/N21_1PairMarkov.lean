import IGBlueprint.Lib.N21_1PairValidity
import IGBlueprint.Lib.N21_1

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew

/-- At any live cut of a valid path with valid rest, the inverse maps
and the trace compose on the closed disk for every later live time. -/
theorem radial_resume_of_valid {r : Radial} (hW : Continuous r.W) (hv : r.valid)
    {s : ℝ≥0} (hs : (s:ℝ≥0∞)<r.life) (hr : (r.rest s).valid) : r.resume s := by
  intro t ht
  have ht' : (t:ℝ≥0∞)<(r.rest s).life := by
    change (t:ℝ≥0∞)<r.life-s
    rw [ENNReal.coe_add,← add_tsub_cancel_of_le hs.le] at ht
    exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 ht
  have hcs : ContinuousOn (radialInv r.W s) (closure D) := (hv.2 s hs).1
  have hcr : ContinuousOn (radialInv (shiftW r.W s) t) (closure D) := (hr.2 t ht').1
  exact ⟨radialTip_add hW hcs hcr,fun v h => radialInv_add_closure hW hcs hcr h⟩

/-- Both the conditional probability and geometric restart conjuncts
for the exact frozen radial Markov statement. -/
theorem radialMarkov_all {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) : RadialMarkov q μ a := by
  by_cases hk : a.killed
  · exact radialMarkov_killed hq ha hk
  intro τ hτ
  refine ⟨?_,radialMarkov_given_all hq ha τ hτ⟩
  have hS : NullMeasurableSet {r : Radial | (τ r:ℝ≥0∞)<r.life} (radial q μ a) :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hτ.1) IGBlueprint.Lib.OneUnique.measurable_life.aemeasurable
  have hrest := ae_event_at_recordStop hq ha hk hτ (p := radialValidityEvent)
    (measurable_radialValidityEvent _) (fun b hb => ae_radialValidityEvent hq hb)
  filter_upwards [ae_restrict_of_ae (ae_radial_valid_all hq ha),ae_restrict_of_ae (ae_radial_live_cuts hq ha hk),
    hrest,ae_restrict_mem₀ hS] with r hvalid hc hcert hτr
  refine radial_resume_of_valid hc.1.1 hvalid.1 hτr (radialValidityEvent_valid ?_ hcert)
  exact ⟨hc.1.1.comp (continuous_const.add continuous_id),fun i => (hc.1.2 i).comp (continuous_const.add continuous_id)⟩

/-- The full first conjunct of the frozen 21.1 theorem, for arbitrary
ordered words. The separate disk-field coupling clause is independent. -/
theorem radial_clauses_all (q b C : ℝ) (hq : 0<q) :
    ∀ a : CircleWord,a.ordered →
      let μ := b/Real.sqrt q
      a.boundary q C ∧ (∃! ν,RadialLaw q μ a ν) ∧ RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a,r.valid ∧ (r.life=0 ↔ a.killed) := by
  intro a ha
  exact ⟨IGBlueprint.Lib.N21_1.boundary a q C,existsUnique_radialLaw_all hq ha,radialStrong_all hq a,
    radialMarkov_all hq ha,ae_radial_valid_all hq ha⟩

end IGBlueprint.Lib.N21_1Pair
