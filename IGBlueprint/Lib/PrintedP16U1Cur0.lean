import IGBlueprint.Lib.N21_3FinLim

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # The curve filtration

What the separator chain needs from a coupling which has the Markov property at times of the
curve: a filtration, the law of the field given it at each time, and the two phases of the ray
read from it. -/

namespace IGBlueprint.Lib.N21_3U

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {p : Seed} {J : Measure (PlanePair p)}

/-- The information of the stopped curves up to time `t`. -/
def curFilt (p : Seed) (J : Measure (PlanePair p)) :
    Filtration ℝ (inferInstance : MeasurableSpace (PlanePair p)) where
  seq t := ⨆ s : Iic t, readSigma J fun x : PlanePair p => x.1.prefixTo s
  mono' _ _ h := iSup_le fun u =>
    le_iSup_of_le (⟨u.1, u.2.trans h⟩ : Iic _) le_rfl
  le' _ := iSup_le fun _ => readSigma_le J _

/-- `curFilt` from the time `S`. -/
def curFrom (p : Seed) (J : Measure (PlanePair p)) (S : ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (PlanePair p)) where
  seq t := curFilt p J (S + t)
  mono' _ _ h := (curFilt p J).mono (add_le_add_right (NNReal.coe_le_coe.2 h) S)
  le' _ := (curFilt p J).le _

theorem read_le_curFilt {s t : ℝ} (h : s ≤ t) :
    (readSigma J fun x : PlanePair p => x.1.prefixTo s) ≤ curFilt p J t :=
  le_iSup (fun u : Iic t => readSigma J fun x : PlanePair p => x.1.prefixTo u) ⟨s, h⟩

/-- The Markov property at deterministic times of the curve, with the two phases read. -/
def CurveMarkov (p : Seed) (J : Measure (PlanePair p)) : Prop :=
  IsProbabilityMeasure J ∧ IsWPField (J.map Prod.snd) ∧ (∀ᵐ x ∂J, x.1.admissible) ∧
  (∀ t : ℝ, ∃ M : PlanePair p → PlaneField,
    (∀ᵐ x ∂J, x.1.hasBanks p t ∧
      ∃ n : ℤ, Represents (M x) (x.1.outside t) (fun z => x.1.mean p t z + n * p.r)) ∧
    ModGreenGiven J (curFilt p J t) Prod.snd M (fun x => x.1.outside t)) ∧
  ∀ s t : ℝ, s ≤ t →
    Measurable[curFilt p J t] fun x : PlanePair p => (cis (rU s x.1), cis (rX s x.1))

theorem ae_goodRay (hJ : CurveMarkov p J) : ∀ᵐ x ∂J, goodRay x.1 :=
  hJ.2.2.1.mono fun _ h => goodRay_of_admissible h

theorem measurable_read (hJ : CurveMarkov p J) {s t : ℝ} (hst : s ≤ t) :
    Measurable[curFilt p J t] fun x : PlanePair p => (cis (rU s x.1), cis (rX s x.1)) :=
  hJ.2.2.2.2 s t hst

end IGBlueprint.Lib.N21_3U
