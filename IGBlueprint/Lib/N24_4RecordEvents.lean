import IGBlueprint.Lib.N24_4RecordLimit
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N21_3Chart

/-! Each record sigma field already contains all ambient null events. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N21_3

variable {p : Seed}

theorem full_at_zero (J : Measure (PlanePair p)) {A : Set (PlanePair p)} (ha : MeasurableSet A)
    (h : ∀ᵐ x ∂J, x ∈ A) : MeasurableSet[⨆ n, recordSteps J n] A :=
  le_iSup (fun n => recordSteps J n) 0 A
    (measurableSet_readSigma_of_ae J (fun x => x.1.record p.ρ (0 : ℕ)) ha h)

theorem event_by_version (J : Measure (PlanePair p)) {A B : Set (PlanePair p)}
    (ha : MeasurableSet A) (hb : MeasurableSet[⨆ n, recordSteps J n] B)
    (he : ∀ᵐ x ∂J, x ∈ A ↔ x ∈ B) : MeasurableSet[⨆ n, recordSteps J n] A := by
  have hb' : MeasurableSet B := (iSup_le (recordSteps J).le) B hb
  have h₁ := full_at_zero J (ha.diff hb').compl (he.mono fun x hx h => h.2 (hx.mp h.1))
  have h₂ := full_at_zero J (hb'.diff ha).compl (he.mono fun x hx h => h.2 (hx.mpr h.1))
  rw [show A = (B ∩ (B \ A)ᶜ) ∪ ((A \ B)ᶜ)ᶜ by ext; simp; tauto]
  exact (hb.inter h₂).union h₁.compl

theorem record_all_le (J : Measure (PlanePair p)) :
    (⨆ n, recordSteps J n) ≤ readSigma J Prod.fst := by
  refine iSup_le fun n => readSigma_mono J ?_
  have hm : Measurable (fun e : PlaneRay => e.record p.ρ n) := by
    have h := (measurable_recMap p.ρ n).comp
      ((measurable_const (a := (n : ℝ))).prodMk ((measurable_past n).prodMk
        (measurable_const (a := CircleWord.reciprocal 0 0 p.ρ))))
    have eq : (fun e : PlaneRay => e.record p.ρ n) = recMap p.ρ n ∘
        (fun e : PlaneRay => ((n : ℝ),e.past n,CircleWord.reciprocal 0 0 p.ρ)) :=
      funext fun e => record_eq e p.ρ (le_refl _)
    rw [eq]
    exact h
  exact observed_comp_le hm

end IGBlueprint.Lib.N24_4
