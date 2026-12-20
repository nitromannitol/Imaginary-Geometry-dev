import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N21_3Lim
import IGBlueprint.Lib.N4_5L

/-! Conditional characters given the entire increasing family of ray records. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N21_3

variable {p : Seed}

def recordSteps (J : Measure (PlanePair p)) :
    Filtration ℕ (inferInstance : MeasurableSpace (PlanePair p)) where
  seq n := recFilt J p.ρ n
  mono' _ _ h := (recFilt J p.ρ).mono (by exact_mod_cast h)
  le' n := (recFilt J p.ρ).le n

def recordChar (J : Measure (PlanePair p)) (φ : PlaneTest) : PlanePair p → ℂ :=
  J[fun x : PlanePair p => x.2.character φ | ⨆ n, recordSteps J n]

theorem exists_record_limit {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) :
    ∃ M : ℕ → PlanePair p → PlaneField, ∀ φ : PlaneTest, resonant p.r φ →
      ∀ᵐ x ∂J, Tendsto (fun m : ℕ => charGaussian (M m x φ)
        (greenCov (x.1.outside m) φ φ)) atTop (𝓝 (recordChar J φ x)) := by
  have := hJ.1
  obtain ⟨M,hM,hV⟩ := exists_charMart J hJ
  refine ⟨fun m => M m,fun φ hφ => ?_⟩
  have hi := integrable_character_of_modGreenGiven (hM 0).2 hφ
  have he := ae_all_iff.2 fun n : ℕ => (hV φ hφ).2 n
  filter_upwards [N4_5L.tendsto_condExp_complex (recordSteps J) hi,he] with x hx h
  exact hx.congr fun n => h n

end IGBlueprint.Lib.N24_4
