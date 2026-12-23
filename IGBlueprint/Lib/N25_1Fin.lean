import IGBlueprint.Lib.N25_1FinAsm
import IGBlueprint.S21Entrance

/-!
# Node 25.1: field germ of a labelled union

`n25_1_general_of`: the statement of node 25.1 for every admissible seed (the conical case), from
the frozen statement of node 22.1. `n25_1_of`: the frozen statement of node 25.1. Node 21.2 is used
through its sealed proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_1Fin

/-- **Node 25.1 for a general seed**, from node 22.1. -/
theorem n25_1_general_of
    (h22_1 : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m →
      (∀ V, exitWindow V U →
        let J := exitJoint p m V U
        (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
        (∀ τ, exitStop V J τ → posterior J τ) ∧
        ∀ O, exitWindow O U → insideCompactly V O →
          HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧
            (PlaneGraph p → ExitGraph p m V O U)) ∧
      (∃ V, Exhausts U V) ∧
      (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
      (PlaneGraph p → ProperGraph p U m))
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (b : Background) (p : Seed) (hp : p.good) (hq : p.q < 4) (P : Measure Ω) (n l : ℕ)
    (z : Fin n → ℂ) (θ : Fin n → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin n → Ray) (s : Ω → Schedule n l)
    (hf : RayFamily b p P z θ h γ) (ha : Schedule.adapted b.U z P γ s .all) :
    ∀ d : Disclosure, SurveyKernel b P h z γ s d := by
  intro d
  have _ := hq
  have : IsProbabilityMeasure P := hf.2.1
  have hh : AEMeasurable h P := hf.2.2.1.1
  exact survey_congr hh.ae_eq_mk (survey_of (fun p hp => IGBlueprint.n21_2 p hp) h22_1 hp
    (family_congr hf hh.ae_eq_mk) hh.measurable_mk ha d)

/-- **Node 25.1**, from node 22.1. -/
theorem n25_1_of
    (h22_1 : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m →
      (∀ V, exitWindow V U →
        let J := exitJoint p m V U
        (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
        (∀ τ, exitStop V J τ → posterior J τ) ∧
        ∀ O, exitWindow O U → insideCompactly V O →
          HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧
            (PlaneGraph p → ExitGraph p m V O U)) ∧
      (∃ V, Exhausts U V) ∧
      (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
      (PlaneGraph p → ProperGraph p U m))
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (b : Background) (k : ℝ) (P : Measure Ω) (n l : ℕ)
    (z : Fin n → ℂ) (θ : Fin n → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin n → Ray) (s : Ω → Schedule n l)
    (hf : OrdinaryFamily b k P z θ h γ) (ha : Schedule.adapted b.U z P γ s .all) :
    ∀ d : Disclosure, SurveyKernel b P h z γ s d := by
  obtain ⟨⟨hk0, hk4⟩, hf⟩ := hf
  refine n25_1_general_of h22_1 b (.flow k 0 0) ⟨hk0, ?_⟩ hk4 P n l z θ h γ s hf ha
  show (-2 : ℝ) < 2 - k + fullTurn * 0 / lam k
  rw [mul_zero, zero_div, add_zero]
  linarith

end IGBlueprint.Lib.N25_1Fin
