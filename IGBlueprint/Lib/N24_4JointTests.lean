import IGBlueprint.Lib.N24_4FiniteLaw
import IGBlueprint.Lib.N24_4Determine
import IGBlueprint.Lib.N20_2Mirror
import IGBlueprint.S21Entrance

/-! Ray rectangle indicators times field characters determine arbitrary
finite measures on pairs. No conditional law is required here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N24_4
open N21_2

def jointTests (p : Seed) : Set (PlanePair p → ℂ) :=
  {f | ∃ A : Set PlaneRay, MeasurableSet A ∧ ∃ φ : PlaneTest, resonant p.r φ ∧
    f = (Prod.fst ⁻¹' A).indicator (fun x => x.2.character φ)}

variable {p : Seed}

theorem joint_tests_bound (hp : p.good) (u) (hu : u ∈ jointTests p) :
    Measurable u ∧ ∀ x, ‖u x‖ ≤ 1 := by
  obtain ⟨A,hA,φ,hφ,rfl⟩ := hu
  exact ⟨((measurable_character (seed_r_pos hp) hφ).comp measurable_snd).indicator
    (measurable_fst hA),fun _ => (norm_indicator_le_norm_self _ _).trans (Lib.norm_cis _).le⟩

theorem joint_tests_conj (u) (hu : u ∈ jointTests p) :
    (fun x => conj (u x)) ∈ jointTests p := by
  obtain ⟨A,hA,φ,⟨n,hn⟩,rfl⟩ := hu
  refine ⟨A,hA,-φ,⟨-n,?_⟩,?_⟩
  · rw [mass_eq,map_neg,← mass_eq,mul_neg,hn,Int.cast_neg,mul_neg]
  · funext x
    by_cases h : x ∈ Prod.fst ⁻¹' A
    · rw [indicator_of_mem h,indicator_of_mem h]
      simp only [ModField.character,map_neg,N20_2.cis_neg_eq_conj]
    · rw [indicator_of_notMem h,indicator_of_notMem h,map_zero]

theorem joint_determines (hp : p.good) : determines (jointTests p) := by
  intro μ ν _ _ h
  have hr := seed_r_pos hp
  have rect (A : Set PlaneRay) (hA : MeasurableSet A) (B : Set (WPField p.r))
      (hB : MeasurableSet B) : μ (A ×ˢ B) = ν (A ×ˢ B) := by
    let C : Set (PlanePair p) := Prod.fst ⁻¹' A
    have he : (μ.restrict C).map Prod.snd = (ν.restrict C).map Prod.snd := by
      apply finite_law hr
      intro φ hφ
      have hm := (measurable_character hr hφ).stronglyMeasurable
      rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
        ← integral_indicator (measurable_fst hA),← integral_indicator (measurable_fst hA)]
      exact h _ ⟨A,hA,φ,hφ,rfl⟩
    have he' := congrArg (fun M : Measure (WPField p.r) => M B) he
    simp only [Measure.map_apply measurable_snd hB,Measure.restrict_apply (measurable_snd hB),
      inter_comm (Prod.snd ⁻¹' B)] at he'
    exact he'
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    exact rect A hA B hB
  · simpa using rect _ MeasurableSet.univ _ MeasurableSet.univ

end IGBlueprint.Lib.N24_4
