import Mathlib

/-!
# Reading the point from a point mass, measurably (lemmas for `S03A11`)
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace MoT.S03A11

/-- There is a measurable map which reads the point `y` from every probability measure carried by
`{y}`. -/
theorem exists_pick (F : Type*) [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F] :
    ∃ pick : Measure F → F, Measurable pick ∧
      ∀ (ν : Measure F) [IsProbabilityMeasure ν] (y : F), (∀ᵐ z ∂ν, z = y) → pick ν = y := by
  have he := measurableEmbedding_embeddingReal F
  obtain ⟨ψ, hψ, hψe⟩ := he.exists_measurable_extend (measurable_id (α := F)) (fun _ => inferInstance)
  refine ⟨fun ν => ψ (Real.log (∫⁻ z, ENNReal.ofReal (Real.exp (embeddingReal F z)) ∂ν).toReal),
    ?_, fun ν _ y hy => ?_⟩
  · exact hψ.comp (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      (Measure.measurable_lintegral
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp he.measurable)))))
  · have h1 : ∫⁻ z, ENNReal.ofReal (Real.exp (embeddingReal F z)) ∂ν
        = ENNReal.ofReal (Real.exp (embeddingReal F y)) := by
      rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (Real.exp (embeddingReal F y)))
        (hy.mono fun z hz => by simp only [hz])]
      simp
    simp only [h1, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    exact congrFun hψe y

/-- If two independent draws from `ν` agree, `ν` is carried by one point. -/
theorem exists_point {F : Type*} [MeasurableSpace F] [StandardBorelSpace F] (ν : Measure F)
    [IsProbabilityMeasure ν] (h : ∀ᵐ p ∂(ν.prod ν), p.1 = p.2) : ∃ y, ∀ᵐ z ∂ν, z = y := by
  obtain ⟨y, hy⟩ := (Measure.ae_ae_of_ae_prod h).exists
  exact ⟨y, hy.mono fun z hz => hz.symm⟩

end MoT.S03A11
