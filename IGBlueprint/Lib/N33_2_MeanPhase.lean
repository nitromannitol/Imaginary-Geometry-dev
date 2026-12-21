import IGBlueprint.S33VisitsData

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 29: a mean is read from the phases of its scaled characters. -/

namespace IGBlueprint.Lib.N33_2

theorem MeanPhase {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (G : MeasurableSpace Ω) (B : Set Ω) (m : Ω → ℝ) (X : ℕ → Ω → ℂ)
    (hx : ∀ n, Measurable[G] (X n))
    (he : ∀ᵐ x ∂P, x ∈ B → ∀ n : ℕ, ∃ a : ℝ, 0 < a ∧
      X n x = cis (m x / ((n : ℝ)+1)) * (a : ℂ)) :
    ∃ f : Ω → ℝ, Measurable[G] f ∧ ∀ᵐ x ∂P, x ∈ B → f x = m x := by
  refine ⟨fun x => limUnder atTop (fun n : ℕ => ((n:ℝ)+1) * (X n x).arg), ?_, ?_⟩
  · have h : ∀ n : ℕ, StronglyMeasurable[G] fun x => ((n:ℝ)+1) * (X n x).arg := fun n => by
      have : Measurable[G] fun x => ((n:ℝ)+1) * (X n x).arg :=
        (Complex.measurable_arg.comp (hx n)).const_mul _
      exact this.stronglyMeasurable
    exact (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) x => ((n:ℝ)+1) * (X n x).arg) h).measurable
  · filter_upwards [he] with x hx' hB
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (|m x| / Real.pi)
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨a, ha, hX⟩ := hx' hB n
    have hn1 : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hsmall : |m x / ((n:ℝ)+1)| < Real.pi := by
      rw [abs_div, abs_of_pos hn1, div_lt_iff₀ hn1]
      rw [div_lt_iff₀ Real.pi_pos] at hN
      have : (N:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    have hmem : m x / ((n:ℝ)+1) ∈ Ioc (-Real.pi) Real.pi :=
      ⟨(abs_lt.1 hsmall).1, (abs_lt.1 hsmall).2.le⟩
    have harg : (X n x).arg = m x / ((n:ℝ)+1) := by
      have : X n x = (a:ℂ) * (Complex.cos ((m x / ((n:ℝ)+1) : ℝ) : ℂ) +
          Complex.sin ((m x / ((n:ℝ)+1) : ℝ) : ℂ) * Complex.I) := by
        rw [hX, cis, Complex.exp_mul_I, mul_comm]
      rw [this, Complex.arg_mul_cos_add_sin_mul_I ha hmem]
    rw [harg]
    field_simp

end IGBlueprint.Lib.N33_2
