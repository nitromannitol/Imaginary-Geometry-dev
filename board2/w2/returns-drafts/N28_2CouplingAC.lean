import IGBlueprint.Lib.N28_2CouplingCompletion
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A bounded density restriction is dominated by the corresponding
multiple of the exact reference law. -/
theorem restrict_density_le {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) (c : ℝ≥0∞) :
    μ.restrict {x | μ.rnDeriv ν x ≤ c} ≤ c • ν := by
  let S := {x | μ.rnDeriv ν x ≤ c}
  have hS : MeasurableSet S := measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const
  change μ.restrict S ≤ c • ν
  calc
    μ.restrict S = (ν.restrict S).withDensity (μ.rnDeriv ν) :=
      (congrArg (fun M : Measure X => M.restrict S) (Measure.withDensity_rnDeriv_eq μ ν h).symm).trans
        (restrict_withDensity hS _)
    (ν.restrict S).withDensity (μ.rnDeriv ν) ≤
        (ν.restrict S).withDensity (fun _ => c) :=
      withDensity_mono ((ae_restrict_mem hS).mono fun x hx => hx)
    _ = c • ν.restrict S := withDensity_const _
    _ ≤ c • ν := by gcongr <;> exact Measure.restrict_le_self

/-- A property holding under every coupling with the two exact
probability marginals also holds under any joint experiment with
absolutely continuous marginals. The property need only be an AE
predicate, so no measurability of the contact quantifiers is needed. -/
theorem ae_of_all_couplings {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Measure (X × Y)} [IsFiniteMeasure P] {E : X × Y → Prop}
    (hμ : P.map Prod.fst ≪ μ) (hν : P.map Prod.snd ≪ ν)
    (hE : ∀ Q : Measure (X × Y), IsProbabilityMeasure Q →
      Q.map Prod.fst = μ → Q.map Prod.snd = ν → ∀ᵐ x ∂Q, E x) :
    ∀ᵐ x ∂P, E x := by
  let a := (P.map Prod.fst).rnDeriv μ
  let b := (P.map Prod.snd).rnDeriv ν
  let c (n : ℕ) : ℝ≥0∞ := n+1
  let S (n : ℕ) := {x : X × Y | a x.1 ≤ c n ∧ b x.2 ≤ c n}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le ((Measure.measurable_rnDeriv _ _).comp measurable_fst) measurable_const).inter
      (measurableSet_le ((Measure.measurable_rnDeriv _ _).comp measurable_snd) measurable_const)
  have hc (n : ℕ) : c n ≠ 0 := by dsimp [c]; positivity
  have hct (n : ℕ) : c n ≠ ∞ := by dsimp [c]; simp
  have hEach (n : ℕ) : ∀ᵐ x ∂P, x ∈ S n → E x := by
    let L := (c n)⁻¹ • P.restrict (S n)
    haveI : IsFiniteMeasure L := by
      dsimp [L]
      exact (P.restrict (S n)).smul_finite (ENNReal.inv_ne_top.2 (hc n))
    have hlμ : L.map Prod.fst ≤ μ := by
      rw [Measure.map_smul _ measurable_fst.aemeasurable]
      have hle : (P.restrict (S n)).map Prod.fst ≤ (c n) • μ := calc
        _ ≤ (P.restrict (Prod.fst ⁻¹' {x | a x ≤ c n})).map Prod.fst :=
          Measure.map_mono (Measure.restrict_mono_set _ fun _ hx => hx.1) measurable_fst
        _ = (P.map Prod.fst).restrict {x | a x ≤ c n} := by
          rw [Measure.restrict_map measurable_fst (measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const)]
        _ ≤ _ := restrict_density_le hμ _
      calc
        _ ≤ (c n)⁻¹ • ((c n) • μ) := by gcongr
        _ = μ := by rw [← smul_assoc,smul_eq_mul,ENNReal.inv_mul_cancel (hc n) (hct n),one_smul]
    have hlν : L.map Prod.snd ≤ ν := by
      rw [Measure.map_smul _ measurable_snd.aemeasurable]
      have hle : (P.restrict (S n)).map Prod.snd ≤ (c n) • ν := calc
        _ ≤ (P.restrict (Prod.snd ⁻¹' {x | b x ≤ c n})).map Prod.snd :=
          Measure.map_mono (Measure.restrict_mono_set _ fun _ hx => hx.2) measurable_snd
        _ = (P.map Prod.snd).restrict {x | b x ≤ c n} := by
          rw [Measure.restrict_map measurable_snd (measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const)]
        _ ≤ _ := restrict_density_le hν _
      calc
        _ ≤ (c n)⁻¹ • ((c n) • ν) := by gcongr
        _ = ν := by rw [← smul_assoc,smul_eq_mul,ENNReal.inv_mul_cancel (hc n) (hct n),one_smul]
    obtain ⟨Q,hQ,hLQ,hQμ,hQν⟩ := complete_subcoupling μ ν L hlμ hlν
    have hL : ∀ᵐ x ∂L, E x := (ae_mono hLQ) (hE Q hQ hQμ hQν)
    exact (ae_restrict_iff' (hS n)).1
      ((ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (hct n))).1 hL)
  have ha : ∀ᵐ x ∂P, a x.1 < ∞ := ae_of_ae_map measurable_fst.aemeasurable
    (hμ.ae_le (Measure.rnDeriv_lt_top _ _))
  have hb : ∀ᵐ x ∂P, b x.2 < ∞ := ae_of_ae_map measurable_snd.aemeasurable
    (hν.ae_le (Measure.rnDeriv_lt_top _ _))
  filter_upwards [ae_all_iff.2 hEach,ha,hb] with x hx hax hbx
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (max_lt hax hbx).ne
  apply hx n
  exact ⟨(le_max_left _ _).trans (hn.le.trans (by simp [c])),
    (le_max_right _ _).trans (hn.le.trans (by simp [c]))⟩

end IGBlueprint.Lib.N28_2
