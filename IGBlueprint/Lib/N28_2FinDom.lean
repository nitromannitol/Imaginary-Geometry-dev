import Mathlib

/-!
# Node 28.2: from exact couplings to dominated ones

`ae_of_couplings`: a statement which holds almost surely under every coupling of two laws holds
almost surely under every joint law whose marginals are only absolutely continuous.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2Fin

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- A small joint law with dominated marginals is part of a coupling. -/
theorem exists_coupling (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (R : Measure (X × Y)) (h1 : R.map Prod.fst ≤ μ)
    (h2 : R.map Prod.snd ≤ ν) (hr : R univ < 1) :
    ∃ Q : Measure (X × Y), IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν ∧
      R ≤ Q := by
  have : IsFiniteMeasure R := ⟨hr.trans ENNReal.one_lt_top⟩
  have m1 : R.map Prod.fst univ = R univ := by
    rw [Measure.map_apply measurable_fst .univ, preimage_univ]
  have m2 : R.map Prod.snd univ = R univ := by
    rw [Measure.map_apply measurable_snd .univ, preimage_univ]
  set A := μ - R.map Prod.fst with hA
  set B := ν - R.map Prod.snd with hB
  have hA1 : A + R.map Prod.fst = μ := Measure.sub_add_cancel_of_le h1
  have hB1 : B + R.map Prod.snd = ν := Measure.sub_add_cancel_of_le h2
  have hAu : A univ = 1 - R univ := by
    rw [hA, Measure.sub_apply .univ h1, measure_univ, m1]
  have hBu : B univ = 1 - R univ := by
    rw [hB, Measure.sub_apply .univ h2, measure_univ, m2]
  have hc0 : 1 - R univ ≠ 0 := (tsub_pos_of_lt hr).ne'
  have hct : 1 - R univ ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  set c := (1 - R univ)⁻¹ with hc
  have hcc : c * (1 - R univ) = 1 := ENNReal.inv_mul_cancel hc0 hct
  have : IsFiniteMeasure A := ⟨by rw [hAu]; exact hct.lt_top⟩
  have : IsFiniteMeasure B := ⟨by rw [hBu]; exact hct.lt_top⟩
  refine ⟨R + c • A.prod B, ?_, ?_, ?_, Measure.le_add_right le_rfl⟩
  · refine ⟨?_⟩
    rw [Measure.add_apply, Measure.smul_apply, ← univ_prod_univ, Measure.prod_prod, hAu, hBu,
      smul_eq_mul, ← mul_assoc, hcc, one_mul, univ_prod_univ]
    exact add_tsub_cancel_of_le hr.le
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_fst_prod, hBu, smul_smul, hcc, one_smul, add_comm]
    · exact hA1
    · exact measurable_fst.aemeasurable
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_snd_prod, hAu, smul_smul, hcc, one_smul, add_comm]
    · exact hB1
    · exact measurable_snd.aemeasurable

/-- **Dominated marginals suffice.** -/
theorem ae_of_couplings (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (J : Measure (X × Y)) [IsFiniteMeasure J]
    (h1 : J.map Prod.fst ≪ μ) (h2 : J.map Prod.snd ≪ ν) {p : X × Y → Prop}
    (hp : ∀ Q : Measure (X × Y), IsProbabilityMeasure Q → Q.map Prod.fst = μ →
      Q.map Prod.snd = ν → ∀ᵐ z ∂Q, p z) : ∀ᵐ z ∂J, p z := by
  set f := (J.map Prod.fst).rnDeriv μ with hf
  set g := (J.map Prod.snd).rnDeriv ν with hg
  have hfm : Measurable f := Measure.measurable_rnDeriv _ _
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  let S : ℕ → Set (X × Y) := fun n => {z | f z.1 ≤ n ∧ g z.2 ≤ n}
  have hS : ∀ n, MeasurableSet (S n) := fun n =>
    (measurableSet_le (hfm.comp measurable_fst) measurable_const).inter
      (measurableSet_le (hgm.comp measurable_snd) measurable_const)
  have hcov : ∀ᵐ z ∂J, ∃ n, z ∈ S n := by
    have a1 : ∀ᵐ z ∂J, f z.1 < ∞ := by
      have := h1.ae_le (Measure.rnDeriv_lt_top (J.map Prod.fst) μ)
      exact ae_of_ae_map measurable_fst.aemeasurable this
    have a2 : ∀ᵐ z ∂J, g z.2 < ∞ := by
      have := h2.ae_le (Measure.rnDeriv_lt_top (J.map Prod.snd) ν)
      exact ae_of_ae_map measurable_snd.aemeasurable this
    filter_upwards [a1, a2] with z z1 z2
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt z1.ne
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt z2.ne
    refine ⟨max n m, hn.le.trans (by exact_mod_cast le_max_left n m),
      hm.le.trans (by exact_mod_cast le_max_right n m)⟩
  have key : ∀ n, ∀ᵐ z ∂J.restrict (S n), p z := by
    intro n
    have b1 : (J.restrict (S n)).map Prod.fst ≤ (n : ℝ≥0∞) • μ := by
      refine Measure.le_iff.2 fun A hA => ?_
      rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
      calc J (Prod.fst ⁻¹' A ∩ S n) ≤ J (Prod.fst ⁻¹' (A ∩ {x | f x ≤ n})) :=
            measure_mono fun z hz => ⟨hz.1, hz.2.1⟩
        _ = (J.map Prod.fst) (A ∩ {x | f x ≤ n}) := (Measure.map_apply measurable_fst
            (hA.inter (measurableSet_le hfm measurable_const))).symm
        _ = ∫⁻ x in A ∩ {x | f x ≤ n}, f x ∂μ := (Measure.setLIntegral_rnDeriv h1 _).symm
        _ ≤ ∫⁻ x in A ∩ {x | f x ≤ n}, (n : ℝ≥0∞) ∂μ :=
            setLIntegral_mono measurable_const fun x hx => hx.2
        _ ≤ (n : ℝ≥0∞) * μ A := by
            rw [setLIntegral_const]; gcongr; exact inter_subset_left
        _ = ((n : ℝ≥0∞) • μ) A := by rw [Measure.smul_apply, smul_eq_mul]
    have b2 : (J.restrict (S n)).map Prod.snd ≤ (n : ℝ≥0∞) • ν := by
      refine Measure.le_iff.2 fun A hA => ?_
      rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]
      calc J (Prod.snd ⁻¹' A ∩ S n) ≤ J (Prod.snd ⁻¹' (A ∩ {x | g x ≤ n})) :=
            measure_mono fun z hz => ⟨hz.1, hz.2.2⟩
        _ = (J.map Prod.snd) (A ∩ {x | g x ≤ n}) := (Measure.map_apply measurable_snd
            (hA.inter (measurableSet_le hgm measurable_const))).symm
        _ = ∫⁻ x in A ∩ {x | g x ≤ n}, g x ∂ν := (Measure.setLIntegral_rnDeriv h2 _).symm
        _ ≤ ∫⁻ x in A ∩ {x | g x ≤ n}, (n : ℝ≥0∞) ∂ν :=
            setLIntegral_mono measurable_const fun x hx => hx.2
        _ ≤ (n : ℝ≥0∞) * ν A := by
            rw [setLIntegral_const]; gcongr; exact inter_subset_left
        _ = ((n : ℝ≥0∞) • ν) A := by rw [Measure.smul_apply, smul_eq_mul]
    set e : ℝ≥0∞ := ((n : ℝ≥0∞) + J univ + 1)⁻¹ with he
    have hJ : J univ ≠ ∞ := measure_ne_top _ _
    have he0 : e ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
    have hen : e * n ≤ 1 := by
      rw [he, mul_comm, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by rw [one_mul, add_assoc]; exact le_self_add)
    have hej : e * J univ < 1 := by
      rw [he, mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (.inl (by simp)) (.inl (by finiteness)),
        one_mul]
      calc J univ < J univ + 1 := ENNReal.lt_add_right hJ one_ne_zero
        _ ≤ (n : ℝ≥0∞) + J univ + 1 := by gcongr; exact le_add_self
    have scale : ∀ {Z : Type} [MeasurableSpace Z] (m l : Measure Z), m ≤ (n : ℝ≥0∞) • l →
        e • m ≤ l := fun m l hml => by
      refine Measure.le_iff.2 fun A hA => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      calc e * m A ≤ e * ((n : ℝ≥0∞) • l) A := by gcongr
        _ = (e * n) * l A := by rw [Measure.smul_apply, smul_eq_mul, mul_assoc]
        _ ≤ 1 * l A := by gcongr
        _ = l A := one_mul _
    obtain ⟨Q, q1, q2, q3, q4⟩ := exists_coupling μ ν (e • J.restrict (S n))
      (by rw [Measure.map_smul]; exacts [scale _ _ b1, measurable_fst.aemeasurable])
      (by rw [Measure.map_smul]; exacts [scale _ _ b2, measurable_snd.aemeasurable])
      (by
        rw [Measure.smul_apply, smul_eq_mul]
        refine lt_of_le_of_lt ?_ hej
        gcongr
        exact Measure.restrict_le_self)
    have h5 := ae_mono q4 (hp Q q1 q2 q3)
    exact (Measure.ae_ennreal_smul_measure_iff he0).1 h5
  have h6 : ∀ᵐ z ∂J, ∀ n, z ∈ S n → p z := ae_all_iff.2 fun n => (ae_restrict_iff' (hS n)).1 (key n)
  filter_upwards [hcov, h6] with z ⟨n, hn⟩ h7 using h7 n hn

end IGBlueprint.Lib.N28_2Fin
