import IGBlueprint.Lib.N39_3FinIso
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Node 39.3: the joint law of a field and a vector

`joint_ext`: the joint law of a random field and a random vector is determined by its characteristic function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib

variable {U : Window} {m : ℕ}

/-- All coordinates of a field and a vector. -/
def kap (p : Fld U × EuclideanSpace ℝ (Fin m)) : Test U ⊕ Fin m → ℝ := Sum.elim (fun φ => p.1 φ) fun i => p.2 i

theorem measurable_kap : Measurable (kap (U := U) (m := m)) := by
  refine measurable_pi_iff.2 ?_
  rintro (φ | i)
  · exact (N25_2.measurable_eval φ).comp measurable_fst
  · exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin m → ℝ))).comp measurable_snd

theorem kap_gen {S : Set (Fld U × EuclideanSpace ℝ (Fin m))} (hS : MeasurableSet S) :
    ∃ S', MeasurableSet S' ∧ kap ⁻¹' S' = S := by
  let M : MeasurableSpace (Fld U × EuclideanSpace ℝ (Fin m)) := MeasurableSpace.comap kap inferInstance
  have hk : @Measurable _ _ M _ (kap (U := U) (m := m)) := comap_measurable _
  have h1 : @Measurable _ _ M _ (fun p : Fld U × EuclideanSpace ℝ (Fin m) => p.1) :=
    (@N25_2.measurable_fld_iff U _ M _).2 fun φ => (measurable_pi_apply (Sum.inl φ)).comp hk
  have h2 : @Measurable _ _ M _ (fun p : Fld U × EuclideanSpace ℝ (Fin m) => p.2) := by
    have h3 : @Measurable _ _ M _ (fun p : Fld U × EuclideanSpace ℝ (Fin m) => WithLp.ofLp p.2) :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply (Sum.inr i)).comp hk
    exact (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp h3
  exact (h1.prodMk h2) hS

/-- A finite combination of coordinates is a pairing. -/
theorem comb_eq (I : Finset (Test U ⊕ Fin m)) (c : I → ℝ) : ∃ (φ : Test U) (t : EuclideanSpace ℝ (Fin m)),
    ∀ p : Fld U × EuclideanSpace ℝ (Fin m), ∑ i, c i * kap p i = p.1 φ + ⟪t, p.2⟫ := by
  classical
  have h : ∀ T : Finset I, ∃ (φ : Test U) (t : EuclideanSpace ℝ (Fin m)),
      ∀ p : Fld U × EuclideanSpace ℝ (Fin m), ∑ i ∈ T, c i * kap p i = p.1 φ + ⟪t, p.2⟫ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, 0, fun p => by simp⟩
    | insert a T ha ih =>
      obtain ⟨φ, t, h1⟩ := ih
      obtain ⟨φ' | i, ha'⟩ := a
      · refine ⟨c ⟨_, ha'⟩ • φ' + φ, t, fun p => ?_⟩
        rw [Finset.sum_insert ha, h1, map_add, map_smul, smul_eq_mul, add_assoc]
        rfl
      · refine ⟨φ, c ⟨_, ha'⟩ • EuclideanSpace.single i 1 + t, fun p => ?_⟩
        rw [Finset.sum_insert ha, h1, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
        change c _ * p.2 i + _ = _
        simp
        ring
  obtain ⟨φ, t, h1⟩ := h Finset.univ
  exact ⟨φ, t, h1⟩

/-- **The joint law is determined by the characteristic function.** -/
theorem joint_ext {μ ν : Measure (Fld U × EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (φ : Test U) (t : EuclideanSpace ℝ (Fin m)), ∫ p, cis (p.1 φ + ⟪t, p.2⟫) ∂μ = ∫ p, cis (p.1 φ + ⟪t, p.2⟫) ∂ν) : μ = ν := by
  classical
  have h1 : μ.map kap = ν.map kap := by
    have hp1 : IsProbabilityMeasure (μ.map kap) := (Measure.isProbabilityMeasure_map_iff measurable_kap.aemeasurable).2 inferInstance
    have hp2 : IsProbabilityMeasure (ν.map kap) := (Measure.isProbabilityMeasure_map_iff measurable_kap.aemeasurable).2 inferInstance
    refine IsProjectiveLimit.unique (P := fun I : Finset (Test U ⊕ Fin m) => (ν.map kap).map I.restrict) (fun I => ?_) fun I => rfl
    have hr := Finset.measurable_restrict (X := fun _ : Test U ⊕ Fin m => ℝ) I
    have hp3 : IsProbabilityMeasure ((μ.map kap).map I.restrict) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
    have hp4 : IsProbabilityMeasure ((ν.map kap).map I.restrict) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    obtain ⟨φ, t, h2⟩ := comb_eq I fun i => L (Pi.single i 1)
    have hL : ∀ y : I → ℝ, L y = ∑ i, L (Pi.single i 1) * y i := fun y => by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Pi.single i (y i) = y i • (Pi.single i 1 : I → ℝ) by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul,
        smul_eq_mul, mul_comm]
    have h3 : ∀ ρ : Measure (Fld U × EuclideanSpace ℝ (Fin m)), charFunDual ((ρ.map kap).map I.restrict) L =
        ∫ p, cis (p.1 φ + ⟪t, p.2⟫) ∂ρ := fun ρ => by
      rw [Measure.map_map hr measurable_kap, charFunDual_apply, integral_map (hr.comp measurable_kap).aemeasurable]
      · refine integral_congr_ae (.of_forall fun p => ?_)
        change Complex.exp ((L (I.restrict (kap p)) : ℂ) * Complex.I) = _
        rw [hL]
        exact congrArg cis (h2 p)
      · exact (by fun_prop : Continuous fun y : I → ℝ => Complex.exp ((L y : ℂ) * Complex.I)).aestronglyMeasurable
    rw [h3, h3, h]
  ext S hS
  obtain ⟨S', hS', rfl⟩ := kap_gen hS
  rw [← Measure.map_apply measurable_kap hS', ← Measure.map_apply measurable_kap hS', h1]

end IGBlueprint.Lib.N39_3Fin
