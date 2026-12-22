import IGBlueprint.Lib.N8_1FinCoup
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Node 8.3: coupling over a common part of two images

* `complete`: a partial coupling extends to a coupling, the remainders being independent.
* `fiber_coupling`: if the images of two probability measures under `T₁`, `T₂` are `ε`-close, there
  is a coupling with `T₁ x = T₂ y` outside probability `ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N8_3Fin

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem complete (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J₀ : Measure (X × Y)) (h1 : J₀.map Prod.fst ≤ μ) (h2 : J₀.map Prod.snd ≤ ν)
    {B : Set (X × Y)} (h0 : J₀ B = 0) :
    ∃ J : Measure (X × Y), J.map Prod.fst = μ ∧ J.map Prod.snd = ν ∧ J B ≤ 1 - J₀ univ := by
  set M := J₀.map Prod.fst with hM
  set N := J₀.map Prod.snd with hN
  have hMu : M univ = J₀ univ := by
    rw [hM, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hNu : N univ = J₀ univ := by
    rw [hN, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  have hMf : IsFiniteMeasure M := ⟨(h1 univ).trans_lt (measure_lt_top μ univ)⟩
  have hNf : IsFiniteMeasure N := ⟨(h2 univ).trans_lt (measure_lt_top ν univ)⟩
  set c : ℝ≥0∞ := 1 - J₀ univ with hc
  have hc1 : c ≠ ⊤ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hr1 : (μ - M) univ = c := by
    rw [Measure.sub_apply MeasurableSet.univ h1, measure_univ, hMu]
  have hr2 : (ν - N) univ = c := by
    rw [Measure.sub_apply MeasurableSet.univ h2, measure_univ, hNu]
  have hs1 : μ - M + M = μ := Measure.sub_add_cancel_of_le h1
  have hs2 : ν - N + N = ν := Measure.sub_add_cancel_of_le h2
  have hfin1 : IsFiniteMeasure (μ - M) := ⟨by rw [hr1]; exact hc1.lt_top⟩
  have hfin2 : IsFiniteMeasure (ν - N) := ⟨by rw [hr2]; exact hc1.lt_top⟩
  by_cases hc0 : c = 0
  · have e1 : μ - M = 0 := Measure.measure_univ_eq_zero.1 (by rw [hr1, hc0])
    have e2 : ν - N = 0 := Measure.measure_univ_eq_zero.1 (by rw [hr2, hc0])
    rw [e1, zero_add] at hs1
    rw [e2, zero_add] at hs2
    exact ⟨J₀, hs1, hs2, by rw [h0]; exact zero_le⟩
  · refine ⟨c⁻¹ • ((μ - M).prod (ν - N)) + J₀, ?_, ?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_fst, ← hM, Measure.map_smul, Measure.map_fst_prod, hr2,
        smul_smul, ENNReal.inv_mul_cancel hc0 hc1, one_smul, hs1]
      exact measurable_fst.aemeasurable
    · rw [Measure.map_add _ _ measurable_snd, ← hN, Measure.map_smul, Measure.map_snd_prod, hr1,
        smul_smul, ENNReal.inv_mul_cancel hc0 hc1, one_smul, hs2]
      exact measurable_snd.aemeasurable
    · rw [Measure.add_apply, h0, add_zero, Measure.smul_apply, smul_eq_mul]
      calc c⁻¹ * ((μ - M).prod (ν - N)) B ≤ c⁻¹ * ((μ - M).prod (ν - N)) univ := by
            gcongr; exact subset_univ _
        _ = c := by
            rw [← univ_prod_univ, Measure.prod_prod, hr1, hr2, ← mul_assoc,
              ENNReal.inv_mul_cancel hc0 hc1, one_mul]

theorem compProd_mono_left {W : Type} [MeasurableSpace W] {m m' : Measure Z} [SFinite m] [SFinite m']
    (h : m ≤ m') (κ : Kernel Z W) [IsSFiniteKernel κ] : m ⊗ₘ κ ≤ m' ⊗ₘ κ := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.compProd_apply hA, Measure.compProd_apply hA]
  exact lintegral_mono' h le_rfl

theorem fiber_coupling [StandardBorelSpace X] [StandardBorelSpace Y] (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T₁ : X → Z} {T₂ : Y → Z}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (hZ : MeasurableSet {p : Z × Z | p.1 = p.2})
    {ε : ℝ≥0∞} (h : ∀ A, MeasurableSet A → μ (T₁ ⁻¹' A) ≤ ν (T₂ ⁻¹' A) + ε) :
    ∃ J : Measure (X × Y), J.map Prod.fst = μ ∧ J.map Prod.snd = ν ∧
      J {p | T₁ p.1 ≠ T₂ p.2} ≤ ε := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hY : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have hP1 : IsProbabilityMeasure (μ.map T₁) := 
    (Measure.isProbabilityMeasure_map_iff hT₁.aemeasurable).2 inferInstance
  have hP2 : IsProbabilityMeasure (ν.map T₂) := 
    (Measure.isProbabilityMeasure_map_iff hT₂.aemeasurable).2 inferInstance
  obtain ⟨m, hm1, hm2, hm⟩ := N8_1Fin.common_part (μ.map T₁) (ν.map T₂) (E := univ)
    MeasurableSet.univ (ε := ε) fun A _ hA => by
      rw [Measure.map_apply hT₁ hA, Measure.map_apply hT₂ hA]
      exact h A hA
  rw [Measure.restrict_univ] at hm1 hm2
  rw [measure_univ] at hm
  have hmf : IsFiniteMeasure m := ⟨(hm1 univ).trans_lt (measure_lt_top _ univ)⟩
  set κ₁ : Kernel Z X := condDistrib id T₁ μ with hκ₁
  set κ₂ : Kernel Z Y := condDistrib id T₂ ν with hκ₂
  have e1 : (μ.map T₁) ⊗ₘ κ₁ = μ.map fun x => (T₁ x, x) :=
    compProd_map_condDistrib hT₁.aemeasurable measurable_id.aemeasurable
  have e2 : (ν.map T₂) ⊗ₘ κ₂ = ν.map fun y => (T₂ y, y) :=
    compProd_map_condDistrib hT₂.aemeasurable measurable_id.aemeasurable
  have hg1 : Measurable fun x => (T₁ x, x) := hT₁.prodMk measurable_id
  have hg2 : Measurable fun y => (T₂ y, y) := hT₂.prodMk measurable_id
  have le1 : m ⊗ₘ κ₁ ≤ μ.map fun x => (T₁ x, x) := by
    rw [← e1]
    exact compProd_mono_left hm1 κ₁
  have le2 : m ⊗ₘ κ₂ ≤ ν.map fun y => (T₂ y, y) := by
    rw [← e2]
    exact compProd_mono_left hm2 κ₂
  have hB1 : MeasurableSet {p : Z × X | T₁ p.2 ≠ p.1} :=
    (((hT₁.comp measurable_snd).prodMk measurable_fst) hZ).compl
  have hB2 : MeasurableSet {p : Z × Y | T₂ p.2 ≠ p.1} :=
    (((hT₂.comp measurable_snd).prodMk measurable_fst) hZ).compl
  have n1 : (m ⊗ₘ κ₁) {p : Z × X | T₁ p.2 ≠ p.1} = 0 := by
    refine le_antisymm ((le1 _).trans ?_) zero_le
    rw [Measure.map_apply hg1 hB1]
    simp
  have n2 : (m ⊗ₘ κ₂) {p : Z × Y | T₂ p.2 ≠ p.1} = 0 := by
    refine le_antisymm ((le2 _).trans ?_) zero_le
    rw [Measure.map_apply hg2 hB2]
    simp
  set J₁ : Measure (Z × X × Y) := m ⊗ₘ (κ₁ ×ₖ κ₂) with hJ₁
  have a1 : J₁.map (fun p => (p.1, p.2.1)) = m ⊗ₘ κ₁ := by
    ext A hA
    have hmm : Measurable fun p : Z × X × Y => (p.1, p.2.1) := by fun_prop
    rw [Measure.map_apply hmm hA, hJ₁, Measure.compProd_apply (hmm hA), Measure.compProd_apply hA]
    refine lintegral_congr fun z => ?_
    rw [Kernel.prod_apply]
    have : Prod.mk z ⁻¹' ((fun p : Z × X × Y => (p.1, p.2.1)) ⁻¹' A) = (Prod.mk z ⁻¹' A) ×ˢ univ := by
      ext p; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  have a2 : J₁.map (fun p => (p.1, p.2.2)) = m ⊗ₘ κ₂ := by
    ext A hA
    have hmm : Measurable fun p : Z × X × Y => (p.1, p.2.2) := by fun_prop
    rw [Measure.map_apply hmm hA, hJ₁, Measure.compProd_apply (hmm hA), Measure.compProd_apply hA]
    refine lintegral_congr fun z => ?_
    rw [Kernel.prod_apply]
    have : Prod.mk z ⁻¹' ((fun p : Z × X × Y => (p.1, p.2.2)) ⁻¹' A) = univ ×ˢ (Prod.mk z ⁻¹' A) := by
      ext p; simp
    rw [this, Measure.prod_prod, measure_univ, one_mul]
  have hB : MeasurableSet {p : X × Y | T₁ p.1 ≠ T₂ p.2} :=
    (((hT₁.comp measurable_fst).prodMk (hT₂.comp measurable_snd)) hZ).compl
  have b0 : (J₁.map Prod.snd) {p : X × Y | T₁ p.1 ≠ T₂ p.2} = 0 := by
    rw [Measure.map_apply measurable_snd hB]
    have hsub : Prod.snd ⁻¹' {p : X × Y | T₁ p.1 ≠ T₂ p.2} ⊆
        ((fun p : Z × X × Y => (p.1, p.2.1)) ⁻¹' {p : Z × X | T₁ p.2 ≠ p.1}) ∪
          ((fun p : Z × X × Y => (p.1, p.2.2)) ⁻¹' {p : Z × Y | T₂ p.2 ≠ p.1}) := by
      rintro ⟨z, x, y⟩ hp
      by_contra hcon
      simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hcon
      exact hp (hcon.1.trans hcon.2.symm)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [← Measure.map_apply (by fun_prop) hB1, a1, n1]
    · rw [← Measure.map_apply (by fun_prop) hB2, a2, n2]
  have c1 : (J₁.map Prod.snd).map Prod.fst ≤ μ := by
    rw [Measure.map_map measurable_fst measurable_snd]
    have : (Prod.fst ∘ Prod.snd : Z × X × Y → X) = Prod.snd ∘ fun p => (p.1, p.2.1) := rfl
    rw [this, ← Measure.map_map measurable_snd (by fun_prop), a1]
    refine (Measure.map_mono le1 measurable_snd).trans ?_
    rw [Measure.map_map measurable_snd hg1]
    exact le_of_eq Measure.map_id
  have c2 : (J₁.map Prod.snd).map Prod.snd ≤ ν := by
    rw [Measure.map_map measurable_snd measurable_snd]
    have : (Prod.snd ∘ Prod.snd : Z × X × Y → Y) = Prod.snd ∘ fun p => (p.1, p.2.2) := rfl
    rw [this, ← Measure.map_map measurable_snd (by fun_prop), a2]
    refine (Measure.map_mono le2 measurable_snd).trans ?_
    rw [Measure.map_map measurable_snd hg2]
    exact le_of_eq Measure.map_id
  have hu : (J₁.map Prod.snd) univ = m univ := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, hJ₁,
      Measure.compProd_apply MeasurableSet.univ]
    simp
  obtain ⟨J, hJ1, hJ2, hJB⟩ := complete μ ν _ c1 c2 b0
  refine ⟨J, hJ1, hJ2, hJB.trans ?_⟩
  rw [hu]
  exact tsub_le_iff_left.2 hm

end IGBlueprint.Lib.N8_3Fin
