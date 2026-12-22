import IGBlueprint.Laws

/-!
# Node 8.1, couplings from common parts

* `common_part`: two finite measures that are `ε`-close from one side on a set `E` have a common
  part on `E` of mass at least `μ E - ε`.
* `glue`: finitely many disjoint common parts, each moved by its own map, together with an
  arbitrary coupling of the remainders, form a coupling of two probability measures.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N8_1Fin

variable {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem common_part (μ ν : Measure X) {E : Set X} (hE : MeasurableSet E)
    {ε : ℝ≥0∞} (h : ∀ A ⊆ E, MeasurableSet A → μ A ≤ ν A + ε) :
    ∃ m : Measure X, m ≤ μ.restrict E ∧ m ≤ ν.restrict E ∧ μ E ≤ m univ + ε := by
  refine ⟨μ.restrict E ⊓ ν.restrict E, inf_le_left, inf_le_right, ?_⟩
  rw [Measure.inf_apply MeasurableSet.univ]
  refine tsub_le_iff_right.1 (le_sInf ?_)
  rintro _ ⟨t, rfl⟩
  rw [inter_univ, inter_univ, tsub_le_iff_right]
  set T := toMeasurable (μ.restrict E) t with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have h1 : μ (E ∩ T) = μ.restrict E t := by
    rw [← measure_toMeasurable (μ := μ.restrict E) t, Measure.restrict_apply hTm, inter_comm]
  have h2 : ν (E \ T) ≤ ν.restrict E tᶜ := by
    rw [sdiff_eq, inter_comm, ← Measure.restrict_apply hTm.compl]
    exact measure_mono (compl_subset_compl.2 (subset_toMeasurable _ _))
  calc μ E = μ (E ∩ T) + μ (E \ T) := (measure_inter_add_sdiff E hTm).symm
    _ ≤ μ (E ∩ T) + (ν (E \ T) + ε) := by gcongr; exact h _ sdiff_subset (hE.diff hTm)
    _ ≤ μ.restrict E t + ν.restrict E tᶜ + ε := by rw [h1, add_assoc]; gcongr

/-- **Gluing the common parts.** -/
theorem glue [Finite ι] (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (m : ι → Measure X) (φ : ι → X → Y) (hφ : ∀ i, Measurable (φ i))
    (E : ι → Set X) (hE : ∀ i, MeasurableSet (E i)) (hEd : Pairwise (fun i j => Disjoint (E i) (E j)))
    (F : ι → Set Y) (hF : ∀ i, MeasurableSet (F i)) (hFd : Pairwise (fun i j => Disjoint (F i) (F j)))
    (h1 : ∀ i, m i ≤ μ.restrict (E i)) (h2 : ∀ i, (m i).map (φ i) ≤ ν.restrict (F i))
    (B : Set (X × Y)) (hB : MeasurableSet B) (hBφ : ∀ i, ∀ x ∈ E i, (x, φ i x) ∉ B) :
    ∃ J : Measure (X × Y), J.map Prod.fst = μ ∧ J.map Prod.snd = ν ∧
      J B ≤ 1 - ∑ᶠ i, m i univ := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  have hsum1 : ∑ i, m i ≤ μ := by
    calc ∑ i, m i ≤ ∑ i, μ.restrict (E i) := Finset.sum_le_sum fun i _ => h1 i
      _ = μ.restrict (⋃ i, E i) := by
          rw [Measure.restrict_iUnion hEd hE, Measure.sum_fintype]
      _ ≤ μ := Measure.restrict_le_self
  have hsum2 : ∑ i, (m i).map (φ i) ≤ ν := by
    calc ∑ i, (m i).map (φ i) ≤ ∑ i, ν.restrict (F i) := Finset.sum_le_sum fun i _ => h2 i
      _ = ν.restrict (⋃ i, F i) := by
          rw [Measure.restrict_iUnion hFd hF, Measure.sum_fintype]
      _ ≤ ν := Measure.restrict_le_self
  set M : Measure X := ∑ i, m i with hM
  set N : Measure Y := ∑ i, (m i).map (φ i) with hN
  have hMf : IsFiniteMeasure M := ⟨(hsum1 univ).trans_lt (measure_lt_top μ univ)⟩
  have hNf : IsFiniteMeasure N := ⟨(hsum2 univ).trans_lt (measure_lt_top ν univ)⟩
  have hMN : M univ = N univ := by
    simp only [hM, hN, Measure.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Measure.map_apply (hφ i) MeasurableSet.univ, preimage_univ]
  have hMu : ∑ i, m i univ = M univ := by
    simp only [hM, Measure.coe_finsetSum, Finset.sum_apply]
  rw [hMu]
  set c : ℝ≥0∞ := 1 - M univ with hc
  have hM1 : M univ ≤ 1 := (hsum1 univ).trans_eq measure_univ
  have hc1 : c ≠ ⊤ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hr1 : (μ - M) univ = c := by
    rw [Measure.sub_apply MeasurableSet.univ hsum1, measure_univ]
  have hr2 : (ν - N) univ = c := by
    rw [Measure.sub_apply MeasurableSet.univ hsum2, measure_univ, ← hMN]
  have hs1 : μ - M + M = μ := Measure.sub_add_cancel_of_le hsum1
  have hs2 : ν - N + N = ν := Measure.sub_add_cancel_of_le hsum2
  have hfin1 : IsFiniteMeasure (μ - M) := ⟨by rw [hr1]; exact hc1.lt_top⟩
  have hfin2 : IsFiniteMeasure (ν - N) := ⟨by rw [hr2]; exact hc1.lt_top⟩
  have hg : ∀ i, Measurable fun x => (x, φ i x) := fun i => measurable_id.prodMk (hφ i)
  let J₀ : Measure (X × Y) := ∑ i, (m i).map fun x => (x, φ i x)
  have hJf : J₀.map Prod.fst = M := by
    ext A hA
    simp only [J₀, hM]
    rw [Measure.map_apply measurable_fst hA]
    simp only [Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply (hg i) (measurable_fst hA)]
    rfl
  have hJs : J₀.map Prod.snd = N := by
    ext A hA
    simp only [J₀, hN]
    rw [Measure.map_apply measurable_snd hA]
    simp only [Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply (hg i) (measurable_snd hA), Measure.map_apply (hφ i) hA]
    rfl
  have hJB : J₀ B = 0 := by
    simp only [J₀, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.map_apply (hg i) hB]
    refine le_antisymm ((h1 i _).trans ?_) zero_le
    rw [Measure.restrict_apply ((hg i) hB)]
    rw [show (fun x => (x, φ i x)) ⁻¹' B ∩ E i = ∅ from
      eq_empty_of_forall_notMem fun x hx => hBφ i x hx.2 hx.1, measure_empty]
  by_cases hc0 : c = 0
  · have e1 : μ - M = 0 := Measure.measure_univ_eq_zero.1 (by rw [hr1, hc0])
    have e2 : ν - N = 0 := Measure.measure_univ_eq_zero.1 (by rw [hr2, hc0])
    rw [e1, zero_add] at hs1
    rw [e2, zero_add] at hs2
    exact ⟨J₀, hJf.trans hs1, hJs.trans hs2, by rw [hJB]; exact zero_le⟩
  · refine ⟨c⁻¹ • ((μ - M).prod (ν - N)) + J₀, ?_, ?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_fst, hJf, Measure.map_smul, Measure.map_fst_prod, hr2,
        smul_smul, ENNReal.inv_mul_cancel hc0 hc1, one_smul, hs1]
      exact measurable_fst.aemeasurable
    · rw [Measure.map_add _ _ measurable_snd, hJs, Measure.map_smul, Measure.map_snd_prod, hr1,
        smul_smul, ENNReal.inv_mul_cancel hc0 hc1, one_smul, hs2]
      exact measurable_snd.aemeasurable
    · rw [Measure.add_apply, hJB, add_zero, Measure.smul_apply, smul_eq_mul]
      calc c⁻¹ * ((μ - M).prod (ν - N)) B ≤ c⁻¹ * ((μ - M).prod (ν - N)) univ := by
            gcongr; exact subset_univ _
        _ = c := by
            rw [← univ_prod_univ, Measure.prod_prod, hr1, hr2, ← mul_assoc,
              ENNReal.inv_mul_cancel hc0 hc1, one_mul]

end IGBlueprint.Lib.N8_1Fin
