import IGBlueprint.Lib.N1_1Cond

/-!
# Node 27.1: transfer of a positive event along a common reading

`abs_transfer`: two samples are read by maps into one standard Borel space, and the law of the
second reading is absolutely continuous with respect to the law of the first one. Then an event of
positive measure of the second sample has a companion in the first one with the same reading.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1Fin

theorem abs_transfer {Ω₁ Ω₂ Y : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    [Nonempty Ω₂] [MeasurableSpace Y] [StandardBorelSpace Y] {κ : Measure Ω₁} {μ : Measure Ω₂}
    [IsFiniteMeasure μ] {S₁ : Ω₁ → Y} {S₂ : Ω₂ → Y} (h₁ : AEMeasurable S₁ κ) (h₂ : AEMeasurable S₂ μ)
    (hac : μ.map S₂ ≪ κ.map S₁) {Z : Set Ω₂} (hZ : μ Z ≠ 0) (hZm : NullMeasurableSet Z μ) :
    κ {x | ∃ c ∈ Z, S₂ c = S₁ x} ≠ 0 := by
  -- a Borel version of the event on which the reading is Borel
  obtain ⟨Z₁, hZ₁Z, hZ₁m, hZ₁e⟩ := hZm.exists_measurable_subset_ae_eq
  set R := h₂.mk S₂ with hR
  have hRm : Measurable R := h₂.measurable_mk
  set N := toMeasurable μ {c | S₂ c ≠ R c} with hN
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact h₂.ae_eq_mk
  set Z' := Z₁ \ N with hZ'
  have hZ'm : MeasurableSet Z' := hZ₁m.diff (measurableSet_toMeasurable _ _)
  have hZ'0 : μ Z' ≠ 0 := by
    rw [hZ', measure_sdiff_null hN0, measure_congr hZ₁e]; exact hZ
  have hZ'R : ∀ c ∈ Z', c ∈ Z ∧ S₂ c = R c := fun c hc => ⟨hZ₁Z hc.1, by
    by_contra h; exact hc.2 (subset_toMeasurable _ _ h)⟩
  -- the fibres of the reading
  set ν := μ.map R with hν
  let κ' : Kernel Y Ω₂ := condDistrib id R μ
  have hdis : ν ⊗ₘ κ' = μ.map fun c => (R c, c) := by
    have h := compProd_map_condDistrib (X := R) (Y := (id : Ω₂ → Ω₂)) (μ := μ) hRm.aemeasurable aemeasurable_id
    exact h
  have hRi : Measurable fun c : Ω₂ => (R c, c) := hRm.prodMk measurable_id
  have hdiag : MeasurableSet {q : Y × Ω₂ | R q.2 = q.1} :=
    measurableSet_eq_fun (hRm.comp measurable_snd) measurable_fst
  have hgood : ∀ᵐ y ∂ν, κ' y {c | R c ≠ y} = 0 := by
    have h1 : (ν ⊗ₘ κ') {q : Y × Ω₂ | R q.2 = q.1}ᶜ = 0 := by
      rw [hdis, Measure.map_apply hRi hdiag.compl]
      convert measure_empty (μ := μ) using 2
      ext c; simp
    rw [Measure.compProd_apply hdiag.compl] at h1
    have h2 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hdiag.compl)).1 h1
    filter_upwards [h2] with y hy
    exact hy
  have hpos : ν {y | κ' y Z' ≠ 0} ≠ 0 := by
    intro h0
    have h1 : (ν ⊗ₘ κ') (univ ×ˢ Z') = 0 := by
      rw [Measure.compProd_apply (MeasurableSet.univ.prod hZ'm)]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (MeasurableSet.univ.prod hZ'm))).2 ?_
      have : ∀ᵐ y ∂ν, κ' y Z' = 0 := by
        rw [ae_iff]; exact h0
      filter_upwards [this] with y hy
      simpa using hy
    rw [hdis, Measure.map_apply hRi (MeasurableSet.univ.prod hZ'm)] at h1
    apply hZ'0
    convert h1 using 2
    ext c; simp
  -- a measurable set of readings
  obtain ⟨D₀, hD₀, hD₀m, hD₀0⟩ : ∃ D₀ : Set Y, D₀ ⊆ {y | κ' y Z' ≠ 0} ∩ {y | κ' y {c | R c ≠ y} = 0} ∧
      MeasurableSet D₀ ∧ ν D₀ ≠ 0 := by
    set M := toMeasurable ν {y | κ' y {c | R c ≠ y} ≠ 0}
    have hM0 : ν M = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hgood
    refine ⟨{y | κ' y Z' ≠ 0} \ M, fun y hy => ⟨hy.1, ?_⟩,
      ((κ'.measurable_coe hZ'm) (measurableSet_singleton 0).compl).diff (measurableSet_toMeasurable _ _), ?_⟩
    · by_contra h; exact hy.2 (subset_toMeasurable _ _ h)
    · rw [measure_sdiff_null hM0]; exact hpos
  have hνe : ν = μ.map S₂ := Measure.map_congr h₂.ae_eq_mk.symm
  have h3 : κ.map S₁ D₀ ≠ 0 := fun h => hD₀0 (by rw [hνe]; exact hac h)
  rw [Measure.map_apply_of_aemeasurable h₁ hD₀m] at h3
  refine fun h => h3 (measure_mono_null (fun x hx => ?_) h)
  obtain ⟨h4, h5⟩ := hD₀ hx
  have h6 : κ' (S₁ x) (Z' \ {c | R c ≠ S₁ x}) ≠ 0 := by rw [measure_sdiff_null h5]; exact h4
  obtain ⟨c, hc, hc'⟩ := nonempty_of_measure_ne_zero h6
  obtain ⟨h7, h8⟩ := hZ'R c hc
  exact ⟨c, h7, h8.trans (not_not.1 hc')⟩

end IGBlueprint.Lib.N27_1Fin
