import IGBlueprint.Lib.N78_MxvMea

/-!
# Node 78.1, `cx_cond`: a function which is constant on the fibres

**`fibre_exact`**: if `f` is constant on the fibres of `v` inside a set `Ω₀` of full measure, then `f` is, for almost every value `w` of `v`, a measurable function of `w`, and this
value is taken at a point of `Ω₀`. The disintegration of `N78_Mxv.fibre_sup`; no analytic set is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib.N78_Mxv

theorem fibre_exact {Z V : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace V] [StandardBorelSpace V] {μ : Measure Z}
    [IsFiniteMeasure μ] {v : Z → V} (hv : AEMeasurable v μ) {f : Z → ℝ≥0∞} (hf : AEMeasurable f μ) {Ω₀ : Set Z} (h0 : ∀ᵐ z ∂μ, z ∈ Ω₀)
    (hinj : ∀ z ∈ Ω₀, ∀ z' ∈ Ω₀, v z = v z' → f z = f z') :
    ∃ (Φ : V → ℝ≥0∞) (E : Set V), Measurable Φ ∧ MeasurableSet E ∧ (∀ᵐ z ∂μ, v z ∈ E) ∧ ∀ w ∈ E, ∃ z ∈ Ω₀, v z = w ∧ Φ w = f z := by
  classical
  have mv := hv.measurable_mk
  have mf := hf.measurable_mk
  have ev := hv.ae_eq_mk
  have ef := hf.ae_eq_mk
  set v' := hv.mk v with hv'
  set f' := hf.mk f with hf'
  set κ := condDistrib id v' μ with hκ
  have hj : μ.map (fun z => (v' z, id z)) = μ.map v' ⊗ₘ κ := (compProd_map_condDistrib mv.aemeasurable aemeasurable_id).symm
  have mT : Measurable fun z => (v' z, id z) := mv.prodMk measurable_id
  have h1 : ∀ᵐ y ∂μ.map v' ⊗ₘ κ, v' y.2 = y.1 ∧ y.2 ∈ Ω₀ ∧ v y.2 = v' y.2 ∧ f y.2 = f' y.2 := by
    rw [← hj]
    have a1 : ∀ᵐ z ∂μ, z ∈ Ω₀ ∧ v z = v' z ∧ f z = f' z := h0.and (ev.and ef)
    have a2 : (μ.map fun z => (v' z, id z)).map Prod.snd = μ := by
      rw [Measure.map_map measurable_snd mT]; exact Measure.map_id
    have a3 : ∀ᵐ y ∂μ.map fun z => (v' z, id z), y.2 ∈ Ω₀ ∧ v y.2 = v' y.2 ∧ f y.2 = f' y.2 :=
      ae_of_ae_map (f := Prod.snd) (p := fun z => z ∈ Ω₀ ∧ v z = v' z ∧ f z = f' z) measurable_snd.aemeasurable (by rw [a2]; exact a1)
    have a4 : ∀ᵐ y ∂μ.map fun z => (v' z, id z), v' y.2 = y.1 :=
      (ae_map_iff mT.aemeasurable (measurableSet_eq_fun (mv.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun z => rfl)
    exact a4.and a3
  have h2 := Measure.ae_ae_of_ae_compProd h1
  obtain ⟨G, hGm, hs', hG0⟩ := good_set h2
  refine ⟨fun w => ∫⁻ z, f' z ∂κ w, G, mf.lintegral_kernel, hGm, ?_, fun w hw => ?_⟩
  · filter_upwards [ae_of_ae_map mv.aemeasurable hG0, ev] with z a1 a2
    rw [a2]; exact a1
  · have h3 := hs' w hw
    obtain ⟨z₀, b1, b2, b3, b4⟩ := h3.exists
    refine ⟨z₀, b2, b3.trans b1, ?_⟩
    calc ∫⁻ z, f' z ∂κ w = ∫⁻ _, f z₀ ∂κ w := by
          refine lintegral_congr_ae ?_
          filter_upwards [h3] with z hz
          rw [← hz.2.2.2]
          exact hinj z hz.2.1 z₀ b2 (by rw [hz.2.2.1, hz.1, b3, b1])
      _ = f z₀ := by simp

end IGBlueprint.Lib.N78_Mzp
