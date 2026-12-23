import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.CondDistrib

/-! # 11.4, `density_record`: a measurable function of the record

`near_record`: when a positive finite measurable `T` changes at most by the factor `M` on `B` between two points
with the same record `R`, there is a measurable `g` of the record, positive and finite everywhere, which is
almost surely on `B` within the factor `M` of `T`: the mean of `T` in the conditional law given the record. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.R11w.Dns

theorem near_record {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] {R : α → β} (hR : Measurable R) {B : Set α} (hB : MeasurableSet B)
    {T : α → ℝ≥0∞} (hT : Measurable T) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (pos : ∀ x ∈ B, T x ≠ 0 ∧ T x ≠ ⊤) (near : ∀ x ∈ B, ∀ y ∈ B, R x = R y → T x ≤ M * T y)
    (hdiag : MeasurableSet {q : β × α | R q.2 = q.1}) :
    ∃ g : β → ℝ≥0∞, Measurable g ∧ (∀ r, g r ≠ 0 ∧ g r ≠ ⊤) ∧
      ∀ᵐ x ∂μ, x ∈ B → T x ≤ M * g (R x) ∧ g (R x) ≤ M * T x := by
  set m := μ.restrict B with hm
  set κ := condDistrib (id : α → α) R m with hκ
  have joint : (m.map R) ⊗ₘ κ = m.map fun x => (R x, x) :=
    compProd_map_condDistrib (μ := m) (X := R) (Y := (id : α → α)) hR.aemeasurable aemeasurable_id
  set E : Set (β × α) := {q | R q.2 = q.1 ∧ q.2 ∈ B} with hE
  have Em : MeasurableSet E := hdiag.inter (measurable_snd hB)
  have full : ∀ᵐ q ∂(m.map R) ⊗ₘ κ, q ∈ E := by
    rw [joint]
    refine (ae_map_iff (μ := m) (f := fun x : α => (R x, x)) (hR.prodMk measurable_id).aemeasurable Em).2 ?_
    filter_upwards [ae_restrict_mem hB] with x hx
    exact ⟨rfl, hx⟩
  have sec : ∀ᵐ r ∂m.map R, ∀ᵐ y ∂κ r, R y = r ∧ y ∈ B := Measure.ae_ae_of_ae_compProd full
  let g₀ : β → ℝ≥0∞ := fun r => ∫⁻ y, T y ∂κ r
  have g₀m : Measurable g₀ := hT.lintegral_kernel
  let G : Set β := {r | g₀ r ≠ 0 ∧ g₀ r ≠ ⊤}
  have Gm : MeasurableSet G := (g₀m (measurableSet_singleton 0).compl).inter (g₀m (measurableSet_singleton ⊤).compl)
  classical
  refine ⟨G.piecewise g₀ fun _ => 1, g₀m.piecewise Gm measurable_const, fun r => ?_, ?_⟩
  · by_cases h : r ∈ G
    · rw [piecewise_eq_of_mem _ _ _ h]; exact h
    · rw [piecewise_eq_of_notMem _ _ _ h]; exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
  have sec' : ∀ᵐ x ∂m, ∀ᵐ y ∂κ (R x), R y = R x ∧ y ∈ B := ae_of_ae_map hR.aemeasurable sec
  filter_upwards [(ae_restrict_iff' hB).1 sec'] with x hx xB
  have h := hx xB
  have up : g₀ (R x) ≤ M * T x := by
    calc g₀ (R x) ≤ ∫⁻ _, M * T x ∂κ (R x) :=
          lintegral_mono_ae (h.mono fun y hy => near y hy.2 x xB hy.1)
      _ = M * T x := by rw [lintegral_const, measure_univ, mul_one]
  have lo : T x ≤ M * g₀ (R x) := by
    calc T x = ∫⁻ _, T x ∂κ (R x) := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ y, M * T y ∂κ (R x) := lintegral_mono_ae (h.mono fun y hy => near x xB y hy.2 hy.1.symm)
      _ = M * g₀ (R x) := lintegral_const_mul _ hT
  have mem : R x ∈ G := ⟨fun k => (pos x xB).1 (le_antisymm (by rw [k, mul_zero] at lo; exact lo) zero_le),
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hM (pos x xB).2) up⟩
  rw [piecewise_eq_of_mem _ _ _ mem]
  exact ⟨lo, up⟩

end IGBlueprint.R11w.Dns

#print axioms IGBlueprint.R11w.Dns.near_record
