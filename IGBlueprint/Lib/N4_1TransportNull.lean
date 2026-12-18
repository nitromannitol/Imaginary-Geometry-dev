import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Transfer almost-everywhere constraints through the clock. Differentiability
at the two endpoints is unnecessary. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace IGBlueprint.Lib.N4_1

theorem clock_ae_transfer {s : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn s (Icc 0 T)) (hz : s 0 = 0)
    (hd : DifferentiableOn ℝ s (Ioo 0 T))
    {P : ℝ → Prop} (hp : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → P (s t)) :
    ∀ᵐ r : ℝ, r ∈ Icc 0 (s T) → P r := by
  let N := {t | t ∈ Ioo 0 T ∧ ¬ P (s t)}
  have hn : N ⊆ Ioo 0 T := fun _ h => h.1
  have hN : volume N = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hp.mono fun _ h hm => hm.2 (h hm.1))
  have hi : volume (s '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hd.mono hn) hN
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hi,Measure.ae_ne volume (s 0),
    Measure.ae_ne volume (s T)] with r hr h₀ hT' hmem
  have hmem' : r ∈ Icc (s 0) (s T) := by rwa [hz]
  obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hT hc hmem'
  by_contra hn'
  have ht' : t ∈ Ioo 0 T :=
    ⟨lt_of_le_of_ne ht.1 (fun e => h₀ (congrArg s e.symm)),
      lt_of_le_of_ne ht.2 (fun e => hT' (congrArg s e))⟩
  exact hr ⟨t,⟨ht',hn'⟩,rfl⟩

end IGBlueprint.Lib.N4_1
