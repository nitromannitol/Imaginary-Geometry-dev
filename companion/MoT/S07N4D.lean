import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# 7.4, part D: a process read at a stopping time

`aemeasurable_stop`: a process whose paths are almost surely continuous up to the time `T` (not after it), read at the time `min t T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S07N4

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_of_stop {𝓕 : Filtration ℝ≥0 mΩ} {T : Ω → ℝ≥0} (h : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) : Measurable T := by
  refine measurable_of_Iic fun c => ?_
  have h1 := 𝓕.le c _ (h c)
  simp only [WithTop.coe_le_coe] at h1
  exact h1

/-- A process, continuous up to `T`, read at the time `min t T`. -/
theorem aemeasurable_stop {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) {T : Ω → ℝ≥0} (hT : Measurable T)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ => X t.toNNReal ω) (Icc 0 (T ω))) (t : ℝ≥0) :
    AEMeasurable (fun ω => X (min t (T ω)) ω) P := by
  let g : ℕ → ℕ → ℝ≥0 := fun n m => min t ((m : ℝ≥0) / (n + 1))
  let N : ℕ → Ω → ℕ := fun n ω => ⌊T ω * (n + 1)⌋₊
  have hle : ∀ n ω, (N n ω : ℝ≥0) / (n + 1) ≤ T ω := fun n ω => by
    rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le zero_le
  refine aemeasurable_of_tendsto_metrizable_ae (u := atTop) (f := fun n ω => X (g n (N n ω)) ω) (fun n => ?_) ?_
  · have h1 : Measurable fun q : ℕ × Ω => X (g n q.1) q.2 := measurable_from_prod_countable_right fun m => hX (g n m)
    exact (h1.comp ((Nat.measurable_floor.comp (hT.mul_const _)).prodMk measurable_id)).aemeasurable
  · filter_upwards [hc] with ω hω
    have hlim : Tendsto (fun n : ℕ => (N n ω : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 (T ω)) := by
      have h0 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := T ω) (T ω).2).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds (C := (1 : ℝ)))
      rw [← NNReal.tendsto_coe]
      refine h0.congr fun n => ?_
      have e : ⌊((T ω : ℝ) * ((n : ℝ) + 1))⌋₊ = ⌊T ω * ((n : ℝ≥0) + 1)⌋₊ := by
        refine (Nat.floor_eq_iff (by positivity)).2 ⟨?_, ?_⟩
        · exact_mod_cast Nat.floor_le (zero_le : 0 ≤ T ω * ((n : ℝ≥0) + 1))
        · exact_mod_cast Nat.lt_floor_add_one (T ω * ((n : ℝ≥0) + 1))
      simp only [Function.comp_apply, N, e]; push_cast; rfl
    have hg : Tendsto (fun n => ((g n (N n ω) : ℝ≥0) : ℝ)) atTop (𝓝[Icc (0 : ℝ) (T ω)] ((min t (T ω) : ℝ≥0) : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 (tendsto_const_nhds.min hlim), Eventually.of_forall fun n => ?_⟩
      exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 ((min_le_right _ _).trans (hle n ω))⟩
    have := (hω _ ⟨NNReal.coe_nonneg (min t (T ω)), NNReal.coe_le_coe.2 (min_le_right _ _)⟩).tendsto.comp hg
    simpa only [Function.comp_def, Real.toNNReal_coe] using this

end MoT.S07N4
