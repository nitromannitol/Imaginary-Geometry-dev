import MoT.S07HA

/-! # S07H, file C: the reverse flow is measurable for the σ-algebra which knows the driver up to the present time -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped NNReal Real

namespace MoT.S07H

/-! ## Measurability -/

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {U : ℝ → Ω → ℝ}

theorem measurable_fl (hU : ∀ ω, Continuous (U · ω)) {s : ℝ} (hm : ∀ r ≤ s, Measurable (U r)) {z : ℂ} (hz : z ∈ D) :
    Measurable fun ω => fl (U · ω) s z := by
  let w (ω : Ω) : C(ℝ≥0, ℝ) := ⟨fun q => U (s - q) ω, (hU ω).comp (by fun_prop)⟩
  have hw : Measurable w := ContinuousMap.measurable_iff_eval.2 fun q => hm _ (by have := NNReal.coe_nonneg q; linarith)
  have h := (N20_1T.continuous_radialInv_point s.toNNReal (mem_D.1 hz)).measurable
  have h2 : (fun ω => fl (U · ω) s z) = (fun w : C(ℝ≥0, ℝ) => radialInv w s.toNNReal z) ∘ w := by
    funext ω; rfl
  rw [h2]
  exact h.comp hw

theorem measurable_cis : Measurable cis := by unfold cis; fun_prop

theorem measurable_xr (hU : ∀ ω, Continuous (U · ω)) {s : ℝ} (hm : ∀ r ≤ s, Measurable (U r)) {z : ℂ} (hz : z ∈ D) :
    Measurable fun ω => xr (U · ω) s z :=
  (measurable_fl hU hm hz).mul (measurable_cis.comp (hm s le_rfl).neg)

theorem measurable_lq (hU : ∀ ω, Continuous (U · ω)) {s : ℝ} (hs : 0 ≤ s) (hm : ∀ r ≤ s, Measurable (U r)) {z z' : ℂ}
    (hz : z ∈ D) (hz' : z' ∈ D) : Measurable fun ω => lq (U · ω) s z z' := by
  have hx : ∀ {z : ℂ}, z ∈ D → Measurable (Function.uncurry fun (r : ℝ) ω => xr (U · ω) (min r s) z) := fun hz =>
    measurable_uncurry_of_continuous_of_measurable (fun ω => (continuous_xr (hU ω) hz).comp (by fun_prop))
      fun r => measurable_xr hU (fun r' h => hm r' (h.trans (min_le_right _ _))) hz
  have hE : Measurable (Function.uncurry fun (ω : Ω) (r : ℝ) => EE (xr (U · ω) (min r s) z) (xr (U · ω) (min r s) z')) := by
    have h1 := (hx hz).comp (measurable_swap (α := Ω) (β := ℝ))
    have h2 := (hx hz').comp (measurable_swap (α := Ω) (β := ℝ))
    exact (measurable_const.div ((measurable_const.sub h1).mul (measurable_const.sub h2))).sub_const _
  have h3 : Measurable fun ω => ∫ r in Ioc 0 s, EE (xr (U · ω) (min r s) z) (xr (U · ω) (min r s) z') :=
    (hE.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 s))).measurable
  have e : (fun ω => lq (U · ω) s z z') =
      fun ω => -∫ r in Ioc 0 s, EE (xr (U · ω) (min r s) z) (xr (U · ω) (min r s) z') := by
    funext ω
    simp only [lq, intervalIntegral.integral_of_le hs]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by simp only [min_eq_left hr.2]
  rw [e]
  exact h3.neg

end Meas

end MoT.S07H
