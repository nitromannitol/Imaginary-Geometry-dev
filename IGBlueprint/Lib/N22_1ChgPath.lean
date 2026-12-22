import IGBlueprint.Lib.N22_1FinPath
import IGBlueprint.Lib.N22_1FinExit

/-!
# Node 22.1, uniqueness: the separator equation between collisions, up to the exit

Coherence with the old boundary points up to a time `T` forces the separator equation on every
interval before `T` without collision (`passive_off'`). This is `N21_3Fin.passive_off` for a ray
which is only coherent up to `T`, in particular for a ray stopped at its exit from a window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N22_1Chg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 GapPath IGBlueprint.Lib.N22_1Fin

variable {e : PlaneRay} {T : ℝ}

/-- Off collisions the cut follows the flow line for a short time. -/
theorem cut_eq_flowAt' (hU : Continuous e.U) (hco : e.coherentTo T) {τ : ℝ}
    (hτ : e.cut τ ∈ Ioo 0 (2 * π)) :
    ∃ ε > 0, ε < π ∧ e.cut τ ∈ Icc ε (2 * π - ε) ∧ ∃ δ > 0, ∀ t ∈ Icc τ (τ + δ), t ≤ T →
      e.cut t = N22_1Fin.flowAt e.U ε τ (e.cut τ) t := by
  set ε := min (min (e.cut τ) (2 * π - e.cut τ) / 4) (π / 5) with hεd
  have hm : 0 < min (e.cut τ) (2 * π - e.cut τ) := lt_min hτ.1 (by linarith [hτ.2])
  have hε : 0 < ε := by positivity
  have hεπ : 4 * ε < π := by
    have : ε ≤ π / 5 := min_le_right _ _
    linarith [Real.pi_pos]
  have hεm : 4 * ε ≤ min (e.cut τ) (2 * π - e.cut τ) := by
    have : ε ≤ min (e.cut τ) (2 * π - e.cut τ) / 4 := min_le_left _ _
    linarith
  have ha := hεm.trans (min_le_left _ _)
  have hb := hεm.trans (min_le_right _ _)
  obtain ⟨δ, hδ, h⟩ := N22_1Fin.old_near hU hε hεπ τ
  have hτI : τ ∈ Icc (τ - δ) (τ + δ) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, by linarith, ⟨by linarith, by linarith⟩, δ, hδ, fun t ht htT => ?_⟩
  rcases ht.1.eq_or_lt with heq | hlt
  · subst heq; rw [N22_1Fin.flowAt_self hU hε (by linarith)]
  have htI : t ∈ Icc (τ - δ) (τ + δ) := ⟨by linarith [ht.1], ht.2⟩
  have hcl : ∀ κ > 0, |e.cut t - N22_1Fin.flowAt e.U ε τ (e.cut τ) t| ≤ κ := by
    intro κ hκ
    set κ' := min κ ε with hκ'
    have hκ'0 : 0 < κ' := lt_min hκ hε
    have hκκ : κ' ≤ κ := min_le_left _ _
    have hκε : κ' ≤ ε := min_le_right _ _
    have h1 := ((h τ hτI t htI ht.1).1 (e.cut τ - κ') ⟨by linarith, by linarith⟩).1
    have h2 := ((h τ hτI t htI ht.1).1 (e.cut τ + κ') ⟨by linarith, by linarith⟩).1
    have c1 := (hco τ t hlt htT _ _ h1).1 (by linarith)
    have c2 := (hco τ t hlt htT _ _ h2).2 (by linarith)
    have d1 := N22_1Fin.abs_flowAt_sub_flowAt_le hU hε (by linarith : ε < π) τ (e.cut τ - κ')
      (e.cut τ) ht.1
    have d2 := N22_1Fin.abs_flowAt_sub_flowAt_le hU hε (by linarith : ε < π) τ (e.cut τ + κ')
      (e.cut τ) ht.1
    rw [show e.cut τ - κ' - e.cut τ = -κ' by ring, abs_neg, abs_of_pos hκ'0] at d1
    rw [show e.cut τ + κ' - e.cut τ = κ' by ring, abs_of_pos hκ'0] at d2
    have d1' := abs_le.1 d1
    have d2' := abs_le.1 d2
    rw [abs_le]; constructor <;> linarith [d1'.1, d2'.2]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun κ hκ => by
    rw [zero_add]; exact hcl κ hκ))

/-- **Between collisions the separator is passive.** -/
theorem passive_off' (hU : Continuous e.U) (hXc : Continuous e.X) (hco : e.coherentTo T) {a b : ℝ}
    (hab : a ≤ b) (hbT : b ≤ T) (hin : ∀ t ∈ Icc a b, e.X t ∈ Ioo 0 (2 * π)) :
    e.X b - e.X a = -(e.U b - e.U a) + ∫ t in a..b, Real.cot (e.X t / 2) := by
  have hcot : ContinuousOn (fun t => Real.cot (e.X t / 2)) (Icc a b) := by
    have hs : ∀ t ∈ Icc a b, Real.sin (e.X t / 2) ≠ 0 := fun t ht =>
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hin t ht).1]) (by linarith [(hin t ht).2])).ne'
    simp only [Real.cot_eq_cos_div_sin]
    exact ContinuousOn.div (Real.continuous_cos.comp (hXc.div_const 2)).continuousOn
      (Real.continuous_sin.comp (hXc.div_const 2)).continuousOn hs
  have hd : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun v => e.X v + e.U v) (Real.cot (e.X t / 2))
      (Ioi t) t := by
    intro t ht
    have hXt := hin t (Ioo_subset_Icc_self ht)
    have hct : e.cut t ∈ Ioo 0 (2 * π) := by
      unfold PlaneRay.cut; rw [N22_1Fin.fullTurn_eq]; constructor <;> linarith [hXt.1, hXt.2]
    obtain ⟨ε, hε, hεπ, hcI, δ, hδ, hfl⟩ := cut_eq_flowAt' hU hco hct
    set δ' := min δ (T - t) with hδ'
    have hδ'0 : 0 < δ' := lt_min hδ (by linarith [ht.2])
    have h1 := N22_1Fin.hasDerivWithinAt_flowAt hU hε hεπ t (e.cut t) (t := t + δ') (by linarith)
      (u := t) ⟨le_rfl, by linarith⟩
    rw [N22_1Fin.flowAt_self hU hε hεπ, gDrift_of_mem hcI, one_mul, sub_zero] at h1
    have h2 : HasDerivWithinAt (fun v => 2 * π - (N22_1Fin.flowAt e.U ε t (e.cut t) v - e.U v))
        (Real.cot (e.X t / 2)) (Icc t (t + δ')) t := by
      have h3 := h1.const_sub (2 * π)
      have h4 : -Real.cot (e.cut t / 2) = Real.cot (e.X t / 2) := by
        unfold PlaneRay.cut; rw [N22_1Fin.fullTurn_eq, cot_two_pi_sub, neg_neg]
      rwa [h4] at h3
    have h5 : HasDerivWithinAt (fun v => e.X v + e.U v) (Real.cot (e.X t / 2))
        (Icc t (t + δ')) t := by
      refine h2.congr_of_mem (fun v hv => ?_) ⟨le_rfl, by linarith⟩
      rw [← hfl v ⟨hv.1, hv.2.trans (by linarith [min_le_left δ (T - t)])⟩
        (hv.2.trans (by linarith [min_le_right δ (T - t)]))]
      unfold PlaneRay.cut; rw [N22_1Fin.fullTurn_eq]; ring
    exact h5.mono_of_mem_nhdsWithin (mem_of_superset
      (Ioc_mem_nhdsGT (by linarith : t < t + δ')) Ioc_subset_Icc_self)
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hXc.add hU).continuousOn hd (hcot.intervalIntegrable_of_Icc hab)
  simp only [Pi.add_apply] at h
  rw [h]; ring

end IGBlueprint.Lib.N22_1Chg
