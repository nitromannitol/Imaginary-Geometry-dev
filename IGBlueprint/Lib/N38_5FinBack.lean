import IGBlueprint.Lib.N38_5FinDefs

/-!
# Node 38.5: reversal

`backStep`: the reversed path has the same law (17.3), and the reflection in the unit circle fixes `-1`. So `Sep` for the
reversed path is `Sep'` for the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)

theorem sep_of_star {c : Curve} (h0 : c.start ≠ c.finish) (h : Sep (starPath c)) : Sep' c := by
  intro u τ t v s huτ hτt htv hvs hτ hst hv hu
  set p : RawCurve := N1_1.rawMap N3_2.iso_anti (N17_2Rev.revRaw c.rep) with hp
  have hval : ∀ u, p u = antiExchange (c.rep (unitInterval.symm u)) := fun u => by
    rw [hp, N1_1.rawMap_apply, N17_2Rev.revRaw_apply]
  have hL : 0 < Curve.clock p 1 := N15_1.clock_pos_of fun he => by
    rw [hval, hval, unitInterval.symm_zero, unitInterval.symm_one] at he
    have := N3_2.anti_invol.injective he
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at this
    exact h0 this.symm
  have hr : ∀ u, (starPath c).rep (N4_3Rep.Phi p (unitInterval.symm u)) = antiExchange (c.rep u) := fun u => by
    rw [N3_2.star_raw, ← N17_2Chart.run_coe, N42_1Fin.run_Phi' hL, hval, unitInterval.symm_symm]
  have hm : ∀ {x y : unitInterval}, x ≤ y → N4_3Rep.Phi p (unitInterval.symm y) ≤ N4_3Rep.Phi p (unitInterval.symm x) :=
    fun {x y} hxy => N4_3Rep.Phi_mono p (by
      show ((unitInterval.symm y : unitInterval) : ℝ) ≤ unitInterval.symm x
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      have : (x : ℝ) ≤ y := hxy
      linarith)
  refine h _ _ _ _ _ (hm hvs) (hm htv) (hm hτt) (hm huτ) ?_ ?_ ?_ ?_
  · rw [hr, hτ, N3_2.anti_real (by norm_num)]; norm_num
  · rw [hr, hr, hst]
  · rw [hr, hr]; exact fun he => hv (N3_2.anti_invol.injective he)
  · rw [hr, hr, hu]

/-- **The past misses the repeated points of the future.** -/
theorem backStep : BackStep := by
  intro hF K hK
  have h1 := hF K hK
  rw [← N17_3Fin.crit_star hK] at h1
  filter_upwards [ae_of_ae_map N3_2.measurable_starPath.aemeasurable h1, N38_4Fin.critical_facts hK] with c h2 h3
  exact sep_of_star (N38_4Fin.ne_ends h3) h2

end IGBlueprint.Lib.N38_5Fin
