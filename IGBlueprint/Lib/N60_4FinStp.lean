import IGBlueprint.Lib.N60_4FinDefs
import IGBlueprint.Lib.N60_2FinLift
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 60.4: the logarithm of the past and the stopped lifts (`StopStep`)

`Lg d E φ`: `E` is the logarithm of the radial path up to the fusion which vanishes at `0`, `φ` the change to the clock of the old lift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_2Fin (gam exists_log lift_is lift_eq contOn_up contOn_base mem0 mem1 toH_inj)
open IGBlueprint.Lib.N59_2Fin
open IGBlueprint.Lib.N62_7Fin (up up_inj up_cont up_shift Clocked exists_clocked map_ofFun ofFun_congr)
open IGBlueprint.Lib.N47_2Fin (arcF arc_def)

/-- The logarithm of the past. -/
structure Lg (d : Fusion) (E : ℝ → ℂ) (φ : ℝ → ℝ) : Prop where
  cont : ContinuousOn E (Icc 0 1)
  zero : E 0 = 0
  exp : ∀ t ∈ Icc (0 : ℝ) 1, cis (2 * d.u.arg) * Complex.exp (E t) = gam d t
  re : ∀ t ∈ Icc (0 : ℝ) 1, (E t).re ≤ 0
  same : ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, gam d s = gam d s' → E s = E s'
  ends : ∃ p ∈ Ico (0 : ℝ) 1, gam d p = gam d 1 ∧ E p ≠ E 1
  clk : Clocked (fun s => up (E s)) φ

variable {d : Fusion} {E : ℝ → ℂ} {φ : ℝ → ℝ} {χ : ℝ≥0 → ℝ}

theorem exists_lg (hF : Fused d) : ∃ E φ, Lg d E φ := by
  obtain ⟨E, hE, hE0, hexp⟩ := exists_log hF.whole hF.zero hF.ne
  obtain ⟨hsame, p, hp, hpe, hpt⟩ : Turn (gam d) fun t => E t + (2 * d.u.arg : ℝ) * Complex.I :=
    hF.turn _ (hE.add continuousOn_const) fun t ht => by
      rw [Complex.exp_add, mul_comm]; exact hexp t ht
  obtain ⟨φ, hφ⟩ := exists_clocked (contOn_up hE)
  refine ⟨E, φ, hE, hE0, hexp, fun s hs => ?_, fun s hs s' hs' e => add_right_cancel (hsame s hs s' hs' e), ⟨p, hp, hpe, fun e => ?_⟩, hφ⟩
  · have h1 : ‖gam d s‖ ≤ 1 := hF.disc _
    rw [← hexp s hs, norm_mul, show ‖cis (2 * d.u.arg)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_exp] at h1
    exact Real.exp_le_one_iff.1 h1
  · rcases hpt with h | h
    · exact Complex.two_pi_I_ne_zero (by linear_combination -h - e)
    · exact Complex.two_pi_I_ne_zero (by linear_combination h + e)

namespace Lg

variable (L : Lg d E φ)
include L

/-- The end is a new value of the logarithm. -/
theorem fresh {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : E v ≠ E 1 := fun h => by
  obtain ⟨p, hp, h1, h2⟩ := L.ends
  have h3 : gam d v = gam d 1 := by rw [← L.exp v ⟨hv.1, hv.2.le⟩, ← L.exp 1 mem1, h]
  exact h2 ((L.same v hv p hp (h3.trans h1.symm)).symm.trans h)

theorem lt_one {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : φ v < 1 :=
  lt_of_le_of_ne (L.clk.maps ⟨hv.1, hv.2.le⟩).2 fun h => L.fresh hv (up_inj (by
    have h1 := L.clk.run v ⟨hv.1, hv.2.le⟩
    have h2 := L.clk.run 1 mem1
    rw [h] at h1
    rw [L.clk.one] at h2
    exact h1.symm.trans h2))

theorem scaled {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun s => E (c * s)) (Icc 0 1) :=
  L.cont.comp (f := fun s => c * s) (by fun_prop) fun s hs => ⟨mul_nonneg hc.1 hs.1, mul_le_one₀ hc.2 hs.1 hs.2⟩

theorem arc_eq (hF : Fused d) {t : ℝ≥0} (ht : t ≤ Fusion.time d) :
    (Fusion.r d).arc t = Curve.ofFun fun s => pt (cis (2 * d.u.arg) * Complex.exp (E ((t / Fusion.time d : ℝ) * s))) := by
  have hT : (0 : ℝ) < Fusion.time d := hF.time
  have hc : ((t : ℝ) / Fusion.time d) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT).2 ht⟩
  rw [arc_def]
  refine ofFun_congr (contOn_base (L.scaled hc)) fun s hs => ?_
  rw [L.exp _ ⟨mul_nonneg hc.1 hs.1, mul_le_one₀ hc.2 hs.1 hs.2⟩]
  show pt ((Fusion.r d).tip _) = pt ((Fusion.r d).tip _)
  congr 3
  field_simp

theorem lift_arc (hF : Fused d) {t : ℝ≥0} (ht : t ≤ Fusion.time d) :
    (coverTrace d.u ((Fusion.r d).arc t)).liftsFrom d.u ((Fusion.r d).arc t) ∧
      coverTrace d.u ((Fusion.r d).arc t) = Curve.ofFun fun s => up (E ((t / Fusion.time d : ℝ) * s)) := by
  have hT : (0 : ℝ) < Fusion.time d := hF.time
  have hc : ((t : ℝ) / Fusion.time d) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT).2 ht⟩
  have h0 : E ((t / Fusion.time d : ℝ) * 0) = 0 := by rw [mul_zero, L.zero]
  have h1 : (coverTrace d.u ((Fusion.r d).arc t)).liftsFrom d.u ((Fusion.r d).arc t) := by
    refine Classical.epsilon_spec (p := fun X : Curve => X.liftsFrom d.u ((Fusion.r d).arc t)) ⟨Curve.ofFun fun s => up (E ((t / Fusion.time d : ℝ) * s)), ?_⟩
    rw [L.arc_eq hF ht]
    exact lift_is (L.scaled hc) h0 fun s hs => L.re _ ⟨mul_nonneg hc.1 hs.1, mul_le_one₀ hc.2 hs.1 hs.2⟩
  refine ⟨h1, lift_eq (u := d.u) (L.scaled hc) h0 ?_⟩
  rw [← L.arc_eq hF ht]; exact h1

theorem old_eq (hF : Fused d) : old d = Curve.ofFun fun s => up (E s) := by
  have h := (L.lift_arc hF le_rfl).2
  have hT : (Fusion.time d : ℝ) ≠ 0 := (NNReal.coe_pos.2 hF.time).ne'
  simp only [div_self hT, one_mul] at h
  exact h

theorem run_old (hF : Fused d) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : (old d).run (φ v) = up (E v) := by
  rw [L.old_eq hF]; exact L.clk.run v hv

/-- The clock of the stopped lifts. -/
theorem stops (hF : Fused d) : Stops d fun t => φ (min ((t : ℝ) / Fusion.time d) 1) := by
  have hT : (0 : ℝ) < Fusion.time d := hF.time
  have hin : ∀ t : ℝ≥0, min ((t : ℝ) / Fusion.time d) 1 ∈ Icc (0 : ℝ) 1 := fun t => ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  refine ⟨?_, fun s t hst => ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => (L.lift_arc hF ht).1⟩
  · exact L.clk.toClk.cont.comp_continuous (((NNReal.continuous_coe).div_const _).min continuous_const) hin
  · exact L.clk.mono (hin s) (hin t) (min_le_min_right _ (div_le_div_of_nonneg_right hst hT.le))
  · simp [L.clk.toClk.zero]
  · simp [div_self hT.ne', L.clk.toClk.one]
  · exact L.lt_one ⟨(hin t).1, (min_le_left _ _).trans_lt ((div_lt_one hT).2 ht)⟩
  · have hc : ((t : ℝ) / Fusion.time d) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT).2 ht⟩
    have h0 : φ 0 = 0 := L.clk.toClk.zero
    rw [(L.lift_arc hF ht).2, min_eq_left hc.2]
    have h1 := N47_2Fin.part_of (d := old d) (G := fun s => up (E s)) (σ := φ) hc.1 (L.clk.toClk.cont.mono (Icc_subset_Icc_right hc.2))
      (L.clk.mono.mono (Icc_subset_Icc_right hc.2)) fun v hv => L.run_old hF ⟨hv.1, hv.2.trans hc.2⟩
    rw [h0] at h1
    rw [h1]
    simp only [zero_add, sub_zero]

end Lg

/-- **`StopStep`.** -/
theorem stopStep : StopStep := fun _ hF => by
  obtain ⟨E, φ, L⟩ := exists_lg hF
  exact ⟨_, L.stops hF⟩

end IGBlueprint.Lib.N60_4Fin
