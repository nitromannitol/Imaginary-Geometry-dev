import IGBlueprint.Lib.N27_4_CoverParam
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4_TurnLock
import IGBlueprint.Lib.N27_4_TurnRead
import IGBlueprint.Lib.N27_4_CalShift
import IGBlueprint.Lib.N6_3Nest

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem cover_calibration {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {e : Side} (h : CoverParam e Ψ j w) (k : ℝ)
    (ht : localRec_tRec Ψ j w ∈ Ioo (j.q_inc : ℝ) 1)
    (hs : (Ψ w).2.Simple) (hf : ∀ v ∈ Ico (0 : ℝ) 1, (Ψ w).2.run v ≠ pole)
    (h0 : (value ((Ψ w).2.run 0)).im = 0)
    (hh : MapsTo (fun v => value ((Ψ w).2.run v)) (Ioo 0 1) H) :
    ∃ n : ℤ, ∀ M : ℕ, ∃ q : ℚ,
      localRec_tRec Ψ j w - 1 / ((M : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < localRec_tRec Ψ j w ∧
      (j.q_inc : ℝ) < (q : ℝ) ∧
      secArgLift (Ψ w).2 q (localRec_tRec Ψ j w) -
        localRec_turnLift Ψ (addCalibration j n) w q = e.select 0 Real.pi := by
  obtain ⟨hL, harg, hloc⟩ := boundaryPassage_spec (k := k) (θ := g.β) hf
    (InjOn.mono Ico_subset_Icc_self hs) h0 (fun v hv => le_of_lt (hh hv))
  have htt : localRec_tRec Ψ j w ∈ Ioo (0 : ℝ) 1 := ⟨j.hq_inc.1.trans ht.1, ht.2⟩
  have hb := hloc _ htt
  obtain ⟨-, x, y, hR⟩ := cover_lift h k
  have hw := (cover_lift h k).1
  obtain ⟨n, hn⟩ := exists_calibrated_shift hb hR
  refine ⟨n, fun M => ?_⟩
  obtain ⟨-, -, -, hdiff, hP, -, -, -, hy0, -, hye⟩ := hR
  have harg' : localRec_arg Ψ (addCalibration j n) w =
      fun z => localRec_arg Ψ j w z + (n : ℝ) * fullTurn := by
    funext z
    show rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) -
        (limUnder atTop fun m => localRec_cdlK Ψ j w (gridPt m (localRec_ζInv Ψ j w z))).im +
        ((j.n_cal + n : ℤ) : ℝ) * fullTurn = localRec_arg Ψ j w z + (n : ℝ) * fullTurn
    unfold localRec_arg
    push_cast
    ring
  have hws := withLift_shiftSector hw n
  have hPs := pairLift_shiftSector hP n
  have hM : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  have hev : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w),
      (boundaryPassage k g.β (Ψ w).2).arg v (localRec_tRec Ψ j w) -
          (shiftSector (localRec_Robs Ψ j w).chart n).turn (y v) 0 = e.select 0 Real.pi ∧
        (y v ∈ e.ray ∧ (localRec_Robs Ψ j w).chart.f (y v) =
          (boundaryPassage k g.β (Ψ w).2).pos v) ∧ |y v| < 2 ∧
        max (j.q_inc : ℝ) (localRec_tRec Ψ j w - 1 / ((M : ℝ) + 1)) < v := by
    have h2 : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w), |y v| < 2 := by
      filter_upwards [hy0 (Metric.ball_mem_nhds (0 : ℝ) two_pos)] with v hv
      simpa [Real.dist_eq] using Metric.mem_ball.1 hv
    have h3 : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w),
        max (j.q_inc : ℝ) (localRec_tRec Ψ j w - 1 / ((M : ℝ) + 1)) < v :=
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (max_lt ht.1 (by linarith)))
    filter_upwards [hn, hye, h2, h3] with v a b c d
    exact ⟨a, b, c, d⟩
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < localRec_tRec Ψ j w from hl)
  obtain ⟨hcal, ⟨hray, hfy⟩, hy2, hmax⟩ := hsub ⟨hq1, hq2⟩
  have hqi : (j.q_inc : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hmax
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := (j.hq_inc.1.trans hqi).le
  refine ⟨q, (le_max_right _ _).trans_lt hmax, hq2, hqi, ?_⟩
  have hne : y q ≠ 0 := by
    intro h00
    have hpos : 0 < e.sign * y q := hray
    rw [h00, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hturn : localRec_turnLift Ψ (addCalibration j n) w q =
      (shiftSector (localRec_Robs Ψ j w).chart n).turn (y q) 0 := by
    refine turn_read (j := addCalibration j n) (y := y q) hy2 hne h.cont h.inj hdiff ?_ hfy h.second hPs ?_
    · rw [harg']; exact hws.1
    · rw [harg']; exact hws.2
  have hsec : secArgLift (Ψ w).2 q (localRec_tRec Ψ j w) =
      (boundaryPassage k g.β (Ψ w).2).arg q (localRec_tRec Ψ j w) :=
    secArgLift_eq_boundaryPassage_arg (k := k) (θ := g.β) hq0 hq2 ht.2 ⟨hL, harg⟩
  rw [hsec, hturn]
  exact hcal

end IGBlueprint.Lib.N27_4
