import IGBlueprint.Lib.N22_1LevGreen
import IGBlueprint.Lib.N22_1FinCap
import IGBlueprint.Lib.N22_1FinBound
import IGBlueprint.Lib.KoebeAreaBound

/-!
# Node 22.1, uniqueness: the exit time and the centre test for stopped rays

`exit_lower`, `exit_upper`: the exit time of a stopped admissible ray from a bounded window which
contains a disk about `0` lies between two deterministic times. `exists_center_adm`: one test of
mass one, off the trace at all stopped times up to `T`, reads the centre value of the mean, and its
variance off the trace at the time `u` is `κ - u` with a deterministic `κ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Lev

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

variable {V : Window} {p : Seed} {e : PlaneRay}

theorem adm_disk (h : Adm p V e) {u : ℝ} (hu : u ≤ e.exitTime V) :
    reciprocalDisk (e.trace u) u (e.inv u) := ((h.geometricTo_le hu).2.2.2 u le_rfl).2.1.1

/-- **The exit time is bounded below.** -/
theorem exit_lower {r : ℝ} (hr : 0 < r) (hV : ball (0 : ℂ) r ⊆ points V) (h : Adm p V e) :
    Real.log (r / 4) ≤ e.exitTime V := by
  have h1 := (KoebeAreaBound.exterior_estimates (adm_disk h le_rfl) (mem_insert _ _)).1
    (e.η (e.exitTime V)) fun hz =>
      connectedComponentIn_subset _ _ hz (mem_image_of_mem pt (mem_insert_of_mem _ ⟨_, mem_Iic.2 le_rfl, rfl⟩))
  have h2 : r ≤ ‖e.η (e.exitTime V)‖ := by
    by_contra hh
    exact h.leaves.1 (hV (mem_ball_zero_iff.2 (not_le.1 hh)))
  rw [Real.log_le_iff_le_exp (by positivity)]
  linarith

/-- **The exit time is bounded above.** -/
theorem exit_upper {R : ℝ} (hR : 0 < R) (h0 : (0 : ℂ) ∈ points V)
    (hV : points V ⊆ closedBall 0 R) (h : Adm p V e) : e.exitTime V ≤ Real.log R := by
  refine le_of_forall_lt fun s hs => ?_
  obtain ⟨t, hst, ht⟩ := exists_between hs
  refine hst.trans_le ?_
  have h1 : e.trace t ⊆ closedBall 0 R := by
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact hV h0
    · exact hV (h.leaves.2 u ((mem_Iic.1 hu).trans_lt ht))
  exact (Real.le_log_iff_exp_le hR).2 (exp_le_of_hull (adm_disk h ht.le) (mem_insert _ _) hR h1)

/-- What the centre test reads at the time `u`. -/
structure Reads (p : Seed) (ψ : TestC) (κ : ℝ) (e : PlaneRay) (u : ℝ) : Prop where
  off : tsupport ψ ⊆ e.outside u
  mean : ∫ z, e.mean p u z * ψ z = centerValue e p u
  var : greenCov (e.outside u) ψ ψ = κ - u
  nonneg : 0 ≤ greenCov (e.outside u) ψ ψ

/-- **The centre test for stopped rays.** -/
theorem exists_center_adm (p : Seed) (T : ℝ) : ∃ (ψ : TestC) (κ : ℝ), mass ψ = 1 ∧
    ∀ (V : Window) (e : PlaneRay), Adm p V e → ∀ u ≤ e.exitTime V, u ≤ T → Reads p ψ κ e u := by
  obtain ⟨ψ, δ, hψ0, hψ1, hδ0, hδ, hsupp, hrad⟩ := exists_annulus_test T
  obtain ⟨ρ, hδρ, hρ⟩ := exists_between hδ
  have hρ0 : 0 < ρ := hδ0.trans_lt hδρ
  refine ⟨planeTest ψ, QuantumZipper.zeroGFFTestCov (ball (0 : ℂ) ρ \ {0}) ψ ψ - Real.log ρ,
    (mass_planeTest ψ).trans hψ1, fun V e h u hu huT => ?_⟩
  have hf := adm_disk h hu
  have hBρ : closedBall (0 : ℂ) ρ ⊆ recipChart (e.inv u) '' ball 0 1 :=
    closedBall_subset_recipImage_koebe hf (hρ.trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg huT))
        QuantumZipper.CA.Koebe.koebeCovConst_pos.le))
  have hBδ : closedBall (0 : ℂ) δ ⊆ recipChart (e.inv u) '' ball 0 1 :=
    (closedBall_subset_closedBall hδρ.le).trans hBρ
  have hts := tsupport_invPush_subset hf hBδ ψ hsupp
  refine ⟨hts.trans (exterior_subset_outside hf), ?_, ?_, ?_⟩
  · have h1 := integral_extMean_invPush hf p hBδ ψ hsupp hrad 0
    rw [hψ1, mul_one, add_zero] at h1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h1
    show e.mean p u z * SupercriticalConformalCovariance.confPushTest invPlane ψ z =
      (e.extMean p u z + 0) * SupercriticalConformalCovariance.confPushTest invPlane ψ z
    by_cases hz : SupercriticalConformalCovariance.confPushTest invPlane ψ z = 0
    · rw [hz, mul_zero, mul_zero]
    · have hze : z ∈ e.exterior u := hts (subset_tsupport _ hz)
      rw [PlaneRay.mean, ite_eq_left hze, add_zero]
  · have h1 := green_fixed hf hρ0 (ball_subset_closedBall.trans hBρ) (h.compact_trace u).isClosed ψ
      hψ0 hδ0 hδρ hsupp hrad
    rw [hψ1] at h1
    exact h1.trans (by ring)
  · have hA := h.pit hu
    exact gc_nonneg (A := hA.op) hA.anch hA.ne (planeTest ψ)

end IGBlueprint.Lib.N22_1Lev
