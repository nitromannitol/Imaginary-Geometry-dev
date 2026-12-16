import IGBlueprint.Lib.N6_1Geom
import IGBlueprint.Lib.N6_1C9P
import InteractingSLE.Spec.Sec7.LocalExtASetup
import InteractingSLE.Spec.Supplement.GB8EnergyKoebe

/-!
# Node 6.1: the small stop

The stop `T` is the local stop of Aux. lemma 55 (`LocalExt.localStop`) with a radius `r` that is
a seed radius for both words and with `5r/8` below the distance of the boxes from `0`.

* `exists_radius`: such a radius;
* `eta_ne_of_far`: the trace at time `s` avoids every point of the closed upper half-plane outside
  a closed ball containing the hull at time `s`;
* `notMem_union_of_le`: up to the stop, the trace stays out of the boxes;
* `goodWord_of_path`: at a positive time before the horizon of a local path of `v`, with the driver
  within `r/4` of `0` and separated images, the word seen from the driver is good.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow

/-! ### The radius -/

theorem isSeedRadius_mono {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {r r' : ℝ}
    (h : LocalExt.IsSeedRadius xL xR r) (hr' : 0 < r') (hle : r' ≤ r) :
    LocalExt.IsSeedRadius xL xR r' :=
  ⟨hr', fun i hi => lt_of_le_of_lt (by linarith) (h.2.1 i hi),
    fun j hj => lt_of_le_of_lt (by linarith) (h.2.2 j hj)⟩

/-- The boxes stay at a positive distance from `0`. -/
theorem exists_unionDist {L : Boxes} (hL : L.valid) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ L.union, d ≤ ‖value p‖ := by
  obtain ⟨d, hd, hdk⟩ := LocalExt.exists_pos_le_of_fintype (fun i => |L.x i| - L.r i)
    fun i => by have := (hL.1 i).2; linarith
  refine ⟨d, hd, fun p hp => ?_⟩
  obtain ⟨-, -, i, hi⟩ := hp
  have h1 := hdk i
  have h2 : ‖((L.x i : ℝ) : ℂ)‖ ≤ ‖value p‖ + ‖value p - (L.x i : ℂ)‖ := by
    have := norm_sub_le (value p) (value p - (L.x i : ℂ))
    rwa [sub_sub_cancel] at this
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  linarith

/-- **A radius for the stop.** -/
theorem exists_radius {L : Boxes} (hL : L.valid) (w v : Word) :
    ∃ r : ℝ, LocalExt.IsSeedRadius w.xL w.xR r ∧ LocalExt.IsSeedRadius v.xL v.xR r ∧
      ∀ p ∈ L.union, 5 * r / 8 < ‖value p‖ := by
  obtain ⟨d, hd, hdp⟩ := exists_unionDist hL
  set r := min (min (LocalExt.seedRadius w.xL w.xR) (LocalExt.seedRadius v.xL v.xR)) (d / 2)
  have hr : 0 < r := lt_min (lt_min (LocalExt.seedRadius_pos _ _) (LocalExt.seedRadius_pos _ _))
    (by linarith)
  refine ⟨r, isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr
      ((min_le_left _ _).trans (min_le_left _ _)),
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr
      ((min_le_left _ _).trans (min_le_right _ _)), fun p hp => ?_⟩
  have h1 : r ≤ d / 2 := min_le_right _ _
  have h2 := hdp p hp
  linarith

/-! ### The trace avoids far points -/

/-- **The trace avoids the points outside a ball containing the hull.** -/
theorem eta_ne_of_far {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) {R : ℝ} (hR : 0 < R)
    (hK : QuantumZipper.fwdHull a.realDriver s ⊆ closedBall 0 R) {z : ℂ} (hz : 0 ≤ z.im)
    (hzR : R < ‖z‖) : a.η s ≠ z := by
  have hU : Continuous a.realDriver := continuous_realDriver hW
  have hU0 : a.realDriver 0 = 0 := realDriver_zero hW0
  have hsol : ∃ u, QuantumZipper.IsForwardSol a.realDriver z s u := by
    rcases lt_or_eq_of_le hz with hpos | hzero
    · refine QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull s.coe_nonneg hpos fun hzK => ?_
      have := hK hzK
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    · have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [← hzero])
      have hnz : ‖z‖ = |z.re| := by rw [hzre, Complex.norm_real, Real.norm_eq_abs]; simp
      have hρ : 0 < ‖z‖ - R := by linarith
      have h := Supp8.GB8.alive_of_ball (W := a.realDriver) hU hU0 s.coe_nonneg hρ
        (x := z.re) (by rw [← hnz]; linarith) fun y hy _ hyK => by
          have h1 := hK hyK
          rw [mem_closedBall, dist_zero_right] at h1
          rw [mem_ball, dist_eq_norm] at hy
          have h2 : ‖z‖ ≤ ‖y‖ + ‖y - (z.re : ℂ)‖ := by
            have := norm_sub_le y (y - (z.re : ℂ))
            rw [sub_sub_cancel] at this
            have e3 : ‖z‖ = ‖((z.re : ℝ) : ℂ)‖ := by rw [hnz, Complex.norm_real, Real.norm_eq_abs]
            rw [e3]; exact this
          linarith
      obtain ⟨u, hu⟩ := h (z.re : ℂ) (mem_ball_self (by linarith))
      exact ⟨u, hzre ▸ hu⟩
  intro he
  obtain ⟨u, hu⟩ := hsol
  have htip := InteractingSLE.IsGeneratingTrace.tendsto_fwdMapInv_tip hg.1 hW.continuousOn hW0 hs
  rw [he] at htip
  exact Supp8.GB6.not_isForwardSol_of_tip (U := a.realDriver) hU hU0 s.coe_nonneg htip hu

/-- **Up to the stop, the trace stays out of the boxes.** -/
theorem notMem_union_of_le {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {L : Boxes} {r : ℝ} (hr : 0 < r)
    (hfar : ∀ p ∈ L.union, 5 * r / 8 < ‖value p‖) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ LocalExt.localStopPath r a.life a.W) (hsl : (s : ℝ≥0∞) < a.life) :
    pt (a.η s) ∉ L.union := by
  intro hU
  have hK := LocalExt.fwdHull_subset_closedBall_of_le_localStopPath hW.continuousOn hW0 hr hs hsl
  exact eta_ne_of_far hg hW hW0 hsl (by positivity) hK (hg.2.1 s hsl.le) (hfar _ hU) rfl

/-! ### The word seen from the driver -/

/-- **The word seen from the driver is good** at a positive time before the horizon. -/
theorem goodWord_of_path {q : ℝ} {v : Word} {W' : ℝ≥0 → ℝ} {VL' : Fin v.left.length → ℝ≥0 → ℝ}
    {VR' : Fin v.right.length → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {σ : ℝ≥0∞}
    (hp : IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR W' VL' VR' b σ) (hord : v.ordered)
    (hready : ¬ ForceWord.ThresholdCondition v.ρL v.ρR 0 v.xL v.xR) {r : ℝ}
    (hr : LocalExt.IsSeedRadius v.xL v.xR r) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < σ)
    (hWT : |W' T| ≤ r / 4) (hsep : ∀ i j, VL' i T < VR' j T) :
    Assembly2.GoodWord v.ρL v.ρR
      ((fun i => VL' i T - W' T), (fun j => VR' j T - W' T)) := by
  refine ⟨fun i j => by have := hsep i j; simp only; linarith, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    have := hp.antitone_vL hT hij
    simp only; linarith
  · intro i; have := hp.vL_le_w hT i; simp only; linarith
  · intro i j hij
    have := hp.monotone_vR hT hij
    simp only; linarith
  · intro j; have := hp.w_le_vR hT j; simp only; linarith
  · have hJR : ∀ i, v.xR i ≠ 0 → VR' i T - W' T ≠ 0 := fun i hi => by
      have := LocalExt.seven_mul_le_vR_sub hp hord hr hi hT hWT
      have := hr.1
      intro h0; linarith
    have hJL : ∀ i, v.xL i ≠ 0 → VL' i T - W' T ≠ 0 := fun i hi => by
      have := LocalExt.seven_mul_le_sub_vL hp hord hr hi hT hWT
      have := hr.1
      intro h0; linarith
    have hMR : ∀ i j, v.xR i = 0 → v.xR j = 0 → VR' i T - W' T = VR' j T - W' T :=
      fun i j hi hj => by rw [LocalExt.vR_eq_vR_of_xR_eq_zero hp hi hj hT]
    have hML : ∀ i j, v.xL i = 0 → v.xL j = 0 → VL' i T - W' T = VL' j T - W' T :=
      fun i j hi hj => by rw [LocalExt.vL_eq_vL_of_xL_eq_zero hp hi hj hT]
    simp only [ForceWord.ThresholdCondition, not_or, not_le] at hready ⊢
    obtain ⟨hsL, hsR⟩ := hready
    have hsL' : -2 < ∑ i ∈ Finset.univ.filter (fun i => v.xL i = 0), v.ρL i := by
      simpa only [eq_comm] using hsL
    have hsR' : -2 < ∑ i ∈ Finset.univ.filter (fun i => v.xR i = 0), v.ρR i := by
      simpa only [eq_comm] using hsR
    constructor
    · rcases LocalExt.sum_filter_eq_zero_or_seed v.xL (fun i => VL' i T - W' T) v.ρL 0 hJL hML
        with h | h <;> rw [h] <;> linarith
    · rcases LocalExt.sum_filter_eq_zero_or_seed v.xR (fun i => VR' i T - W' T) v.ρR 0 hJR hMR
        with h | h <;> rw [h] <;> linarith

end IGBlueprint.Lib.N6_1
