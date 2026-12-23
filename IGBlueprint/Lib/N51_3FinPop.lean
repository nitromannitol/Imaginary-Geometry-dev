import IGBlueprint.Lib.N51_3FinBub

/-!
# Node 51.3: a small set is swallowed in each time interval

`pop`: near an interior visit at the time `t₀` there are times `q < r` in the given interval and an open set `O` in the domain at the time `q`, such
that at the time `r` the component of each point of `O` off the path is in a compact subset `E` of the open half-plane. `Pops`: the same for a
curve, with a boundary target `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull fwdMapInv fwdMap)
open QuantumZipper.RS (shiftDrive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N33_1FinHo
open IGBlueprint.Lib.N33_1Fin (real_cont real_zero real_eta nice_trace)
open IGBlueprint.Lib.N36_2Fin (Past)

local notation "ℍp" => QuantumZipper.H

variable {a : Stage}

/-- A component off the path up to `r` which is swallowed after `q` is swallowed as a whole. -/
theorem comp_swallowed (ha : Nice a) {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) {z : ℂ} (h1 : z ∈ fwdHull a.realDriver r) (h2 : z ∉ fwdHull a.realDriver q)
    (h3 : z ∉ gm a '' Icc 0 r) :
    connectedComponentIn (ℍp \ gm a '' Icc 0 r) z ⊆ fwdHull a.realDriver r \ fwdHull a.realDriver q := by
  have hcl : ∀ s, IsClosed (gm a '' Icc 0 s) := fun s => (isCompact_Icc.image (real_eta ha)).isClosed
  have hull : ∀ s, 0 ≤ s → ∀ y, y ∉ gm a '' Icc 0 s →
      (y ∈ fwdHull a.realDriver s ↔ y ∈ ℍp ∧ Bornology.IsBounded (connectedComponentIn (ℍp \ gm a '' Icc 0 s) y)) := fun s hs y hy => by
    have e := (nice_trace ha (s + 1)).2.2 s hs (by linarith)
    have e' : (fun s : ℝ => a.η s.toNNReal) '' Icc 0 s = gm a '' Icc 0 s := rfl
    rw [e, e']
    show (y ∈ ℍp ∧ (y ∈ closure (gm a '' Icc 0 s) ∨ _)) ↔ _
    rw [(hcl s).closure_eq]
    exact and_congr_right fun _ => or_iff_right hy
  intro y hy
  have hyU := connectedComponentIn_subset _ _ hy
  have hr := hq.trans hqr
  refine ⟨(hull r hr y hyU.2).2 ⟨hyU.1, ?_⟩, fun h => h2 ?_⟩
  · rw [← connectedComponentIn_eq hy]; exact ((hull r hr z h3).1 h1).2
  · have hsub : gm a '' Icc 0 q ⊆ gm a '' Icc 0 r := image_mono (Icc_subset_Icc_right hqr)
    have hyq : y ∉ gm a '' Icc 0 q := fun h' => hyU.2 (hsub h')
    have hzq : z ∉ gm a '' Icc 0 q := fun h' => h3 (hsub h')
    refine (hull q hq z hzq).2 ⟨h1.1, ?_⟩
    have h4 : y ∈ connectedComponentIn (ℍp \ gm a '' Icc 0 q) z :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (show z ∈ ℍp \ gm a '' Icc 0 r from ⟨h1.1, h3⟩))
        ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right hsub)) hy
    rw [connectedComponentIn_eq h4]
    exact ((hull q hq y hyq).1 h).2

/-- The hulls of a continuous driver are small at small times. -/
theorem hull_small {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ u, 0 < u → u < η → ∀ z ∈ fwdHull W u, ‖z‖ < δ := by
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hW.continuousAt (δ / 4) (by linarith : (0:ℝ) < δ / 4)
  refine ⟨min η ((δ / 12) ^ 2), lt_min hη (by positivity), fun u hu hu' z hz => ?_⟩
  have h1 : ∀ r ∈ Icc (0:ℝ) u, |W r| ≤ δ / 4 := fun r hr => by
    have := h (x := r) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hr.2.trans_lt (hu'.trans_le (min_le_left _ _)))
    rw [hW0, Real.dist_eq, sub_zero] at this; exact this.le
  have h2 := QuantumZipper.CaraR.fwdHull_subset_closedBall hW hu h1 hz
  rw [Metric.mem_closedBall, dist_zero_right] at h2
  have h3 : Real.sqrt u ≤ δ / 12 := by
    rw [show δ / 12 = Real.sqrt ((δ / 12) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (hu'.trans_le (min_le_right _ _)).le
  linarith

/-- **A small set is swallowed.** -/
theorem pop (ha : Nice a) (hh : Halves a) {t₀ s t : ℝ} (hs : 0 ≤ s) (h1 : s < t₀) (h2 : t₀ < t) (hz : 0 < (gm a t₀).im) :
    ∃ q r, s < q ∧ q < r ∧ r < t ∧ ∃ O E : Set ℂ, IsOpen O ∧ O.Nonempty ∧ O ⊆ ℍp \ fwdHull a.realDriver q ∧ IsCompact E ∧ E ⊆ ℍp ∧
      ∀ z ∈ O, z ∉ gm a '' Icc 0 r → connectedComponentIn (ℍp \ gm a '' Icc 0 r) z ⊆ E := by
  have hW := real_cont ha
  have hW0 := real_zero ha
  have ht0 : 0 < t₀ := hs.trans_lt h1
  have hc : Continuous (gm a) := real_eta ha
  obtain ⟨ε, hε, hF⟩ := hh t₀ ht0 hz
  obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const (Complex.continuous_im.comp hc)) t₀ hz
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max s (max (t₀ - ε) (t₀ - d)) < t₀ from max_lt h1 (max_lt (by linarith) (by linarith)))
  have hsq : s < q := (le_max_left _ _).trans_lt hq1
  have hq3 : t₀ - ε < q := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hq1
  have hq4 : t₀ - d < q := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hq1
  have hq0 : (0:ℝ) < q := hs.trans_lt hsq
  have hqi : 0 < (gm a q).im := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  set ρ := (gm a q).im / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  have hball : Metric.closedBall (gm a q) ρ ⊆ ℍp := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h3 := (Complex.abs_im_le_norm (y - gm a q)).trans hy
    rw [Complex.sub_im] at h3
    show 0 < y.im
    linarith [(abs_le.1 h3).1]
  have htip := InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT (nice_trace ha q) hW hW0 hq0 hc.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 htip ρ hρ0
  have hS := QuantumZipper.RS.continuous_shiftDrive hW (q : ℝ)
  obtain ⟨η, hη, hsm⟩ := hull_small hS (QuantumZipper.RS.shiftDrive_zero _ _) hδ
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show (0:ℝ) < min η (min (t - q) (t₀ + ε - q)) from
    lt_min hη (lt_min (by linarith) (by linarith)))
  have hu3 : (u:ℝ) < η := hu2.trans_le (min_le_left _ _)
  have hu4 : (u:ℝ) < t - q := hu2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu5 : (u:ℝ) < t₀ + ε - q := hu2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e, he, hhb⟩ := hF q u hq0.le hq3 hu1 (by linarith)
  have hadd := QuantumZipper.fwdHull_add_diff hW hq0.le hu1.le
  refine ⟨q, q + u, hsq, by linarith, by linarith, (ℍp \ fwdHull a.realDriver q) ∩ fwdMap a.realDriver q ⁻¹' Metric.ball 0 e,
    Metric.closedBall (gm a q) ρ, ?_, ?_, inter_subset_left, isCompact_closedBall _ _, hball, ?_⟩
  · exact (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW hq0.le).continuousOn.isOpen_inter_preimage
      (QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW hq0.le) Metric.isOpen_ball
  · have h3 : ((e / 2 : ℝ) : ℂ) * Complex.I ∈ ℍp := by show 0 < (((e / 2 : ℝ) : ℂ) * Complex.I).im; simp; linarith
    refine ⟨fwdMapInv a.realDriver q (((e / 2 : ℝ) : ℂ) * Complex.I), QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hq0.le h3, ?_⟩
    rw [mem_preimage, QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hq0.le h3, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rintro z ⟨hz1, hz2⟩ hz3
    have h4 : fwdMap a.realDriver q z ∈ fwdHull (shiftDrive a.realDriver q) u :=
      hhb _ (QuantumZipper.FwdHolo.mapsTo_fwdMap hW hq0.le hz1) (by rwa [mem_preimage, Metric.mem_ball, dist_zero_right] at hz2)
    have h5 : z ∈ fwdHull a.realDriver (q + u) \ fwdHull a.realDriver q := by rw [hadd]; exact ⟨hz1, h4⟩
    have h6 := comp_swallowed ha hq0.le (by linarith : (q:ℝ) ≤ q + u) h5.1 h5.2 hz3
    refine h6.trans fun y hy => ?_
    rw [hadd] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have h7 := hsm u hu1 hu3 _ hy2
    have h8 := hδ' (QuantumZipper.FwdHolo.mapsTo_fwdMap hW hq0.le hy1) (by rw [dist_zero_right]; exact h7)
    rw [QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hq0.le hy1] at h8
    exact Metric.ball_subset_closedBall h8

end IGBlueprint.Lib.N51_3Fin
