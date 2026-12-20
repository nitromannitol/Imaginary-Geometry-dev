import IGBlueprint.Lib.N23_1SmallWindowStep
import IGBlueprint.Lib.N23_1CutGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib WinDet RadSew

/-- The actual canonical chart geometry and force read on the countable
rational cuts, retaining continuity on each cleared window. -/
def RationalWindowFull (W g : Angle) : Prop :=
  ∀ (s pole : ℚ), 0 ≤ s → ∀ (k : ℤ) (n : ℕ),
    let s' := (s : ℝ).toNNReal
    AvoidsMod pole (W s'+g s') →
    ∀ T : ℝ, 0 < T → T < 1 →
    (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ)-wOf W s' 0-2*π*k)
      (wOf W s') a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
    RadialWindowGeometry (shiftW W s') pole ((pole : ℝ)-wOf W s' 0-2*π*k) (g s') T ∧
      RadialWindowForceRead (shiftW W s') (shiftW g s') T ∧
      ContinuousOn (radialTip (shiftW W s')) {r : ℝ≥0 | (r : ℝ) ≤ T}

/-- At each rational cut there is an actual cleared chart for every
sufficiently short continuation, with the initial pole angle in the opposite
semicircle. This form allows the chart grid to be relative to that cut. -/
def LocalWindowFull (W g : Angle) : Prop :=
  ∀ s : ℚ, 0 ≤ s → let s' := (s : ℝ).toNNReal
    ∀ T : ℝ, 0 < T → T < 1 → Real.cot (1/8)*T ≤ 1/4 →
    (∀ a ∈ Icc 0 T, |W (s'+a.toNNReal)-W s'| ≤ 1/4) →
    ∃ pole y : ℝ, y ∈ Icc (π/2) (3*π/2) ∧ pole = W s'+y ∧
      RadialWindowGeometry (shiftW W s') pole y (g s') T ∧
      RadialWindowForceRead (shiftW W s') (shiftW g s') T ∧
      ContinuousOn (radialTip (shiftW W s')) {r : ℝ≥0 | (r : ℝ) ≤ T}

/-- Rational absolute-pole availability implies the local chart property. -/
theorem RationalWindowFull.local {W g : Angle} (h : RationalWindowFull W g) (hW : Continuous W) :
    LocalWindowFull W g := by
  intro s hs
  dsimp only
  intro T hT hT1 hTc hosc
  let s' := (s : ℝ).toNNReal
  obtain ⟨pole,hpole1,hpole2,havoid⟩ := exists_rat_avoids
    (show W s'+π/2 < W s'+3*π/2 by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (W s'+g s')
  let y := (pole : ℝ)-W s'
  have hy : y ∈ Icc (π/2) (3*π/2) := ⟨by dsimp [y]; linarith,by dsimp [y]; linarith⟩
  have hclear := canonical_window_clear_of_osc (continuous_wOf hW s') hy hT.le hTc (fun r hr => by
    simpa [wOf,shiftW] using hosc r hr)
  have hwin := h s pole hs 0 0 havoid T hT hT1 (by simpa [y,wOf,shiftW] using hclear)
  obtain ⟨hgeom,hread,hc⟩ := hwin
  exact ⟨pole,y,hy,by dsimp [y]; ring,by simpa [y,wOf,shiftW] using hgeom,hread,hc⟩

/-- On a compact capacity horizon, a sufficiently fine rational mesh
preserves the periodic invariant up to its final integer endpoint. -/
theorem periodicFrontier_integer_of_local {W g : Angle} (hW : Continuous W) (hg : Continuous g)
    (hgen : ∀ t, diskGenerated W t) (hwin : LocalWindowFull W g)
    (hgap : ∀ s : ℚ, 0 ≤ s → g ((s : ℝ).toNNReal) ∈ Ioo (0 : ℝ) (2*π))
    (N : ℕ) : PeriodicFrontier W g N := by
  have hWu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) ((N : ℝ≥0)+1)) hW.continuousOn
  have hFu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) ((N : ℝ≥0)+1)) (hW.add hg).continuousOn
  obtain ⟨δ,hδ,hδW⟩ := Metric.uniformContinuousOn_iff.1 hWu (1/100) (by norm_num)
  obtain ⟨δ',hδ',hδF⟩ := Metric.uniformContinuousOn_iff.1 hFu (π/2) (by positivity)
  let C := max 1 |Real.cot (1/8)|
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left ..)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max (2/δ) (2/δ')) (max 10000 (8*C)))
  have hnδ : 2/δ < (n : ℝ) := (le_max_left ..).trans_lt ((le_max_left ..).trans_lt hn)
  have hnδ' : 2/δ' < (n : ℝ) := (le_max_right ..).trans_lt ((le_max_left ..).trans_lt hn)
  have hnbig : (10000 : ℝ) < n := (le_max_left ..).trans_lt ((le_max_right ..).trans_lt hn)
  have hnC : 8*C < (n : ℝ) := (le_max_right ..).trans_lt ((le_max_right ..).trans_lt hn)
  have hnpos : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  let d : ℝ≥0 := 1/(n : ℝ≥0)
  let T : ℝ := 2/n
  have hd : (d : ℝ) = 1/(n : ℝ) := by simp [d]
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hdT : (d : ℝ) < T := by rw [hd]; dsimp [T]; gcongr; norm_num
  have hTδ : T < δ := (div_lt_iff₀ hnR).2 (by have hh := (div_lt_iff₀ hδ).1 hnδ; nlinarith)
  have hTδ' : T < δ' := (div_lt_iff₀ hnR).2 (by have hh := (div_lt_iff₀ hδ').1 hnδ'; nlinarith)
  have hT1 : T < 1 := (div_lt_iff₀ hnR).2 (by linarith)
  have hdsmall : (d : ℝ) ≤ (1/100 : ℝ)^2 := by rw [hd]; exact (div_le_iff₀ hnR).2 (by norm_num; linarith)
  have hTc : Real.cot (1/8)*T ≤ 1/4 := by
    dsimp [T]
    rw [←mul_div_assoc,div_le_iff₀ hnR]
    have hh : Real.cot (1/8) ≤ C := (le_abs_self _).trans (le_max_right ..)
    linarith
  let a (j : ℕ) : ℝ≥0 := (j : ℝ≥0)*d
  let b (j : ℕ) : ℚ := (j : ℚ)/n
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  have hab (j : ℕ) : ((b j : ℚ) : ℝ).toNNReal = a j := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by exact_mod_cast hb j)]
    simp [a,b,hd,div_eq_mul_inv]
  have ha (j : ℕ) : (a j : ℝ) = (j : ℝ)/n := by simp [a,hd,div_eq_mul_inv]
  have hsucc (j : ℕ) : a (j+1) = a j+d := by simp [a,Nat.cast_add,add_mul]
  have haN (j : ℕ) (hj : j ≤ N*n) : a j ≤ N := by
    rw [←NNReal.coe_le_coe,ha]
    simp only [NNReal.coe_natCast]
    apply (div_le_iff₀ hnR).2
    exact_mod_cast hj
  have hgap' (j : ℕ) : g (a j) ∈ Ioo (0 : ℝ) (2*π) := by rw [←hab]; exact hgap (b j) (hb j)
  have hmain (j : ℕ) (hj : j ≤ N*n) : PeriodicFrontier W g (a j) := by
    induction j with
    | zero =>
      have h0 : a 0 = 0 := by simp [a]
      rw [h0]
      have h0g := hgap' 0
      rw [h0] at h0g
      exact periodicFrontier_zero hW (hgen 0) ⟨h0g.1.le,h0g.2.le⟩
    | succ j ih =>
      have hs := haN j (Nat.le_of_succ_le hj)
      have hI (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : a j+r ∈ Icc (0 : ℝ≥0) ((N : ℝ≥0)+1) := by
        refine ⟨zero_le,add_le_add hs ?_⟩
        exact NNReal.coe_le_coe.1 (hr.trans hT1.le)
      have hIs : a j ∈ Icc (0 : ℝ≥0) ((N : ℝ≥0)+1) := ⟨zero_le,hs.trans (le_add_right le_rfl)⟩
      have hosc (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : |W (a j+r)-W (a j)| ≤ 1/100 := by
        have hdist : dist (a j+r) (a j) < δ := by
          rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]
          exact hr.trans_lt hTδ
        have h := hδW (a j+r) (hI r hr) (a j) hIs hdist
        exact (by simpa only [Real.dist_eq] using h.le)
      have hmotion : |W (a j+d)+g (a j+d)-(W (a j)+g (a j))| < π/2 := by
        have hdist : dist (a j+d) (a j) < δ' := by
          rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]
          exact hdT.trans hTδ'
        exact hδF (a j+d) (hI d hdT.le) (a j) hIs hdist
      have hlocal := hwin (b j) (hb j)
      dsimp only at hlocal
      rw [hab] at hlocal
      obtain ⟨pole,y,hy,hpole,hgeom',hread,hc⟩ := hlocal T hT hT1 hTc (fun r hr =>
        (hosc r.toNNReal (by rw [Real.coe_toNNReal _ hr.1]; exact hr.2)).trans (by norm_num))
      have hnext := (ih (Nat.le_of_succ_le hj)).step_of_small_window hW (fun r _ => hgen r) hdpos hdT hgeom' hread hc hy
        (k := 0) (by simpa using hpole) (hgap' j) (by rw [←hsucc]; exact hgap' (j+1)) hdsmall
        (fun r hr => hosc r ((NNReal.coe_le_coe.2 hr).trans hdT.le)) hmotion
      rwa [hsucc]
  have hlast : a (N*n) = N := by
    apply NNReal.coe_injective
    rw [ha]
    simp only [Nat.cast_mul,NNReal.coe_natCast]
    field_simp
  rw [←hlast]
  exact hmain (N*n) le_rfl

theorem periodicFrontier_integer {W g : Angle} (hW : Continuous W) (hg : Continuous g)
    (hgen : ∀ t, diskGenerated W t) (hwin : RationalWindowFull W g)
    (hgap : ∀ s : ℚ, 0 ≤ s → g ((s : ℝ).toNNReal) ∈ Ioo 0 (2*π))
    (N : ℕ) : PeriodicFrontier W g N :=
  periodicFrontier_integer_of_local hW hg hgen (hwin.local hW) hgap N

end IGBlueprint.Lib.N23_1
