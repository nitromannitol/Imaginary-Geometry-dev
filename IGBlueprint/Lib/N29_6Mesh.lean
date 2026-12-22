import IGBlueprint.Lib.N29_6Defs

/-!
The mesh piece of node 29.6: every rational restart of a generated ray has a periodic frontier up
to a time at which the gap is strictly inside the circle. The dyadic frontier induction runs along
the rational grid and ends with one shorter step to the real terminal time.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_6
open N23_1 N22_1 RadSew

/-- A periodic frontier at an arbitrary positive time whose final gap is inside the circle. -/
theorem periodicFrontier_of_local {W g : Angle} (hW : Continuous W) (hg : Continuous g)
    (hgen : ∀ t, diskGenerated W t) (hwin : LocalWindowFull W g)
    (hgap : ∀ s : ℚ, 0 ≤ s → g ((s : ℝ).toNNReal) ∈ Ioo (0 : ℝ) (2*π))
    (b : ℝ≥0) (hb0 : 0 < b) (hend : g b ∈ Ioo (0 : ℝ) (2*π)) : PeriodicFrontier W g b := by
  set N : ℕ := ⌈(b : ℝ)⌉₊ with hN
  have hbN : b ≤ (N : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact Nat.le_ceil _
  have hWu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ≥0) ((N : ℝ≥0)+1)) hW.continuousOn
  have hFu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ≥0) ((N : ℝ≥0)+1)) (hW.add hg).continuousOn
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
  have hdsmall : (d : ℝ) ≤ (1/100 : ℝ)^2 := by
    rw [hd]; exact (div_le_iff₀ hnR).2 (by norm_num; linarith)
  have hTc : Real.cot (1/8)*T ≤ 1/4 := by
    dsimp [T]
    rw [←mul_div_assoc,div_le_iff₀ hnR]
    have hh : Real.cot (1/8) ≤ C := (le_abs_self _).trans (le_max_right ..)
    linarith
  let a (j : ℕ) : ℝ≥0 := (j : ℝ≥0)*d
  let q (j : ℕ) : ℚ := (j : ℚ)/n
  have hq (j : ℕ) : 0 ≤ q j := by dsimp [q]; positivity
  have haq (j : ℕ) : ((q j : ℚ) : ℝ).toNNReal = a j := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq j)]
    simp [a,q,hd,div_eq_mul_inv]
  have ha (j : ℕ) : (a j : ℝ) = (j : ℝ)/n := by simp [a,hd,div_eq_mul_inv]
  have hsucc (j : ℕ) : a (j+1) = a j+d := by simp [a,Nat.cast_add,add_mul]
  have hgap' (j : ℕ) : g (a j) ∈ Ioo (0 : ℝ) (2*π) := by rw [←haq]; exact hgap (q j) (hq j)
  have hstep (j : ℕ) (hs : a j ≤ N) (h : PeriodicFrontier W g (a j)) (t' : ℝ≥0) (ht' : 0 < t')
      (htd : t' ≤ d) (hendj : g (a j+t') ∈ Ioo (0 : ℝ) (2*π)) : PeriodicFrontier W g (a j+t') := by
    have htdR : (t' : ℝ) ≤ d := NNReal.coe_le_coe.2 htd
    have htT : (t' : ℝ) < T := htdR.trans_lt hdT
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
    have hmotion : |W (a j+t')+g (a j+t')-(W (a j)+g (a j))| < π/2 := by
      have hdist : dist (a j+t') (a j) < δ' := by
        rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]
        exact htT.trans hTδ'
      exact hδF (a j+t') (hI t' htT.le) (a j) hIs hdist
    have hlocal := hwin (q j) (hq j)
    dsimp only at hlocal
    rw [haq] at hlocal
    obtain ⟨pole,y,hy,hpole,hgeom',hread,hc⟩ := hlocal T hT hT1 hTc (fun r hr =>
      (hosc r.toNNReal (by rw [Real.coe_toNNReal _ hr.1]; exact hr.2)).trans (by norm_num))
    exact h.step_of_small_window hW (fun r _ => hgen r) ht' htT hgeom' hread hc hy
      (k := 0) (by simpa using hpole) (hgap' j) hendj (htdR.trans hdsmall)
      (fun r hr => hosc r ((NNReal.coe_le_coe.2 hr).trans htT.le)) hmotion
  have hmain (j : ℕ) (hj : a j < b) : PeriodicFrontier W g (a j) := by
    induction j with
    | zero =>
      have h0 : a 0 = 0 := by simp [a]
      rw [h0]
      have h0g := hgap' 0
      rw [h0] at h0g
      exact periodicFrontier_zero hW (hgen 0) ⟨h0g.1.le,h0g.2.le⟩
    | succ j ih =>
      have hjlt : a j < b := lt_of_le_of_lt (by rw [hsucc]; exact le_self_add) hj
      have h := hstep j (hjlt.le.trans hbN) (ih hjlt) d hdpos le_rfl
        (by rw [←hsucc]; exact hgap' (j+1))
      rwa [hsucc]
  set x : ℝ := (b : ℝ)*n with hx
  have hx0 : 0 < x := mul_pos (NNReal.coe_pos.2 hb0) hnR
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx0).ne'
  set J := ⌈x⌉₊ - 1 with hJ
  have hJR : (J : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by rw [hJ, Nat.cast_sub hc1, Nat.cast_one]
  have hJlt : a J < b := by
    rw [← NNReal.coe_lt_coe, ha, div_lt_iff₀ hnR, ← hx, hJR]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have hJle : b ≤ a J + d := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, ha, hd, ← add_div, le_div_iff₀ hnR, ← hx, hJR]
    have := Nat.le_ceil x
    linarith
  have hsum : a J + (b - a J) = b := add_tsub_cancel_of_le hJlt.le
  have h := hstep J (hJlt.le.trans hbN) (hmain J hJlt) (b - a J) (tsub_pos_of_lt hJlt)
    (tsub_le_iff_left.2 hJle) (by rw [hsum]; exact hend)
  rwa [hsum] at h

variable {e : PlaneRay} {t : ℝ}

theorem mesh (hg : e.generated) (hc : Continuous e.X) (hw : Windows e)
    (hx : e.X t ∈ Ioo 0 fullTurn) : Mesh e t := by
  intro s hs
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u =>
    (hg (u + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
  set W : Angle := (e.inward s).W with hW
  set g : Angle := fun r => 2 * π - e.X ((s : ℝ) + r) with hg'
  have hWval : W = fun r : ℝ≥0 => e.w s - (e.U ((s : ℝ) + r) - e.U s) := rfl
  have hWc : Continuous W := by
    rw [hWval]
    exact continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub
      continuous_const)
  have hgc : Continuous g := continuous_const.sub
    (hc.comp (continuous_const.add NNReal.continuous_coe))
  have hgen : ∀ r, diskGenerated W r := fun r => by
    have hle : (s : ℝ) ≤ s + r := le_add_of_nonneg_right r.coe_nonneg
    exact (((hg (s + r)).2.2.2 s hle).2.2.2 r le_rfl).1
  have hb : (((t - (s : ℝ)).toNNReal : ℝ≥0) : ℝ) = t - s := Real.coe_toNNReal _ (by linarith)
  refine periodicFrontier_of_local hWc hgc hgen (hw s).1 (hw s).2 _
    (Real.toNNReal_pos.2 (by linarith)) ?_
  have hgb : g (t - (s : ℝ)).toNNReal = 2 * π - e.X t := by
    simp only [hg', hb, add_sub_cancel]
  rw [hgb]
  change e.X t ∈ Ioo 0 (2 * π) at hx
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

end IGBlueprint.Lib.N29_6
