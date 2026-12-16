import IGBlueprint.Lib.N1_2Axis
import InteractingSLE.Foundations.Loewner.YuanCorollary13Slit
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Spec.Sec2.OneForceLaw

/-!
# The explicit stage law with zero driver (node 1.2, clauses 2–3)

For the zero driver the hull at time `t` is the slit `(0, 2i√t]`, the trace is `η t = 2i√t`,
and a force point `x ≥ 0` moves as `√(x² + 4t)`. This file checks the pathwise parts: the
generating trace, the force images and the integrated SLE path conditions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology intervalIntegral
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

/-! ### Real calculus -/

theorem hasDerivAt_sqrt_lin {c r : ℝ} (hr : 0 < c + 4 * r) :
    HasDerivAt (fun r : ℝ => Real.sqrt (c + 4 * r)) (2 / Real.sqrt (c + 4 * r)) r := by
  have h1 : HasDerivAt (fun r : ℝ => c + 4 * r) 4 r := by
    simpa using ((hasDerivAt_id r).const_mul (4 : ℝ)).const_add c
  have hs : 0 < Real.sqrt (c + 4 * r) := Real.sqrt_pos.2 hr
  convert h1.sqrt hr.ne' using 1
  rw [div_eq_div_iff hs.ne' (mul_pos two_pos hs).ne']
  ring

theorem sqrt_lin_integral {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    IntervalIntegrable (fun r : ℝ => 2 / Real.sqrt (c + 4 * r)) volume 0 t ∧
    ∫ r in (0 : ℝ)..t, 2 / Real.sqrt (c + 4 * r) = Real.sqrt (c + 4 * t) - Real.sqrt c := by
  have hcont : ContinuousOn (fun r : ℝ => Real.sqrt (c + 4 * r)) (Icc 0 t) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hd : ∀ r ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun r : ℝ => Real.sqrt (c + 4 * r)) (2 / Real.sqrt (c + 4 * r)) r :=
    fun r hr => hasDerivAt_sqrt_lin (by linarith [hr.1])
  have hint : IntervalIntegrable (fun r : ℝ => 2 / Real.sqrt (c + 4 * r)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      (integrableOn_deriv_of_nonneg hcont hd fun r _ => by positivity)
  refine ⟨hint, ?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le ht hcont hd hint]
  simp

/-! ### Item 3: the hull and the trace of the zero driver -/

/-- The trace of the zero driver, `η t = 2i√t`. -/
def eta0 (t : ℝ≥0) : ℂ := ((2 * Real.sqrt t : ℝ) : ℂ) * Complex.I

theorem continuous_eta0 : Continuous eta0 := by
  unfold eta0
  exact (Complex.continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_sqrt.comp NNReal.continuous_coe))).mul continuous_const

theorem fwdHull_zero_eq {t : ℝ} (ht : 0 ≤ t) :
    QuantumZipper.fwdHull (fun _ => (0 : ℝ)) t = seg (2 * Real.sqrt t) := by
  ext z
  by_cases hz : z ∈ QuantumZipper.H
  · rw [InteractingSLE.YuanCorollary13.mem_fwdHull_zero_iff ht hz]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hz, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  · exact ⟨fun h => absurd h.1 hz, fun h => absurd h.2.1 hz⟩

theorem H_diff_eta0 (t : ℝ≥0) :
    QuantumZipper.H \ eta0 '' Icc 0 t = QuantumZipper.H \ seg (2 * Real.sqrt t) := by
  ext z
  refine and_congr_right fun hz => not_congr ?_
  have hz' : 0 < z.im := hz
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨axis_re _, hz', ?_⟩
    rw [eta0, axis_im]
    have := Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 hs.2)
    linarith
  · rintro ⟨hre, -, hle⟩
    refine ⟨((z.im / 2) ^ 2).toNNReal, ⟨(zero_le : (0 : ℝ≥0) ≤ _), ?_⟩, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sq_nonneg _)]
      have h1 : z.im / 2 ≤ Real.sqrt t := by linarith
      have h2 := Real.sq_sqrt (NNReal.coe_nonneg t)
      nlinarith
    · apply Complex.ext
      · rw [eta0, axis_re, hre]
      · rw [eta0, axis_im, Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq (by linarith)]
        ring

theorem isFilling_eta0 (t : ℝ≥0) :
    InteractingSLE.IsFilling (QuantumZipper.fwdHull (fun _ => (0 : ℝ)) t) (eta0 '' Icc 0 t) := by
  rw [fwdHull_zero_eq (NNReal.coe_nonneg t)]
  unfold InteractingSLE.IsFilling
  rw [H_diff_eta0]
  set h := 2 * Real.sqrt t with hh
  have hh0 : 0 ≤ h := by positivity
  have hmem : ∀ M : ℝ, h < M → ((M : ℂ) * Complex.I) ∈ QuantumZipper.H \ seg h := by
    intro M hM
    refine ⟨?_, fun hs => ?_⟩
    · show 0 < ((M : ℂ) * Complex.I).im
      rw [axis_im]
      linarith
    · have := hs.2.2
      rw [axis_im] at this
      linarith
  refine ⟨⟨_, hmem (h + 1) (by linarith), ?_⟩, ?_⟩
  · rw [(isPreconnected_H_diff_seg hh0).connectedComponentIn (hmem (h + 1) (by linarith))]
  · intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    have hM : h < max C h + 1 := by linarith [le_max_right C h]
    have := hC _ (hmem _ hM)
    have hpos : 0 < max C h + 1 := by linarith
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos] at this
    linarith [le_max_left C h]

theorem isGeneratingTrace_eta0 :
    InteractingSLE.IsGeneratingTrace (fun _ => 0) ⊤ eta0 := by
  refine ⟨?_, continuous_eta0.continuousOn, fun t _ => isFilling_eta0 t⟩
  simp [eta0]

/-! ### Item 5: force images of the zero driver -/

section ForceImages

open InteractingSLE.MartChar.RealFlow

theorem isPosSol_zero {y t : ℝ} (hy : 0 < y) :
    IsPosSol (fun _ => (0 : ℝ)) y t (fun s => Real.sqrt (y ^ 2 + 4 * s)) := by
  refine ⟨(Real.continuous_sqrt.comp
    (continuous_const.add (continuous_const.mul continuous_id))).continuousOn, fun s hs => ⟨?_, ?_⟩⟩
  · exact Real.sqrt_pos.2 (by nlinarith [hs.1])
  · beta_reduce
    rw [(sqrt_lin_integral (sq_nonneg y) hs.1).2, Real.sqrt_sq hy.le]
    ring

theorem rightImg_zero_driver {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    rightImg (fun _ => (0 : ℝ)) x t = Real.sqrt (x ^ 2 + 4 * t) := by
  have hw : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hg : ∀ y, 0 < y → Alive (fun _ => (0 : ℝ)) y t ∧
      gImg (fun _ => (0 : ℝ)) y t = Real.sqrt (y ^ 2 + 4 * t) := by
    intro y hy
    have hX := isPosSol_zero (t := t) hy
    refine ⟨⟨_, hX⟩, ?_⟩
    simp only [gImg, cflow_eq_of_isPosSol hw hX ⟨ht, le_rfl⟩, zero_add]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_)
    (le_csInf (imgSet_nonempty hw x ht) ?_)
  · obtain ⟨hA, hG⟩ := hg (x + δ) (by linarith)
    refine (rightImg_le_gImg hw ht (by linarith) hA).trans ?_
    rw [hG]
    have h1 : x ≤ Real.sqrt (x ^ 2 + 4 * t) := by
      calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    have h2 := Real.sq_sqrt (show 0 ≤ x ^ 2 + 4 * t by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 hδ.le
    calc Real.sqrt ((x + δ) ^ 2 + 4 * t) ≤ Real.sqrt ((Real.sqrt (x ^ 2 + 4 * t) + δ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (x ^ 2 + 4 * t) + δ := Real.sqrt_sq (by positivity)
  · rintro _ ⟨y, hxy, hy, rfl⟩
    rw [(hg y (by linarith)).2]
    exact Real.sqrt_le_sqrt (by nlinarith)

end ForceImages

theorem isRightForceImage_zero {x : ℝ} (hx : 0 ≤ x) :
    InteractingSLE.IsRightForceImage (fun _ => 0) x (fun t => Real.sqrt (x ^ 2 + 4 * (t : ℝ))) :=
  InteractingSLE.Certify2426.isRightForceImage_iff.2 ⟨continuous_const, rfl, hx, fun t =>
    (rightImg_zero_driver hx (NNReal.coe_nonneg t)).symm⟩

theorem isLeftForceImage_zero {x : ℝ} (hx : 0 ≤ x) :
    InteractingSLE.IsLeftForceImage (fun _ => 0) (-x)
      (fun t => -Real.sqrt (x ^ 2 + 4 * (t : ℝ))) := by
  refine InteractingSLE.Certify2426.isLeftForceImage_iff.2
    ⟨continuous_const, rfl, by linarith, fun t => ?_⟩
  show -Real.sqrt (x ^ 2 + 4 * (t : ℝ)) =
    -InteractingSLE.MartChar.RealFlow.rightImg (fun _ : ℝ => -(0 : ℝ)) (-(-x)) t
  rw [neg_neg, neg_zero, rightImg_zero_driver hx (NNReal.coe_nonneg t)]

/-! ### Item 4: the integrated path conditions -/

theorem fin_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (i j : Fin n) : i = j :=
  Fin.ext (by have := i.isLt; have := j.isLt; omega)

/-- The pathwise conditions of an integrated `SLE_0` evolution for at most one force point on
each side, all weights zero, with the driver `0` and the force points `±√(x² + 4t)`. -/
theorem isIntegratedSLEPath_zero {nL nR : ℕ} (hnL : nL ≤ 1) (hnR : nR ≤ 1)
    (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (hxL : ∀ i, xL i ≤ 0) (hxR : ∀ i, 0 ≤ xR i) (hρL : ∀ i, ρL i = 0) (hρR : ∀ i, ρR i = 0)
    (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ)
    (hvL : ∀ i t, vL i t = -Real.sqrt (xL i ^ 2 + 4 * (t : ℝ)))
    (hvR : ∀ i t, vR i t = Real.sqrt (xR i ^ 2 + 4 * (t : ℝ))) (b : ℝ≥0 → ℝ) :
    InteractingSLE.IsIntegratedSLEPath 0 xL xR ρL ρR (fun _ => 0) vL vR b ⊤ := by
  have hcL : ∀ i, Continuous (vL i) := fun i => by
    rw [show vL i = fun t : ℝ≥0 => -Real.sqrt (xL i ^ 2 + 4 * (t : ℝ)) from funext (hvL i)]
    exact (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul NNReal.continuous_coe))).neg
  have hcR : ∀ i, Continuous (vR i) := fun i => by
    rw [show vR i = fun t : ℝ≥0 => Real.sqrt (xR i ^ 2 + 4 * (t : ℝ)) from funext (hvR i)]
    exact Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul NNReal.continuous_coe))
  refine ⟨rfl, ?_, ?_, continuousOn_const, fun i => (hcL i).continuousOn,
    fun i => (hcR i).continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hvL, NNReal.coe_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos (hxL i),
      neg_neg]
  · intro i
    rw [hvR, NNReal.coe_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (hxR i)]
  · intro t _ i j _
    obtain rfl := fin_eq_of_le_one hnL i j
    exact le_rfl
  · intro t _ i
    rw [hvL]
    exact neg_nonpos.2 (Real.sqrt_nonneg _)
  · intro t _ i
    rw [hvR]
    exact Real.sqrt_nonneg _
  · intro t _ i j _
    obtain rfl := fin_eq_of_le_one hnR i j
    exact le_rfl
  · intro t _ i
    refine (((sqrt_lin_integral (sq_nonneg (xL i)) (NNReal.coe_nonneg t)).1.const_mul
      (1 / 2 : ℝ))).congr fun s hs => ?_
    rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
    beta_reduce
    rw [hvL, Real.coe_toNNReal _ hs.1.le]
    ring
  · intro t _ i
    refine (((sqrt_lin_integral (sq_nonneg (xR i)) (NNReal.coe_nonneg t)).1.const_mul
      (-1 / 2 : ℝ))).congr fun s hs => ?_
    rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
    beta_reduce
    rw [hvR, Real.coe_toNNReal _ hs.1.le]
    ring
  · intro t _
    simp [hρL, hρR]
  · intro t _ i
    beta_reduce
    rw [intervalIntegral.integral_congr
      (g := fun s : ℝ => -(2 / Real.sqrt (xL i ^ 2 + 4 * s))) ?_]
    · rw [intervalIntegral.integral_neg,
        (sqrt_lin_integral (sq_nonneg (xL i)) (NNReal.coe_nonneg t)).2, hvL,
        Real.sqrt_sq_eq_abs, abs_of_nonpos (hxL i)]
      ring
    · intro s hs
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
      beta_reduce
      rw [hvL, Real.coe_toNNReal _ hs.1]
      ring
  · intro t _ i
    beta_reduce
    rw [intervalIntegral.integral_congr
      (g := fun s : ℝ => 2 / Real.sqrt (xR i ^ 2 + 4 * s)) ?_]
    · rw [(sqrt_lin_integral (sq_nonneg (xR i)) (NNReal.coe_nonneg t)).2, hvR,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (hxR i)]
      ring
    · intro s hs
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
      beta_reduce
      rw [hvR, Real.coe_toNNReal _ hs.1, sub_zero]
  · intro i
    refine measure_mono_null (fun s hs => ?_) (Real.volume_singleton (a := 0))
    obtain ⟨h0, -, he⟩ := hs
    beta_reduce at he
    rw [hvL, Real.coe_toNNReal _ h0] at he
    have h1 : Real.sqrt (xL i ^ 2 + 4 * s) = 0 := by linarith
    have h2 := Real.sqrt_eq_zero'.1 h1
    exact Set.mem_singleton_iff.2 (by nlinarith [sq_nonneg (xL i)])
  · intro i
    refine measure_mono_null (fun s hs => ?_) (Real.volume_singleton (a := 0))
    obtain ⟨h0, -, he⟩ := hs
    beta_reduce at he
    rw [hvR, Real.coe_toNNReal _ h0] at he
    have h2 := Real.sqrt_eq_zero'.1 he.symm
    exact Set.mem_singleton_iff.2 (by nlinarith [sq_nonneg (xR i)])
  · intro t _
    norm_num [InteractingSLE.ForceWord.ThresholdCondition, hρL, hρR]
  · intro h
    exact absurd h ENNReal.top_ne_zero
  · intro T _ hT
    exact absurd hT ENNReal.coe_ne_top

/-! ### Item 6 (part): the stage and its law -/

/-- The stage of the zero driver with a mark at distance `x` on side `s`. -/
def stage0 (s : Side) (x : ℝ) : Stage where
  W := fun _ => 0
  V := fun s' i t => if s' = s ∧ i = 0 then s.sign * Real.sqrt (x ^ 2 + 4 * (t : ℝ)) else 0
  life := ⊤
  η := eta0

theorem tendsto_eta0 : Tendsto (pt ∘ eta0) atTop (𝓝 pole) := by
  have h : Tendsto eta0 atTop (Filter.coclosedCompact ℂ) := by
    rw [Filter.coclosedCompact_eq_cocompact]
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 (tendsto_atTop_atTop.2 fun b =>
      ⟨((b / 2) ^ 2).toNNReal, fun t ht => ?_⟩)
    show b ≤ dist (eta0 t) 0
    have h1 : (b / 2) ^ 2 ≤ (t : ℝ) := by
      have := NNReal.coe_le_coe.2 ht
      rwa [Real.coe_toNNReal _ (sq_nonneg _)] at this
    have h2 := Real.abs_le_sqrt h1
    rw [dist_zero_right, eta0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [le_abs_self (b / 2)]
  exact OnePoint.tendsto_coe_infty.comp h

theorem stage0_generated (s : Side) (x : ℝ) : (stage0 s x).generated := by
  refine ⟨isGeneratingTrace_eta0, fun t _ => ?_,
    fun t ht => absurd ht (not_le.2 ENNReal.coe_lt_top), fun _ => tendsto_eta0⟩
  show 0 ≤ (eta0 t).im
  rw [eta0, axis_im]
  positivity

theorem stage0_frozen (s : Side) (x : ℝ) :
    (stage0 s x).toDrive.frozen (.one s (s.sign * x) 0) := by
  refine ⟨continuous_const, fun s' i => ?_, fun s' i hi => ?_,
    fun t ht => absurd ht (not_le.2 ENNReal.coe_lt_top)⟩
  · show Continuous fun t : ℝ≥0 =>
      if s' = s ∧ i = 0 then s.sign * Real.sqrt (x ^ 2 + 4 * (t : ℝ)) else 0
    exact continuous_if_const _ (fun _ => continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul NNReal.continuous_coe))))
      (fun _ => continuous_const)
  · funext t
    show (if s' = s ∧ i = 0 then s.sign * Real.sqrt (x ^ 2 + 4 * (t : ℝ)) else 0) = 0
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    cases s' <;> exact absurd hi (Nat.not_succ_le_zero 0)

/-- The pathwise part (for every Brownian path `b`) and the force-point transport of the
zero-driver stage. -/
theorem stage0_path_transports (s : Side) {x : ℝ} (hx : 0 ≤ x) :
    (∀ b : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath 0 (Word.one s (s.sign * x) 0).xL
      (Word.one s (s.sign * x) 0).xR (Word.one s (s.sign * x) 0).ρL
      (Word.one s (s.sign * x) 0).ρR (fun _ => 0)
      (fun i => (stage0 s x).toDrive.left (.one s (s.sign * x) 0) i)
      (fun i => (stage0 s x).toDrive.right (.one s (s.sign * x) 0) i) b ⊤) ∧
    (stage0 s x).toDrive.transports (.one s (s.sign * x) 0) := by
  cases s
  · have hget : ∀ i : Fin (Word.one .left (Side.left.sign * x) 0).left.length,
        (Word.one .left (Side.left.sign * x) 0).left.get i = (Side.left.sign * x, 0) :=
      fun i => List.mem_singleton.1 (List.get_mem _ i)
    have hi : ∀ i : Fin (Word.one .left (Side.left.sign * x) 0).left.length, (i : ℕ) = 0 :=
      fun i => by
        have h1 : (i : ℕ) < 1 := i.isLt
        omega
    have hxi : ∀ i, (Word.one .left (Side.left.sign * x) 0).xL i = -x := fun i => by
      show ((Word.one .left (Side.left.sign * x) 0).left.get i).1 = -x
      rw [hget]
      show -1 * x = -x
      ring
    have hv : ∀ i t, (stage0 .left x).toDrive.left (.one .left (Side.left.sign * x) 0) i t =
        -Real.sqrt ((Word.one .left (Side.left.sign * x) 0).xL i ^ 2 + 4 * (t : ℝ)) := by
      intro i t
      show (if Side.left = Side.left ∧ (i : ℕ) = 0 then
        Side.left.sign * Real.sqrt (x ^ 2 + 4 * (t : ℝ)) else 0) = _
      rw [if_pos ⟨rfl, hi i⟩, hxi, neg_sq]
      show -1 * Real.sqrt (x ^ 2 + 4 * (t : ℝ)) = _
      ring
    refine ⟨fun b => isIntegratedSLEPath_zero
      (nL := (Word.one .left (Side.left.sign * x) 0).left.length)
      (nR := (Word.one .left (Side.left.sign * x) 0).right.length) (le_refl _) (Nat.zero_le _)
      _ _ _ _
      (fun i => by rw [hxi]; linarith) (fun i => i.elim0) (fun i => ?_) (fun i => i.elim0)
      _ _ hv (fun i => i.elim0) b, fun t _ => ⟨fun i => ⟨fun u =>
        -Real.sqrt ((Word.one .left (Side.left.sign * x) 0).xL i ^ 2 + 4 * (u : ℝ)), ?_,
        fun u _ => hv i u⟩, fun i => i.elim0⟩⟩
    · show ((Word.one .left (Side.left.sign * x) 0).left.get i).2 = 0
      rw [hget]
    · rw [hxi, neg_sq]
      exact isLeftForceImage_zero hx
  · have hget : ∀ i : Fin (Word.one .right (Side.right.sign * x) 0).right.length,
        (Word.one .right (Side.right.sign * x) 0).right.get i = (Side.right.sign * x, 0) :=
      fun i => List.mem_singleton.1 (List.get_mem _ i)
    have hi : ∀ i : Fin (Word.one .right (Side.right.sign * x) 0).right.length, (i : ℕ) = 0 :=
      fun i => by
        have h1 : (i : ℕ) < 1 := i.isLt
        omega
    have hxi : ∀ i, (Word.one .right (Side.right.sign * x) 0).xR i = x := fun i => by
      show ((Word.one .right (Side.right.sign * x) 0).right.get i).1 = x
      rw [hget]
      show 1 * x = x
      ring
    have hv : ∀ i t, (stage0 .right x).toDrive.right (.one .right (Side.right.sign * x) 0) i t =
        Real.sqrt ((Word.one .right (Side.right.sign * x) 0).xR i ^ 2 + 4 * (t : ℝ)) := by
      intro i t
      show (if Side.right = Side.right ∧ (i : ℕ) = 0 then
        Side.right.sign * Real.sqrt (x ^ 2 + 4 * (t : ℝ)) else 0) = _
      rw [if_pos ⟨rfl, hi i⟩, hxi]
      show 1 * Real.sqrt (x ^ 2 + 4 * (t : ℝ)) = _
      ring
    refine ⟨fun b => isIntegratedSLEPath_zero
      (nL := (Word.one .right (Side.right.sign * x) 0).left.length)
      (nR := (Word.one .right (Side.right.sign * x) 0).right.length) (Nat.zero_le _) (le_refl _)
      _ _ _ _
      (fun i => i.elim0) (fun i => by rw [hxi]; exact hx) (fun i => i.elim0) (fun i => ?_)
      _ _ (fun i => i.elim0) hv b, fun t _ => ⟨fun i => i.elim0, fun i => ⟨fun u =>
        Real.sqrt ((Word.one .right (Side.right.sign * x) 0).xR i ^ 2 + 4 * (u : ℝ)), ?_,
        fun u _ => hv i u⟩⟩⟩
    · show ((Word.one .right (Side.right.sign * x) 0).right.get i).2 = 0
      rw [hget]
    · rw [hxi]
      exact isRightForceImage_zero hx

/-- **The explicit stage law** (items 4–6 without the path law): the point mass at the
zero-driver stage is a stage law for `q = 0` and the word `Word.one s (s.sign * x) 0`, and the
stage transports its force point. -/
theorem isStageLaw_stage0 (s : Side) {x : ℝ} (hx : 0 ≤ x) :
    IsStageLaw 0 (.one s (s.sign * x) 0) (Measure.dirac (stage0 s x)) ∧
    (stage0 s x).toDrive.transports (.one s (s.sign * x) 0) := by
  obtain ⟨Ω, mΩ, P, hP, F, B, hB, -, -⟩ := InteractingSLE.OneForce.exists_filteredBrownian
  obtain ⟨hpath, htr⟩ := stage0_path_transports s hx
  refine ⟨⟨⟨Ω, mΩ, P⟩, fun _ => stage0 s x, ⟨measurable_const, ⟨F, B, hP, hB, ?_, ?_, ?_,
    Eventually.of_forall fun ω => hpath _⟩, Eventually.of_forall fun _ =>
      ⟨stage0_frozen s x, stage0_generated s x⟩⟩, ⟨measurable_const.aemeasurable, ?_⟩⟩, htr⟩
  · intro t A _
    exact MeasurableSet.const ((t : ℝ≥0∞) < ⊤ ∧ (0 : ℝ) ∈ A)
  · intro i t A _
    exact MeasurableSet.const ((t : ℝ≥0∞) < ⊤ ∧ (stage0 s x).V .left (i : ℕ) t ∈ A)
  · intro i t A _
    exact MeasurableSet.const ((t : ℝ≥0∞) < ⊤ ∧ (stage0 s x).V .right (i : ℕ) t ∈ A)
  · show P.map (fun _ => stage0 s x) = _
    rw [Measure.map_const, measure_univ, one_smul]

end IGBlueprint.Lib.N1_2
