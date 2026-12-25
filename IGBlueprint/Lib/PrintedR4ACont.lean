import IGBlueprint.Lib.PrintedR4APInt

/-!
# Continuity of the canonical functional in the time

As long as the point and the support of the test function are off the hull, the characteristic
functional read from the state path is continuous in the time.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Coupling QuantumZipper ProbabilityTheory LQGMetric Complex
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ} {κ α β θ : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {z : ℂ}

theorem stateExt_eq_formula (p : DState nL nR) (w : ℂ) :
    stateExt κ ρL ρR p w = π / Real.sqrt κ * (-1 + 2 * Impl.jumpExt 0 w
      - ∑ i, ρL i * (1 - Impl.jumpExt (min 0 (p.2.1 i - p.1)) w)
      + ∑ i, ρR i * Impl.jumpExt (max 0 (p.2.2 i - p.1)) w) := rfl

/-- The harmonic extension is continuous in the state and the point together. -/
theorem continuousOn_stateExt :
    ContinuousOn (fun q : DState nL nR × ℂ => stateExt κ ρL ρR q.1 q.2) (univ ×ˢ H) := by
  have hj : ∀ {g : DState nL nR × ℂ → ℝ}, Continuous g →
      ContinuousOn (fun q : DState nL nR × ℂ => Impl.jumpExt (g q) q.2) (univ ×ˢ H) := by
    intro g hg
    have e : (fun q : DState nL nR × ℂ => Impl.jumpExt (g q) q.2)
        = fun q => 1 - Complex.arg (q.2 - g q) / π := funext fun q => Impl.jumpExt_eq _ _
    rw [e]
    refine continuousOn_const.sub (ContinuousOn.div_const (fun q hq => ?_) _)
    have hs : q.2 - (g q : ℂ) ∈ slitPlane := Or.inr (by
      rw [sub_im, ofReal_im, sub_zero]
      exact (ne_of_gt hq.2))
    have hsub : Continuous fun q : DState nL nR × ℂ => q.2 - (g q : ℂ) :=
      continuous_snd.sub (continuous_ofReal.comp hg)
    exact (ContinuousAt.comp (g := Complex.arg)
      (f := fun q : DState nL nR × ℂ => q.2 - (g q : ℂ)) (x := q) (continuousAt_arg hs)
      hsub.continuousAt).continuousWithinAt
  have h1 : Continuous fun q : DState nL nR × ℂ => q.1.1 := continuous_fst.comp continuous_fst
  have hL : ∀ i, Continuous fun q : DState nL nR × ℂ => min 0 (q.1.2.1 i - q.1.1) := fun i =>
    continuous_const.min (((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).sub h1)
  have hR : ∀ i, Continuous fun q : DState nL nR × ℂ => max 0 (q.1.2.2 i - q.1.1) := fun i =>
    continuous_const.max (((continuous_apply i).comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).sub h1)
  simp only [stateExt_eq_formula]
  refine continuousOn_const.mul (((continuousOn_const.add
    (continuousOn_const.mul (hj continuous_const))).sub ?_).add ?_)
  · exact continuousOn_finset_sum _ fun i _ =>
      continuousOn_const.mul (continuousOn_const.sub (hj (hL i)))
  · exact continuousOn_finset_sum _ fun i _ => continuousOn_const.mul (hj (hR i))

theorem abs_log_le_of_mem {a b x : ℝ} (ha : 0 < a) (h1 : a ≤ x) (h2 : x ≤ b) :
    |Real.log x| ≤ |Real.log a| + |Real.log b| := by
  have hx : 0 < x := ha.trans_le h1
  have e1 := Real.log_le_log ha h1
  have e2 := Real.log_le_log hx h2
  have f1 := neg_abs_le (Real.log a)
  have f2 := le_abs_self (Real.log b)
  have g1 := abs_nonneg (Real.log a)
  have g2 := abs_nonneg (Real.log b)
  exact abs_le.2 ⟨by linarith, by linarith⟩

section Fixed

variable {f : C(ℝ≥0, DState nL nR)} {R : ℝ≥0} {φ : TestOn upperHalfPlaneOpens}

theorem fwdMap_drvC_eq {r : ℝ≥0} (hr : r ≤ R) (w : ℂ) :
    fwdMap (drvC f r) r w = fwdMap (drvC f R) r w := by
  refine InteractingSLE.Ito.fwdMap_congr_of_eqOn (W' := drvC f R) (fun s hs => ?_)
  have h1 : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hs.2
  show (f (min s.toNNReal r)).1 - (f 0).1 = (f (min s.toNNReal R)).1 - (f 0).1
  rw [min_eq_left h1, min_eq_left (h1.trans hr)]

/-- A lower bound for the height and an upper bound for the size along the flow of a compact set
off the hull. -/
theorem exists_flow_bounds {W : ℝ → ℝ} (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T) {S : Set ℂ}
    (hS : IsCompact S) (hSU : S ⊆ H \ fwdHull W T) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 T, ∀ w ∈ S,
      δ ≤ (fwdMap W s w).im ∧ ‖fwdMap W s w‖ ≤ M := by
  have hc := continuousOn_fwdMap_prod_compact hW hT hS hSU
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ S) := isCompact_Icc.prod hS
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨1, 0, one_pos, fun s _ w hw => by simp [he] at hw⟩
  have hne' : (Icc (0 : ℝ) T ×ˢ S).Nonempty := (nonempty_Icc.2 hT).prod hne
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne' (continuous_im.comp_continuousOn hc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨(fwdMap W p.1 p.2).im, M, ?_, fun s hs w hw => ⟨?_, hM (s, w) ⟨hs, hw⟩⟩⟩
  · exact im_fwdMap_pos hW (hSU hp.2) hp.1
  · exact isMinOn_iff.1 hmin (s, w) ⟨hs, hw⟩

/-- **The canonical functional is continuous in the time** off the hull. -/
theorem continuousOn_canonVal (hf0 : (f 0).1 = 0) (hz : z ∈ H \ fwdHull (drvC f R) R)
    (hψ : tsupport φ ⊆ H \ fwdHull (drvC f R) R) :
    ContinuousOn (fun r => canonVal κ α β θ ρL ρR z φ (f, r)) (Icc 0 R) := by
  set W := drvC f R with hWdef
  have hW : Continuous W := continuous_drvC _ _
  have hW0 : W 0 = 0 := drvC_zero _ _
  have hR : (0 : ℝ) ≤ R := R.coe_nonneg
  have hψc : Continuous (φ : ℂ → ℝ) := φ.contDiff.continuous
  have hψs : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  set K := tsupport (φ : ℂ → ℝ) with hKdef
  have hKc : IsCompact K := hψs.isCompact
  obtain ⟨δ, M, hδ, hb⟩ := exists_flow_bounds hW hR (hKc.insert z)
    (insert_subset hz hψ)
  have hzS : z ∈ insert z K := mem_insert _ _
  have hwS : ∀ {w}, w ∈ K → w ∈ insert z K := fun h => mem_insert_of_mem _ h
  have hrI : ∀ r ∈ Icc (0 : ℝ≥0) R, (r : ℝ) ∈ Icc (0 : ℝ) R := fun r hr =>
    ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hr.2⟩
  -- the flow of a point of the set, as a function of the time
  have hflow : ∀ w ∈ insert z K, ContinuousOn (fun s => fwdMap W s w) (Icc (0 : ℝ) R) := by
    intro w hw
    have h := continuousOn_fwdMap_prod_compact hW hR (hKc.insert z) (insert_subset hz hψ)
    exact h.comp ((continuous_id.prodMk continuous_const).continuousOn)
      fun s hs => ⟨hs, hw⟩
  have hflow' : ∀ w ∈ insert z K,
      ContinuousOn (fun r : ℝ≥0 => fwdMap W r w) (Icc 0 R) := fun w hw =>
    (hflow w hw).comp NNReal.continuous_coe.continuousOn hrI
  have hne : ∀ w ∈ insert z K, ∀ s ∈ Icc (0 : ℝ) R, fwdMap W s w ≠ 0 := by
    intro w hw s hs h0
    have h := (hb s hs w hw).1
    rw [h0, zero_im] at h
    exact absurd (hδ.trans_le h) (lt_irrefl _)
  -- the quotient integral
  have hq : ∀ x ∈ insert z K, ∀ w ∈ insert z K,
      ContinuousOn (fun r : ℝ≥0 => quotInt W r x w) (Icc 0 R) ∧
        ∀ r ∈ Icc (0 : ℝ≥0) R, ‖quotInt W r x w‖ ≤ 2 / δ ^ 2 * R := by
    intro x hx w hw
    set g : ℝ → ℂ := fun s => 2 / (fwdMap W (max s 0) w * fwdMap W (max s 0) x) with hg
    have hmax : ∀ s ∈ Icc (0 : ℝ) R, max s 0 = s := fun s hs => max_eq_left hs.1
    have hgc : ContinuousOn g (Icc (0 : ℝ) R) := by
      have h : ContinuousOn (fun s => 2 / (fwdMap W s w * fwdMap W s x)) (Icc (0 : ℝ) R) :=
        continuousOn_const.div ((hflow w hw).mul (hflow x hx))
          fun s hs => mul_ne_zero (hne w hw s hs) (hne x hx s hs)
      exact h.congr fun s hs => by simp only [hg, hmax s hs]
    have hgb : ∀ s ∈ Icc (0 : ℝ) R, ‖g s‖ ≤ 2 / δ ^ 2 := by
      intro s hs
      have h1 : δ ≤ ‖fwdMap W s w‖ := ((hb s hs w hw).1.trans (le_abs_self _)).trans
        (abs_im_le_norm _)
      have h2 : δ ≤ ‖fwdMap W s x‖ := ((hb s hs x hx).1.trans (le_abs_self _)).trans
        (abs_im_le_norm _)
      simp only [hg, hmax s hs, norm_div, norm_mul, RCLike.norm_ofNat]
      rw [sq]
      gcongr
    have hgi : IntervalIntegrable g volume 0 R := hgc.intervalIntegrable_of_Icc hR
    have he : ∀ r ∈ Icc (0 : ℝ≥0) R, quotInt W r x w = ∫ s in (0 : ℝ)..r, g s := fun r _ => by
      rw [intervalIntegral.integral_of_le r.coe_nonneg]
      rfl
    refine ⟨?_, fun r hr => ?_⟩
    · have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := (R : ℝ))
        (f := g) (μ := volume) (by
          rw [uIcc_of_le hR]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hR).1 hgi)
      rw [uIcc_of_le hR] at h
      exact (h.comp NNReal.continuous_coe.continuousOn hrI).congr he
    · rw [he r hr]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (r : ℝ))
        (C := 2 / δ ^ 2) (f := g) (fun s hs => by
          rw [uIoc_of_le r.coe_nonneg] at hs
          exact hgb s ⟨hs.1.le, hs.2.trans (hrI r hr).2⟩)
      rw [sub_zero, abs_of_nonneg r.coe_nonneg] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hrI r hr).2 (by positivity))
  -- the mean, with the fixed driver
  set m : ℝ≥0 → ℂ → ℝ := fun r w =>
    stateExt κ ρL ρR (f r) (fwdMap W r w) - chiC κ * (-quotInt W r w w).im
      - α * (-quotInt W r z w).im - β * (-quotInt W r z w).re
      - α * arg (fwdMap W r w - conj (fwdMap W r z))
      + β * Real.log ‖fwdMap W r w - conj (fwdMap W r z)‖ with hm
  have hquot : ∀ r ∈ Icc (0 : ℝ≥0) R, ∀ x w, quotInt (drvC f r) r x w = quotInt W r x w := by
    intro r hr x w
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs0 : max s 0 = s := max_eq_left hs.1.le
    have e : ∀ y, fwdMap (drvC f r) s y = fwdMap W s y := fun y => by
      refine InteractingSLE.Ito.fwdMap_congr_of_eqOn (W' := W) (fun q hq' => ?_)
      have h1 : q.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 (hq'.2.trans hs.2)
      show (f (min q.toNNReal r)).1 - (f 0).1 = (f (min q.toNNReal R)).1 - (f 0).1
      rw [min_eq_left h1, min_eq_left (h1.trans hr.2)]
    simp only [hs0, e]
  have hmean : ∀ r ∈ Icc (0 : ℝ≥0) R, ∀ w,
      canonMean κ α β ρL ρR z (f, r) w = m r w := by
    intro r hr w
    have e : ∀ y, fwdMap (drvC f r) r y = fwdMap W r y := fun y => fwdMap_drvC_eq hr.2 y
    simp only [canonMean, hm, e, hquot r hr]
  have hmc : ∀ w ∈ K, ContinuousOn (fun r => m r w) (Icc 0 R) := by
    intro w hw
    have h1 : ContinuousOn (fun r => stateExt κ ρL ρR (f r) (fwdMap W r w)) (Icc 0 R) := by
      refine continuousOn_stateExt.comp (f := fun r => (f r, fwdMap W r w))
        (f.continuous.continuousOn.prodMk (hflow' w (hwS hw))) fun r hr => ⟨mem_univ _, ?_⟩
      exact hδ.trans_le (hb r (hrI r hr) w (hwS hw)).1
    have hd : ContinuousOn (fun r : ℝ≥0 => fwdMap W r w - conj (fwdMap W r z)) (Icc 0 R) :=
      (hflow' w (hwS hw)).sub (continuous_conj.comp_continuousOn (hflow' z hzS))
    have him : ∀ r ∈ Icc (0 : ℝ≥0) R, 0 < (fwdMap W r w - conj (fwdMap W r z)).im := by
      intro r hr
      rw [sub_im, conj_im, sub_neg_eq_add]
      exact add_pos (hδ.trans_le (hb r (hrI r hr) w (hwS hw)).1)
        (hδ.trans_le (hb r (hrI r hr) z hzS).1)
    have harg : ContinuousOn (fun r : ℝ≥0 => arg (fwdMap W r w - conj (fwdMap W r z)))
        (Icc 0 R) := fun r hr =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (continuousAt_arg (Or.inr (ne_of_gt (him r hr)))) (hd r hr)
    have hlog : ContinuousOn (fun r : ℝ≥0 => Real.log ‖fwdMap W r w - conj (fwdMap W r z)‖)
        (Icc 0 R) := hd.norm.log fun r hr h0 => by
      have h := him r hr
      rw [norm_eq_zero.1 h0, zero_im] at h
      exact lt_irrefl _ h
    have h2 := (hq w (hwS hw) w (hwS hw)).1
    have h3 := (hq z hzS w (hwS hw)).1
    exact ((((h1.sub (continuousOn_const.mul (continuous_im.comp_continuousOn h2.neg))).sub
      (continuousOn_const.mul (continuous_im.comp_continuousOn h3.neg))).sub
      (continuousOn_const.mul (continuous_re.comp_continuousOn h3.neg))).sub
      (continuousOn_const.mul harg)).add (continuousOn_const.mul hlog)
  set Bm : ℝ := boundU κ ρL ρR + |chiC κ| * (2 / δ ^ 2 * R) + |α| * (2 / δ ^ 2 * R)
    + |β| * (2 / δ ^ 2 * R) + |α| * π
    + |β| * (|Real.log (2 * δ)| + |Real.log (2 * M)|) with hBm
  have hmb : ∀ r ∈ Icc (0 : ℝ≥0) R, ∀ w ∈ K, |m r w| ≤ Bm := by
    intro r hr w hw
    have hfw := hb r (hrI r hr) w (hwS hw)
    have hfz := hb r (hrI r hr) z hzS
    have h1 : |stateExt κ ρL ρR (f r) (fwdMap W r w)| ≤ boundU κ ρL ρR :=
      abs_stateExt_le _ (show (0 : ℝ) < (fwdMap W r w).im from hδ.trans_le hfw.1)
    have hmul : ∀ {c x B : ℝ}, |x| ≤ B → |c * x| ≤ |c| * B := fun h => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have h2 : |chiC κ * (-quotInt W r w w).im| ≤ |chiC κ| * (2 / δ ^ 2 * R) :=
      hmul ((abs_im_le_norm _).trans (by
        rw [norm_neg]
        exact (hq w (hwS hw) w (hwS hw)).2 r hr))
    have h3 : |α * (-quotInt W r z w).im| ≤ |α| * (2 / δ ^ 2 * R) :=
      hmul ((abs_im_le_norm _).trans (by
        rw [norm_neg]
        exact (hq z hzS w (hwS hw)).2 r hr))
    have h4 : |β * (-quotInt W r z w).re| ≤ |β| * (2 / δ ^ 2 * R) :=
      hmul ((abs_re_le_norm _).trans (by
        rw [norm_neg]
        exact (hq z hzS w (hwS hw)).2 r hr))
    have h5 : |α * arg (fwdMap W r w - conj (fwdMap W r z))| ≤ |α| * π :=
      hmul (abs_arg_le_pi _)
    have h6 : |β * Real.log ‖fwdMap W r w - conj (fwdMap W r z)‖|
        ≤ |β| * (|Real.log (2 * δ)| + |Real.log (2 * M)|) := by
      refine hmul (abs_log_le_of_mem (by positivity) ?_ ?_)
      · refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
        rw [sub_im, conj_im, sub_neg_eq_add, two_mul]
        exact add_le_add hfw.1 hfz.1
      · refine (norm_sub_le _ _).trans ?_
        rw [RCLike.norm_conj, two_mul]
        exact add_le_add hfw.2 hfz.2
    simp only [hm, hBm]
    rw [abs_le]
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    have a3 := abs_le.1 h3
    have a4 := abs_le.1 h4
    have a5 := abs_le.1 h5
    have a6 := abs_le.1 h6
    exact ⟨by linarith [a1.1, a2.2, a3.2, a4.2, a5.2, a6.1],
      by linarith [a1.2, a2.1, a3.1, a4.1, a5.1, a6.2]⟩
  have hφ0 : ∀ w, w ∉ K → φ w = 0 := fun w hw => image_eq_zero_of_notMem_tsupport hw
  have hmeanc : ContinuousOn (fun r => ∫ w, canonMean κ α β ρL ρR z (f, r) w * φ w)
      (Icc 0 R) := by
    refine continuousOn_of_dominated (bound := fun w => Bm * ‖φ w‖) (fun r _ => ?_)
      (fun r hr => Eventually.of_forall fun w => ?_) ?_ (Eventually.of_forall fun w => ?_)
    · exact ((measurable_canonMean (F := fun _ : ℂ => f) (r := fun _ => r) (w := fun w => w)
        measurable_const measurable_const measurable_id).mul
          hψc.measurable).aestronglyMeasurable
    · by_cases hw : w ∈ K
      · rw [norm_mul, hmean r hr, Real.norm_eq_abs (m r w)]
        exact mul_le_mul_of_nonneg_right (hmb r hr w hw) (norm_nonneg _)
      · rw [hφ0 w hw, mul_zero, norm_zero, mul_zero]
    · exact ((hψc.integrable_of_hasCompactSupport hψs).norm).const_mul _
    · by_cases hw : w ∈ K
      · have h : ContinuousOn (fun r => m r w * φ w) (Icc 0 R) :=
          (hmc w hw).mul continuousOn_const
        exact h.congr fun r hr => by
          show canonMean κ α β ρL ρR z (f, r) w * φ w = m r w * φ w
          rw [hmean r hr]
      · simp only [hφ0 w hw, mul_zero]
        exact continuousOn_const
  -- the energy
  have hUr : ∀ r ∈ Icc (0 : ℝ≥0) R, ∀ w ∈ K, w ∈ H \ fwdHull W r := fun r hr w hw =>
    mem_compl_fwdHull_mono (hrI r hr).2 (hψ hw)
  have henergy : ∀ r ∈ Icc (0 : ℝ≥0) R, canonEnergy (f, r) φ = flowPair W r φ φ := by
    intro r hr
    have e : ∀ y, fwdMap (drvC f r) r y = fwdMap W r y := fun y => fwdMap_drvC_eq hr.2 y
    have hKH : ∀ y, y ∉ H → φ y = 0 := fun y hy => hφ0 y fun h => hy (hψ h).1
    simp only [canonEnergy, e, flowPair, flowPot]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := H)
      fun y hy => by rw [hKH y hy, zero_mul]]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show (∫ w, φ y * greenH (fwdMap W r y) (fwdMap W r w) * φ w)
      = φ y * ∫ w in H, greenH (flowExt W r y) (flowExt W r w) * φ w
    by_cases hy : y ∈ K
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := H)
        fun w hw => by rw [hKH w hw, mul_zero], ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      show φ y * greenH (fwdMap W r y) (fwdMap W r w) * φ w
        = φ y * (greenH (flowExt W r y) (flowExt W r w) * φ w)
      by_cases hw : w ∈ K
      · rw [flowExt_of_mem (hUr r hr y hy), flowExt_of_mem (hUr r hr w hw), mul_assoc]
      · simp only [hφ0 w hw, mul_zero]
    · simp only [hφ0 y hy, zero_mul, integral_zero]
  have henc : ContinuousOn (fun r => canonEnergy (f, r) φ) (Icc 0 R) := by
    have hlow : ∀ t ≤ (R : ℝ), ∃ m : ℝ, 0 < m ∧ ∀ y ∈ H, φ y ≠ 0 → ∀ s ∈ Icc 0 t,
        m ≤ ‖fwdMap W s y‖ := by
      intro t ht
      refine ⟨δ, hδ, fun y _ hy s hs => ?_⟩
      have hyK : y ∈ K := subset_tsupport _ hy
      exact ((hb s ⟨hs.1, hs.2.trans ht⟩ y (hwS hyK)).1.trans (le_abs_self _)).trans
        (abs_im_le_norm _)
    have hd : ∀ t ≤ (R : ℝ), ∀ y ∈ H, φ y ≠ 0 → y ∈ H \ fwdHull W t := fun t ht y _ hy =>
      mem_compl_fwdHull_mono ht (hψ (subset_tsupport _ hy))
    have hR' := (flowPair_sub hW hW0 hR hψc hψs (hd R le_rfl) (hlow R le_rfl)).2.2.1
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := (R : ℝ))
      (f := fun s => imPair W φ s ^ 2) (μ := volume) (by
        rw [uIcc_of_le hR]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hR).1 hR')
    rw [uIcc_of_le hR] at hprim
    have h : ContinuousOn (fun r : ℝ≥0 => flowPair W 0 φ φ
        + -4 * ∫ s in (0 : ℝ)..r, imPair W φ s ^ 2) (Icc 0 R) :=
      continuousOn_const.add (continuousOn_const.mul
        (hprim.comp NNReal.continuous_coe.continuousOn hrI))
    refine h.congr fun r hr => ?_
    have h1 := (flowPair_sub hW hW0 r.coe_nonneg hψc hψs (hd r (hrI r hr).2)
      (hlow r (hrI r hr).2)).1
    show canonEnergy (f, r) φ = _
    rw [henergy r hr]
    linarith
  -- the functional
  have h1 := continuous_ofReal.comp_continuousOn hmeanc
  have h2 := continuous_ofReal.comp_continuousOn henc
  exact continuous_exp.comp_continuousOn
    ((continuousOn_const.mul h1).sub ((continuousOn_const.mul h2).div_const _))

end Fixed

end IGBlueprint.PrintedIV.R4A
