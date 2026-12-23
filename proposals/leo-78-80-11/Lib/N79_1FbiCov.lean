import IGBlueprint.Lib.N79_1FbiFlo
import IGBlueprint.Lib.N23_1FinFlow

/-!
# Node 79.1, second line: the lifted inverse chart along the flow

Nothing is assumed on the restarted drivers. `cover_step`: at interior points the lifted inverse chart at the time `s + r` is the one at the time `s` after a transition which
is near the identity for small `r`. `cover_flow`: along the cotangent flow of a real access the lifted inverse chart is constant. `cover_birth`: the same at a time at which
the flow runs into the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fbi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew

variable {W : Angle}

theorem trajInt_eq (hW : Continuous W) {T : ℝ≥0} {z : ℂ} (hz : z ∈ D) {y : ℝ → ℂ} (hy : SolOn W 0 T y) (hyT : y T = z) :
    trajInt W T z = ∫ u in (0 : ℝ)..T, radQ (y u * cis (-W u.toNNReal)) := by
  have h1 := logRatio_eq_neg_integral (contW hW T) hz hy hyT
  rw [logRatio_eq_neg_trajInt (contW hW T) z hz] at h1
  exact neg_injective h1

/-- The trajectory splits at the time `s`. -/
theorem split (hW : Continuous W) (s r : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    trajInt W (s + r) z = trajInt W s (radialInv (shiftW W s) r z) + trajInt (shiftW W s) r z := by
  have hW' := continuous_shiftW hW s
  obtain ⟨hyT, hy⟩ := traj_spec (contW hW (s + r)) hz
  set y := traj W (s + r) z
  obtain ⟨h1, h2⟩ := diskSol_split (diskSol_of_solOn hy)
  have hyT' : y (s + r) = z := by rw [← NNReal.coe_add]; exact hyT
  have hs2 := N21_3.solOn_of_diskSol h2
  have hs1 := N21_3.solOn_of_diskSol h1
  have e : radialInv (shiftW W s) r z = y s := by
    rw [radialInv_eq_of_solOn (contW hW' r) hz hs2 hyT', add_zero]
  have hys : y s ∈ D := (hs1 s ⟨s.coe_nonneg, le_rfl⟩).1
  rw [e, trajInt_eq hW hz hy hyT, trajInt_eq hW hys hs1 rfl, trajInt_eq hW' hz hs2 hyT']
  have hc := (radQ_traj_continuousOn (contW hW (s + r)) hy)
  have hsr : ((s + r : ℝ≥0) : ℝ) = s + r := NNReal.coe_add s r
  rw [hsr] at hc ⊢
  have hle : (s : ℝ) ≤ s + r := by linarith [r.coe_nonneg]
  have i1 : IntervalIntegrable (fun u : ℝ => radQ (y u * cis (-W u.toNNReal))) volume 0 s :=
    (hc.mono (Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc s.coe_nonneg
  have i2 : IntervalIntegrable (fun u : ℝ => radQ (y u * cis (-W u.toNNReal))) volume s (s + r) :=
    (hc.mono (Icc_subset_Icc_left s.coe_nonneg)).intervalIntegrable_of_Icc hle
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  congr 1
  have h3 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := r) (fun u : ℝ => radQ (y u * cis (-W u.toNNReal))) (s : ℝ)
  rw [add_zero] at h3
  rw [← h3]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le r.coe_nonneg] at hu
  simp only [shiftW, RadSew.toNNReal_add hu.1]

theorem coverLog_eq (hW : Continuous W) {t : ℝ≥0} (hg : diskGenerated W t) : ∀ z ∈ D, radialCoverLog W t z = -trajInt W t z := by
  obtain ⟨h1, h2, h3⟩ := radialCoverLog_spec hW hg
  refine eq_of_exp_eq_on_D (g₂ := fun z => -trajInt W t z) (h1.mono subset_closure) (trajInt_continuousOn (contW hW t)).neg (fun z hz => ?_) ?_
  · rw [h3 z (subset_closure hz), exp_neg_trajInt (contW hW t) hz]
  · rw [h2, trajInt_zero (contW hW t)]

theorem exp_mem {z : ℂ} (hz : 0 < z.im) : Complex.exp (Complex.I * z) ∈ D := by
  change _ ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Real.exp_lt_one_iff]
  linarith

/-- The lifted transition from the time `s + r` back to `s`, at interior points. -/
def stp (W : Angle) (s r : ℝ≥0) (z : ℂ) : ℂ := z + Complex.I * trajInt (shiftW W s) r (Complex.exp (Complex.I * z))

theorem stp_exp (hW : Continuous W) (s r : ℝ≥0) {z : ℂ} (hz : 0 < z.im) :
    Complex.exp (Complex.I * stp W s r z) = radialInv (shiftW W s) r (Complex.exp (Complex.I * z)) := by
  have hne : Complex.exp (Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have h := exp_neg_trajInt (contW (continuous_shiftW hW s) r) (exp_mem hz)
  rw [ite_eq_right hne, eq_div_iff hne] at h
  rw [← h, ← Complex.exp_add]
  congr 1
  unfold stp
  linear_combination trajInt (shiftW W s) r (Complex.exp (Complex.I * z)) * Complex.I_mul_I

theorem stp_im (hW : Continuous W) (s r : ℝ≥0) {z : ℂ} (hz : 0 < z.im) : 0 < (stp W s r z).im := by
  have h := radialInv_mem_D (continuous_shiftW hW s) (T := r) (exp_mem hz)
  rw [← stp_exp hW s r hz] at h
  have h' := mem_ball_zero_iff.1 h
  rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Real.exp_lt_one_iff] at h'
  linarith

theorem cover_step (hW : Continuous W) {s r : ℝ≥0} (h1 : diskGenerated W s) (h2 : diskGenerated W (s + r)) {z : ℂ} (hz : 0 < z.im) :
    radialCoverInv W (s + r) z = radialCoverInv W s (stp W s r z) := by
  unfold radialCoverInv
  rw [coverLog_eq hW h2 _ (exp_mem hz), stp_exp hW s r hz,
    coverLog_eq hW h1 _ (radialInv_mem_D (continuous_shiftW hW s) (exp_mem hz)), split hW s r (exp_mem hz)]
  unfold stp
  ring

/-- The transition is near the identity when the disk map is. -/
theorem stp_near (hW : Continuous W) {s r : ℝ≥0} {ε : ℝ} (hε : ε ≤ 1 / 4) (hn : ∀ z ∈ D, ‖radialInv (shiftW W s) r z - z‖ ≤ ε) {z : ℂ} (hz : 0 < z.im) :
    ‖stp W s r z - z‖ ≤ 3 * ε := by
  have hW' := continuous_shiftW hW s
  set V := shiftW W s
  set F := radialInv V r
  have hcV := contW hW' r
  have hF0 : F 0 = 0 := radialInv_zero hcV
  let R : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else F z / z
  have hRds (z : ℂ) : R z = dslope F 0 z := by
    by_cases h : z = 0
    · simp [R, h, dslope_same]
    · rw [dslope_of_ne _ h, slope_def_field, hF0, sub_zero, sub_zero]
      exact ite_eq_right h
  have hRn (z : ℂ) (hz : z ∈ D) : ‖R z - 1‖ ≤ 2 * ε := by
    rw [hRds]
    exact N29_1.dslope_near hW' hn z hz
  have hsl (z : ℂ) (hz : z ∈ D) : R z ∈ Complex.slitPlane := by
    rw [show R z = 1 + (R z - 1) by ring]
    exact Complex.mem_slitPlane_of_norm_lt_one (by linarith [hRn z hz])
  have hRc : ContinuousOn R D := (radialInv_quot hcV).1.continuousOn
  have hEq : ∀ z ∈ D, -trajInt V r z = Complex.log (R z) := by
    refine eq_of_exp_eq_on_D (g₁ := fun z => -trajInt V r z) (g₂ := fun z => Complex.log (R z)) (trajInt_continuousOn hcV).neg
      (fun z hz => (hRc z hz).clog (hsl z hz)) (fun z hz => ?_) ?_
    · rw [exp_neg_trajInt hcV hz, Complex.exp_log (Complex.slitPlane_ne_zero (hsl z hz))]
    · have e : R 0 = Complex.exp (((-(r : ℝ) : ℝ)) : ℂ) := by
        change (if (0 : ℂ) = 0 then deriv F 0 else F 0 / 0) = _
        rw [ite_eq_left rfl, (radialInv_hasDerivAt_zero hcV).deriv]
        push_cast; rfl
      rw [trajInt_zero hcV, e, Complex.log_exp]
      · push_cast; rfl
      · simp [Real.pi_pos]
      · simp [Real.pi_pos.le]
  have hw := exp_mem hz
  have hb : ‖trajInt V r (Complex.exp (Complex.I * z))‖ ≤ 3 * ε := by
    rw [← norm_neg, hEq _ hw, show R (Complex.exp (Complex.I * z)) = 1 + (R (Complex.exp (Complex.I * z)) - 1) by ring]
    have h := Complex.norm_log_one_add_half_le_self (show ‖R (Complex.exp (Complex.I * z)) - 1‖ ≤ 1 / 2 by linarith [hRn _ hw])
    exact h.trans (by linarith [hRn _ hw])
  unfold stp
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
  exact hb

theorem nebot (c : ℝ) : (𝓝[{z : ℂ | 0 < z.im}] (c : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
  simp

theorem cover_lim (hW : Continuous W) {t : ℝ≥0} (hg : diskGenerated W t) (c : ℝ) :
    Tendsto (radialCoverInv W t) (𝓝[{z : ℂ | 0 < z.im}] (c : ℂ)) (𝓝 (radialCoverInv W t c)) :=
  ((radialCoverInv_spec hW hg).1 (c : ℂ) (by simp)).mono fun z (hz : 0 < z.im) => show 0 ≤ z.im from hz.le

theorem Back.shift {s t : ℝ≥0} {Θ : ℝ → ℝ} (h : Back W s t Θ) : Back (shiftW W s) 0 (t - s) fun u => Θ (s + u) := by
  have e : ((t - s : ℝ≥0) : ℝ) = t - s := NNReal.coe_sub h.le
  have hm : MapsTo (fun u : ℝ => (s : ℝ) + u) (Icc ((0 : ℝ≥0) : ℝ) (t - s : ℝ≥0)) (Icc (s : ℝ) t) := fun u hu => by
    rw [e, NNReal.coe_zero] at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hs : ∀ u ∈ Icc ((0 : ℝ≥0) : ℝ) (t - s : ℝ≥0), shiftW W s u.toNNReal = W ((s : ℝ) + u).toNNReal := fun u hu => by
    rw [RadSew.toNNReal_add (by simpa using hu.1)]; rfl
  refine ⟨bot_le, fun u hu => ?_, fun u hu => ?_⟩
  · rw [hs u hu]
    have h2 : HasDerivWithinAt (fun u : ℝ => (s : ℝ) + u) 1 (Icc ((0 : ℝ≥0) : ℝ) (t - s : ℝ≥0)) u := ((hasDerivAt_id u).const_add _).hasDerivWithinAt
    exact ((h.der _ (hm hu)).comp u h2 hm).congr_deriv (mul_one _)
  · rw [hs u hu]
    exact h.gap _ (hm hu)

/-- **The lifted inverse chart is constant along the flow.** -/
theorem cover_flow (hW : Continuous W) {s t : ℝ≥0} (h1 : diskGenerated W s) (h2 : diskGenerated W t) {Θ : ℝ → ℝ} (h : Back W s t Θ) :
    radialCoverInv W t (Θ t) = radialCoverInv W s (Θ s) := by
  have hs := h.shift
  have e : (s : ℝ) + ((t - s : ℝ≥0) : ℝ) = t := by rw [NNReal.coe_sub h.le]; ring
  have hst : s + (t - s) = t := add_tsub_cancel_of_le h.le
  have hl := lim_int hs (contW (continuous_shiftW hW s) _)
  simp only [e, add_zero] at hl
  have := nebot (Θ t)
  have hex : Tendsto (fun z : ℂ => Complex.exp (Complex.I * z)) (𝓝[{z : ℂ | 0 < z.im}] (Θ t : ℂ)) (𝓝[D] cis (Θ t)) := by
    rw [show cis (Θ t) = Complex.exp (Complex.I * (Θ t : ℂ)) by unfold cis; rw [mul_comm]]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using exp_mem hz
  have hst' : Tendsto (stp W s (t - s)) (𝓝[{z : ℂ | 0 < z.im}] (Θ t : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (Θ s : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (Θ t : ℂ)) (s := {z : ℂ | 0 < z.im}))).add ((hl.comp hex).const_mul Complex.I)
      have e2 : (Θ t : ℂ) + Complex.I * (((Θ t - Θ s : ℝ) : ℂ) * Complex.I) = Θ s := by
        push_cast
        linear_combination ((Θ t : ℂ) - Θ s) * Complex.I_mul_I
      rw [e2] at h3
      exact h3
    · filter_upwards [self_mem_nhdsWithin] with z hz using (stp_im hW s _ hz).le
  have a := ((radialCoverInv_spec hW h1).1 (Θ s : ℂ) (by simp)).tendsto.comp hst'
  refine tendsto_nhds_unique (cover_lim hW h2 (Θ t)) (a.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have := cover_step hW (r := t - s) h1 (by rwa [hst]) hz
  rw [hst] at this
  exact this.symm

/-- **The flow runs into the driver at the time `a`**: the access was the tip then. Here `c = 0` or `c = 2π`. -/
theorem cover_birth (hW : Continuous W) (hg : ∀ t, diskGenerated W t) {a t : ℝ≥0} {θ c : ℝ}
    (h : ∀ ε > 0, ∃ s : ℝ≥0, a ≤ s ∧ (s : ℝ) < a + ε ∧ ∃ Θ, Back W s t Θ ∧ Θ t = θ ∧ |Θ s - W s - c| < ε) :
    radialCoverInv W t θ = radialCoverInv W a ((W a + c : ℝ) : ℂ) := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 ((radialCoverInv_spec hW (hg a)).1 ((W a + c : ℝ) : ℂ) (by simp)) ε hε
  set κ := min (δ / 480) (1 / 80) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ1 : κ ≤ δ / 480 := min_le_left _ _
  have hκ2 : κ ≤ 1 / 80 := min_le_right _ _
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1 (hW.continuousAt (x := a)) κ hκ0
  obtain ⟨s, has, hs, Θ, hB, hΘt, hΘs⟩ := h (min (min η (κ ^ 2)) (δ / 4)) (by positivity)
  have hm1 := min_le_left (min η (κ ^ 2)) (δ / 4)
  have hm2 := min_le_right (min η (κ ^ 2)) (δ / 4)
  have hm3 := min_le_left η (κ ^ 2)
  have hm4 := min_le_right η (κ ^ 2)
  have hsa : ((s - a : ℝ≥0) : ℝ) = s - a := NNReal.coe_sub has
  have hosc : ∀ u : ℝ≥0, a ≤ u → u ≤ s → |W u - W a| ≤ κ := fun u h1 h2 => by
    have h3 : dist u a < η := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h1))]
      have := NNReal.coe_le_coe.2 h2
      linarith
    have := hηc h3
    rw [Real.dist_eq] at this
    exact this.le
  have hn := N29_1.radialInv_near_of_osc (W := shiftW W a) (c := s - a) (continuous_shiftW hW a) hκ0 (by linarith) (by rw [hsa]; linarith) fun r hr => by
    have hr2 : r.toNNReal ≤ s - a := Real.toNNReal_le_iff_le_coe.2 hr.2
    have h2 : a + r.toNNReal ≤ s := (add_le_add_right hr2 a).trans (add_tsub_cancel_of_le has).le
    simpa only [shiftW, add_zero] using hosc _ le_self_add h2
  have hval : radialCoverInv W t θ = radialCoverInv W s (Θ s) := by rw [← hΘt]; exact cover_flow hW (hg s) (hg t) hB
  rw [hval]
  have := nebot (Θ s)
  have hl := ((cover_lim hW (hg s) (Θ s)).sub_const (radialCoverInv W a ((W a + c : ℝ) : ℂ))).norm
  refine le_of_tendsto hl ?_
  have hball : ball (Θ s : ℂ) (δ / 4) ∈ 𝓝 (Θ s : ℂ) := ball_mem_nhds _ (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with z hz hzb
  have h1 := cover_step hW (r := s - a) (hg a) (hg _) hz
  rw [add_tsub_cancel_of_le has] at h1
  rw [h1, ← dist_eq_norm]
  refine (hδc (show _ ∈ {z : ℂ | 0 ≤ z.im} from (stp_im hW a _ hz).le) ?_).le
  have h2 := stp_near hW (s := a) (r := s - a) (ε := 20 * κ) (by linarith) hn hz
  rw [mem_ball] at hzb
  have h3 : dist (Θ s : ℂ) ((W a + c : ℝ) : ℂ) < δ / 2 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, show Θ s - (W a + c) = (Θ s - W s - c) + (W s - W a) by ring]
    have := hosc s has le_rfl
    exact (abs_add_le _ _).trans_lt (by linarith)
  have h4 := dist_triangle4 (stp W a (s - a) z) z (Θ s : ℂ) ((W a + c : ℝ) : ℂ)
  rw [dist_eq_norm (stp W a (s - a) z) z] at h4
  linarith

end IGBlueprint.Lib.N79_1Fbi
