import IGBlueprint.Lib.N29_7FinCov
import IGBlueprint.Lib.N29_5FinTurn

/-! The cover maps at two times differ by the lifted inverse transition. The later tips are read
along a continuous path of the closed half plane which goes to infinity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
  IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin

variable {e : PlaneRay}

/-- The lifted inverse transition. -/
def Gm (e : PlaneRay) (s : ℝ) (c : ℝ≥0) : ℂ → ℂ := radialCoverInv (drv e s) c

theorem Gm_spec (hg : e.generated) (s : ℝ) (c : ℝ≥0) :
    ContinuousOn (Gm e s c) {z | 0 ≤ z.im} ∧ DifferentiableOn ℂ (Gm e s c) H ∧
      MapsTo (Gm e s c) {z | 0 ≤ z.im} {z | 0 ≤ z.im} ∧ MapsTo (Gm e s c) H H ∧ InjOn (Gm e s c) H ∧
      (∀ z : ℂ, 0 ≤ z.im → cexp (I * Gm e s c z) = radialInv (drv e s) c (cexp (I*z))) ∧
      ∀ (z : ℂ) (n : ℤ), Gm e s c (z+2*π*n) = Gm e s c z+2*π*n :=
  radialCoverInv_spec (drv_allGen hg s).cont ((drv_allGen hg s).gen0 c)

theorem inv_Gm (hg : e.generated) (s : ℝ) (c : ℝ≥0) {y : ℂ} (hy : 0 ≤ y.im) :
    e.inv (s + c) (pt (cexp (I * y))) = e.inv s (pt (cexp (I * Gm e s c y))) := by
  rw [(Gm_spec hg s c).2.2.2.2.2.1 y hy, (step_at hg s c).2.2 _ (exp_mem_cl hy)]
  rw [show (e.inward s).inv = radialInv (drv e s) from inv_drv e s]

theorem Gm_infty (hg : e.generated) (s : ℝ) (c : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ y : ℂ, R ≤ y.im → ‖Gm e s c y - (y + I * c)‖ ≤ ε := by
  obtain ⟨hc, h0, -⟩ := radialCoverLog_spec (drv_allGen hg s).cont ((drv_allGen hg s).gen0 c)
  have hD : (0 : ℂ) ∈ D := by simp [D]
  have hc : ContinuousAt (radialCoverLog (drv e s) c) 0 :=
    (hc.mono subset_closure).continuousAt (isOpen_ball.mem_nhds hD)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hc⟩ := hc ε hε
  refine ⟨max 1 (1 - Real.log δ), by positivity, fun y hy => ?_⟩
  have hn : ‖cexp (I * y)‖ < δ := by
    rw [Complex.norm_exp]
    have h1 : (I * y).re = -y.im := by simp
    rw [h1, ← Real.exp_log hδ]
    exact Real.exp_lt_exp.2 (by linarith [le_max_right (1 : ℝ) (1 - Real.log δ)])
  have h2 := hc (by rwa [dist_zero_right])
  rw [h0, dist_eq_norm] at h2
  have h3 : Gm e s c y - (y + I * c) = -I * (radialCoverLog (drv e s) c (cexp (I * y)) - -((c : ℝ) : ℂ)) := by
    unfold Gm radialCoverInv
    ring
  rw [h3, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact h2.le

theorem Psi_step_int (hg : e.generated) (s : ℝ) (c : ℝ≥0) {y : ℂ} (hy : 0 < y.im) :
    Psi e (s + c) y = Psi e s (Gm e s c y) := by
  obtain ⟨-, hGd, -, hGm, -⟩ := Gm_spec hg s c
  set d : ℂ → ℂ := fun y => Psi e (s + c) y - Psi e s (Gm e s c y) with hd
  have hdc : ContinuousOn d H := (Psi_diff hg _).continuousOn.sub
    ((Psi_diff hg s).continuousOn.comp hGd.continuousOn hGm)
  have hde : ∀ z ∈ H, cexp (d z) = 1 := by
    intro z hz
    have h1 := inv_exp hg (vis_of_pos hg (s + c) hz)
    have h2 := inv_exp hg (vis_of_pos hg s (hGm hz))
    have h3 := inv_Gm hg s c (show 0 ≤ z.im from (show 0 < z.im from hz).le)
    rw [h1, h2] at h3
    rw [hd]
    simp only
    rw [Complex.exp_sub, OnePoint.coe_injective h3, div_self (Complex.exp_ne_zero _)]
  have hconst : ∀ z ∈ H, d y = d z := fun z hz =>
    N29_5Fin.const_of_exp_one (convex_halfSpace_im_gt 0).isPreconnected hdc hde hy hz
  have hsmall : ∀ ε > 0, ‖d y‖ ≤ ε := by
    intro ε hε
    obtain ⟨R₁, -, h1⟩ := Psi_infty hg (s + c) (ε := ε / 3) (by positivity)
    obtain ⟨R₂, -, h2⟩ := Psi_infty hg s (ε := ε / 3) (by positivity)
    obtain ⟨R₃, hR3, h3⟩ := Gm_infty hg s c (ε := min 1 (ε / 3)) (by positivity)
    set z : ℂ := ((|R₁| + |R₂| + R₃ + 1 : ℝ) : ℂ) * I with hz
    have hzi : z.im = |R₁| + |R₂| + R₃ + 1 := by simp [hz]
    have hzH : z ∈ H := by
      change 0 < z.im
      rw [hzi]; positivity
    have e1 := h1 z (by rw [hzi]; linarith [le_abs_self R₁, abs_nonneg R₂])
    have e3 := h3 z (by rw [hzi]; linarith [abs_nonneg R₁, abs_nonneg R₂])
    have e2 := h2 (Gm e s c z) (by
      have h4 := (Complex.abs_im_le_norm _).trans (e3.trans (min_le_left _ _))
      have h5 : (Gm e s c z - (z + I * c)).im = (Gm e s c z).im - (z.im + c) := by simp
      rw [h5] at h4
      have h6 := (abs_le.1 h4).1
      have h7 : (0 : ℝ) ≤ c := c.2
      rw [hzi] at h6
      linarith [le_abs_self R₂, abs_nonneg R₁])
    rw [hconst z hzH]
    have h8 : d z = (Psi e (s + c) z - (((s + c : ℝ) : ℂ) - I * z)) -
        (Psi e s (Gm e s c z) - (s - I * Gm e s c z)) + I * (Gm e s c z - (z + I * c)) := by
      rw [hd]
      push_cast
      linear_combination (c : ℂ) * Complex.I_sq
    rw [h8]
    refine (norm_add_le _ _).trans ?_
    have h9 : ‖I * (Gm e s c z - (z + I * c))‖ ≤ ε / 3 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact e3.trans (min_le_right _ _)
    linarith [norm_sub_le (Psi e (s + c) z - (((s + c : ℝ) : ℂ) - I * z))
      (Psi e s (Gm e s c z) - (s - I * Gm e s c z))]
  have h0 : d y = 0 := by
    by_contra h
    have := hsmall (‖d y‖ / 2) (by positivity)
    linarith [norm_pos_iff.2 h]
  exact sub_eq_zero.1 h0

theorem vis_Gm (hg : e.generated) {s : ℝ} {c : ℝ≥0} {y : ℂ} (hy : Vis e (s + c) y) : Vis e s (Gm e s c y) :=
  ⟨(Gm_spec hg s c).2.2.1 hy.1, by rw [← inv_Gm hg s c hy.1]; exact hy.2⟩

theorem nhds_H_neBot {y : ℂ} (hy : 0 ≤ y.im) : (𝓝[H] y).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h1 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h1]; exact hy

/-- **The sewing of the cover maps.** -/
theorem Psi_step (hg : e.generated) (s : ℝ) (c : ℝ≥0) {y : ℂ} (hy : Vis e (s + c) y) :
    Psi e (s + c) y = Psi e s (Gm e s c y) := by
  have := nhds_H_neBot hy.1
  have hsub : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z (hz : 0 < z.im) => hz.le
  have h1 := (Psi_cont hg hy).tendsto.mono_left (nhdsWithin_mono y hsub)
  have hG := (Gm_spec hg s c).1 y hy.1
  have h2 : Tendsto (Gm e s c) (𝓝[H] y) (𝓝[{z | 0 ≤ z.im}] (Gm e s c y)) :=
    tendsto_nhdsWithin_iff.2 ⟨hG.tendsto.mono_left (nhdsWithin_mono y hsub), by
      filter_upwards [self_mem_nhdsWithin] with z hz using (Gm_spec hg s c).2.2.1 (hsub hz)⟩
  have h3 := (Psi_cont hg (vis_Gm hg hy)).tendsto.comp h2
  refine tendsto_nhds_unique h1 (h3.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz using (Psi_step_int hg s c hz).symm

/-- The tip of time `s + c` in the chart of time `s`. -/
def om (e : PlaneRay) (s : ℝ) (c : ℝ≥0) : ℂ := radialCoverTip (drv e s) c

theorem om_eq (e : PlaneRay) (s : ℝ) (c : ℝ≥0) : om e s c = Gm e s c ((-e.U (s + c) : ℝ) : ℂ) := by
  unfold om radialCoverTip Gm drv; rfl

theorem om_cont (hg : e.generated) (s : ℝ) : Continuous (om e s) := continuous_coverTip (drv_allGen hg s)

theorem om_zero (hg : e.generated) (s : ℝ) : om e s 0 = ((-e.U s : ℝ) : ℂ) := by
  unfold om
  rw [radialCoverTip_zero (drv_allGen hg s).cont ((drv_allGen hg s).gen0 0)]
  simp [drv]

theorem vis_om (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) (s : ℝ) (c : ℝ≥0) : Vis e s (om e s c) := by
  rw [om_eq]; exact vis_Gm hg (vis_tip hg hne _)

theorem Psi_om (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) (s : ℝ) (c : ℝ≥0) :
    Psi e s (om e s c) = e.tipLog (s + c) := by
  rw [om_eq, ← Psi_step hg s c (vis_tip hg hne _), Psi_tip]

/-- The real part of the cover map is at most the height plus a constant. -/
theorem re_Psi_le (hg : e.generated) (s : ℝ) : ∃ M, ∀ y, Vis e s y → (Psi e s y).re ≤ y.im + M := by
  have hK : IsCompact (closure D) := by rw [closure_D_eq]; exact isCompact_closedBall _ _
  have hf := gen_disk hg s
  have hfc := hf.1.2
  have hB : ∃ M : ℝ, ∀ q ∈ closure D, q ≠ 0 → ‖q * value (e.inv s (pt q))‖ ≤ M := by
    obtain ⟨hd, h0, he⟩ := logAt_diskB hf (zero_mem_trace e s)
    have hc0 : ContinuousAt (logAt D (diskB s (e.inv s)) 0 0) 0 :=
      (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
    have hloc : ∀ q ∈ closure D, ∃ M : ℝ, ∀ᶠ z in 𝓝[closure D] q, z ≠ 0 → ‖z * value (e.inv s (pt z))‖ ≤ M := by
      intro q hq
      by_cases hq0 : q = 0
      · subst hq0
        have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖logAt D (diskB s (e.inv s)) 0 0 z‖ < 1 := by
          have := hc0.norm.eventually (gt_mem_nhds (show ‖logAt D (diskB s (e.inv s)) 0 0 0‖ < 1 by simp [h0]))
          exact this
        refine ⟨Real.exp (1 + s), nhdsWithin_le_nhds ?_⟩
        filter_upwards [h1, isOpen_ball.mem_nhds (show (0 : ℂ) ∈ D by simp [D])] with z hz hzD hz0
        have h2 := he z hzD
        rw [diskB_of_ne hz0] at h2
        have h3 : ‖z * value (e.inv s (pt z))‖ = Real.exp s * ‖(Real.exp (-s) : ℂ) * z * localCoord (e.inv s) z‖ := by
          rw [mul_assoc, norm_mul (Real.exp (-s) : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            ← mul_assoc, ← Real.exp_add]
          simp [localCoord]
        rw [h3, ← h2, Complex.norm_exp, ← Real.exp_add, add_comm]
        exact Real.exp_le_exp.2 (by linarith [(Complex.abs_re_le_norm (logAt D (diskB s (e.inv s)) 0 0 z)), le_abs_self (logAt D (diskB s (e.inv s)) 0 0 z).re])
      · obtain ⟨w, hw⟩ := inv_ne_pole hg s hq hq0
        have h1 := extB_continuousWithinAt (t := s) hfc hq hw
        have h2 := h1.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
        refine ⟨Real.exp s * (‖extB s (e.inv s) q‖ + 1), ?_⟩
        filter_upwards [h2] with z hz _
        have h3 : ‖z * value (e.inv s (pt z))‖ = Real.exp s * ‖extB s (e.inv s) z‖ := by
          rw [extB, mul_assoc, norm_mul (Real.exp (-s) : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            ← mul_assoc, ← Real.exp_add]
          simp
        rw [h3]
        exact mul_le_mul_of_nonneg_left hz.le (Real.exp_pos _).le
    refine hK.induction_on (p := fun S => ∃ M : ℝ, ∀ q ∈ S, q ≠ 0 → ‖q * value (e.inv s (pt q))‖ ≤ M) ⟨0, by simp⟩
      (fun S T hST ⟨M, hM⟩ => ⟨M, fun q hq => hM q (hST hq)⟩) (fun S T ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun q hq h0 => ?_⟩) ?_
    · rcases hq with h | h
      · exact (hM q h h0).trans (le_max_left _ _)
      · exact (hN q h h0).trans (le_max_right _ _)
    · intro q hq
      obtain ⟨M, hM⟩ := hloc q hq
      exact ⟨_, hM, M, fun z hz => hz⟩
  obtain ⟨M, hM⟩ := hB
  refine ⟨Real.log (max M 1), fun y hy => ?_⟩
  obtain ⟨w, hw0, hw⟩ := vis_val hg hy
  have h1 := hM _ (exp_mem_cl hy.1) (Complex.exp_ne_zero _)
  rw [hw] at h1
  change ‖cexp (I * y) * w‖ ≤ M at h1
  rw [← exp_Psi hg hy hw, ← Complex.exp_add, Complex.norm_exp] at h1
  have h2 := (Real.le_log_iff_exp_le (by positivity)).2 (h1.trans (le_max_left M 1))
  have h3 : (I * y + Psi e s y).re = -y.im + (Psi e s y).re := by simp
  rw [h3] at h2
  linarith

theorem om_infty (hg : e.generated) (hl : LogProps e) (s : ℝ) :
    Tendsto (fun c : ℝ≥0 => (om e s c).im) atTop atTop := by
  obtain ⟨M, hM⟩ := re_Psi_le hg s
  have h1 : Tendsto (fun c : ℝ≥0 => (e.tipLog (s + c)).re - M) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_re_tipLog_atTop hl).comp
      (tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)))
  refine tendsto_atTop_mono (fun c => ?_) h1
  have := hM _ (vis_om hg hl.ne s c)
  rw [Psi_om hg hl.ne] at this
  linarith

end IGBlueprint.Lib.N29_7Fin
