import IGBlueprint.Lib.ArcSurvive
import IGBlueprint.Lib.Herglotz

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib

/-! Separation of interior trajectories from the driver near an arc carried into the
circle (`arc_separated`), by the Herglotz bound applied to window averages of
`radQ` along the trajectories; then `backwardArc_flow`. -/

theorem D_eq_ball : D = Metric.ball (0 : ℂ) 1 := rfl

theorem shift_continuousOn {w : ℝ → ℝ} {s t : ℝ} (hw : ContinuousOn w (Icc s t)) {s' : ℝ}
    (hs : s ≤ s') (ht : s' ≤ t) :
    ContinuousOn (fun r : ℝ => (fun u : ℝ≥0 => w (s' + (u : ℝ))) r.toNNReal)
      (Icc 0 (((t - s').toNNReal : ℝ≥0) : ℝ)) := by
  have hT : (((t - s').toNNReal : ℝ≥0) : ℝ) = t - s' := Real.coe_toNNReal _ (by linarith)
  rw [hT]
  have h1 : ContinuousOn (fun r : ℝ => w (s' + r)) (Icc 0 (t - s')) :=
    hw.comp (continuousOn_const.add continuousOn_id)
      (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  exact h1.congr (fun r hr => by
    show w (s' + ((r.toNNReal : ℝ≥0) : ℝ)) = w (s' + r)
    rw [Real.coe_toNNReal _ hr.1])

theorem solOn_shift {w : ℝ → ℝ} {s a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {y : ℝ → ℂ}
    (hy : SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 b y) :
    SolOn (fun u : ℝ≥0 => w ((s + a) + (u : ℝ))) 0 (b - a) (fun u => y (a + u)) := by
  intro u hu
  have hmap : MapsTo (fun u : ℝ => a + u) (Icc 0 (b - a)) (Icc 0 b) :=
    fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨hyD, hyd⟩ := hy (a + u) (hmap hu)
  refine ⟨hyD, ?_⟩
  have hh : HasDerivWithinAt (fun u : ℝ => a + u) 1 (Icc 0 (b - a)) u :=
    ((hasDerivAt_id u).const_add a).hasDerivWithinAt
  have h1 := (hyd.scomp u hh hmap).congr_deriv (one_smul ℝ _)
  have e : radField (fun u : ℝ≥0 => w (s + (u : ℝ))) (a + u) (y (a + u)) =
      radField (fun u : ℝ≥0 => w ((s + a) + (u : ℝ))) u (y (a + u)) := by
    show y (a + u) * radQ (y (a + u) * cis (-w (s + (((a + u).toNNReal : ℝ≥0) : ℝ)))) =
      y (a + u) * radQ (y (a + u) * cis (-w ((s + a) + ((u.toNNReal : ℝ≥0) : ℝ))))
    rw [Real.coe_toNNReal _ (by linarith [hu.1] : 0 ≤ a + u), Real.coe_toNNReal _ hu.1, add_assoc]
  rw [e] at h1
  exact h1

theorem logRatio_shift_eq {w : ℝ → ℝ} {s t a : ℝ} (hw : ContinuousOn w (Icc s t)) (ha : 0 ≤ a)
    (hat : a ≤ t - s) {z : ℂ} (hz : z ∈ D) {y : ℝ → ℂ}
    (hy : SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s) y) (hyT : y (t - s) = z) :
    logRatio D (radialInv (fun u : ℝ≥0 => w ((s + a) + (u : ℝ))) (t - (s + a)).toNNReal)
      (-(((t - (s + a)).toNNReal : ℝ≥0) : ℝ)) z =
    -∫ u in a..(t - s), radQ (y u * cis (-w (s + u))) := by
  have hT' : (((t - (s + a)).toNNReal : ℝ≥0) : ℝ) = t - s - a := by
    rw [Real.coe_toNNReal _ (by linarith)]
    ring
  have hW' := shift_continuousOn hw (by linarith : s ≤ s + a) (by linarith : s + a ≤ t)
  have hy' := solOn_shift ha hat hy
  rw [← hT'] at hy'
  have hy'T : (fun u => y (a + u)) (((t - (s + a)).toNNReal : ℝ≥0) : ℝ) = z := by
    show y (a + _) = z
    rw [hT', show a + (t - s - a) = t - s by ring, hyT]
  rw [logRatio_eq_neg_integral hW' hz hy' hy'T]
  congr 1
  have hcv := intervalIntegral.integral_comp_add_left
    (fun v => radQ (y v * cis (-w (s + v)))) a (a := 0) (b := t - s - a)
  simp only [add_zero] at hcv
  rw [show a + (t - s - a) = t - s by ring] at hcv
  rw [hT', ← hcv]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (by linarith)] at hu
  show radQ (y (a + u) * cis (-w ((s + a) + ((u.toNNReal : ℝ≥0) : ℝ)))) =
    radQ (y (a + u) * cis (-w (s + (a + u))))
  rw [Real.coe_toNNReal _ hu.1, add_assoc]

theorem traj_g_continuousOn {w : ℝ → ℝ} {s t : ℝ} (hw : ContinuousOn w (Icc s t)) {y : ℝ → ℂ}
    (hy : SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s) y) :
    ContinuousOn (fun u => radQ (y u * cis (-w (s + u)))) (Icc 0 (t - s)) := by
  have hyc : ContinuousOn y (Icc 0 (t - s)) := fun u hu => (hy u hu).2.continuousWithinAt
  have hwc : ContinuousOn (fun u => w (s + u)) (Icc 0 (t - s)) :=
    hw.comp (continuousOn_const.add continuousOn_id)
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hc : ContinuousOn (fun u => cis (-w (s + u))) (Icc 0 (t - s)) := by
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hwc.neg).mul continuousOn_const)
  apply radQ_comp_continuousOn hyc hc
  intro u hu h
  have h1 := congrArg norm h
  rw [norm_mul, norm_cis, mul_one, norm_one] at h1
  have := (hy u hu).1
  rw [D_eq_ball, mem_ball_zero_iff] at this
  linarith

/-- The window average of `radQ` along trajectories, as a function of the endpoint. -/
def winQ (w : ℝ → ℝ) (s t a b : ℝ) (z : ℂ) : ℂ :=
  (logRatio D (radialInv (fun u : ℝ≥0 => w ((s + b) + (u : ℝ))) (t - (s + b)).toNNReal)
      (-(((t - (s + b)).toNNReal : ℝ≥0) : ℝ)) z -
    logRatio D (radialInv (fun u : ℝ≥0 => w ((s + a) + (u : ℝ))) (t - (s + a)).toNNReal)
      (-(((t - (s + a)).toNNReal : ℝ≥0) : ℝ)) z) / ((b - a : ℝ) : ℂ)

theorem winQ_eq {w : ℝ → ℝ} {s t a b : ℝ} (hw : ContinuousOn w (Icc s t)) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ t - s) {z : ℂ} (hz : z ∈ D) {y : ℝ → ℂ}
    (hy : SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s) y) (hyT : y (t - s) = z) :
    winQ w s t a b z = (∫ u in a..b, radQ (y u * cis (-w (s + u)))) / ((b - a : ℝ) : ℂ) := by
  unfold winQ
  rw [logRatio_shift_eq hw (ha.trans hab) hb hz hy hyT,
    logRatio_shift_eq hw ha (hab.trans hb) hz hy hyT, neg_sub_neg]
  congr 1
  have hg := traj_g_continuousOn hw hy
  have h1 : IntervalIntegrable (fun u => radQ (y u * cis (-w (s + u)))) MeasureTheory.volume a b :=
    (hg.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have h2 : IntervalIntegrable (fun u => radQ (y u * cis (-w (s + u)))) MeasureTheory.volume
      b (t - s) :=
    (hg.mono (Icc_subset_Icc (ha.trans hab) le_rfl)).intervalIntegrable_of_Icc hb
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_right]

theorem re_integral_radQ {w : ℝ → ℝ} {s t : ℝ} (hw : ContinuousOn w (Icc s t)) {y : ℝ → ℂ}
    (hy : SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s) y) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ t - s) :
    (∫ u in a..b, radQ (y u * cis (-w (s + u)))).re =
      ∫ u in a..b, (radQ (y u * cis (-w (s + u)))).re := by
  have hg := traj_g_continuousOn hw hy
  have h1 : IntervalIntegrable (fun u => radQ (y u * cis (-w (s + u)))) MeasureTheory.volume a b :=
    (hg.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have := (Complex.reCLM.intervalIntegral_comp_comm h1).symm
  simpa only [Complex.reCLM_apply] using this

theorem re_radQ_traj_nonneg {w : ℝ → ℝ} {s t : ℝ} {y : ℝ → ℂ}
    (hy : SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s) y) {u : ℝ} (hu : u ∈ Icc 0 (t - s)) :
    0 ≤ (radQ (y u * cis (-w (s + u)))).re := by
  apply re_radQ_nonneg
  have := (hy u hu).1
  rw [D_eq_ball, mem_ball_zero_iff] at this
  rw [norm_mul, norm_cis, mul_one]
  exact this

theorem integral_re_nonneg {w : ℝ → ℝ} {s t : ℝ} {y : ℝ → ℂ}
    (hy : SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s) y) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ t - s) :
    0 ≤ ∫ u in a..b, (radQ (y u * cis (-w (s + u)))).re :=
  intervalIntegral.integral_nonneg hab
    (fun u hu => re_radQ_traj_nonneg hy ⟨ha.trans hu.1, hu.2.trans hb⟩)

theorem winQ_props {w : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hw : ContinuousOn w (Icc s t)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t - s) :
    DifferentiableOn ℂ (winQ w s t a b) D ∧ winQ w s t a b 0 = 1 ∧
    (∀ z ∈ D, 0 ≤ (winQ w s t a b z).re) ∧
    (∀ z ∈ D, z ≠ 0 → (winQ w s t a b z).re ≤
      -Real.log ‖radialInv (fun u : ℝ≥0 => w (s + (u : ℝ))) (t - s).toNNReal z‖ / (b - a)) := by
  have hTv : (((t - s).toNNReal : ℝ≥0) : ℝ) = t - s := Real.coe_toNNReal _ (by linarith)
  have hba : (0 : ℝ) < b - a := by linarith
  have hne : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hba.ne'
  have hW := shift_continuousOn hw (le_refl s) hst.le
  have hWa := shift_continuousOn hw (by linarith : s ≤ s + a) (by linarith : s + a ≤ t)
  have hWb := shift_continuousOn hw (by linarith : s ≤ s + b) (by linarith : s + b ≤ t)
  have hsol : ∀ z ∈ D, ∃ y : ℝ → ℂ, y (t - s) = z ∧
      SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s) y := by
    intro z hz
    have hW0 : ContinuousOn (fun r : ℝ => (fun u : ℝ≥0 => w (s + (u : ℝ))) r.toNNReal)
        (Icc 0 (((t - s).toNNReal : ℝ≥0) : ℝ)) := by
      have := shift_continuousOn hw (le_refl s) hst.le
      exact this
    obtain ⟨y, hyT, hy⟩ := backward_exists (W := fun u : ℝ≥0 => w (s + (u : ℝ)))
      (T := (t - s).toNNReal) hW0 hz
    rw [hTv] at hyT hy
    exact ⟨y, hyT, hy⟩
  have hre_eq : ∀ z ∈ D, ∀ y : ℝ → ℂ, SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s) y →
      y (t - s) = z → (winQ w s t a b z).re =
        (∫ u in a..b, (radQ (y u * cis (-w (s + u)))).re) / (b - a) := by
    intro z hz y hy hyT
    rw [winQ_eq hw ha hab.le hb hz hy hyT, Complex.div_ofReal_re,
      re_integral_radQ hw hy ha hab.le hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold winQ
    exact ((logRatio_radialInv hWb).1.sub (logRatio_radialInv hWa).1).div_const _
  · have h0D : (0 : ℂ) ∈ D := by rw [D_eq_ball]; exact mem_ball_self one_pos
    rw [winQ_eq hw ha hab.le hb h0D (solOn_zero 0 (t - s)) rfl]
    have e : ∀ u : ℝ, radQ ((fun _ : ℝ => (0 : ℂ)) u * cis (-w (s + u))) = 1 := by
      intro u
      unfold radQ
      simp
    simp only [e, intervalIntegral.integral_const, Complex.real_smul, mul_one]
    exact div_self hne
  · intro z hz
    obtain ⟨y, hyT, hy⟩ := hsol z hz
    rw [hre_eq z hz y hy hyT]
    exact div_nonneg (integral_re_nonneg hy ha hab.le hb) hba.le
  · intro z hz hz0
    obtain ⟨y, hyT, hy⟩ := hsol z hz
    rw [hre_eq z hz y hy hyT]
    apply div_le_div_of_nonneg_right _ hba.le
    -- the full integral
    have hL := logRatio_shift_eq hw (le_refl 0) (by linarith : (0 : ℝ) ≤ t - s) hz hy hyT
    simp only [add_zero] at hL
    have hexp := (logRatio_radialInv (W := fun u : ℝ≥0 => w (s + (u : ℝ)))
      (T := (t - s).toNNReal) hW).2.2 z hz
    rw [if_neg hz0, hL] at hexp
    have hre_full : (∫ u in (0 : ℝ)..(t - s), radQ (y u * cis (-w (s + u)))).re =
        -Real.log ‖radialInv (fun u : ℝ≥0 => w (s + (u : ℝ))) (t - s).toNNReal z / z‖ := by
      rw [← hexp, Complex.norm_exp, Real.log_exp, Complex.neg_re, neg_neg]
    have hFne : radialInv (fun u : ℝ≥0 => w (s + (u : ℝ))) (t - s).toNNReal z ≠ 0 :=
      radialInv_ne_zero hW hz hz0
    have hz1 : ‖z‖ ≤ 1 := by
      have := hz
      rw [D_eq_ball, mem_ball_zero_iff] at this
      exact this.le
    rw [norm_div, Real.log_div (norm_ne_zero_iff.2 hFne) (norm_ne_zero_iff.2 hz0)] at hre_full
    have hlogz : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hz1
    rw [re_integral_radQ hw hy (le_refl 0) (by linarith) le_rfl] at hre_full
    have hg := traj_g_continuousOn hw hy
    have hint : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ t - s →
        IntervalIntegrable (fun u => (radQ (y u * cis (-w (s + u)))).re) MeasureTheory.volume c d :=
      fun c d hc hcd hd => ((Complex.continuous_re.comp_continuousOn hg).mono
        (Icc_subset_Icc hc hd)).intervalIntegrable_of_Icc hcd
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 a le_rfl ha (by linarith)) (hint a (t - s) ha (by linarith) le_rfl)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint a b ha hab.le hb) (hint b (t - s) (by linarith) hb le_rfl)
    have p1 := integral_re_nonneg hy le_rfl ha (by linarith : a ≤ t - s)
    have p2 := integral_re_nonneg hy (by linarith : (0 : ℝ) ≤ b) hb le_rfl
    linarith

/-- Arc points: circle points near `cis x` lie in `cis '' I` for open `I ∋ x`. -/
theorem arc_nbhd {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ ρ > 0, ∀ p : ℂ, ‖p‖ = 1 → ‖p - cis x‖ ≤ 3 * ρ → p ∈ cis '' I := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI x hx
  have hcis0 : cis 0 = 1 := by
    unfold cis
    simp
  have h1 : cis x * cis (-x) = 1 := by rw [cis_mul_cis, add_neg_cancel, hcis0]
  have hcont : ContinuousAt (fun p : ℂ => Complex.arg (p * cis (-x))) (cis x) := by
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_)
      (continuousAt_id.mul continuousAt_const)
    show cis x * cis (-x) ∈ Complex.slitPlane
    rw [h1]
    exact Complex.one_mem_slitPlane
  obtain ⟨ρ', hρ', hρ'c⟩ := Metric.continuousAt_iff.1 hcont ε hε
  refine ⟨ρ' / 4, by positivity, fun p hp hpx => ?_⟩
  have hd : dist p (cis x) < ρ' := by rw [dist_eq_norm]; linarith
  have h2 := hρ'c hd
  rw [h1, Complex.arg_one, Real.dist_eq, sub_zero] at h2
  refine ⟨x + Complex.arg (p * cis (-x)), hball ?_, ?_⟩
  · rw [mem_ball, Real.dist_eq, show x + Complex.arg (p * cis (-x)) - x =
      Complex.arg (p * cis (-x)) by ring]
    exact h2
  · have hq : ‖p * cis (-x)‖ = 1 := by rw [norm_mul, norm_cis, hp, mul_one]
    have hcq : cis (Complex.arg (p * cis (-x))) = p * cis (-x) := by
      have := Complex.norm_mul_exp_arg_mul_I (p * cis (-x))
      rw [hq, Complex.ofReal_one, one_mul] at this
      unfold cis
      exact this
    rw [← cis_mul_cis, hcq, ← mul_assoc, mul_comm (cis x) p, mul_assoc, h1, mul_one]

/-- Uniform approach to the circle near an arc where `F` is continuous with circle values. -/
theorem unif_close {F : ℂ → ℂ} {A : Set ℂ} (hF : ContinuousOn F (D ∪ A))
    (hM : MapsTo F A circle) {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (harc : ∀ p : ℂ, ‖p‖ = 1 → ‖p - c‖ ≤ 3 * ρ → p ∈ A) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ < 1, ∀ ξ ∈ D, ‖ξ - c‖ < 2 * ρ → r₀ < ‖ξ‖ → 1 - η < ‖F ξ‖ := by
  obtain ⟨U, hUo, hU⟩ := continuousOn_iff'.1 hF {ζ : ℂ | 1 - η < ‖ζ‖}
    (isOpen_lt continuous_const continuous_norm)
  have hKc : IsCompact (sphere (0 : ℂ) 1 ∩ closedBall c (3 * ρ)) :=
    (isCompact_sphere 0 1).inter_right isClosed_closedBall
  have hKU : sphere (0 : ℂ) 1 ∩ closedBall c (3 * ρ) ⊆ U := by
    intro p hp
    have hpn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp.1
    have hpA : p ∈ A := harc p hpn (by
      have := hp.2
      rwa [mem_closedBall, dist_eq_norm] at this)
    have hmem : p ∈ F ⁻¹' {ζ : ℂ | 1 - η < ‖ζ‖} ∩ (D ∪ A) := by
      refine ⟨?_, Or.inr hpA⟩
      have := hM hpA
      show 1 - η < ‖F p‖
      rw [show circle = sphere (0 : ℂ) 1 from rfl, mem_sphere_zero_iff_norm] at this
      linarith
    rw [hU] at hmem
    exact hmem.1
  obtain ⟨δ, hδ, hth⟩ := hKc.exists_thickening_subset_open hUo hKU
  refine ⟨max (1 - min δ ρ) 0, max_lt (by linarith [lt_min hδ hρ]) one_pos,
    fun ξ hξ hξc hξr => ?_⟩
  have hξn : 0 < ‖ξ‖ := (le_max_right _ _).trans_lt hξr
  have hξr' : 1 - min δ ρ < ‖ξ‖ := (le_max_left _ _).trans_lt hξr
  have hξ1 : ‖ξ‖ < 1 := by
    have := hξ
    rw [D_eq_ball, mem_ball_zero_iff] at this
    exact this
  have hp : ‖((‖ξ‖)⁻¹ : ℝ) • ξ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hξn.ne']
  have hpξ : ‖((‖ξ‖)⁻¹ : ℝ) • ξ - ξ‖ = 1 - ‖ξ‖ := by
    rw [show ((‖ξ‖)⁻¹ : ℝ) • ξ - ξ = ((‖ξ‖)⁻¹ - 1) • ξ by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by rw [sub_nonneg]; exact (one_le_inv₀ hξn).2 hξ1.le),
      sub_mul, inv_mul_cancel₀ hξn.ne', one_mul]
  have hpK : ((‖ξ‖)⁻¹ : ℝ) • ξ ∈ sphere (0 : ℂ) 1 ∩ closedBall c (3 * ρ) := by
    refine ⟨mem_sphere_zero_iff_norm.2 hp, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (((‖ξ‖)⁻¹ : ℝ) • ξ) ξ c
    linarith [min_le_right δ ρ]
  have hξU : ξ ∈ U := hth (mem_thickening_iff.2 ⟨_, hpK, by
    rw [dist_eq_norm, norm_sub_rev, hpξ]
    linarith [min_le_left δ ρ]⟩)
  have hfin : ξ ∈ U ∩ (D ∪ A) := ⟨hξU, Or.inl hξ⟩
  rw [← hU] at hfin
  exact hfin.1

theorem arc_separated (w v : ℝ → ℝ) (s t : ℝ) (hst : s < t) (hw : ContinuousOn w (Icc s t))
    (e : Side) (δ : ℝ) (hδ : 0 < δ)
    (hF : ContinuousOn (radialInv (fun u => w (s+u)) (t-s).toNNReal)
      (D ∪ cis '' {x | e.sign*(x-v t) ∈ Ioo 0 δ}))
    (hM : MapsTo (radialInv (fun u => w (s+u)) (t-s).toNNReal)
      (cis '' {x | e.sign*(x-v t) ∈ Ioo 0 δ}) circle)
    (x : ℝ) (hx : e.sign * (x - v t) ∈ Ioo 0 δ) (hb : x ∈ Ioo (w t - 2 * π) (w t)) :
    ∃ κ > 0, ∃ N ∈ 𝓝 (cis x), ∀ z ∈ N ∩ D, ∀ y : ℝ → ℂ,
      SolOn (fun u : ℝ≥0 => w (s + (u : ℝ))) 0 (t - s).toNNReal y →
      y ((t - s).toNNReal : ℝ) = z → ∀ u ∈ Icc (0 : ℝ) (t - s).toNNReal,
        κ ≤ ‖1 - y u * cis (-w (s + u))‖ := by
  have hIo : IsOpen {x | e.sign * (x - v t) ∈ Ioo 0 δ} :=
    isOpen_Ioo.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  obtain ⟨ρ, hρ, harc⟩ := arc_nbhd hIo hx
  have hTv : (((t - s).toNNReal : ℝ≥0) : ℝ) = t - s := Real.coe_toNNReal _ (by linarith)
  have hTs : (0 : ℝ) < t - s := by linarith
  refine ⟨2 / (2 / ρ + 1), by positivity, ball (cis x) ρ, ball_mem_nhds _ hρ, ?_⟩
  rintro z ⟨hzN, hzD⟩ y hy hyT u hu
  rw [hTv] at hy hyT hu
  have hzp : ‖z - cis x‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hzN
  have hg := traj_g_continuousOn hw hy
  -- the Herglotz bound on every window
  have hwin : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ t - s →
      ‖(∫ r in a..b, radQ (y r * cis (-w (s + r)))) / ((b - a : ℝ) : ℂ)‖ ≤ 2 / ρ := by
    intro a b ha hab hb
    obtain ⟨hd, h0, hre, hup⟩ := winQ_props hst hw ha hab hb
    rw [← winQ_eq hw ha hab.le hb hzD hy hyT]
    refine herglotz_bound hd h0 hre hρ ?_ hzD hzp
    intro ε hε
    have hba : (0 : ℝ) < b - a := by linarith
    obtain ⟨r₀, hr₀1, hr₀⟩ := unif_close hF hM hρ harc
      (η := 1 - Real.exp (-(ε * (b - a)) / 2))
      (by
        have := Real.exp_lt_exp.2 (by nlinarith : -(ε * (b - a)) / 2 < 0)
        rw [Real.exp_zero] at this
        linarith)
    refine ⟨max r₀ 0, max_lt hr₀1 one_pos, fun ξ hξ hξc hξr => ?_⟩
    have hξ0 : ξ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hξr
      exact lt_irrefl _ ((le_max_right _ _).trans_lt hξr)
    have hFξ := hr₀ ξ hξ hξc ((le_max_left _ _).trans_lt hξr)
    rw [sub_sub_cancel] at hFξ
    have hlog : -(ε * (b - a)) / 2 < Real.log
        ‖radialInv (fun u : ℝ≥0 => w (s + (u : ℝ))) (t - s).toNNReal ξ‖ :=
      (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hFξ)).2 hFξ
    have hq := hup ξ hξ hξ0
    have : -Real.log ‖radialInv (fun u : ℝ≥0 => w (s + (u : ℝ))) (t - s).toNNReal ξ‖ / (b - a)
        < ε := by
      rw [div_lt_iff₀ hba]
      have := mul_pos hε hba
      linarith
    exact lt_of_le_of_lt hq this
  -- pointwise bound by continuity
  have hpt : ‖radQ (y u * cis (-w (s + u)))‖ ≤ 2 / ρ := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨δ', hδ', hδ'g⟩ := Metric.continuousOn_iff.1 hg u hu (ε / 2) (by linarith)
    obtain ⟨h, hhe⟩ : ∃ h : ℝ, h = min (δ' / 2) (t - s) := ⟨_, rfl⟩
    have hh0 : 0 < h := by rw [hhe]; exact lt_min (by linarith) hTs
    have hh1 : h ≤ δ' / 2 := by rw [hhe]; exact min_le_left _ _
    have hh2 : h ≤ t - s := by rw [hhe]; exact min_le_right _ _
    obtain ⟨a, b, ha, hab, hb, hclose⟩ : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ t - s ∧
        ∀ r ∈ Icc a b, dist r u < δ' := by
      by_cases hc : u + h ≤ t - s
      · exact ⟨u, u + h, hu.1, by linarith, hc, fun r hr => by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hr.1, hr.2]⟩
      · push Not at hc
        exact ⟨t - s - h, t - s, by linarith, by linarith, le_rfl, fun r hr => by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hr.1, hr.2, hu.2]⟩
    have hba : (0 : ℝ) < b - a := by linarith
    have hne : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hba.ne'
    have hgi : IntervalIntegrable (fun r => radQ (y r * cis (-w (s + r)))) MeasureTheory.volume a b :=
      (hg.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab.le
    have hdiff : ‖∫ r in a..b, (radQ (y u * cis (-w (s + u))) - radQ (y r * cis (-w (s + r))))‖
        ≤ ε / 2 * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      rw [uIoc_of_le hab.le] at hr
      have hr' : r ∈ Icc a b := Ioc_subset_Icc_self hr
      have hrT : r ∈ Icc (0 : ℝ) (t - s) := ⟨ha.trans hr'.1, hr'.2.trans hb⟩
      have := hδ'g r hrT (hclose r hr')
      rw [dist_eq_norm] at this
      rw [norm_sub_rev]
      exact this.le
    rw [intervalIntegral.integral_sub intervalIntegrable_const hgi,
      intervalIntegral.integral_const, Complex.real_smul, abs_of_pos hba] at hdiff
    have hsplit : radQ (y u * cis (-w (s + u))) =
        (∫ r in a..b, radQ (y r * cis (-w (s + r)))) / ((b - a : ℝ) : ℂ) +
        (((b - a : ℝ) : ℂ) * radQ (y u * cis (-w (s + u))) -
          ∫ r in a..b, radQ (y r * cis (-w (s + r)))) / ((b - a : ℝ) : ℂ) := by
      field_simp
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans_lt ?_
    have h1 := hwin a b ha hab hb
    have h2 : ‖(((b - a : ℝ) : ℂ) * radQ (y u * cis (-w (s + u))) -
        ∫ r in a..b, radQ (y r * cis (-w (s + r)))) / ((b - a : ℝ) : ℂ)‖ ≤ ε / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hba, div_le_iff₀ hba]
      exact hdiff
    linarith
  -- separation from the bound
  have hm : ‖y u * cis (-w (s + u))‖ < 1 := by
    have := (hy u hu).1
    rw [D_eq_ball, mem_ball_zero_iff] at this
    rw [norm_mul, norm_cis, mul_one]
    exact this
  have hm1 : (1 : ℂ) - y u * cis (-w (s + u)) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hm
    exact lt_irrefl _ hm
  have hid : (radQ (y u * cis (-w (s + u))) + 1) * (1 - y u * cis (-w (s + u))) = 2 := by
    unfold radQ
    field_simp
    ring
  have hn := congrArg norm hid
  rw [norm_mul, Complex.norm_two] at hn
  have hle : ‖radQ (y u * cis (-w (s + u))) + 1‖ ≤ 2 / ρ + 1 := by
    have := norm_add_le (radQ (y u * cis (-w (s + u)))) 1
    rw [norm_one] at this
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg ((1 : ℂ) - y u * cis (-w (s + u))),
    norm_nonneg (radQ (y u * cis (-w (s + u))) + 1)]

theorem backwardArc_flow (w v : ℝ → ℝ) (s t : ℝ) (hst : s < t) (hw : ContinuousOn w (Icc s t))
    (e : Side) (h : backwardArc w v s t e) : BackwardFlow w v s t e :=
  backwardArc_flow_of_separated w v s t hst hw e h
    (fun δ hδ hF hM x hx hb => arc_separated w v s t hst hw e δ hδ hF hM x hx hb)

end IGBlueprint.Lib
