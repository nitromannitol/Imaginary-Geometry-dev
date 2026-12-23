import IGBlueprint.Lib.N11_1FinDec
import IGBlueprint.Lib.N11_1FinPole
import IGBlueprint.Lib.N11_1FinOneGeo
import IGBlueprint.Lib.N4_6BoundaryTurn
import IGBlueprint.Lib.N4_1Refl

/-! # Node 11.1, `CapDensity`: boundary points

A gate covers a neighborhood of its rails (`rail_nhds`). A bounded harmonic function with boundary value
zero near a real point has limit zero at the point too (`vanish`), also at the pole (`vanish_pole`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinMax (harm_max)
open IGBlueprint.Lib.N11_1FinDec
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open QuantumZipper (H)

namespace IGBlueprint.Lib.N11_1FinCap

/-! ### Neighborhoods of the rails -/

theorem low_nhds {P : ℂ → ℂ} (h : Rail P) {p : ℂ} (hp : p.re ∈ J) (h0 : p.im = 0) :
    𝓝[H] (P p) ≤ map P (𝓝[box J 0 1] p) := by
  intro S hS
  rw [mem_map, mem_nhdsWithin] at hS
  obtain ⟨N, hN, hpN, hs⟩ := hS
  have hO : IsOpen (box J (-1) 1) := isOpen_box isOpen_J _ _
  have hpO : p ∈ box J (-1) 1 := ⟨hp, by rw [h0]; norm_num⟩
  have h1 : rf P '' (N ∩ box J (-1) 1) ∈ 𝓝 (P p) :=
    (QuantumZipper.CA.isOpen_image_of_injOn hO h.rdiff h.rinj (hN.inter hO) inter_subset_right).mem_nhds
      ⟨p, ⟨hpN, hpO⟩, rf_up h0.ge⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with v hv hvH
  obtain ⟨z, ⟨hzN, hzO⟩, rfl⟩ := hv
  have hvH' : 0 < (rf P z).im := hvH
  rcases lt_trichotomy z.im 0 with h2 | h2 | h2
  · exact absurd hvH' (not_lt.2 (h.rf_neg hzO h2).le)
  · rw [rf_up h2.ge, h.real0 z hzO.1 h2] at hvH'
    exact absurd hvH' (lt_irrefl 0)
  · rw [rf_up h2.le]
    exact hs ⟨hzN, hzO.1, h2, hzO.2.2⟩

/-- **A gate covers a neighborhood of its rails.** -/
theorem rail_nhds {P : ℂ → ℂ} (h : Rail P) {p : ℂ} (hp : p.re ∈ J) (h0 : p.im = 0 ∨ p.im = 1) :
    𝓝[H] (P p) ≤ map P (𝓝[box J 0 1] p) := by
  rcases h0 with h0 | h0
  · exact low_nhds h hp h0
  have h1 := low_nhds h.flip (p := turn p) (by rw [turn_re, neg_J]; exact hp) (by rw [turn_im, h0, sub_self])
  simp only [turn_turn] at h1
  refine h1.trans ?_
  have h2 : Tendsto turn (𝓝[box J 0 1] (turn p)) (𝓝[box J 0 1] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (turn_diff.continuous.tendsto (turn p)).mono_left (nhdsWithin_le_nhds (s := box J 0 1))
      rwa [turn_turn] at this
    · filter_upwards [self_mem_nhdsWithin] with z hz using turn_box hz
  show map (P ∘ turn) _ ≤ _
  rw [← map_map]
  exact map_mono h2

/-! ### Exceptional points -/

theorem Sm_lim {x r : ℝ} (hr : 0 < r) : Tendsto (Sm x r) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 0) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : Qm x r x = -1 := by
    unfold Qm
    rw [sub_self, zero_sub, zero_add, neg_div, div_self hr']
  have h1 : ContinuousAt (Qm x r) (x : ℂ) := by
    unfold Qm
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [sub_self, zero_add]; exact hr'
  have h2 : Tendsto (Qm x r) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (-1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨e ▸ h1.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using (Qm_im_pos hr hz).le
  have h3 := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -1) (by simp)
    (by simp)).comp h2
  have h4 := (h3.const_mul (2 / Real.pi)).const_sub 2
  rw [div_mul_cancel₀ _ Real.pi_pos.ne', sub_self] at h4
  exact h4

theorem log_harm {x : ℝ} {z : ℂ} (hz : 0 < z.im) :
    HarmonicAt (fun z : ℂ => Real.log ‖z - x‖) z := by
  have hne : z - x ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have h1 : AnalyticAt ℂ (fun w : ℂ => w - x) z := analyticAt_id.sub analyticAt_const
  exact h1.harmonicAt_log_norm hne

theorem vanish_le {x r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {u : ℂ → ℝ} (hu : HarmonicOnNhd u (hb x r))
    (hb1 : ∀ z ∈ hb x r, u z ≤ B)
    (h0 : ∀ t : ℝ, t ≠ x → |t - x| ≤ r → Tendsto u (𝓝[hb x r] (t : ℂ)) (𝓝 0)) :
    ∀ z ∈ hb x r, u z ≤ B * Sm x r z := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ z ∈ hb x r, u z - B * Sm x r z - ε * (Real.log r - Real.log ‖z - x‖) ≤ 0 := by
    intro ε hε
    refine harm_max (isOpen_hb x r) (isBounded_ball.subset inter_subset_left) (fun z hz => ?_)
      fun p hp η hη => ?_
    · exact ((hu z hz).sub ((Sm_harm hr hz.2).const_smul (c := B))).sub
        (((harmonicAt_const (x := z) (Real.log r)).sub (log_harm hz.2)).const_smul (c := ε))
    have hlog : ∀ z ∈ hb x r, 0 ≤ ε * (Real.log r - Real.log ‖z - x‖) := fun z hz => by
      refine mul_nonneg hε.le (sub_nonneg.2 (Real.log_le_log (norm_pos_iff.2 fun h => ?_) ?_))
      · have h1 := congrArg Complex.im h
        have h2 := hz.2
        simp only [mem_ofPred_eq] at h2
        simp at h1
        linarith
      · have h1 := hz.1
        rw [mem_ball, dist_eq_norm] at h1
        exact h1.le
    have hpc : ‖p - x‖ ≤ r := by
      have h2 : p ∈ closedBall (x : ℂ) r :=
        closure_ball_subset_closedBall (closure_mono inter_subset_left hp.1)
      rwa [mem_closedBall, dist_eq_norm] at h2
    have hpi : 0 ≤ p.im := by
      have h2 : p ∈ closure {z : ℂ | 0 < z.im} := closure_mono inter_subset_right hp.1
      exact closure_minimal (s := {z : ℂ | 0 < z.im}) (t := {z : ℂ | 0 ≤ z.im})
        (fun z hz => le_of_lt (show 0 < z.im from hz))
        (isClosed_le continuous_const Complex.continuous_im) h2
    by_cases hpx : p = x
    · have h1 : Tendsto (fun z : ℂ => ‖z - x‖) (𝓝[hb x r] p) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h2 : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
          have h3 := h2.tendsto p
          rw [hpx, sub_self, norm_zero] at h3
          rw [hpx]
          exact h3.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          refine norm_pos_iff.2 fun h => ?_
          have h1 := congrArg Complex.im h
          have h2 := hz.2
          simp only [mem_ofPred_eq] at h2
          simp at h1
          linarith
      have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
      filter_upwards [h2.eventually (eventually_le_atBot (Real.log r - B / ε)), self_mem_nhdsWithin] with z hz hzO
      have h3 := mul_nonneg hB (Sm_nonneg (x := x) (r := r) z)
      have h4 : B ≤ ε * (Real.log r - Real.log ‖z - x‖) := by
        have h5 : B / ε ≤ Real.log r - Real.log ‖z - x‖ := by
          simp only [comp_apply] at hz
          linarith
        rwa [div_le_iff₀' hε] at h5
      linarith [hb1 z hzO]
    rcases eq_or_lt_of_le hpi with h2 | h2
    · have hpr : p = (p.re : ℂ) := Complex.ext rfl (by simpa using h2.symm)
      have h3 := h0 p.re (fun h => hpx (by rw [hpr, h])) (by
        rw [hpr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hpc
        simpa using hpc)
      rw [← hpr] at h3
      filter_upwards [h3.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with z hz hzO
      have := mul_nonneg hB (Sm_nonneg (x := x) (r := r) z)
      linarith [hlog z hzO]
    · have hcirc : ‖p - x‖ = r := by
        refine le_antisymm hpc (not_lt.1 fun hlt => hp.2 ?_)
        rw [(isOpen_hb x r).interior_eq]
        exact ⟨by rwa [mem_ball, dist_eq_norm], h2⟩
      have h3 : ContinuousAt (fun z => B * Sm x r z) p :=
        continuousAt_const.mul (Sm_harm hr h2).1.continuousAt
      have h4 : B - η < B * Sm x r p := by
        have := mul_le_mul_of_nonneg_left (Sm_circle (x := x) h2 hcirc) hB
        linarith
      filter_upwards [nhdsWithin_le_nhds (h3.eventually (lt_mem_nhds h4)), self_mem_nhdsWithin]
        with z hz hzO
      linarith [hb1 z hzO, hlog z hzO]
  intro z hz
  have h1 : Tendsto (fun ε : ℝ => u z - B * Sm x r z - ε * (Real.log r - Real.log ‖z - x‖)) (𝓝[>] 0)
      (𝓝 (u z - B * Sm x r z - 0 * (Real.log r - Real.log ‖z - x‖))) :=
    ((by fun_prop : Continuous fun ε : ℝ => u z - B * Sm x r z - ε *
      (Real.log r - Real.log ‖z - x‖)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, sub_zero] at h1
  have h2 := le_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε z hz)
  linarith

/-- **An exceptional point is harmless.** -/
theorem vanish {x r B : ℝ} (hr : 0 < r) {u : ℂ → ℝ} (hu : HarmonicOnNhd u (hb x r))
    (hb1 : ∀ z ∈ hb x r, |u z| ≤ B)
    (h0 : ∀ t : ℝ, t ≠ x → |t - x| < r → Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Tendsto u (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hr2 : 0 < r / 2 := by positivity
  have hsub : hb x (r / 2) ⊆ hb x r := inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hz0 : ((x : ℂ) + (r / 2 : ℝ) * Complex.I) ∈ hb x r := by
    refine ⟨?_, by simpa using hr⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr2]
    linarith
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb1 _ hz0)
  have hin : ∀ t : ℝ, 𝓝[hb x (r / 2)] (t : ℂ) ≤ 𝓝[H] (t : ℂ) := fun t => nhdsWithin_mono _ fun z hz => hz.2
  have h1 := vanish_le hr2 hB (fun z hz => hu z (hsub hz)) (fun z hz => (le_abs_self _).trans (hb1 z (hsub hz)))
    fun t ht htr => (h0 t ht (by linarith)).mono_left (hin t)
  have h2 := vanish_le (u := fun z => -u z) hr2 hB (fun z hz => (hu z (hsub hz)).neg)
    (fun z hz => (neg_le_abs _).trans (hb1 z (hsub hz)))
    fun t ht htr => by simpa using ((h0 t ht (by linarith)).mono_left (hin t)).neg
  have h3 : Tendsto (fun z => B * Sm x (r / 2) z) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have h4 := (Sm_lim (x := x) hr2).const_mul B
    rwa [mul_zero] at h4
  refine squeeze_zero_norm' ?_ h3
  have h4 : ball (x : ℂ) (r / 2) ∈ 𝓝[H] (x : ℂ) := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr2)
  filter_upwards [h4, self_mem_nhdsWithin] with z hz hzH
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1 z ⟨hz, hzH⟩, h2 z ⟨hz, hzH⟩]

/-! ### The pole -/

/-- The inversion of the half-plane. -/
def iv (z : ℂ) : ℂ := -z⁻¹

theorem iv_iv (z : ℂ) : iv (iv z) = z := by simp [iv]

theorem iv_im (z : ℂ) : (iv z).im = z.im / Complex.normSq z := by
  rw [iv, Complex.neg_im, Complex.inv_im]; ring

theorem iv_H {z : ℂ} (hz : z ∈ H) : iv z ∈ H := by
  have h : 0 < z.im := hz
  show 0 < (iv z).im
  rw [iv_im]
  refine div_pos h (Complex.normSq_pos.2 fun h0 => ?_)
  rw [h0] at h
  exact lt_irrefl _ h

theorem ne_zero_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by
  have h1 : 0 < z.im := hz
  rw [h] at h1
  exact lt_irrefl _ h1

theorem iv_norm (z : ℂ) : ‖iv z‖ = ‖z‖⁻¹ := by rw [iv, norm_neg, norm_inv]

theorem iv_deriv {z : ℂ} (hz : z ≠ 0) : HasDerivAt iv (z⁻¹ * z⁻¹) z := by
  have h := (hasDerivAt_inv hz).neg
  rw [neg_neg, pow_two, mul_inv] at h
  exact h

theorem iv_lim {z : ℂ} (hz : z ≠ 0) : Tendsto iv (𝓝[H] z) (𝓝[H] (iv z)) :=
  tendsto_nhdsWithin_iff.2 ⟨(iv_deriv hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with w hw using iv_H hw⟩

theorem iv_real (t : ℝ) : iv t = ((-t⁻¹ : ℝ) : ℂ) := by rw [iv]; push_cast; rfl

theorem iv_far {l : Filter ℂ} (hl : l ≤ 𝓟 H) (h : Tendsto (fun z : ℂ => ‖z‖) l atTop) :
    Tendsto iv l (𝓝[H] ((0 : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · rw [Complex.ofReal_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [iv_norm]
    exact h.inv_tendsto_atTop
  · filter_upwards [hl (mem_principal_self H)] with z hz using iv_H hz

/-- **The pole is harmless.** -/
theorem vanish_pole {R B : ℝ} {u : ℂ → ℝ} (hu : HarmonicOnNhd u H)
    (hb1 : ∀ z ∈ H, R < ‖z‖ → |u z| ≤ B) (h0 : ∀ t : ℝ, R < |t| → Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0))
    {l : Filter ℂ} (hl : l ≤ 𝓟 H) (h : Tendsto (fun z : ℂ => ‖z‖) l atTop) : Tendsto u l (𝓝 0) := by
  set r : ℝ := (|R| + 1)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hbig : ∀ w : ℝ, 0 < w → w < r → R < w⁻¹ := fun w hw hwr => by
    have h1 : |R| + 1 < w⁻¹ := by rwa [lt_inv_comm₀ (by positivity) hw]
    linarith [le_abs_self R]
  have h1 : Tendsto (u ∘ iv) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    refine vanish hr0 (B := B) (fun z hz => ?_) (fun z hz => ?_) fun t ht htr => ?_
    · have h2 : z ∈ H := hz.2
      refine IGBlueprint.Lib.N4_1.harmonicAt_comp (hu _ (iv_H h2)) ?_
      have h3 := ne_zero_H h2
      unfold iv
      fun_prop (disch := assumption)
    · have h2 : z ∈ H := hz.2
      refine hb1 _ (iv_H h2) ?_
      rw [iv_norm]
      have h3 := hz.1
      rw [mem_ball, Complex.ofReal_zero, dist_zero_right] at h3
      exact hbig _ (norm_pos_iff.2 (ne_zero_H h2)) h3
    · rw [sub_zero] at htr
      have h2 : Tendsto u (𝓝[H] ((-t⁻¹ : ℝ) : ℂ)) (𝓝 0) := h0 _ (by
        rw [abs_neg, abs_inv]; exact hbig _ (abs_pos.2 ht) htr)
      rw [← iv_real] at h2
      exact h2.comp (iv_lim (by exact_mod_cast ht))
  have h2 := h1.comp (iv_far hl h)
  refine h2.congr fun z => ?_
  simp only [comp_apply, iv_iv]

end IGBlueprint.Lib.N11_1FinCap
