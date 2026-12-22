import IGBlueprint.Lib.N27_6FinFlt
import QuantumZipper.Proofs.Thm18.LWExcMaxPrin

/-!
# Node 27.6: a removable point at the diameter

`remov`: a harmonic function on a half disk which vanishes on both sides of the origin and is at most `C / √(Im z)` is bounded near
the origin. The proof compares it on half annuli with `bar a`, the real part of a power `-3/4` with its pole at the real point `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint
open QuantumZipper.Thm18Asm.LWFar (lwExc_harm_le_zero)

/-- The barrier. -/
def bar (a : ℝ) (z : ℂ) : ℝ := (cexp (-(3 / 4 : ℝ) * Complex.log (-I * (z - a)))).re

theorem bar_eq (a : ℝ) (z : ℂ) :
    bar a z = Real.exp (-(3 / 4) * Real.log ‖z - a‖) * Real.cos (3 / 4 * (-I * (z - a)).arg) := by
  have h1 : ((-(3 / 4 : ℝ) : ℂ) * Complex.log (-I * (z - a))).re = -(3 / 4) * Real.log ‖z - a‖ := by
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.log_re, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h2 : ((-(3 / 4 : ℝ) : ℂ) * Complex.log (-I * (z - a))).im = -(3 / 4 * (-I * (z - a)).arg) := by
    rw [← Complex.ofReal_neg, Complex.im_ofReal_mul, Complex.log_im]; ring
  rw [bar, Complex.exp_re, h1, h2, Real.cos_neg]

theorem bar_re (a : ℝ) (z : ℂ) : (-I * (z - a)).re = z.im := by simp

theorem bar_low {a : ℝ} {z : ℂ} (hz : 0 < z.im) : 1 / 4 * Real.exp (-(3 / 4) * Real.log ‖z - a‖) ≤ bar a z := by
  have h1 : |(-I * (z - a)).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [bar_re]; exact hz))
  have h2 : 1 / 4 ≤ Real.cos (3 / 4 * (-I * (z - a)).arg) := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have h3 := Real.one_sub_mul_le_cos (x := 3 / 4 * |(-I * (z - a)).arg|) (by positivity)
      (by nlinarith [Real.pi_pos])
    refine le_trans ?_ h3
    have h4 : 2 / π * (3 / 4 * |(-I * (z - a)).arg|) ≤ 2 / π * (3 / 4 * (π / 2)) := by gcongr
    have h5 : 2 / π * (3 / 4 * (π / 2)) = 3 / 4 := by field_simp
    linarith
  rw [bar_eq]
  nlinarith [Real.exp_pos (-(3 / 4) * Real.log ‖z - a‖)]

theorem bar_nonneg {a : ℝ} {z : ℂ} (hz : 0 < z.im) : 0 ≤ bar a z :=
  le_trans (by positivity) (bar_low hz)

theorem bar_up {a : ℝ} {z : ℂ} (hz : 0 < z.im) : bar a z ≤ Real.exp (-(3 / 4) * Real.log z.im) := by
  have h1 : z.im ≤ ‖z - a‖ := by
    have := (le_abs_self _).trans (Complex.abs_im_le_norm (z - a))
    simpa using this
  have h2 := Real.log_le_log hz h1
  rw [bar_eq]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans (Real.exp_le_exp.2 (by linarith))

theorem bar_harm (a : ℝ) {z : ℂ} (hz : 0 < z.im) : InnerProductSpace.HarmonicAt (bar a) z := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => cexp (-(3 / 4 : ℝ) * Complex.log (-I * (z - a)))) z := by
    refine AnalyticAt.cexp (analyticAt_const.mul (AnalyticAt.clog ?_ (Or.inl (by rw [bar_re]; exact hz))))
    exact analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  exact h1.harmonicAt_re

/-- The barriers on a half circle. -/
theorem bar_circle {ε : ℝ} {z : ℂ} (hz : 0 < z.im) (hn : ‖z‖ = ε) :
    1 / Real.sqrt z.im ≤ 8 * Real.exp (1 / 4 * Real.log ε) * (bar ε z + bar (-ε) z) := by
  have hsq : z.re ^ 2 + z.im ^ 2 = ε ^ 2 := by rw [← hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hε : 0 < ε := by
    rw [← hn]; exact norm_pos_iff.2 fun h => by rw [h] at hz; simp at hz
  have hyε : z.im ≤ ε := by nlinarith [sq_nonneg z.re]
  have hsum : 1 / 4 * Real.exp (-(3 / 4) * Real.log (2 * z.im)) ≤ bar ε z + bar (-ε) z := by
    have key : ∀ a : ℝ, a ^ 2 = ε ^ 2 → 0 ≤ a * z.re → 1 / 4 * Real.exp (-(3 / 4) * Real.log (2 * z.im)) ≤ bar a z := by
      intro a ha hax
      refine le_trans ?_ (bar_low hz)
      have h1 : ‖z - a‖ ≤ 2 * z.im := by
        refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        have h2 : (a * z.re) ^ 2 ≤ ε ^ 2 * ε ^ 2 := by
          rw [mul_pow, ha]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg z.im]) (sq_nonneg _)
        have h3 : a * z.re ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
        have h4 : (a * z.re) ^ 2 = ε ^ 2 * z.re ^ 2 := by rw [mul_pow, ha]
        have h5 : ε ^ 2 * z.im ^ 2 = (ε ^ 2 - a * z.re) * (ε ^ 2 + a * z.re) := by nlinarith
        have h6 : ε ^ 2 - a * z.re ≤ z.im ^ 2 := by
          by_contra hc
          push Not at hc
          nlinarith [mul_nonneg (sub_nonneg.2 h3) hax, sq_pos_of_pos hε, sq_nonneg z.im]
        nlinarith
      have h0 : 0 < ‖z - a‖ := norm_pos_iff.2 fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have := Real.log_le_log h0 h1
      have := Real.exp_le_exp.2 (show -(3 / 4) * Real.log (2 * z.im) ≤ -(3 / 4) * Real.log ‖z - a‖ by linarith)
      linarith
    rcases le_total 0 z.re with h | h
    · linarith [key ε rfl (by positivity), bar_nonneg (a := -ε) hz]
    · linarith [key (-ε) (by ring) (by nlinarith), bar_nonneg (a := ε) hz]
  have h1 : 1 / Real.sqrt z.im = Real.exp (-(1 / 2) * Real.log z.im) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz, one_div, ← Real.exp_neg]; ring_nf
  have h2 : Real.log (2 * z.im) = Real.log 2 + Real.log z.im := Real.log_mul two_ne_zero hz.ne'
  have h3 := Real.log_le_log hz hyε
  have h4 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h5 : Real.exp (-(1 / 2) * Real.log z.im) ≤
      8 * Real.exp (1 / 4 * Real.log ε) * (1 / 4 * Real.exp (-(3 / 4) * Real.log (2 * z.im))) := by
    have h6 : 8 * Real.exp (1 / 4 * Real.log ε) * (1 / 4 * Real.exp (-(3 / 4) * Real.log (2 * z.im))) =
        2 * Real.exp (1 / 4 * Real.log ε + -(3 / 4) * Real.log (2 * z.im)) := by rw [Real.exp_add]; ring
    have h7 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
    rw [h6]
    nth_rw 2 [h7]
    rw [← Real.exp_add, Real.exp_le_exp, h2]
    have := Real.log_pos one_lt_two
    linarith
  rw [h1]
  exact h5.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

theorem half_cl {z : ℂ} (hz : z ∈ closure H) : 0 ≤ z.im :=
  closure_minimal (t := {z : ℂ | 0 ≤ z.im}) (fun w hw => le_of_lt (show 0 < w.im from hw))
    (isClosed_le continuous_const Complex.continuous_im) hz

/-- A bound on one half circle. -/
theorem circle_bound {u : ℂ → ℝ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) (hu : Harmonic (halfDisk R) u)
    (h0 : ∀ t : ℝ, t ≠ 0 → |t| < R → Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ H, ‖z‖ = δ → |u z| ≤ M := by
  have hK : IsCompact (sphere (0 : ℂ) δ ∩ {z | 0 ≤ z.im}) :=
    (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  suffices h : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ sphere (0 : ℂ) δ ∩ {z | 0 ≤ z.im}, z ∈ H → |u z| ≤ M by
    obtain ⟨M, h1, h2⟩ := h
    exact ⟨M, h1, fun z hz hn => h2 z ⟨mem_sphere_zero_iff_norm.2 hn, le_of_lt (show 0 < z.im from hz)⟩ hz⟩
  refine hK.induction_on (p := fun S => ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S, z ∈ H → |u z| ≤ M) ⟨0, le_rfl, fun z hz => hz.elim⟩
    (fun S T hST ⟨M, h1, h2⟩ => ⟨M, h1, fun z hz => h2 z (hST hz)⟩)
    (fun S T ⟨M, h1, h2⟩ ⟨M', h1', h2'⟩ => ⟨max M M', le_max_of_le_left h1, fun z hz hzH => ?_⟩) fun x hx => ?_
  · rcases hz with hz | hz
    · exact (h2 z hz hzH).trans (le_max_left _ _)
    · exact (h2' z hz hzH).trans (le_max_right _ _)
  · have hxn := mem_sphere_zero_iff_norm.1 hx.1
    rcases (show 0 ≤ x.im from hx.2).eq_or_lt with h | h
    · have hxr : x = (x.re : ℂ) := Complex.ext rfl (by simp [← h])
      have h1 : |x.re| = δ := by rw [hxr, Complex.norm_real] at hxn; exact hxn
      have h2 := h0 x.re (fun h3 => by rw [h3, abs_zero] at h1; linarith) (by rw [h1]; exact hδR)
      rw [← hxr] at h2
      have h3 := h2.eventually (Metric.ball_mem_nhds 0 one_pos)
      obtain ⟨S, hS, hS'⟩ := (eventually_nhdsWithin_iff.1 h3).exists_mem
      refine ⟨S, mem_nhdsWithin_of_mem_nhds hS, 1, zero_le_one, fun z hz hzH => ?_⟩
      have := hS' z hz hzH
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    · have h1 : ContinuousAt u x := (hu x ⟨h, mem_ball_zero_iff.2 (by linarith)⟩).1.continuousAt
      have h3 := h1.eventually (Metric.ball_mem_nhds (u x) one_pos)
      obtain ⟨S, hS, hS'⟩ := h3.exists_mem
      refine ⟨S, mem_nhdsWithin_of_mem_nhds hS, |u x| + 1, by positivity, fun z hz _ => ?_⟩
      have := hS' z hz
      rw [Real.dist_eq] at this
      linarith [abs_sub_abs_le_abs_sub (u z) (u x)]

/-- One half annulus. -/
theorem annulus {u : ℂ → ℝ} {R C δ M : ℝ} (hδR : δ < R) (hC : 0 ≤ C) (hu : Harmonic (halfDisk R) u)
    (hb : ∀ z ∈ halfDisk R, u z ≤ C / Real.sqrt z.im) (h0 : ∀ t : ℝ, t ≠ 0 → |t| < R → Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0))
    (hM : 0 ≤ M) (hM' : ∀ z ∈ H, ‖z‖ = δ → u z ≤ M) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 0 < z.im) (h1 : ε < ‖z‖) (h2 : ‖z‖ < δ) :
    u z ≤ M + 8 * C * Real.exp (1 / 4 * Real.log ε) * (bar ε z + bar (-ε) z) := by
  set c := 8 * C * Real.exp (1 / 4 * Real.log ε) with hc
  have hc0 : 0 ≤ c := by positivity
  set V : Set ℂ := H ∩ {z | ε < ‖z‖ ∧ ‖z‖ < δ} with hV
  have hVo : IsOpen V := N27_1Fin.isOpen_H.inter ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const))
  set v : ℂ → ℝ := fun z => u z - (M + c * (bar ε z + bar (-ε) z)) with hv
  have hharm : ∀ z ∈ halfDisk R, InnerProductSpace.HarmonicAt v z := fun z hz => by
    have h3 := (((bar_harm ε hz.1).add (bar_harm (-ε) hz.1)).const_smul (c := c))
    have h4 : InnerProductSpace.HarmonicAt (fun _ : ℂ => M) z := InnerProductSpace.harmonicAt_const _
    exact (hu z hz).sub (h4.add h3)
  have hVR : V ⊆ halfDisk R := fun z hz => ⟨hz.1, mem_ball_zero_iff.2 (hz.2.2.trans hδR)⟩
  have key := lwExc_harm_le_zero (f := v) hVo (fun z hz => hharm z (hVR hz)) (fun x hx e he => ?_)
    (fun e _ => ⟨δ, fun y hy hn => absurd hy.2.2 (not_lt.2 hn)⟩) z ⟨hz, h1, h2⟩
  · have := key; simp only [hv] at this; linarith
  · have hxc : x ∈ closure V := hx.1
    have hxV : x ∉ V := by rw [hVo.frontier_eq] at hx; exact hx.2
    have h3 : 0 ≤ x.im := half_cl (closure_mono inter_subset_left hxc)
    have h4 : ε ≤ ‖x‖ ∧ ‖x‖ ≤ δ := closure_minimal (t := {z : ℂ | ε ≤ ‖z‖ ∧ ‖z‖ ≤ δ}) (fun w hw => ⟨hw.2.1.le, hw.2.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) hxc
    have h5 : ∀ᶠ y in 𝓝[V] x, v y ≤ e := by
      rcases h3.eq_or_lt with h | h
      · have hxr : x = (x.re : ℂ) := Complex.ext rfl (by simp [← h])
        have h6 : ‖x‖ = |x.re| := by rw [hxr, Complex.norm_real]; rfl
        have h7 := h0 x.re (fun h7 => by rw [h7, abs_zero] at h6; linarith) (by rw [← h6]; linarith)
        rw [← hxr] at h7
        have h8 := (h7.mono_left (nhdsWithin_mono x (inter_subset_left : V ⊆ H))).eventually (gt_mem_nhds he)
        filter_upwards [h8, self_mem_nhdsWithin] with y hy hyV
        have h9 := bar_nonneg (a := ε) hyV.1
        have h10 := bar_nonneg (a := -ε) hyV.1
        have : 0 ≤ c * (bar ε y + bar (-ε) y) := by positivity
        show u y - _ ≤ e
        linarith
      · have hxR : x ∈ halfDisk R := ⟨h, mem_ball_zero_iff.2 (by linarith)⟩
        have h6 : v x ≤ 0 := by
          have h9 := bar_nonneg (a := ε) h
          have h10 := bar_nonneg (a := -ε) h
          have h11 : 0 ≤ c * (bar ε x + bar (-ε) x) := by positivity
          show u x - _ ≤ 0
          by_cases h7 : ‖x‖ = δ
          · have := hM' x h h7; linarith
          · have h8 : ‖x‖ = ε := by
              by_contra h12
              exact hxV ⟨h, lt_of_le_of_ne h4.1 (Ne.symm h12), lt_of_le_of_ne h4.2 h7⟩
            have h12 := hb x hxR
            have h13 := mul_le_mul_of_nonneg_left (bar_circle h h8) hC
            rw [mul_one_div] at h13
            have h14 : C * (8 * Real.exp (1 / 4 * Real.log ε) * (bar ε x + bar (-ε) x)) = c * (bar ε x + bar (-ε) x) := by
              rw [hc]; ring
            linarith
        have h7 : ContinuousAt v x := (hharm x hxR).1.continuousAt
        exact mem_nhdsWithin_of_mem_nhds ((h7.eventually (gt_mem_nhds (h6.trans_lt he))).mono fun y hy => le_of_lt hy)
    obtain ⟨S, hS, hS'⟩ := (eventually_nhdsWithin_iff.1 h5).exists_mem
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 hS
    exact ⟨r, hr, fun y hy hd => hS' y (hrS hd) hy⟩

/-- **A removable point.** -/
theorem remov {u : ℂ → ℝ} {R C : ℝ} (hR : 0 < R) (hu : Harmonic (halfDisk R) u)
    (hb : ∀ z ∈ halfDisk R, |u z| ≤ C / Real.sqrt z.im)
    (h0 : ∀ t : ℝ, t ≠ 0 → |t| < R → Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ δ > 0, ∃ M, ∀ z ∈ halfDisk δ, |u z| ≤ M := by
  have hδ : 0 < R / 2 := by linarith
  obtain ⟨M, hM, hM'⟩ := circle_bound hδ (by linarith) hu h0
  have hb' : ∀ z ∈ halfDisk R, |u z| ≤ |C| / Real.sqrt z.im := fun z hz =>
    (hb z hz).trans (div_le_div_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  refine ⟨R / 2, hδ, M, fun z hz => ?_⟩
  have hzi : 0 < z.im := hz.1
  have hz2 := mem_ball_zero_iff.1 hz.2
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by rw [h] at hzi; simp at hzi
  have key : ∀ (w : ℂ → ℝ), Harmonic (halfDisk R) w → (∀ z ∈ halfDisk R, w z ≤ |C| / Real.sqrt z.im) →
      (∀ t : ℝ, t ≠ 0 → |t| < R → Tendsto w (𝓝[H] (t : ℂ)) (𝓝 0)) → (∀ z ∈ H, ‖z‖ = R / 2 → w z ≤ M) → w z ≤ M := by
    intro w w1 w2 w3 w4
    set B := Real.exp (-(3 / 4) * Real.log z.im) with hB
    have h1 : Tendsto (fun ε : ℝ => M + 8 * |C| * Real.exp (1 / 4 * Real.log ε) * (B + B)) (𝓝[>] 0)
        (𝓝 (M + 8 * |C| * 0 * (B + B))) := by
      refine tendsto_const_nhds.add ((tendsto_const_nhds.mul ?_).mul_const _)
      refine Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (by norm_num) ?_)
      exact Real.tendsto_log_nhdsGT_zero
    rw [mul_zero, zero_mul, add_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hz0] with ε hε
    refine (annulus (by linarith) (abs_nonneg C) w1 w2 w3 hM w4 hε.1 hzi hε.2 hz2).trans ?_
    have := bar_up (a := ε) hzi
    have := bar_up (a := -ε) hzi
    gcongr
  rw [abs_le]
  have h1 := key u hu (fun z hz => (le_abs_self _).trans (hb' z hz)) h0 fun z hz hn => (le_abs_self _).trans (hM' z hz hn)
  have h2 := key (fun z => -u z) (fun z hz => (hu z hz).neg) (fun z hz => (neg_le_abs _).trans (hb' z hz))
    (fun t ht hT => by simpa using (h0 t ht hT).neg) fun z hz hn => (neg_le_abs _).trans (hM' z hz hn)
  exact ⟨by linarith, h1⟩

end IGBlueprint.Lib.N27_6Fin
