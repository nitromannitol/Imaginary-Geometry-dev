import IGBlueprint.Lib.N66_1FinRRid
import IGBlueprint.Lib.N64_4FinGap
import IGBlueprint.Lib.N24_3FinTopo

/-!
# Node 66.1, `ReadStep`: the cover near a real point

`InLap σ m x`: the real point `x` of the cover is on the side `σ` in the lap `m`. There the argument of the cover is `-σ 2πm` (`arg_lap`,
`tendsto_lap`), and the cover is conformal in a disc and keeps the half-plane (`cov_win`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (ec cv cv_mem cv_real pt_cv hasDerivAt_cv kap_pos kap im_mob cv_eq norm_ec)

/-- The real point `x` is on the side `σ`, in the lap `m`. -/
def InLap (σ : Side) (m : ℕ) (x : ℝ) : Prop := σ.sign * coverLap x ∈ Ioo (-(m + 1 : ℝ)) (-m)

variable {u : ℂ} {σ : Side} {m : ℕ} {x : ℝ}

theorem InLap.ne (h : InLap σ m x) : x ≠ 0 := by
  rintro rfl
  have h1 := h.2
  unfold coverLap at h1
  simp only [mul_zero, div_zero] at h1
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem InLap.side (h : InLap σ m x) : 0 < σ.sign * x := by
  have h1 := h.2
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : σ.sign * coverLap x < 0 := by linarith
  have hx := h.ne
  by_contra hn
  rw [not_lt] at hn
  have h4 : 0 ≤ (σ.sign * coverLap x) * (σ.sign * x) := mul_nonneg_of_nonpos_of_nonpos h3.le hn
  have h5 : (σ.sign * coverLap x) * (σ.sign * x) = -1 / (2 * π) := by
    unfold coverLap fullTurn
    have : σ.sign * σ.sign = 1 := by cases σ <;> norm_num [Side.sign]
    have hp := Real.pi_ne_zero
    field_simp
    linear_combination -this
  rw [h5] at h4
  have : -1 / (2 * π) < 0 := div_neg_of_neg_of_pos (by norm_num) Real.two_pi_pos
  linarith

theorem InLap.not_int (h : InLap σ m x) (n : ℤ) : coverLap x ≠ n := fun e => by
  obtain ⟨h1, h2⟩ := h
  rw [e] at h1 h2
  cases σ <;> simp only [Side.sign] at h1 h2
  · have a1 : (m : ℝ) < n := by linarith
    have a2 : (n : ℝ) < m + 1 := by linarith
    have b1 : (m : ℤ) < n := by exact_mod_cast a1
    have b2 : n < (m : ℤ) + 1 := by exact_mod_cast a2
    omega
  · have a1 : (n : ℝ) < -m := by linarith
    have a2 : -(m + 1 : ℝ) < n := by linarith
    have b1 : n < -(m : ℤ) := by exact_mod_cast a1
    have b2 : -((m : ℤ) + 1) < n := by exact_mod_cast a2
    omega

/-- **The argument of the cover in the lap `m`.** -/
theorem InLap.arg (h : InLap σ m x) : coverArgument (x : ℂ) = -(σ.sign * (m * (2 * π))) := by
  rw [N64_4Fin.coverArgument_real h.ne h.not_int]
  have hs := h.side
  obtain ⟨h1, h2⟩ := h
  cases σ <;> simp only [Side.sign] at h1 h2 hs ⊢
  · have : ⌊coverLap x⌋ = (m : ℤ) := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this, Complex.arg_ofReal_of_neg (by linarith)]; push_cast; ring
  · have : ⌊coverLap x⌋ = -((m : ℤ) + 1) := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this, Complex.arg_ofReal_of_nonneg (by linarith)]; push_cast; ring

theorem InLap.ec_ne (h : InLap σ m x) : ec x ≠ 1 := by
  unfold ec
  rw [N64_4Fin.coverTurn_eq h.ne, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  refine h.not_int n ?_
  have h1 := congrArg Complex.im hn
  simp at h1
  have hp := Real.pi_pos
  nlinarith [h1]

/-- **The limit of the argument at a real point of the lap `m`.** -/
theorem InLap.tendsto (h : InLap σ m x) : Tendsto coverArgument (𝓝[H] (x : ℂ)) (𝓝 (-(σ.sign * (m * (2 * π))))) := by
  rw [← h.arg]
  have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne
  have hE := h.ec_ne
  have h1 : 0 < (1 - ec x).re := by
    have h2 : ‖ec x‖ = 1 := by rw [norm_ec]; simp
    have h3 : (ec x).re ≤ 1 := (Complex.re_le_norm _).trans h2.le
    have h4 : (ec x).re ≠ 1 := fun e => hE (by
      have h5 : ‖ec x‖ ^ 2 = 1 := by rw [h2]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, e] at h5
      have h6 : (ec x).im = 0 := by nlinarith
      exact Complex.ext e h6)
    rw [Complex.sub_re, Complex.one_re]
    linarith [lt_of_le_of_ne h3 h4]
  have a1 : Tendsto (fun v : ℂ => v.arg) (𝓝[H] (x : ℂ)) (𝓝 (x : ℂ).arg) :=
    ((N28_2P7.continuousOn_arg_up (x : ℂ) ⟨by simp, h0⟩).tendsto).mono_left (nhdsWithin_mono _ fun z hz => ⟨le_of_lt hz, fun e => by
      have h3 : 0 < z.im := hz
      rw [e] at h3; simp at h3⟩)
  have a2 : ContinuousAt (fun v : ℂ => (coverTurn v).im) (x : ℂ) :=
    Complex.continuous_im.continuousAt.comp (continuousAt_const.div continuousAt_id h0)
  have a3 : ContinuousAt (fun v : ℂ => (1 - ec v).arg) (x : ℂ) :=
    ContinuousAt.comp (g := Complex.arg) (f := fun v => 1 - ec v) (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h1)))
      (continuousAt_const.sub (N59_2Fin.hasDerivAt_ec h0).continuousAt)
  exact (((tendsto_const_nhds (x := π)).sub (a1.const_mul 2)).add (a2.tendsto.mono_left nhdsWithin_le_nhds)).sub
    ((a3.tendsto.mono_left nhdsWithin_le_nhds).const_mul 2)

/-- **The cover near a real point.** -/
theorem cov_win (hu : u ∈ H) (h : InLap σ m x) : ∃ ρ > 0, DifferentiableOn ℂ (cov u) (ball (x : ℂ) ρ) ∧ InjOn (cov u) (ball (x : ℂ) ρ) ∧
    ∀ z ∈ ball (x : ℂ) ρ, coverOut u (pt z) = pt (cov u z) ∧ (z.im = 0 ↔ (cov u z).im = 0) ∧ (0 < z.im ↔ 0 < (cov u z).im) ∧ (z.im = 0 → InLap σ m z.re) := by
  have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne
  have hc : ContinuousAt ec (x : ℂ) := (N59_2Fin.hasDerivAt_ec h0).continuousAt
  have hlap : ∀ᶠ z in 𝓝 (x : ℂ), InLap σ m z.re := by
    have h2 : ContinuousAt (fun y : ℝ => σ.sign * coverLap y) x := by
      refine continuousAt_const.mul (continuousAt_const.div (continuousAt_const.mul continuousAt_id) ?_)
      exact mul_ne_zero (by unfold fullTurn; positivity) h.ne
    have h3 := h2.eventually (isOpen_Ioo.mem_nhds h)
    have h4 : Tendsto (fun z : ℂ => z.re) (𝓝 (x : ℂ)) (𝓝 x) := by
      have := Complex.continuous_re.tendsto (x : ℂ); rwa [Complex.ofReal_re] at this
    exact h4.eventually h3
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu (show pt x ≠ pt 0 from fun e => h0 (OnePoint.coe_injective e))
  have hO' : ∀ᶠ z in 𝓝 (x : ℂ), pt z ∈ O := (OnePoint.continuous_coe (X := ℂ)).continuousAt.eventually hO
  have hne : ∀ᶠ z in 𝓝 (x : ℂ), z ≠ 0 := isOpen_ne.mem_nhds h0
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hne.and (hc.eventually_ne h.ec_ne)).and (hlap.and hO'))
  have hE : ∀ z ∈ ball (x : ℂ) ρ, coverOut u (pt z) = pt (cov u z) := fun z hz => pt_cv hu (hb z hz).1.1 (hb z hz).1.2
  refine ⟨ρ, hρ, fun z hz => (hasDerivAt_cv hu (hb z hz).1.1 (hb z hz).1.2).differentiableAt.differentiableWithinAt, fun z hz w hw e => ?_, fun z hz => ?_⟩
  · refine OnePoint.coe_injective (hi (hb z hz).2.2 (hb w hw).2.2 ?_)
    show coverOut u (pt z) = coverOut u (pt w)
    rw [hE z hz, hE w hw, e]
  obtain ⟨⟨z0, z1⟩, z2, -⟩ := hb z hz
  have key : (cov u z).im = kap u / 2 * (1 - ‖ec z‖ ^ 2) / Complex.normSq (1 - ec z) := by
    show (cv u z).im = _
    rw [cv_eq hu z0 z1, im_mob hu z1]
  have hN : 0 < Complex.normSq (1 - ec z) := Complex.normSq_pos.2 fun e => z1 (by linear_combination -e)
  have hZ : 0 < Complex.normSq z := Complex.normSq_pos.2 z0
  have hk := kap_pos hu
  have hq : 0 < kap u / 2 / Complex.normSq (1 - ec z) := by positivity
  have key' : (cov u z).im = kap u / 2 / Complex.normSq (1 - ec z) * (1 - Real.exp (-(z.im / Complex.normSq z)) ^ 2) := by rw [key, norm_ec]; ring
  have hexp : ∀ t : ℝ, 1 - Real.exp (-t) ^ 2 = 1 - Real.exp (-(2 * t)) := fun t => by rw [sq, ← Real.exp_add]; ring_nf
  rw [hexp] at key'
  refine ⟨hE z hz, ⟨fun e => by rw [key', e]; simp, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩, fun _ => z2⟩
  · rw [key'] at e
    have h1 := (mul_eq_zero.1 e).resolve_left hq.ne'
    have h2 : Real.exp (-(2 * (z.im / Complex.normSq z))) = 1 := by linarith
    have h3 := (Real.exp_eq_one_iff _).1 h2
    have h4 : z.im / Complex.normSq z = 0 := by linarith
    exact (div_eq_zero_iff.1 h4).resolve_right hZ.ne'
  · rw [key']
    refine mul_pos hq (sub_pos.2 (Real.exp_lt_one_iff.2 ?_))
    have := div_pos e hZ; linarith
  · rw [key'] at e
    have h1 := (mul_pos_iff_of_pos_left hq).1 e
    have h2 : Real.exp (-(2 * (z.im / Complex.normSq z))) < 1 := by linarith
    have h3 := Real.exp_lt_one_iff.1 h2
    exact (div_pos_iff_of_pos_right hZ).1 (by linarith)

end IGBlueprint.Lib.N66_1Fin
