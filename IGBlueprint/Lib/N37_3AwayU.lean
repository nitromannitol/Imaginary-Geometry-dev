import IGBlueprint.Lib.N37_3Far
import IGBlueprint.Lib.N37_3Decay
import IGBlueprint.Lib.N37_3Kern0
import QuantumZipper.Proofs.Zipper.B5LocDet
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# Node 37.3, the energy clause for the mean `u₀`

For a stage with continuous driver from `0`, the energy clause of `carried` holds for the mean
`u₀ = w.mean k` (`awayEnergy_mean`), with no further condition. On `H` far out,
`meanK − hvalue(active (regular u₀)) = Im Φ`, where, with `f` the extension of the inverse Loewner
map near infinity (`N37_3F.exists_extF`),
`Φ(w) = −(1/√κ)(2 log(w/f w) + Σ ρL log((w−pᵢ)/(f w−qᵢ)) + Σ ρR log((w−pⱼ)/(f w−qⱼ)))
        + χ log f'(w)`:
* each jump of `meanK` (at the centred marks) is paired with the jump of `u₀ ∘ f` (at the initial
  marks); the difference of the two arguments is `Im log` of the ratio (`arg_div_eq`), and the
  ratio tends to `1` because `f` moves points a bounded distance (`decay_logratio`);
* the log-derivative term of the active field is `−Im log f'` since `f' = exp(−log g_T'(f))` and
  `log g_T'` is small far out (`logDerivFwd_small`, Leo's displacement bound `B5`); `log f'` decays
  by Cauchy's estimate (`decay_logderiv`);
* `Φ` is real on `ℝ` because `f` commutes with conjugation.
Then `awayEnergy_of_decay` concludes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped ComplexConjugate NNReal

namespace IGBlueprint.Lib.N37_3A

open IGBlueprint QuantumZipper

/-! ### Logarithms of ratios -/

theorem decay_logratio {f : ℂ → ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hder : ∀ w : ℂ, R < ‖w‖ → DifferentiableAt ℂ f w)
    (hdisp : ∀ w : ℂ, R < ‖w‖ → ‖f w - w‖ ≤ C)
    (hconj : ∀ w : ℂ, R < ‖w‖ → f (conj w) = conj (f w)) (p q : ℝ) :
    Decay fun w => log ((w - p) / (f w - q)) := by
  set K0 := C + |p| + |q| with hK0d
  have hK0 : 0 ≤ K0 := by positivity
  have hpn : ‖(p : ℂ)‖ = |p| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have key : ∀ w : ℂ, R + 4 * K0 + 1 < ‖w‖ → f w - q ≠ 0 ∧
      ‖(w - p) / (f w - q) - 1‖ ≤ 2 * K0 / ‖w‖ ∧ 2 * K0 / ‖w‖ ≤ 1 / 2 := by
    intro w hw
    have hwR : R < ‖w‖ := by linarith
    have h1 := hdisp w hwR
    have hn : 0 < ‖w‖ := by linarith
    have hden : ‖w‖ / 2 ≤ ‖f w - q‖ := by
      have h2 : ‖w‖ ≤ ‖f w - q‖ + ‖w - f w‖ + ‖(q : ℂ)‖ := by
        calc ‖w‖ = ‖(f w - q) + (w - f w) + q‖ := by
              rw [show (f w - q) + (w - f w) + q = w by ring]
          _ ≤ _ := norm_add₃_le
      rw [norm_sub_rev w, hqn] at h2
      have := abs_nonneg p
      linarith
    have hne : f w - q ≠ 0 := fun h => by
      rw [h, norm_zero] at hden
      linarith
    refine ⟨hne, ?_, ?_⟩
    · rw [div_sub_one hne, norm_div]
      have hnum : ‖w - p - (f w - q)‖ ≤ K0 := by
        calc ‖w - p - (f w - q)‖ = ‖-(f w - w) - p + q‖ := by
              rw [show w - p - (f w - q) = -(f w - w) - p + q by ring]
          _ ≤ ‖-(f w - w)‖ + ‖(p : ℂ)‖ + ‖(q : ℂ)‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
          _ ≤ K0 := by rw [norm_neg, hpn, hqn]; linarith
      calc ‖w - p - (f w - q)‖ / ‖f w - q‖ ≤ K0 / (‖w‖ / 2) :=
            div_le_div₀ hK0 hnum (by positivity) hden
        _ = 2 * K0 / ‖w‖ := by field_simp
    · rw [div_le_iff₀ hn]
      linarith
  have hre : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → 0 < z.re := fun z hz => by
    have := abs_re_le_norm (z - 1)
    rw [sub_re, one_re, abs_le] at this
    linarith
  refine ⟨R + 4 * K0 + 1, 3 * K0, by positivity, by positivity, fun w hw => ?_, fun w hw => ?_,
    fun x hx => ?_⟩
  · obtain ⟨hne, hb, hb2⟩ := key w hw
    have hwR : R < ‖w‖ := by simp only [mem_setOf_eq] at hw; linarith
    have hd : DifferentiableAt ℂ (fun w => (w - p) / (f w - q)) w :=
      (differentiableAt_id.sub (differentiableAt_const _)).div
        ((hder w hwR).sub (differentiableAt_const _)) hne
    exact (hd.clog (Or.inl (hre _ (hb.trans hb2)))).differentiableWithinAt
  · obtain ⟨hne, hb, hb2⟩ := key w hw
    have h := norm_log_one_add_half_le_self (hb.trans hb2)
    rw [add_sub_cancel] at h
    calc ‖log ((w - p) / (f w - q))‖ ≤ 3 / 2 * ‖(w - p) / (f w - q) - 1‖ := h
      _ ≤ 3 / 2 * (2 * K0 / ‖w‖) := by gcongr
      _ = 3 * K0 / ‖w‖ := by ring
  · have hxn : R + 4 * K0 + 1 < ‖(x : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hne, hb, hb2⟩ := key x hxn
    have hfx : (f x).im = 0 := by
      have h := hconj x (by linarith)
      rw [Complex.conj_ofReal] at h
      exact Complex.conj_eq_iff_im.1 h.symm
    rw [log_im, arg_eq_zero_iff]
    refine ⟨(hre _ (hb.trans hb2)).le, ?_⟩
    rw [div_im]
    simp [hfx]

theorem decay_logderiv {f : ℂ → ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hdiff : DifferentiableOn ℂ f {w | R < ‖w‖})
    (hdisp : ∀ w : ℂ, R < ‖w‖ → ‖f w - w‖ ≤ C)
    (hconj : ∀ w : ℂ, R < ‖w‖ → f (conj w) = conj (f w)) :
    Decay fun w => log (deriv f w) := by
  have key : ∀ w : ℂ, 2 * R + 4 * C + 1 < ‖w‖ →
      ‖deriv f w - 1‖ ≤ 2 * C / ‖w‖ ∧ 2 * C / ‖w‖ ≤ 1 / 2 := by
    intro w hw
    have hwR : 2 * R < ‖w‖ := by linarith
    have hn : 0 < ‖w‖ := by linarith
    have hg : DifferentiableOn ℂ (fun z => f z - z) {w | R < ‖w‖} := hdiff.sub differentiableOn_id
    have h1 := norm_deriv_le_far hR.le hg hwR (B := C) fun ζ hζ => hdisp ζ (by linarith)
    have hd : deriv (fun z => f z - z) w = deriv f w - 1 := by
      have hfd : HasDerivAt f (deriv f w) w := (hdiff.differentiableAt ((isOpen_ext R).mem_nhds (by
        show R < ‖w‖; linarith))).hasDerivAt
      exact (hfd.sub (hasDerivAt_id w)).deriv
    rw [hd] at h1
    refine ⟨h1.trans (le_of_eq (by field_simp)), ?_⟩
    rw [div_le_iff₀ hn]
    linarith
  have hre : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → 0 < z.re := fun z hz => by
    have := abs_re_le_norm (z - 1)
    rw [sub_re, one_re, abs_le] at this
    linarith
  have hdd : DifferentiableOn ℂ (deriv f) {w | R < ‖w‖} := hdiff.deriv (isOpen_ext R)
  refine ⟨2 * R + 4 * C + 1, 3 * C, by positivity, by positivity, fun w hw => ?_, fun w hw => ?_,
    fun x hx => ?_⟩
  · obtain ⟨hb, hb2⟩ := key w hw
    have hwR : R < ‖w‖ := by simp only [mem_setOf_eq] at hw; linarith
    exact ((hdd.differentiableAt ((isOpen_ext R).mem_nhds hwR)).clog
      (Or.inl (hre _ (hb.trans hb2)))).differentiableWithinAt
  · obtain ⟨hb, hb2⟩ := key w hw
    have h := norm_log_one_add_half_le_self (hb.trans hb2)
    rw [add_sub_cancel] at h
    calc ‖log (deriv f w)‖ ≤ 3 / 2 * ‖deriv f w - 1‖ := h
      _ ≤ 3 / 2 * (2 * C / ‖w‖) := by gcongr
      _ = 3 * C / ‖w‖ := by ring
  · have hxn : 2 * R + 4 * C + 1 < ‖(x : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hb, hb2⟩ := key x hxn
    have hxR : R < ‖(x : ℂ)‖ := by linarith
    have hd : HasDerivAt f (deriv f x) x :=
      (hdiff.differentiableAt ((isOpen_ext R).mem_nhds hxR)).hasDerivAt
    have h2 := hd.conj_conj
    rw [Complex.conj_ofReal] at h2
    have hev : (⇑(starRingEnd ℂ) ∘ f ∘ ⇑(starRingEnd ℂ)) =ᶠ[𝓝 (x : ℂ)] f := by
      filter_upwards [(isOpen_ext R).mem_nhds hxR] with w hw
      simp only [Function.comp_apply]
      rw [hconj w hw, conj_conj]
    have h3 : HasDerivAt f (conj (deriv f x)) x := h2.congr_of_eventuallyEq hev.symm
    have him := Complex.conj_eq_iff_im.1 (h3.unique hd)
    rw [log_im, arg_eq_zero_iff]
    exact ⟨(hre _ (hb.trans hb2)).le, him⟩

/-! ### The log-derivative of the Loewner map far out -/

theorem logDerivFwd_small {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ}
    (hT : 0 ≤ T) : ∃ R2 : ℝ, ∀ z ∈ H \ fwdHull W T, R2 < ‖z‖ → ‖logDerivFwd W T z‖ < 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hW.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  set c := 6 * M + 6 * Real.sqrt T
  refine ⟨c + 2 * T + 2, fun z hz hzn => ?_⟩
  have hlow : ∀ s ∈ Set.uIoc 0 T, ‖2 / fwdMap W s z ^ 2‖ ≤ 2 / (2 * T + 2) ^ 2 := by
    intro s hs
    rw [Set.uIoc_of_le hT] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hzs : z ∈ H \ fwdHull W s := by
      obtain ⟨hzi, T', hT', u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff hT).1 hz
      exact (FwdHolo.mem_compl_fwdHull_iff hs0).2 ⟨hzi, T', by linarith [hs.2], u, hu⟩
    have hu := FwdHolo.mapsTo_fwdMap hW hs0 hzs
    have h1 := B5.norm_fwdMapInv_sub_le hW hW0 hs.1 (M := M)
      (fun r hr => by rw [← Real.norm_eq_abs]; exact hM r ⟨hr.1, hr.2.trans hs.2⟩) hu
    rw [RS.fwdMapInv_fwdMap hW hW0 hs0 hzs] at h1
    have hsq : Real.sqrt s ≤ Real.sqrt T := Real.sqrt_le_sqrt hs.2
    have h2 : 2 * T + 2 ≤ ‖fwdMap W s z‖ := by
      have := norm_sub_norm_le z (z - fwdMap W s z)
      rw [sub_sub_cancel] at this
      linarith
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) h2 2)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hlow
  rw [logDerivFwd, norm_neg]
  refine hb.trans_lt ?_
  rw [sub_zero, abs_of_nonneg hT, div_mul_eq_mul_div, div_lt_one (by positivity)]
  nlinarith

/-! ### Arguments and the explicit means -/

theorem arg_div_eq {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) : arg (a / b) = arg a - arg b := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_im] at ha; exact lt_irrefl 0 ha
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_im] at hb; exact lt_irrefl 0 hb
  have h := arg_div_coe_angle ha0 hb0
  have h1 : 0 ≤ arg a := arg_nonneg_iff.2 ha.le
  have h2 : arg a < Real.pi := arg_lt_pi_iff.2 (Or.inr ha.ne')
  have h3 : 0 ≤ arg b := arg_nonneg_iff.2 hb.le
  have h4 : arg b < Real.pi := arg_lt_pi_iff.2 (Or.inr hb.ne')
  calc arg (a / b) = (arg (a / b) : Real.Angle).toReal := (arg_coe_angle_toReal_eq_arg _).symm
    _ = ((arg a - arg b : ℝ) : Real.Angle).toReal := by rw [h, Real.Angle.coe_sub]
    _ = arg a - arg b := Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, by linarith⟩

theorem im_log_div {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im) (b c : ℝ) :
    (log ((w - b) / (z - c))).im = arg (w - b) - arg (z - c) := by
  rw [log_im]
  exact arg_div_eq (by simpa using hw) (by simpa using hz)

/-- **Difference of two explicit means**, at points of `H`. -/
theorem forceExt_sub {κ : ℝ} (hκ : 0 < κ) (F : InteractingSLE.Impl.ForceWord)
    (vL xL : Fin F.nL → ℝ) (vR xR : Fin F.nR → ℝ) {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im) :
    InteractingSLE.Impl.forceExt κ F vL vR w - InteractingSLE.Impl.forceExt κ F xL xR z =
      (-1 / Real.sqrt κ) * (2 * (log ((w - ((0 : ℝ) : ℂ)) / (z - ((0 : ℝ) : ℂ)))).im +
        ∑ i, F.ρL i * (log ((w - ((min 0 (vL i) : ℝ) : ℂ)) / (z - ((min 0 (xL i) : ℝ) : ℂ)))).im +
        ∑ j, F.ρR j * (log ((w - ((max 0 (vR j) : ℝ) : ℂ)) / (z - ((max 0 (xR j) : ℝ) : ℂ)))).im) := by
  simp only [InteractingSLE.Impl.forceExt, InteractingSLE.Impl.jumpExt_eq, im_log_div hw hz]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  simp only [sub_sub_cancel, mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc,
    ← Finset.sum_div]
  field_simp
  ring

/-- The mean of a word is the explicit mean on `H`. -/
theorem eqOn_mean (w : Word) (k : ℝ) :
    EqOn (w.mean k) (InteractingSLE.Impl.forceExt k (InteractingSLE.Ito.weightWord w.ρL w.ρR)
      w.xL w.xR) H := by
  have h1 : InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData k w.ρL w.ρR w.xL w.xR)
      (InteractingSLE.forceJumpSet w.xL w.xR) (w.mean k) :=
    Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (w.heights k) w.marks)
      ⟨_, InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt k
        (InteractingSLE.Ito.weightWord w.ρL w.ρR) w.xL w.xR⟩
  exact N37_3K0.eqOn_of_isBHE (N37_3K0.forceJumpSet_finite _ _)
    (N37_3K0.forceJumpSet_finite _ _) h1
    (InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt k _ _ _)

theorem harmonic_mean (w : Word) (k : ℝ) : Harmonic H (w.mean k) := by
  have h1 : InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData k w.ρL w.ρR w.xL w.xR)
      (InteractingSLE.forceJumpSet w.xL w.xR) (w.mean k) :=
    Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (w.heights k) w.marks)
      ⟨_, InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt k
        (InteractingSLE.Ito.weightWord w.ρL w.ρR) w.xL w.xR⟩
  exact h1.1

end IGBlueprint.Lib.N37_3A
