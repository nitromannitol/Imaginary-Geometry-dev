import IGBlueprint.WallArrivalData
import IGBlueprint.Lib.N25_6FinRay

/-!
# Node 25.6: step data equivalent to a constant height, and its wall collars

The data `period k` on the left of zero and `0` on the right are the image of the constant height
`0` under `z ↦ -1/z`: the bounded harmonic extension is `(period k / π) arg`. In every collar of a
real point other than zero, and in the collar `z ↦ -1/z` of the point at infinity, the wall has a
constant height, `0` or `period k` (`good_real`, `good_pole`). The seed is `i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint

/-- The image of the constant height zero under `z ↦ -1/z`. -/
def data (k : ℝ) : Steps := ⟨fun y => if y < 0 then period k else 0, {0}⟩

theorem data_valid (k : ℝ) : (data k).valid := by
  intro y hy
  rcases lt_or_gt_of_ne (show y ≠ 0 by simpa [data] using hy) with h | h
  · filter_upwards [Iio_mem_nhds h] with w hw
    show (if w < 0 then period k else 0) = if y < 0 then period k else 0
    rw [ite_eq_left (show w < 0 from hw), ite_eq_left h]
  · filter_upwards [Ioi_mem_nhds h] with w hw
    show (if w < 0 then period k else 0) = if y < 0 then period k else 0
    rw [ite_eq_right (not_lt.2 (le_of_lt hw)), ite_eq_right (not_lt.2 h.le)]

theorem harmonicAt_arg {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    InnerProductSpace.HarmonicAt Complex.arg w := by
  have h : AnalyticAt ℂ Complex.log w := analyticAt_clog hw
  simpa only [Complex.log_im] using h.harmonicAt_im

theorem harmonic_mul {f : ℂ → ℝ} {S : Set ℂ} (c : ℝ)
    (h : InnerProductSpace.HarmonicOnNhd f S) :
    InnerProductSpace.HarmonicOnNhd (fun z => c * f z) S := by
  have := h.const_smul (c := c)
  simpa only [Pi.smul_def, smul_eq_mul] using this

theorem slit_of_H {w : ℂ} (hw : w ∈ H) : w ∈ Complex.slitPlane :=
  Or.inr (ne_of_gt (show 0 < w.im from hw))

theorem data_mean (k : ℝ) : EqOn (data k).mean (fun w => period k / π * w.arg) H := by
  obtain ⟨u, hu, huniq⟩ :=
    InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension (data_valid k)
  have h1 : InteractingSLE.IsBoundedHarmonicExtension (data k).value ((data k).changes : Set ℝ)
      fun w => period k / π * w.arg := by
    refine ⟨harmonic_mul _ fun w hw => harmonicAt_arg (slit_of_H hw),
      ⟨|period k / π| * π, fun w _ => ?_⟩, fun y hy => ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi w) (abs_nonneg _)
    · rcases lt_or_gt_of_ne (show y ≠ 0 by simpa [data] using hy) with h | h
      · have h2 : ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im} (y : ℂ) :=
          Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using h) (by simp)
        have h3 := (h2.mono fun z (hz : 0 < z.im) => hz.le).tendsto.const_mul (period k / π)
        have e : (data k).value y = period k / π * Complex.arg (y : ℂ) := by
          rw [Complex.arg_ofReal_of_neg h]
          show (if y < 0 then period k else 0) = _
          rw [ite_eq_left h]; field_simp
        rw [e]; exact h3
      · have h2 : ContinuousAt Complex.arg (y : ℂ) :=
          Complex.continuousAt_arg (Or.inl (by simpa using h))
        have h3 := (h2.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[QuantumZipper.H] (y : ℂ)) _).const_mul
          (period k / π)
        have e : (data k).value y = period k / π * Complex.arg (y : ℂ) := by
          rw [Complex.arg_ofReal_of_nonneg h.le]
          show (if y < 0 then period k else 0) = _
          rw [ite_eq_right (not_lt.2 h.le), mul_zero]
        rw [e]; exact h3
  exact fun w hw => (huniq _ (mean_spec (data_valid k)) hw).trans (huniq _ h1 hw).symm

/-! ### The parameters of an ordinary flow line -/

theorem flow_r {k : ℝ} (hk : 0 < k) : (Seed.flow k 0 0).r = period k := by
  have h1 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  show (2 - k + fullTurn * 0 / lam k + 2) * lam k = 2 * π * chi k
  rw [mul_zero, zero_div]
  unfold lam chi InteractingSLE.sleLambda QuantumZipper.chiC
  field_simp
  nlinarith [h2]

theorem flow_A {k : ℝ} (hk : 0 < k) : (Seed.flow k 0 0).A = 0 := by
  show (Seed.flow k 0 0).r / fullTurn - chi k = 0
  rw [flow_r hk]
  unfold period fullTurn
  field_simp
  ring

theorem period_eq {k : ℝ} (hk : 0 < k) : period k = (4 - k) * lam k := by
  rw [← flow_r hk]
  show (2 - k + fullTurn * 0 / lam k + 2) * lam k = _
  rw [mul_zero, zero_div]; ring

theorem correction_eq {k : ℝ} (hk : 0 < k) (W : WallCollar) (ζ : ℂ) :
    W.correction (.flow k 0 0) ζ = -chi k * W.arg ζ := by
  unfold WallCollar.correction
  rw [flow_A hk]
  show -0 * W.branch ζ - 0 * Real.log ‖W.f ζ‖ - chi k * W.arg ζ = _
  ring

/-! ### Collars of real points -/

/-- The window with seed `i`. -/
abbrev win₀ : Window := around hWin Complex.I

def meanAt (k : ℝ) (u : ℂ) : ℝ := (data k).mean (u + Complex.I)

/-- The collar of the real point `c`, read from the seed `i`. -/
def realCollar (k c : ℝ) : WallCollar where
  r := min |c| 1 / 2
  f ζ := ζ + c - Complex.I
  arg _ := 0
  turn _ _ := 0
  branch ζ := (ζ + c - Complex.I).arg
  value := if c < 0 then period k else 0

theorem mem_win₀ {w : ℂ} : w ∈ points win₀ ↔ 0 < w.im + 1 := by
  rw [mem_around_hWin]
  show 0 < (w + Complex.I).im ↔ _
  simp

theorem escape_of {f : ℂ → ℂ} {S : Set ℂ} {x : ℂ} (hf : ContinuousAt f x) (hx : f x ∉ points win₀)
    {L : Set ℂ} (hL : L ⊆ points win₀) (hLc : IsCompact L) : ∀ᶠ w in 𝓝[S] x, f w ∉ L :=
  (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (hLc.isClosed.isOpen_compl.mem_nhds fun h => hx (hL h))

theorem argOf_arg {w : ℂ} (hw : w ≠ 0) : ArgOf w.arg w :=
  ⟨hw, by unfold cis; rw [Complex.norm_mul_exp_arg_mul_I]⟩

theorem good_real {k c : ℝ} (hk : 0 < k) (hc : c ≠ 0) :
    (realCollar k c).good (.flow k 0 0) win₀ (meanAt k) := by
  have hr : 0 < min |c| 1 / 2 := by positivity
  have hr1 : min |c| 1 / 2 ≤ 1 / 2 := by linarith [min_le_right |c| 1]
  have hrc : min |c| 1 / 2 ≤ |c| / 2 := by linarith [min_le_left |c| 1]
  have hder : ∀ z : ℂ, HasDerivAt (fun ζ : ℂ => ζ + c - Complex.I) 1 z := fun z =>
    ((hasDerivAt_id z).add_const _).sub_const _
  have him : ∀ z ∈ halfDisk (min |c| 1 / 2), 0 < z.im ∧ z.im < 1 / 2 := by
    rintro z ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 h2)
    linarith [le_abs_self z.im]
  have hslit : ∀ z ∈ halfDisk (min |c| 1 / 2), (z + c - Complex.I) ∈ Complex.slitPlane := by
    intro z hz
    right
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, add_zero]
    linarith [(him z hz).2]
  have hone : ArgOf 0 1 := ⟨one_ne_zero, by simp [cis]⟩
  refine ⟨⟨hr, fun z _ => (hder z).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩,
    ⟨continuousOn_const, fun z _ => ?_⟩, ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩,
    fun z _ => tendsto_const_nhds, ?_, fun z hz => ?_, ?_⟩
  · intro a _ b _ hab
    exact add_right_cancel (sub_left_injective hab)
  · intro z hz
    rw [mem_win₀]
    simp only [realCollar, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, add_zero]
    linarith [(him z hz).1]
  · intro x _ L hL hLc
    refine escape_of (hder x).continuousAt ?_ hL hLc
    rw [mem_win₀]
    simp
  · show ArgOf 0 (deriv (fun ζ : ℂ => ζ + c - Complex.I) z)
    rw [(hder z).deriv]; exact hone
  · show ArgOf 0 ((w + c - Complex.I - (z + c - Complex.I)) / (w - z))
    have : (w + c - Complex.I - (z + c - Complex.I)) / (w - z) = 1 := by
      rw [show w + c - Complex.I - (z + c - Complex.I) = w - z by ring]
      exact div_self (sub_ne_zero.2 hzw.symm)
    rw [this]; exact hone
  · intro z hz
    have h1 : ContinuousAt Complex.arg (z + c - Complex.I) := Complex.continuousAt_arg (hslit z hz)
    exact (ContinuousAt.comp (f := fun ζ : ℂ => ζ + c - Complex.I) h1
      (hder z).continuousAt).continuousWithinAt
  · exact argOf_arg (Complex.slitPlane_ne_zero (hslit z hz))
  · have hg : ∀ z ∈ halfDisk (min |c| 1 / 2), meanAt k ((realCollar k c).f z) +
        (realCollar k c).correction (.flow k 0 0) z - (realCollar k c).value =
        period k / π * (z + c).arg - if c < 0 then period k else 0 := by
      intro z hz
      rw [correction_eq hk]
      have hH : z + c ∈ H := by
        show 0 < (z + c).im
        simpa using (show 0 < z.im from hz.1)
      have := data_mean k hH
      simp only at this
      show (data k).mean (z + c - Complex.I + Complex.I) + -chi k * 0 - _ = _
      rw [sub_add_cancel, this, mul_zero, add_zero]
      rfl
    have hre : ∀ z ∈ ball (0 : ℂ) (min |c| 1 / 2), |z.re| < |c| / 2 := fun z hz =>
      (Complex.abs_re_le_norm z).trans_lt ((mem_ball_zero_iff.1 hz).trans_le hrc)
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have hs : ∀ z ∈ ball (0 : ℂ) (min |c| 1 / 2), -(z + c) ∈ Complex.slitPlane := by
        intro z hz
        left
        have := (abs_lt.1 (hre z hz)).2
        rw [abs_of_neg hneg] at this
        simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
        linarith
      refine ⟨fun z => period k / π * (-(z + c)).arg, ?_, ?_, ?_⟩
      · refine harmonic_mul _ fun z hz => ?_
        have h1 : AnalyticAt ℂ (fun z : ℂ => Complex.log (-(z + c))) z :=
          AnalyticAt.clog (by fun_prop) (hs z hz)
        simpa only [Complex.log_im] using h1.harmonicAt_im
      · intro z hz
        have h0 : 0 < (z + c).im := by simpa using (show 0 < z.im from hz.1)
        have := hg z hz
        simp only [this, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h0, ite_eq_left hneg]
        field_simp
      · intro z hz
        have h1 : -(star z + c) = conj (-(z + c)) := by simp
        have h2 : (-(z + c)).arg ≠ π := (Complex.mem_slitPlane_iff_arg.1 (hs z hz)).1
        simp only [h1, Complex.arg_conj, ite_eq_right h2]
        ring
    · have hs : ∀ z ∈ ball (0 : ℂ) (min |c| 1 / 2), (z + c) ∈ Complex.slitPlane := by
        intro z hz
        left
        have := (abs_lt.1 (hre z hz)).1
        rw [abs_of_pos hpos] at this
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith
      refine ⟨fun z => period k / π * (z + c).arg, ?_, ?_, ?_⟩
      · refine harmonic_mul _ fun z hz => ?_
        have h1 : AnalyticAt ℂ (fun z : ℂ => Complex.log (z + c)) z :=
          AnalyticAt.clog (by fun_prop) (hs z hz)
        simpa only [Complex.log_im] using h1.harmonicAt_im
      · intro z hz
        have := hg z hz
        simp only [this, ite_eq_right (not_lt.2 hpos.le), sub_zero]
      · intro z hz
        have h1 : star z + c = conj (z + c) := by simp
        have h2 : (z + c).arg ≠ π := (Complex.mem_slitPlane_iff_arg.1 (hs z hz)).1
        simp only [h1, Complex.arg_conj, ite_eq_right h2]
        ring

/-! ### The collar of the point at infinity -/

/-- The collar `ζ ↦ -1/ζ` of the point at infinity, read from the seed `i`. -/
def poleCollar (k : ℝ) : WallCollar where
  r := 1 / 2
  f ζ := -ζ⁻¹ - Complex.I
  arg ζ := -2 * ζ.arg
  turn z w := -z.arg - w.arg
  branch ζ := π - ζ.arg + (1 + Complex.I * ζ).arg
  value := period k

theorem argOf_mul {a b : ℝ} {z w : ℂ} (hz : ArgOf a z) (hw : ArgOf b w) :
    ArgOf (a + b) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  have : cis (a + b) = cis a * cis b := by
    unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf
  rw [this, norm_mul, Complex.ofReal_mul]
  nth_rewrite 1 [hz.2, hw.2]
  ring

theorem argOf_inv {a : ℝ} {z : ℂ} (hz : ArgOf a z) : ArgOf (-a) z⁻¹ := by
  refine ⟨inv_ne_zero hz.1, ?_⟩
  have : cis (-a) = (cis a)⁻¹ := by
    unfold cis; rw [← Complex.exp_neg]; push_cast; ring_nf
  rw [this, norm_inv, Complex.ofReal_inv, ← mul_inv, ← hz.2]

theorem neg_inv_mem {ζ : ℂ} (h : ζ ∈ H) : -ζ⁻¹ ∈ H := by
  have h0 : ζ ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) h
  show 0 < (-ζ⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h (Complex.normSq_pos.2 h0)

theorem arg_neg_inv {ζ : ℂ} (h : ζ ∈ H) : (-ζ⁻¹).arg = π - ζ.arg := by
  have h1 : (ζ⁻¹).im < 0 := by
    have : 0 < (-ζ⁻¹).im := neg_inv_mem h
    rw [Complex.neg_im] at this; linarith
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1, Complex.arg_inv, ite_eq_right
    (Complex.mem_slitPlane_iff_arg.1 (slit_of_H h)).1]
  ring

theorem good_pole {k : ℝ} (hk : 0 < k) :
    (poleCollar k).good (.flow k 0 0) win₀ (meanAt k) := by
  have hne : ∀ z ∈ halfDisk (1 / 2), z ≠ 0 := by
    rintro z hz rfl; exact lt_irrefl (0 : ℝ) hz.1
  have hder : ∀ z : ℂ, z ≠ 0 → HasDerivAt (fun ζ : ℂ => -ζ⁻¹ - Complex.I) ((z ^ 2)⁻¹) z := by
    intro z hz
    have := ((hasDerivAt_inv hz).neg).sub_const Complex.I
    simpa using this
  have hcarg : ContinuousOn Complex.arg (halfDisk (1 / 2)) := fun z hz =>
    (Complex.continuousAt_arg (slit_of_H hz.1)).continuousWithinAt
  have hslit : ∀ z ∈ halfDisk (1 / 2), 1 + Complex.I * z ∈ Complex.slitPlane := by
    intro z hz
    left
    have h1 := (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz.2)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub]
    linarith [le_abs_self z.im]
  refine ⟨⟨by show (0 : ℝ) < 1 / 2; norm_num, fun z hz =>
      (hder z (hne z hz)).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩,
    ⟨continuousOn_const.mul hcarg, fun z hz => ?_⟩, ⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩,
    fun z hz => ?_, ?_, fun z hz => ?_, ?_⟩
  · intro a _ b _ hab
    exact inv_injective (neg_injective (sub_left_injective hab))
  · intro z hz
    rw [mem_win₀]
    have h1 : 0 < (-z⁻¹).im := neg_inv_mem hz.1
    show 0 < (-z⁻¹ - Complex.I).im + 1
    rw [Complex.sub_im, Complex.I_im]
    linarith
  · intro x _ L hL hLc
    rcases eq_or_ne x 0 with rfl | hx
    · obtain ⟨B, hB⟩ := hLc.isBounded.exists_norm_le
      have h1 : Tendsto (fun w : ℂ => ‖w⁻¹‖) (𝓝[halfDisk (1 / 2)] ((0 : ℝ) : ℂ)) atTop := by
        refine (tendsto_norm_inv_nhdsNE_zero_atTop).mono_left ?_
        rw [Complex.ofReal_zero]
        exact nhdsWithin_mono _ fun z hz => hne z hz
      filter_upwards [h1.eventually_gt_atTop (B + 1)] with w hw hwL
      have h2 := hB _ hwL
      have h3 : ‖w⁻¹‖ ≤ ‖-w⁻¹ - Complex.I‖ + 1 := by
        have := norm_add_le (-w⁻¹ - Complex.I) Complex.I
        rwa [sub_add_cancel, norm_neg, Complex.norm_I] at this
      have h4 : ‖-w⁻¹ - Complex.I‖ ≤ B := h2
      linarith
    · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
      refine escape_of (hder _ hx').continuousAt ?_ hL hLc
      rw [mem_win₀, ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.sub_im, Complex.ofReal_im,
        Complex.I_im]
      norm_num
  · show ArgOf (-2 * z.arg) (deriv (fun ζ : ℂ => -ζ⁻¹ - Complex.I) z)
    rw [(hder z (hne z hz)).deriv]
    have h1 := argOf_arg (hne z hz)
    have h2 := argOf_inv (argOf_mul h1 h1)
    rwa [← pow_two, show -(z.arg + z.arg) = -2 * z.arg by ring] at h2
  · show ContinuousOn (fun q : ℂ × ℂ => -q.1.arg - q.2.arg) _
    exact ((hcarg.comp continuousOn_fst fun q hq => hq.1).neg).sub
      (hcarg.comp continuousOn_snd fun q hq => hq.2.1)
  · show ArgOf (-z.arg - w.arg) ((-w⁻¹ - Complex.I - (-z⁻¹ - Complex.I)) / (w - z))
    have hz0 := hne z hz
    have hw0 := hne w hw
    have h1 := argOf_inv (argOf_mul (argOf_arg hz0) (argOf_arg hw0))
    have e : (-w⁻¹ - Complex.I - (-z⁻¹ - Complex.I)) / (w - z) = (z * w)⁻¹ := by
      have : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
      field_simp
      ring
    rw [e, show -z.arg - w.arg = -(z.arg + w.arg) by ring]
    exact h1
  · show -z.arg - w.arg = -w.arg - z.arg
    ring
  · show Tendsto (fun w : ℂ => -z.arg - w.arg) (𝓝[≠] z) (𝓝 (-2 * z.arg))
    have h1 : ContinuousAt (fun w : ℂ => -z.arg - w.arg) z :=
      continuousAt_const.sub (Complex.continuousAt_arg (slit_of_H hz.1))
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    rwa [show -z.arg - z.arg = -2 * z.arg by ring] at h2
  · refine (continuousOn_const.sub hcarg).add fun z hz => ?_
    exact (ContinuousAt.comp (f := fun ζ : ℂ => 1 + Complex.I * ζ)
      (Complex.continuousAt_arg (hslit z hz)) (by fun_prop)).continuousWithinAt
  · show ArgOf (π - z.arg + (1 + Complex.I * z).arg) (-z⁻¹ - Complex.I)
    have hz0 := hne z hz
    have h1 := argOf_arg (w := -z⁻¹) (neg_ne_zero.2 (inv_ne_zero hz0))
    rw [arg_neg_inv hz.1] at h1
    have h2 := argOf_mul h1 (argOf_arg (Complex.slitPlane_ne_zero (hslit z hz)))
    have e : -z⁻¹ * (1 + Complex.I * z) = -z⁻¹ - Complex.I := by field_simp; ring
    rwa [e] at h2
  · refine ⟨fun _ => 0, fun w _ => InnerProductSpace.harmonicAt_const 0, fun z hz => ?_,
      fun w _ => by simp⟩
    have hd := data_mean k (neg_inv_mem hz.1)
    simp only at hd
    show (0 : ℝ) = (data k).mean (-z⁻¹ - Complex.I + Complex.I) +
      (poleCollar k).correction (.flow k 0 0) z - period k
    rw [correction_eq hk, sub_add_cancel, hd, arg_neg_inv hz.1]
    show (0 : ℝ) = period k / π * (π - z.arg) + -chi k * (-2 * z.arg) - period k
    unfold period
    field_simp
    ring

end IGBlueprint.Lib.N25_6Fin
