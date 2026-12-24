import IGBlueprint.Lib.N78_MuaSidB

/-! Node 78.1, the branch of the argument of a chamber chart: the exponential map of the strip, the Cayley map, one end only (`top_end`).
Taken over from `IGBlueprint/QScratch/SideSame.lean` (commit ae51ffd5, team/w3, l. 531 to 873) of the other group, text and names unchanged. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3

variable (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
  (D : Chamber) (hD : D ∈ I.disks A second)
include hI hA hD

namespace Piece

omit hI hA hD in
/-- The exponential map which folds the strip `0 < re < m` onto the upper half plane, sending
its upper end to `0`. -/
def expStrip (m : ℝ) (w : ℂ) : ℂ := Complex.exp (Complex.I * ((π / m : ℝ) : ℂ) * w)

omit hI hA hD in
/-- The Cayley map, which sends the upper half plane into the unit disk. -/
def cay (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

omit hI hA hD in
/-- Real and imaginary part of `i κ w`. -/
theorem mul_I_re_im (κ : ℝ) (w : ℂ) :
    (Complex.I * (κ : ℂ) * w).re = -(κ * w.im) ∧ (Complex.I * (κ : ℂ) * w).im = κ * w.re := by
  constructor <;> simp [Complex.mul_re, Complex.mul_im]

omit hI hA hD in
theorem norm_expStrip (m : ℝ) (w : ℂ) : ‖expStrip m w‖ = Real.exp (-(π / m * w.im)) := by
  rw [expStrip, Complex.norm_exp, (mul_I_re_im (π / m) w).1]

omit hI hA hD in
/-- The fold sends the open strip into the upper half plane. -/
theorem expStrip_mem {m : ℝ} (hm : 0 < m) {w : ℂ} (h1 : 0 < w.re) (h2 : w.re < m) :
    expStrip m w ∈ QuantumZipper.H := by
  show 0 < (expStrip m w).im
  rw [expStrip, Complex.exp_im, (mul_I_re_im (π / m) w).1, (mul_I_re_im (π / m) w).2]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (div_pos Real.pi_pos hm) h1) ?_)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hm]
  exact mul_lt_mul_of_pos_left h2 Real.pi_pos

omit hI hA hD in
/-- The fold is injective on the open strip. -/
theorem expStrip_inj {m : ℝ} (hm : 0 < m) {u v : ℂ} (hu1 : 0 < u.re) (hu2 : u.re < m)
    (hv1 : 0 < v.re) (hv2 : v.re < m) (e : expStrip m u = expStrip m v) : u = v := by
  have hκ : 0 < π / m := div_pos Real.pi_pos hm
  unfold expStrip at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have key : (n : ℂ) * (2 * π * Complex.I) = Complex.I * ((2 * π * n : ℝ) : ℂ) * 1 := by
    push_cast; ring
  rw [key] at hn
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  rw [Complex.add_re, (mul_I_re_im _ u).1, (mul_I_re_im _ v).1, (mul_I_re_im _ 1).1,
    Complex.one_im, mul_zero, neg_zero, add_zero] at hre
  rw [Complex.add_im, (mul_I_re_im _ u).2, (mul_I_re_im _ v).2, (mul_I_re_im _ 1).2,
    Complex.one_re, mul_one] at him
  have him' : u.im = v.im := mul_left_cancel₀ hκ.ne' (neg_inj.1 hre)
  have a1 : π / m * u.re < π := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm]; exact mul_lt_mul_of_pos_left hu2 Real.pi_pos
  have a2 : π / m * v.re < π := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm]; exact mul_lt_mul_of_pos_left hv2 Real.pi_pos
  have b1 : 0 < π / m * u.re := mul_pos hκ hu1
  have b2 : 0 < π / m * v.re := mul_pos hκ hv1
  -- the shift `2πn` is less than `π` in absolute value, so `n = 0`
  have n1 : (n : ℝ) < 1 / 2 := by nlinarith [Real.pi_pos]
  have n2 : -(1 / 2) < (n : ℝ) := by nlinarith [Real.pi_pos]
  have n0 : n = 0 := by
    have c1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    have c2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
    omega
  rw [n0, Int.cast_zero, mul_zero, add_zero] at him
  exact Complex.ext (mul_left_cancel₀ hκ.ne' him) him'

omit hI hA hD in
/-- Every point of the upper half disk of radius `exp (-(π/m) M)` is the image under the fold of
a point of the strip above height `M`. -/
theorem expStrip_surj {m M : ℝ} (hm : 0 < m) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hr : ‖ζ‖ < Real.exp (-(π / m * M))) :
    ∃ w : ℂ, 0 < w.re ∧ w.re < m ∧ M < w.im ∧ expStrip m w = ζ := by
  have hκ : 0 < π / m := div_pos Real.pi_pos hm
  have hm0 : m ≠ 0 := hm.ne'
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, Complex.zero_im] at hζ; exact lt_irrefl _ hζ
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have ha1 : 0 < Complex.arg ζ := by
    rcases (Complex.arg_nonneg_iff.2 hζ.le).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 hζ.ne'
  have ha2 : Complex.arg ζ < π := Complex.arg_lt_pi_iff.2 (Or.inr hζ.ne')
  have hlog : Real.log ‖ζ‖ < -(π / m * M) := (Real.log_lt_iff_lt_exp hn).2 hr
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Complex.arg ζ / (π / m) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -Real.log ‖ζ‖ / (π / m) := ⟨_, rfl⟩
  have hwre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  have hwim : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ?_, ?_, ?_, ?_⟩
  · rw [hwre, ha]; exact div_pos ha1 hκ
  · rw [hwre, ha, div_lt_iff₀ hκ]
    have : m * (π / m) = π := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hm0]
    linarith
  · rw [hwim, hb, lt_div_iff₀ hκ]
    linarith
  · have hlogeq : Complex.I * ((π / m : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) =
        Complex.log ζ := by
      apply Complex.ext
      · rw [(mul_I_re_im _ _).1, hwim, Complex.log_re, hb, mul_div_assoc',
          mul_div_cancel_left₀ _ hκ.ne', neg_neg]
      · rw [(mul_I_re_im _ _).2, hwre, Complex.log_im, ha, mul_div_assoc',
          mul_div_cancel_left₀ _ hκ.ne']
    rw [expStrip, hlogeq, Complex.exp_log hζ0]

omit hI hA hD in
/-- A map into the strip which tends to infinity while staying above a fixed height is folded
to a map tending to `0` inside the upper half plane. -/
theorem exp_tendsto {m M : ℝ} (hm : 0 < m) {Ψ : ℂ → ℂ} {l : Filter ℂ}
    (hmaps : ∀ᶠ z in l, 0 < (Ψ z).re ∧ (Ψ z).re < m ∧ -M ≤ (Ψ z).im)
    (h : Tendsto Ψ l (cocompact ℂ)) :
    Tendsto (fun z => expStrip m (Ψ z)) l (𝓝[QuantumZipper.H] 0) := by
  have hκ : 0 < π / m := div_pos Real.pi_pos hm
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at h
  -- the imaginary part tends to infinity, since the real part stays bounded
  have him : Tendsto (fun z => (Ψ z).im) l atTop := by
    have h2 := h.atTop_add (tendsto_const_nhds (x := -(m + 2 * |M|)))
    refine tendsto_atTop_mono' _ (hmaps.mono fun z hz => ?_) h2
    show ‖Ψ z‖ + -(m + 2 * |M|) ≤ (Ψ z).im
    have := Complex.norm_le_abs_re_add_abs_im (Ψ z)
    rw [abs_of_pos hz.1] at this
    have h3 : |(Ψ z).im| ≤ (Ψ z).im + 2 * |M| := by
      rcases le_or_gt 0 (Ψ z).im with h4 | h4
      · rw [abs_of_nonneg h4]; linarith [abs_nonneg M]
      · rw [abs_of_neg h4]; linarith [le_abs_self M, hz.2.2]
    linarith [hz.2.1]
  have hn : Tendsto (fun z => ‖expStrip m (Ψ z)‖) l (𝓝 0) := by
    simp only [norm_expStrip]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (him.const_mul_atTop hκ))
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff_norm_tendsto_zero.2 hn,
    hmaps.mono fun z hz => expStrip_mem hm hz.1 hz.2.1⟩

omit hI hA hD in
theorem cay_ne {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.add_im, Complex.I_im, Complex.zero_im] at this
  linarith

omit hI hA hD in
theorem cay_at {z : ℂ} (hz : 0 ≤ z.im) : DifferentiableAt ℂ cay z := by
  have h1 : DifferentiableAt ℂ (fun y : ℂ => y - Complex.I) z := differentiableAt_id.sub_const _
  have h2 : DifferentiableAt ℂ (fun y : ℂ => y + Complex.I) z := differentiableAt_id.add_const _
  exact h1.div h2 (cay_ne hz)

omit hI hA hD in
theorem cay_real_ne (x : ℝ) : cay x ≠ 1 := by
  intro h
  rw [cay, div_eq_one_iff_eq (cay_ne (Complex.ofReal_im x).ge)] at h
  have := congrArg Complex.im h
  norm_num at this

omit hI hA hD in
theorem cay_sq (z : ℂ) : ‖z - Complex.I‖ ^ 2 = z.re ^ 2 + (z.im - 1) ^ 2 ∧
    ‖z + Complex.I‖ ^ 2 = z.re ^ 2 + (z.im + 1) ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, sub_zero, add_zero]
  constructor <;> ring

omit hI hA hD in
/-- The Cayley map sends the upper half plane into the unit disk. -/
theorem cay_lt {z : ℂ} (hz : 0 < z.im) : ‖cay z‖ < 1 := by
  obtain ⟨h1, h2⟩ := cay_sq z
  have hq : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (cay_ne hz.le)
  rw [cay, norm_div, div_lt_one hq]
  nlinarith [norm_nonneg (z - Complex.I)]

omit hI hA hD in
/-- The Cayley map sends points near the real line, or far out, close to the unit circle. -/
theorem cay_near {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im)
    (h : z.im < δ ∨ 1 / δ < |z.re| ∨ 1 / δ < z.im) : 1 - 4 * δ ≤ ‖cay z‖ := by
  obtain ⟨h1, h2⟩ := cay_sq z
  have hq : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (cay_ne hz.le)
  have hlt := cay_lt hz
  have key : z.im ≤ δ * (|z.re| ^ 2 + (z.im + 1) ^ 2) := by
    rcases h with h | h | h
    · nlinarith [mul_nonneg hδ.le (sq_nonneg |z.re|), mul_pos hδ hz, mul_pos (mul_pos hδ hz) hz]
    · rw [div_lt_iff₀ hδ] at h
      nlinarith [mul_nonneg hδ.le (sq_nonneg (|z.re| - (z.im + 1))),
        mul_pos (sub_pos.2 h) (by linarith : 0 < z.im + 1)]
    · rw [div_lt_iff₀ hδ] at h
      nlinarith [mul_nonneg hδ.le (sq_nonneg |z.re|), mul_pos (sub_pos.2 h) hz, mul_pos hδ hz]
  rw [sq_abs] at key
  have hc : ‖cay z‖ * ‖z + Complex.I‖ = ‖z - Complex.I‖ := by
    rw [cay, norm_div, div_mul_cancel₀ _ hq.ne']
  have hp2 : (1 - 4 * δ) * ‖z + Complex.I‖ ^ 2 ≤ ‖z - Complex.I‖ ^ 2 := by
    rw [h1, h2]; nlinarith [key]
  have hc2 : 1 - 4 * δ ≤ ‖cay z‖ ^ 2 := by
    have : (1 - 4 * δ) * ‖z + Complex.I‖ ^ 2 ≤ ‖cay z‖ ^ 2 * ‖z + Complex.I‖ ^ 2 := by
      rw [← mul_pow, hc]; exact hp2
    exact le_of_mul_le_mul_right this (pow_pos hq 2)
  nlinarith [mul_nonneg (norm_nonneg (cay z)) (sub_nonneg.2 hlt.le)]

omit hI hA hD in
/-- A map tending to infinity still does so after the point reflection `w ↦ c - w`. -/
theorem tendsto_sub_left {l : Filter ℂ} {f : ℂ → ℂ} (c : ℂ) (h : Tendsto f l (cocompact ℂ)) :
    Tendsto (fun z => c - f z) l (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact] at h ⊢
  rw [← tendsto_norm_atTop_iff_cobounded] at h ⊢
  have h2 := h.atTop_add (tendsto_const_nhds (x := -‖c‖))
  refine tendsto_atTop_mono (fun z => ?_) h2
  show ‖f z‖ + -‖c‖ ≤ ‖c - f z‖
  have := norm_sub_norm_le (f z) c
  rw [norm_sub_rev]
  linarith

omit hI hA hD in
/-- The Cayley map tends to `1` at infinity. -/
theorem cay_inf : Tendsto cay (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 1) := by
  have h1 := tendsto_sub_left (-Complex.I) (tendsto_id (x := cocompact ℂ))
  rw [← Metric.cobounded_eq_cocompact] at h1
  have h2 := ((tendsto_inv₀_cobounded.comp h1).const_mul (2 * Complex.I)).const_add 1
  rw [mul_zero, add_zero] at h2
  refine (h2.mono_left (inf_le_left.trans Metric.cobounded_eq_cocompact.ge)).congr'
    (eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
  show 1 + 2 * Complex.I * (-Complex.I - z)⁻¹ = cay z
  have hne := cay_ne (le_of_lt (show (0 : ℝ) < z.im from hz))
  have hne' : -Complex.I - z ≠ 0 := by
    rw [show -Complex.I - z = -(z + Complex.I) by ring]; exact neg_ne_zero.2 hne
  rw [cay]
  field_simp
  ring

omit hI hA hD in
/-- Infinity is approached from inside the upper half plane. -/
theorem neBot_inf : (cocompact ℂ ⊓ 𝓟 QuantumZipper.H).NeBot := by
  rw [inf_principal_neBot_iff]
  intro U hU
  obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 hU
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨((|r| + 1 : ℝ) : ℂ) * Complex.I, hKU fun hmem => ?_, ?_⟩
  · have h1 := hr hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < |r| + 1)] at h1
    linarith [le_abs_self r]
  · show 0 < (((|r| + 1 : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity

omit hI hA hD in
/-- A univalent map of the half plane into a strip, bounded below, whose image contains the far
upper part of the strip, does not tend to infinity at a finite boundary point if it does so at
infinity. -/
theorem top_end {m M x : ℝ} (hm : 0 < m) {Ψ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Ψ QuantumZipper.H) (hi : InjOn Ψ QuantumZipper.H)
    (hmaps : ∀ z ∈ QuantumZipper.H, 0 < (Ψ z).re ∧ (Ψ z).re < m ∧ -M ≤ (Ψ z).im)
    (hsurj : ∀ w : ℂ, 0 < w.re → w.re < m → M < w.im → w ∈ Ψ '' QuantumZipper.H)
    (hinf : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (cocompact ℂ))
    (hx : Tendsto Ψ (𝓝[QuantumZipper.H] (x : ℂ)) (cocompact ℂ)) : False := by
  -- Fold the strip by the exponential: the upper end goes to `0`.
  have hr0 : 0 < Real.exp (-(π / m * M)) := Real.exp_pos _
  set G : ℂ → ℂ := fun z => expStrip m (Ψ z) with hGdef
  have hGH : ∀ z ∈ QuantumZipper.H, G z ∈ QuantumZipper.H := fun z hz =>
    expStrip_mem hm (hmaps z hz).1 (hmaps z hz).2.1
  have hGinj : InjOn G QuantumZipper.H := fun a ha b hb e =>
    hi ha hb (expStrip_inj hm (hmaps a ha).1 (hmaps a ha).2.1 (hmaps b hb).1 (hmaps b hb).2.1 e)
  have hGd : DifferentiableOn ℂ G QuantumZipper.H := by
    have : Differentiable ℂ (expStrip m) := by unfold expStrip; fun_prop
    exact this.comp_differentiableOn hd
  -- The folded map covers a half disk around `0`.
  have hdisk : halfDisk (Real.exp (-(π / m * M))) ⊆ G '' QuantumZipper.H := by
    intro ζ hζ
    rw [IGBlueprint.Lib.N30_2Fin.mem_halfDisk] at hζ
    obtain ⟨w, h1, h2, h3, e⟩ := expStrip_surj hm hζ.1 hζ.2
    obtain ⟨z, hz, rfl⟩ := hsurj w h1 h2 h3
    exact ⟨z, hz, e⟩
  have hB : SupercriticalConformalCovariance.IsConformalBijection G QuantumZipper.H
      (G '' QuantumZipper.H) := ⟨hGd, hGinj.bijOn_image⟩
  have hF := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hB
  set F := invFunOn G QuantumZipper.H with hFdef
  have hFH : ∀ ζ ∈ G '' QuantumZipper.H, F ζ ∈ QuantumZipper.H := fun ζ hζ => hF.2.mapsTo hζ
  have hGF : ∀ ζ ∈ G '' QuantumZipper.H, G (F ζ) = ζ := fun ζ hζ => Function.invFunOn_eq hζ
  have hFG : ∀ z ∈ QuantumZipper.H, F (G z) = z := fun z hz => hGinj.leftInvOn_invFunOn hz
  -- The inverse followed by the Cayley map is a map of the half disk into the unit disk.
  have hΘd : DifferentiableOn ℂ (fun ζ => cay (F ζ)) (halfDisk (Real.exp (-(π / m * M)))) := by
    intro ζ hζ
    have hz := hFH ζ (hdisk hζ)
    exact DifferentiableAt.comp_differentiableWithinAt ζ
      (cay_at (le_of_lt (show (0 : ℝ) < (F ζ).im from hz))) ((hF.1 ζ (hdisk hζ)).mono hdisk)
  have hΘm : MapsTo (fun ζ => cay (F ζ)) (halfDisk (Real.exp (-(π / m * M)))) (Metric.ball 0 1) :=
    fun ζ hζ => mem_ball_zero_iff.2 (cay_lt (hFH ζ (hdisk hζ)))
  -- Its modulus tends to `1` at the real line, since the inverse leaves every compact set.
  have hbd : ∀ x' ∈ Ioo (-Real.exp (-(π / m * M))) (Real.exp (-(π / m * M))),
      Tendsto (fun ζ => ‖cay (F ζ)‖) (𝓝[QuantumZipper.H] (x' : ℂ)) (𝓝 1) := by
    intro x' hx'
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ0 : 0 < ε / 8 := by positivity
    have hKH : {z : ℂ | ε / 8 ≤ z.im ∧ |z.re| ≤ 1 / (ε / 8) ∧ z.im ≤ 1 / (ε / 8)} ⊆
        QuantumZipper.H := fun z hz => lt_of_lt_of_le hδ0 hz.1
    have hKc : IsCompact {z : ℂ | ε / 8 ≤ z.im ∧ |z.re| ≤ 1 / (ε / 8) ∧ z.im ≤ 1 / (ε / 8)} := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact (isClosed_le continuous_const Complex.continuous_im).inter
          ((isClosed_le Complex.continuous_re.abs continuous_const).inter
            (isClosed_le Complex.continuous_im continuous_const))
      · refine (Metric.isBounded_closedBall (x := (0 : ℂ))
          (r := 1 / (ε / 8) + 1 / (ε / 8))).subset fun z hz => ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        have := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos (lt_of_lt_of_le hδ0 hz.1)] at this
        linarith [hz.2.1, hz.2.2]
    have hGK := hKc.image_of_continuousOn (hGd.continuousOn.mono hKH)
    have hx'K : (x' : ℂ) ∉ G '' {z : ℂ | ε / 8 ≤ z.im ∧ |z.re| ≤ 1 / (ε / 8) ∧
        z.im ≤ 1 / (ε / 8)} := by
      rintro ⟨z, hz, e⟩
      have h0 : (0 : ℝ) < (G z).im := hGH z (hKH hz)
      rw [e, Complex.ofReal_im] at h0
      exact lt_irrefl _ h0
    have hnb := hGK.isClosed.isOpen_compl.mem_nhds hx'K
    filter_upwards [IGBlueprint.Lib.N30_2Fin.halfDisk_mem_nhdsWithin hx',
      mem_nhdsWithin_of_mem_nhds hnb] with ζ hζ hζK
    have hz := hFH _ (hdisk hζ)
    have hnK : ¬ (ε / 8 ≤ (F ζ).im ∧ |(F ζ).re| ≤ 1 / (ε / 8) ∧ (F ζ).im ≤ 1 / (ε / 8)) :=
      fun h => hζK ⟨F ζ, h, hGF ζ (hdisk hζ)⟩
    have hcond : (F ζ).im < ε / 8 ∨ 1 / (ε / 8) < |(F ζ).re| ∨ 1 / (ε / 8) < (F ζ).im := by
      by_contra hc
      simp only [not_or, not_lt] at hc
      exact hnK ⟨hc.1, hc.2.1, hc.2.2⟩
    have h1 := cay_near hδ0 hz hcond
    have h2 := cay_lt hz
    show dist ‖cay (F ζ)‖ 1 < ε
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  obtain ⟨ω, -, hω, -⟩ := IGBlueprint.Lib.N30_2Fin.boundary_value hr0 hΘd hΘm hbd
  -- Read through the fold, the limit at `0` is the limit of the Cayley map at infinity ...
  have hT1 : Tendsto G (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[QuantumZipper.H] 0) :=
    exp_tendsto hm (eventually_inf_principal.2 (Eventually.of_forall fun z hz => hmaps z hz)) hinf
  have hc1 : Tendsto cay (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 ω) :=
    (hω.comp hT1).congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz => by
      show cay (F (G z)) = cay z
      rw [hFG z hz]))
  have : (cocompact ℂ ⊓ 𝓟 QuantumZipper.H).NeBot := neBot_inf
  have e1 : ω = 1 := tendsto_nhds_unique hc1 cay_inf
  -- ... and also its value at the finite point `x`, which differs.
  have hT2 : Tendsto G (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[QuantumZipper.H] 0) :=
    exp_tendsto hm (eventually_nhdsWithin_of_forall fun z hz => hmaps z hz) hx
  have hc2 : Tendsto cay (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ω) :=
    (hω.comp hT2).congr' (eventually_nhdsWithin_of_forall fun z hz => by
      show cay (F (G z)) = cay z
      rw [hFG z hz])
  have hc3 : Tendsto cay (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (cay x)) :=
    (cay_at (Complex.ofReal_im x).ge).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1
      (by rw [InteractingSLE.closure_H]; exact (Complex.ofReal_im x).ge)
  exact cay_real_ne x ((tendsto_nhds_unique hc3 hc2).trans e1)

end Piece

end IGBlueprint.E3
