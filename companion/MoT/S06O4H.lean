import MoT.S06O4C

/-!
# 6.O4, part H: the two frames; the kernel and the mean in the coordinate `e^{-z}`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open Anc6 (mixKer rightStrip FreeEnd Frame.mean Frame.ker Frame.win)
open S03F1 (kerH kerD)

/-- The function which makes the kernel of the disk even at the boundary: `log |ζ|`; zero for the half-plane. -/
def adj : Anc6.Frame → ℂ → ℝ
  | .half => fun _ => 0
  | .disk => fun ζ => Real.log ‖ζ‖

theorem mem_h {z : ℂ} : z ∈ points hWin ↔ 0 < z.im := S03F1.mem_half
theorem pts_h : points hWin = {z : ℂ | 0 < z.im} := by ext z; exact mem_h
theorem pts_d : points dWin = Metric.ball (0 : ℂ) 1 := Metric.isOpen_ball.interior_eq

theorem fr_h {z : ℂ} (h : z ∈ frontier (points hWin)) : z.im = 0 := by
  rw [pts_h, Complex.frontier_setOfPred_lt_im] at h; exact h

theorem fr_d {z : ℂ} (h : z ∈ frontier (points dWin)) : ‖z‖ = 1 := by
  rw [pts_d, frontier_ball _ one_ne_zero] at h; simpa using h

/-! ## The Möbius map of the disk to the half-plane, `U ↦ ∞`, `0 ↦ i` -/

def mob (U ζ : ℂ) : ℂ := Complex.I * (U + ζ) / (U - ζ)

section
variable {U : ℂ} (hU : ‖U‖ = 1)

theorem mob_sub {ζ ω : ℂ} (h1 : ζ ≠ U) (h2 : ω ≠ U) :
    mob U ζ - mob U ω = 2 * Complex.I * U * (ζ - ω) / ((U - ζ) * (U - ω)) := by
  have h1' := sub_ne_zero.2 h1.symm
  have h2' := sub_ne_zero.2 h2.symm
  unfold mob; field_simp; ring

include hU in
theorem U_ne : U ≠ 0 := fun h => by simp [h] at hU

include hU in
theorem U_star : U * star U = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hU]; norm_num

include hU in
theorem star_mob {ω : ℂ} (h2 : ω ≠ U) : 1 - U * star ω ≠ 0 ∧ star (mob U ω) = -Complex.I * (1 + U * star ω) / (1 - U * star ω) := by
  have h3 : 1 - U * star ω = U * star (U - ω) := by rw [star_sub, mul_sub, U_star hU]
  have h4 : 1 + U * star ω = U * star (U + ω) := by rw [star_add, mul_add, U_star hU]
  have h5 : star (U - ω) ≠ 0 := star_ne_zero.2 (sub_ne_zero.2 h2.symm)
  have h0 := U_ne hU
  refine ⟨by rw [h3]; exact mul_ne_zero h0 h5, ?_⟩
  unfold mob
  rw [star_div₀, star_mul, h3, h4, Complex.star_def, Complex.conj_I, ← Complex.star_def]
  field_simp

include hU in
theorem mob_star {ζ ω : ℂ} (h1 : ζ ≠ U) (h2 : ω ≠ U) :
    mob U ζ - star (mob U ω) = 2 * Complex.I * U * (1 - ζ * star ω) / ((U - ζ) * (1 - U * star ω)) := by
  obtain ⟨h3, h4⟩ := star_mob hU h2
  have h1' := sub_ne_zero.2 h1.symm
  rw [h4]; unfold mob; field_simp; ring

include hU in
theorem norm_oms (ω : ℂ) : ‖1 - U * star ω‖ = ‖U - ω‖ := by
  have h3 : 1 - U * star ω = U * star (U - ω) := by rw [star_sub, mul_sub, U_star hU]
  rw [h3, norm_mul, hU, one_mul, norm_star]

theorem norm_two (c : ℂ) (hU : ‖U‖ = 1) : ‖2 * Complex.I * U * c‖ = 2 * ‖c‖ := by simp [hU]

include hU in
theorem mob_im {ω : ℂ} (h2 : ω ≠ U) : (mob U ω).im = (1 - ‖ω‖ ^ 2) / ‖U - ω‖ ^ 2 := by
  have hd : (0 : ℝ) < Complex.normSq (U - ω) := Complex.normSq_pos.2 (sub_ne_zero.2 h2.symm)
  have hn : U.re * U.re + U.im * U.im = 1 := by
    have := Complex.normSq_eq_norm_sq U; rw [hU, Complex.normSq_apply] at this; linarith
  have h3 : mob U ω = Complex.I * ((U + ω) / (U - ω)) := by unfold mob; ring
  rw [h3, Complex.I_mul_im, Complex.div_re, ← Complex.normSq_eq_norm_sq ω, ← Complex.normSq_eq_norm_sq]
  rw [← add_div]
  congr 1
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.normSq_apply]
  nlinarith

include hU in
theorem ball_ne {ζ : ℂ} (h : ζ ∈ points dWin) : ζ ≠ U := by
  rw [pts_d] at h
  rintro rfl
  simp [hU] at h

theorem mob_zero (h0 : U ≠ 0) : mob U 0 = Complex.I := by unfold mob; field_simp; ring

theorem star_I : star Complex.I = -Complex.I := Complex.conj_I

/-- The logarithms. -/
theorem lg2 (c : ℂ) (a b : ℝ) (hU : ‖U‖ = 1) (hc : c ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    Real.log (‖2 * Complex.I * U * c‖ / (a * b)) = Real.log 2 + Real.log ‖c‖ - Real.log a - Real.log b := by
  rw [norm_two c hU, Real.log_div (mul_pos two_pos (norm_pos_iff.2 hc)).ne' (mul_pos ha hb).ne',
    Real.log_mul two_ne_zero (norm_pos_iff.2 hc).ne', Real.log_mul ha.ne' hb.ne']; ring

theorem pos_sub {ζ : ℂ} (h1 : ζ ≠ U) : 0 < ‖U - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 h1.symm)

include hU in
theorem log_mob_sub {ζ ω : ℂ} (h1 : ζ ≠ U) (h2 : ω ≠ U) (h : ζ ≠ ω) :
    Real.log ‖mob U ζ - mob U ω‖ = Real.log 2 + Real.log ‖ζ - ω‖ - Real.log ‖U - ζ‖ - Real.log ‖U - ω‖ := by
  rw [mob_sub h1 h2, norm_div, norm_mul (U - ζ), lg2 _ _ _ hU (sub_ne_zero.2 h) (pos_sub h1) (pos_sub h2)]

theorem one_sub_ne' {ζ ω : ℂ} (h1 : ζ ∈ points dWin) (h2 : ω ∈ points dWin) : 1 - ζ * star ω ≠ 0 := by
  rw [pts_d, mem_ball_zero_iff] at h1 h2
  intro h
  have h3 : ‖ζ * star ω‖ < 1 := by rw [norm_mul, norm_star]; nlinarith [norm_nonneg ζ, norm_nonneg ω]
  rw [← sub_eq_zero.1 h, norm_one] at h3
  exact lt_irrefl _ h3

include hU in
theorem log_mob_star {ζ ω : ℂ} (h1 : ζ ∈ points dWin) (h2 : ω ∈ points dWin) :
    Real.log ‖mob U ζ - star (mob U ω)‖ = Real.log 2 + Real.log ‖1 - ζ * star ω‖ - Real.log ‖U - ζ‖ - Real.log ‖U - ω‖ := by
  rw [mob_star hU (ball_ne hU h1) (ball_ne hU h2), norm_div, norm_mul (U - ζ), norm_oms hU,
    lg2 _ _ _ hU (one_sub_ne' h1 h2) (pos_sub (ball_ne hU h1)) (pos_sub (ball_ne hU h2))]

theorem zero_d : (0 : ℂ) ∈ points dWin := by rw [pts_d]; simp

include hU in
/-- The even function `log |m - i| + log |m + i|`. -/
theorem log_mob_I {ζ : ℂ} (h1 : ζ ∈ points dWin) (h0 : ζ ≠ 0) :
    Real.log ‖mob U ζ - Complex.I‖ + Real.log ‖mob U ζ - star Complex.I‖ =
      2 * Real.log 2 + Real.log ‖ζ‖ - 2 * Real.log ‖U - ζ‖ := by
  have hz := mob_zero (U_ne hU)
  have e1 := log_mob_sub hU (ball_ne hU h1) (U_ne hU).symm h0
  have e2 := log_mob_star hU h1 zero_d
  rw [hz] at e1 e2
  rw [e1, e2]
  simp [hU]; ring

include hU in
theorem ker_mob {ζ ω : ℂ} (h1 : ζ ∈ points dWin) (h2 : ω ∈ points dWin) (h0 : ζ ≠ 0) (h : ζ ≠ ω) :
    kerD ζ ω + Real.log ‖ζ‖ = kerH (mob U ζ) (mob U ω) +
      (Real.log ‖mob U ζ - Complex.I‖ + Real.log ‖mob U ζ - star Complex.I‖) + -(2 * Real.log ‖U - ω‖) := by
  rw [log_mob_I hU h1 h0]
  unfold kerH kerD
  rw [log_mob_sub hU (ball_ne hU h1) (ball_ne hU h2) h, log_mob_star hU h1 h2]; ring

theorem mob_deriv {ζ : ℂ} (h1 : ζ ≠ U) : HasDerivAt (mob U) (2 * Complex.I * U / (U - ζ) ^ 2) ζ := by
  have h1' := sub_ne_zero.2 h1.symm
  have h := (((hasDerivAt_id ζ).const_add U).const_mul Complex.I).div ((hasDerivAt_id ζ).const_sub U) h1'
  refine h.congr_deriv ?_
  simp only [id]; field_simp; ring

include hU in
theorem mob_inj {ζ ω : ℂ} (h1 : ζ ≠ U) (h2 : ω ≠ U) (h : mob U ζ = mob U ω) : ζ = ω := by
  have e := mob_sub h1 h2
  rw [h, sub_self] at e
  have h3 := U_ne hU
  rcases div_eq_zero_iff.1 e.symm with h4 | h4
  · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero, h3, false_or] at h4
    exact sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero (sub_ne_zero.2 h1.symm) (sub_ne_zero.2 h2.symm))

end

/-! ## Both frames in the half-plane form -/

variable {F : ℂ → ℂ} {U V : ℂ}

theorem half_end (h : FreeEnd .half F U V) : HalfEnd F V U := by
  have hU : U.im = 0 := fr_h h.tip
  refine ⟨h.conf, fr_h h.force, hU.ge, h.ne, ?_, fun x hx y hy => ?_, h.analytic⟩
  · rintro ⟨z, hz, e⟩
    have := mem_h.1 (h.conf.maps (S06O2.mem_strip.2 hz))
    rw [e] at this; exact this.ne' hU
  · obtain ⟨ζ, h1, h2, h3, h4⟩ := h.sides x hx y hy
    exact ⟨ζ, fr_h h1, h2, h3, h4⟩

theorem disk_end (h : FreeEnd .disk F U V) : HalfEnd (fun z => mob U (F z)) (mob U V) Complex.I := by
  have hU : ‖U‖ = 1 := fr_d h.tip
  have hV : ‖V‖ = 1 := fr_d h.force
  have hm : ∀ z ∈ points quantumStrip, F z ∈ points dWin := fun z hz => h.conf.maps hz
  have hin : ∀ ζ, ‖ζ‖ = 1 → ζ ≠ U → (mob U ζ).im = 0 := fun ζ h1 h2 => by rw [mob_im hU h2, h1]; simp
  refine ⟨⟨fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_⟩, hin V hV h.ne.symm, by simp, ?_, ?_, fun x hx y hy => ?_, ?_⟩
  · exact ((mob_deriv (ball_ne hU (hm z hz))).differentiableAt.comp z
      (h.conf.diff.differentiableAt (quantumStrip.isOpen.mem_nhds hz))).differentiableWithinAt
  · exact h.conf.inj hz hw (mob_inj hU (ball_ne hU (hm z hz)) (ball_ne hU (hm w hw)) e)
  · have h1 := hm z hz
    have h2 := pos_sub (ball_ne hU h1)
    show mob U (F z) ∈ points hWin
    rw [mem_h, mob_im hU (ball_ne hU h1)]
    rw [pts_d, mem_ball_zero_iff] at h1
    have : ‖F z‖ ^ 2 < 1 := by nlinarith [norm_nonneg (F z)]
    exact div_pos (by linarith) (by positivity)
  · intro e
    have := hin V hV h.ne.symm
    rw [← e] at this; simp at this
  · rintro ⟨z, hz, e⟩
    have hz' := S06O2.mem_strip.2 hz
    rw [← mob_zero (U_ne hU)] at e
    exact h.zero rfl ⟨z, hz', mob_inj hU (ball_ne hU (hm z hz')) (U_ne hU).symm e⟩
  · obtain ⟨ζ, h1, h2, h3, h4⟩ := h.sides x hx y hy
    have h5 : ‖ζ‖ = 1 := fr_d h1
    refine ⟨mob U ζ, hin ζ h5 h2, fun e => ?_, fun e => h3 (mob_inj hU h2 h.ne.symm e),
      ((mob_deriv h2).continuousAt.tendsto).comp h4⟩
    have := hin ζ h5 h2
    rw [e] at this; simp at this
  · obtain ⟨ε, hε, g, h1, h2, h3, h4⟩ := h.analytic
    have hc : ContinuousAt g 0 := (h1.differentiableAt (Metric.ball_mem_nhds _ hε)).continuousAt
    have hne : ∀ᶠ ζ in 𝓝 (0 : ℂ), g ζ ≠ U := hc.eventually_ne (by rw [h3]; exact h.ne.symm)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hne
    have hs : Metric.ball (0 : ℂ) (min ε δ) ⊆ Metric.ball 0 ε := Metric.ball_subset_ball (min_le_left _ _)
    have hs' : ∀ ζ ∈ Metric.ball (0 : ℂ) (min ε δ), g ζ ≠ U := fun ζ hζ =>
      hb ζ (Metric.ball_subset_ball (min_le_right _ _) hζ)
    refine ⟨min ε δ, lt_min hε hδ, fun ζ => mob U (g ζ), fun ζ hζ => ?_, fun ζ hζ ω hω e => ?_, by simp only [h3],
      fun z hz hζ => by simp only [h4 z hz (hs hζ)]⟩
    · exact ((mob_deriv (hs' ζ hζ)).differentiableAt.comp ζ
        (h1.differentiableAt (Metric.isOpen_ball.mem_nhds (hs hζ)))).differentiableWithinAt
    · exact h2 (hs hζ) (hs hω) (mob_inj hU (hs' ζ hζ) (hs' ω hω) e)

/-! ## Kernel and mean -/

theorem right_strip {z : ℂ} (hz : z ∈ points rightStrip) : z ∈ points quantumStrip :=
  S06O2.mem_strip.2 (right_iff.1 hz).1

theorem frame_ker {D : Anc6.Frame} (h : FreeEnd D F U V) {w : ℂ} (hw : w ∈ points D.win) (h1 : w ∉ F '' points rightStrip) :
    Reflects fun z => D.ker (F z) w + adj D (F z) := by
  cases D with
  | half =>
    obtain ⟨G, hG⟩ := exists_ext (half_end h)
    exact (reflects_ker hG (half_end h) (mem_h.1 hw) h1).congr fun z _ => by simp [adj, Frame.ker]
  | disk =>
    have hU : ‖U‖ = 1 := fr_d h.tip
    have hE := disk_end h
    obtain ⟨G, hG⟩ := exists_ext hE
    have hw' : w ∈ points dWin := hw
    have hm : ∀ z ∈ points quantumStrip, F z ∈ points dWin := fun z hz => h.conf.maps hz
    have h2 : 0 < (mob U w).im := by
      have h3 := pos_sub (ball_ne hU hw')
      rw [mob_im hU (ball_ne hU hw')]
      rw [pts_d, mem_ball_zero_iff] at hw'
      have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      exact div_pos (by linarith) (by positivity)
    have h3 : mob U w ∉ (fun z => mob U (F z)) '' points rightStrip := by
      rintro ⟨z, hz, e⟩
      exact h1 ⟨z, hz, mob_inj hU (ball_ne hU (hm z (right_strip hz))) (ball_ne hU hw') e⟩
    refine (((reflects_ker hG hE h2 h3).add (reflects_p hG hE)).add (reflects_const (-(2 * Real.log ‖U - w‖)))).congr fun z hz => ?_
    have hz' := right_strip hz
    exact ker_mob hU (hm z hz') hw' (fun e => h.zero rfl ⟨z, hz', e⟩) fun e => h1 ⟨z, hz, e⟩

theorem frame_mix {D : Anc6.Frame} (h : FreeEnd D F U V) {w : ℂ} (hw : w ∈ points rightStrip) :
    ∃ c : ℝ, Reflects (Function.update (fun z => D.ker (F z) (F w) + adj D (F z) - mixKer z w) w c) := by
  cases D with
  | half =>
    obtain ⟨G, hG⟩ := exists_ext (half_end h)
    obtain ⟨c, hc⟩ := reflects_mix hG (half_end h) hw
    refine ⟨c, hc.congr fun z _ => ?_⟩
    by_cases hz : z = w
    · simp [hz]
    · rw [Function.update_of_ne hz, Function.update_of_ne hz]; simp [adj, Frame.ker]
  | disk =>
    have hU : ‖U‖ = 1 := fr_d h.tip
    have hE := disk_end h
    obtain ⟨G, hG⟩ := exists_ext hE
    have hm : ∀ z ∈ points quantumStrip, F z ∈ points dWin := fun z hz => h.conf.maps hz
    obtain ⟨c, hc⟩ := reflects_mix hG hE hw
    have hw' := right_strip hw
    refine ⟨c + (Real.log ‖mob U (F w) - Complex.I‖ + Real.log ‖mob U (F w) - star Complex.I‖) + -(2 * Real.log ‖U - F w‖),
      ((hc.add (reflects_p hG hE)).add (reflects_const (-(2 * Real.log ‖U - F w‖)))).congr fun z hz => ?_⟩
    by_cases hzw : z = w
    · subst hzw; simp only [Function.update_self]
    · have hz' := right_strip hz
      simp only [Function.update_of_ne hzw]
      have := ker_mob hU (hm z hz') (hm w hw') (fun e => h.zero rfl ⟨z, hz', e⟩) fun e => hzw (h.conf.inj hz' hw' e)
      show kerD (F z) (F w) + Real.log ‖F z‖ - mixKer z w = _
      rw [this]; ring

theorem frame_mean {D : Anc6.Frame} (h : FreeEnd D F U V) {γ : ℝ} (hγ : γ ≠ 0) (w : ℝ) :
    Reflects fun z => D.mean γ (w + 2) U V (F z) + corr γ F z - wedgeDrift γ w * z.re := by
  have hd : wedgeDrift γ w = (w + 2) / γ - Q γ := by unfold wedgeDrift Q QuantumZipper.Qc; field_simp; ring
  cases D with
  | half =>
    have hE := half_end h
    have hU : star U = U := Complex.conj_eq_iff_im.2 (fr_h h.tip)
    obtain ⟨G, hG⟩ := exists_ext hE
    refine ((((reflects_p hG hE).mul (1 / γ)).add ((reflects_V hG hE).mul (-((w + 2) / γ)))).add
      ((reflects_deriv hG hE).mul (Q γ))).congr fun z _ => ?_
    simp only [Frame.mean, corr, hU, hd]; ring
  | disk =>
    have hU : ‖U‖ = 1 := fr_d h.tip
    have hE := disk_end h
    obtain ⟨G, hG⟩ := exists_ext hE
    have hm : ∀ z ∈ points quantumStrip, F z ∈ points dWin := fun z hz => h.conf.maps hz
    set α := Q γ - (w + 2 - 2) / (2 * γ) with hα
    refine ((((reflects_p hG hE).mul (-α)).add ((reflects_V hG hE).mul (-((w + 2) / γ)))).add
      ((reflects_deriv hG hE).mul (Q γ))).add (reflects_const
        (α * (2 * Real.log 2) + (w + 2) / γ * (Real.log 2 - Real.log ‖U - V‖) - Q γ * Real.log 2)) |>.congr fun z hz => ?_
    have hz' := right_strip hz
    have h1 := hm z hz'
    have hV : F z ≠ V := fun e => by
      have h2 : ‖V‖ = 1 := fr_d h.force
      rw [pts_d, mem_ball_zero_iff, e, h2] at h1; exact lt_irrefl _ h1
    have e1 := log_mob_I hU h1 fun e => h.zero rfl ⟨z, hz', e⟩
    have e2 := log_mob_sub hU (ball_ne hU h1) h.ne.symm hV
    have hFd : HasDerivAt F (deriv F z) z := (h.conf.diff.differentiableAt (quantumStrip.isOpen.mem_nhds hz')).hasDerivAt
    have hF0 : deriv F z ≠ 0 :=
      h.conf.deriv_ne hz'
    have e3 : Real.log ‖deriv (fun z => mob U (F z)) z‖ = Real.log 2 - 2 * Real.log ‖U - F z‖ + Real.log ‖deriv F z‖ := by
      have h3 : HasDerivAt (fun z => mob U (F z)) (2 * Complex.I * U / (U - F z) ^ 2 * deriv F z) z :=
        (mob_deriv (ball_ne hU h1)).comp z hFd
      have h4 := pos_sub (ball_ne hU h1)
      rw [h3.deriv, norm_mul, norm_div, norm_pow, Real.log_mul (div_pos (by simp [hU]) (by positivity)).ne' (norm_pos_iff.2 hF0).ne',
        Real.log_div (by simp [hU]) (by positivity), Real.log_pow]
      simp [hU]
    have e4 : ‖F z - U‖ = ‖U - F z‖ := norm_sub_rev _ _
    simp only [Frame.mean, corr, e1, e2, e3, e4, hd, ← hα]
    have e5 : α = Q γ - (w + 2 - 2) / (2 * γ) := hα
    have e6 : (w + 2 - 2) / (2 * γ) * 2 = (w + 2) / γ - 2 / γ := by field_simp
    have e7 : 2 * α = 2 * Q γ - ((w + 2) / γ - 2 / γ) := by rw [e5]; linarith
    generalize Real.log ‖U - F z‖ = ℓ at *
    linear_combination (-ℓ) * e7

end MoT.S06O4
