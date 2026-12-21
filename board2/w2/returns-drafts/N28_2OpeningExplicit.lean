import IGBlueprint.Lib.N29_2OpeningField

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn

/-- The actual opening logs have the explicit normalized holomorphic
form of PlaneTurn.logsExist. The additional equalities identify their
values jointly in the original variable target and driver. -/
theorem opening_logs_explicit (w v ρ : ℝ) (z : ℂ) (R x : ℝ)
    (hR : 0<R) (hz : 8*R<z.im) :
    let o := before w v ρ z R x
    EqOn o.lift (fun u=>(w:ℂ)*Complex.I+Complex.log (1-u/z)-Complex.log (1-u/star z))
      (ball 0 (3*R)) ∧
    EqOn o.dlift (fun u=>(Real.log ‖deriv o.f 0‖:ℂ)+((w:ℂ)+(π:ℂ)/2)*Complex.I-
        2*Complex.log (1-u/star z)) (ball 0 (3*R)) := by
  have hzim : 0 < z.im := by linarith
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hzim; exact lt_irrefl _ hzim
  have hzs0 : star z ≠ 0 := star_ne_zero.2 hz0
  have hsmall : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R), ∀ a : ℂ, ‖a‖ = ‖z‖ → ‖u / a‖ < 1 := by
    intro u hu a ha
    have hu' : ‖u‖ < 3 * R := by simpa using hu
    have ha0 : 0 < ‖a‖ := by rw [ha]; linarith [Complex.im_le_norm z]
    rw [norm_div, div_lt_one ha0, ha]
    linarith [Complex.im_le_norm z]
  have hslit : ∀ a : ℂ, ‖a‖ < 1 → 1 - a ∈ Complex.slitPlane := fun a ha =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by
      rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm a]))
  have hne : ∀ a : ℂ, ‖a‖ < 1 → 1 - a ≠ 0 := fun a ha => Complex.slitPlane_ne_zero (hslit a ha)
  have hz1 : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R), ‖u / z‖ < 1 := fun u hu => hsmall u hu z rfl
  have hz2 : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R), ‖u / star z‖ < 1 :=
    fun u hu => hsmall u hu (star z) (norm_star z)
  have hden : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R), u - star z ≠ 0 := by
    intro u hu h
    apply hne _ (hz2 u hu)
    rw [show u = star z by linear_combination h, div_self hzs0, sub_self]
  -- the derivative at the tip
  set t : ℝ := 2 * z.im / Complex.normSq z
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  have ht : 0 < t := by positivity
  have hsub : z - star z = 2 * z.im * Complex.I := by
    apply Complex.ext <;> simp; ring
  have hmul : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  have hf0 : Complex.exp (w * Complex.I) * star z / z * (z - star z) / (0 - star z) ^ 2 =
      (t : ℂ) * (Complex.exp (w * Complex.I) * Complex.I) := by
    have htc : (t : ℂ) = 2 * z.im / (z * star z) := by
      rw [hmul]; show ((2 * z.im / Complex.normSq z : ℝ) : ℂ) = _; push_cast; ring
    rw [htc, hsub]
    field_simp
    ring
  have hd0 : deriv (before w v ρ z R x).f 0 = (t : ℂ) * (Complex.exp (w * Complex.I) * Complex.I) := by
    rw [(hasDerivAt_f w v ρ z R x (by rw [zero_sub]; exact neg_ne_zero.2 hzs0)).deriv, hf0]
  have hnorm : ‖deriv (before w v ρ z R x).f 0‖ = t := by
    rw [hd0, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    ring
  have hA : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R),
      DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 - u / z)) u := fun u hu =>
    ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const z)).clog (hslit _ (hz1 u hu))
  have hB : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R),
      DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 - u / star z)) u := fun u hu =>
    ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const (star z))).clog
      (hslit _ (hz2 u hu))
  let o := before w v ρ z R x
  let g := fun u : ℂ=>(w:ℂ)*Complex.I+Complex.log (1-u/z)-Complex.log (1-u/star z)
  let d := fun u : ℂ=> (Real.log ‖deriv o.f 0‖:ℂ)+((w:ℂ)+(π:ℂ)/2)*Complex.I-2*Complex.log (1-u/star z)
  have hg : DifferentiableOn ℂ g (ball 0 (3*R)) ∧ g 0=(o.a.w:ℂ)*Complex.I ∧
      ∀ u∈ball (0:ℂ) (3*R),Complex.exp (g u)=o.f u := by
    refine ⟨?_,?_,?_⟩
    · intro u hu
      exact (((differentiableAt_const _).add (hA u hu)).sub (hB u hu)).differentiableWithinAt
    · show (w : ℂ) * Complex.I + Complex.log (1 - 0 / z) - Complex.log (1 - 0 / star z) =
        (w : ℂ) * Complex.I
      simp
    · intro u hu
      dsimp only [g,o]
      show _ = Complex.exp (w * Complex.I) * star z / z * (u - z) / (u - star z)
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (hne _ (hz1 u hu)),
        Complex.exp_log (hne _ (hz2 u hu))]
      have h1 := hden u hu
      have key : (1 - u / z) / (1 - u / star z) = star z / z * (u - z) / (u - star z) := by
        rw [div_eq_div_iff (hne _ (hz2 u hu)) h1]
        field_simp
        ring
      rw [mul_div_assoc, key]
      ring
  have hd : DifferentiableOn ℂ d (ball 0 (3*R)) ∧ d 0=(Real.log ‖deriv o.f 0‖:ℂ)+
      ((o.a.w:ℂ)+(π:ℂ)/2)*Complex.I ∧ ∀ u∈ball (0:ℂ) (3*R),Complex.exp (d u)=deriv o.f u := by
    refine ⟨?_,?_,?_⟩
    · intro u hu
      exact ((differentiableAt_const _).sub ((hB u hu).const_mul 2)).differentiableWithinAt
    · show _ - 2 * Complex.log (1 - 0 / star z) = ((Real.log ‖deriv (before w v ρ z R x).f 0‖ : ℝ) : ℂ) +
        ((w : ℂ) + (π : ℂ) / 2) * Complex.I
      simp
    · intro u hu
      dsimp only [d,o]
      rw [(hasDerivAt_f w v ρ z R x (hden u hu)).deriv, Complex.exp_sub, Complex.exp_add,
        show (2 : ℂ) * Complex.log (1 - u / star z) = ((2 : ℕ) : ℂ) * Complex.log (1 - u / star z) by
          norm_num,
        Complex.exp_nat_mul, Complex.exp_log (hne _ (hz2 u hu)), hnorm, ← Complex.ofReal_exp,
        Real.exp_log ht, add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      have h1 := hden u hu
      have h2 := hne _ (hz2 u hu)
      rw [← hf0, div_div, ← mul_pow,
        show (0 - star z) * (1 - u / star z) = u - star z by field_simp; ring]
  have h0 : (0:ℂ)∈ball 0 (3*R) := mem_ball_self (by positivity)
  refine ⟨?_,?_⟩
  · exact logAt_unique (convex_ball _ _).isPreconnected h0 hg
  · exact logAt_unique (convex_ball _ _).isPreconnected h0 hd

end IGBlueprint.Lib.N28_2
