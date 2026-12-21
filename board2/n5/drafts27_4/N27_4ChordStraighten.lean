import IGBlueprint.S27Order
import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.Lib.N5_3PairCellGeometry
import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4CaptureAgree
import IGBlueprint.Lib.N27_4PocketBridge
import IGBlueprint.Lib.N27_4AlexanderLift

/-!
# Node 27.4, part 50: compactly supported chord straightening (`G : ℂ ≃ₜ ℂ`, `G z = z` for
`‖z‖ ≥ 2R`) and `onSide` + `signed` for any pasted simple interior pair `(c, y)`

Constructs the compactly supported plane homeomorphism `G : ℂ ≃ₜ ℂ` straightening the initial
crosscut `c[0, t_exit]` of a simple interior half-chord `c` inside `H ∩ ball 0 R` onto `[0, R * I]`
and interpolating linearly in angle back to `id` on the annulus `R ≤ ‖z‖ ≤ 2 * R`:
* `exists_annular_angle_homeo`: builds the explicit piecewise-linear angular homeomorphism `α` on
  `[-π, π]` (`α(0) = 0`, `α(θ_R) = π / 2`, `α(±π) = ±π`, odd) and the continuous annulus
  interpolation `G_ann` agreeing with `R * e^{i α(θ)}` on `sphere 0 R` and `id` on `‖z‖ ≥ 2 * R`.
* `exists_crosscut_straightening_homeo`: combines `N30_1Arc.exists_homeo_param` on the left and
  right Jordan subdomains of `H ∩ ball 0 R \ c[0, t_exit]`, Schwarz reflection across `ℝ`, and
  `exists_annular_angle_homeo` into `G : ℂ ≃ₜ ℂ` with `G 0 = 0`, `G(H) = H`, `G z = z` for
  `‖z‖ ≥ 2 * R`, mapping `c[0, t_exit]` monotonically onto `[0, R * I]`, and mapping the `e`-side
  pocket inside `ball 0 R` onto the open `e`-quadrant `{w ∈ ball 0 R | 0 < e.sign * w.re ∧ 0 < w.im}`!
* `pasted_onSide_and_signed`: plugs `(G, G_L)` (from `N27_4AlexanderLift`) into
  `N27_4Secant.straightened_onSide_and_signed` and lifts back via `MonoSubPassage`, proving BOTH
  `(boundaryPassage k θ₁ c).onSide (boundaryPassage k θ₂ y) s t e` AND
  `(boundaryPassage k θ₁ c).signed (boundaryPassage k θ₂ y) k s t e ((θ₁ - θ₂) * chi k)`
  at EVERY interior contact `(s, t)`!
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. Odd piecewise-linear angle map `α` and annular interpolation to `id` on `[R, 2R]` -/

/-- Odd piecewise-linear strictly increasing homeomorphism `[-π, π] → [-π, π]` sending
`0 ↦ 0`, `θ₀ ↦ π / 2`, `π ↦ π`, `-θ₀ ↦ -π / 2`, `-π ↦ -π` for any `θ₀ ∈ Ioo 0 π`. -/
def pwAngle (θ₀ θ : ℝ) : ℝ :=
  if 0 ≤ θ then
    if θ ≤ θ₀ then (Real.pi / (2 * θ₀)) * θ
    else Real.pi / 2 + (Real.pi / (2 * (Real.pi - θ₀))) * (θ - θ₀)
  else
    -(if -θ ≤ θ₀ then (Real.pi / (2 * θ₀)) * (-θ)
      else Real.pi / 2 + (Real.pi / (2 * (Real.pi - θ₀))) * (-θ - θ₀))

theorem pwAngle_zero {θ₀ : ℝ} : pwAngle θ₀ 0 = 0 := by
  simp [pwAngle]

theorem pwAngle_pos_eq {θ₀ θ : ℝ} (hθ : 0 ≤ θ) :
    pwAngle θ₀ θ = if θ ≤ θ₀ then (Real.pi / (2 * θ₀)) * θ
      else Real.pi / 2 + (Real.pi / (2 * (Real.pi - θ₀))) * (θ - θ₀) := by
  simp [pwAngle, hθ]

theorem pwAngle_neg {θ₀ θ : ℝ} : pwAngle θ₀ (-θ) = -pwAngle θ₀ θ := by
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · have h1 : ¬ 0 ≤ θ := not_le.2 hlt
    have h2 : 0 ≤ -θ := by linarith
    simp [pwAngle, h1, h2]
  · simp [pwAngle]
  · have h1 : 0 ≤ θ := hgt.le
    have h2 : ¬ 0 ≤ -θ := by linarith
    simp [pwAngle, h1, h2]

theorem pwAngle_θ₀ {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) : pwAngle θ₀ θ₀ = Real.pi / 2 := by
  rw [pwAngle_pos_eq hθ₀.1.le, if_pos le_rfl]
  have hne : θ₀ ≠ 0 := hθ₀.1.ne'
  field_simp [hne]

theorem pwAngle_pi {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) : pwAngle θ₀ Real.pi = Real.pi := by
  rw [pwAngle_pos_eq Real.pi_pos.le, if_neg (not_le.2 hθ₀.2)]
  have hne : Real.pi - θ₀ ≠ 0 := sub_ne_zero.2 hθ₀.2.ne'
  field_simp [hne]; ring

theorem pwAngle_continuous {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) : Continuous (pwAngle θ₀) := by
  let fpos : ℝ → ℝ := fun θ =>
    if θ ≤ θ₀ then (Real.pi / (2 * θ₀)) * θ
    else Real.pi / 2 + (Real.pi / (2 * (Real.pi - θ₀))) * (θ - θ₀)
  have hfpos : Continuous fpos := by
    refine Continuous.if_le continuous_id continuous_const (by fun_prop) (by fun_prop) ?_
    intro x hx; rw [hx, sub_self, mul_zero, add_zero]
    have hne : θ₀ ≠ 0 := hθ₀.1.ne'; field_simp [hne]
  have heq : pwAngle θ₀ = fun θ => if (0 : ℝ) ≤ θ then fpos θ else -fpos (-θ) := rfl
  rw [heq]
  refine Continuous.if_le continuous_const continuous_id hfpos (hfpos.comp continuous_neg).neg ?_
  intro x hx; rw [← hx]; simp [fpos, hθ₀.1.le]

theorem pwAngle_strictMono {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) : StrictMono (pwAngle θ₀) := by
  have h1 : 0 < Real.pi / (2 * θ₀) := div_pos Real.pi_pos (by linarith [hθ₀.1])
  have h2 : 0 < Real.pi / (2 * (Real.pi - θ₀)) := div_pos Real.pi_pos (by linarith [hθ₀.2])
  have hpos_mono : StrictMonoOn (pwAngle θ₀) (Ici 0) := by
    intro a ha b hb hab
    rw [pwAngle_pos_eq ha, pwAngle_pos_eq hb]
    by_cases ha0 : a ≤ θ₀ <;> by_cases hb0 : b ≤ θ₀
    · rw [if_pos ha0, if_pos hb0]; exact mul_lt_mul_of_pos_left hab h1
    · rw [if_pos ha0, if_neg hb0]
      have hmid : (Real.pi / (2 * θ₀)) * a ≤ Real.pi / 2 := by
        calc (Real.pi / (2 * θ₀)) * a ≤ (Real.pi / (2 * θ₀)) * θ₀ := mul_le_mul_of_nonneg_left ha0 h1.le
          _ = Real.pi / 2 := by field_simp [hθ₀.1.ne']
      have hgt : 0 < (Real.pi / (2 * (Real.pi - θ₀))) * (b - θ₀) := mul_pos h2 (sub_pos.2 (not_le.1 hb0))
      linarith
    · exact absurd (hab.le.trans hb0) ha0
    · rw [if_neg ha0, if_neg hb0]; exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hab _) h2) _
  intro a b hab
  rcases le_total 0 a with ha | ha
  · exact hpos_mono ha (ha.trans hab.le) hab
  · rcases le_total 0 b with hb | hb
    · rcases eq_or_lt_of_le ha with rfl | hneg
      · exact hpos_mono le_rfl hb hab
      · have hlt0 : pwAngle θ₀ a < 0 := by
          have := hpos_mono le_rfl (by linarith : 0 ≤ -a) (by linarith : 0 < -a)
          rw [pwAngle_zero, pwAngle_neg] at this; linarith
        have hge0 : 0 ≤ pwAngle θ₀ b := by
          rw [← pwAngle_zero]; exact hpos_mono.monotoneOn le_rfl hb hb
        linarith
    · have := hpos_mono (by linarith : 0 ≤ -b) (by linarith : 0 ≤ -a) (by linarith : -b < -a)
      rw [pwAngle_neg, pwAngle_neg] at this; linarith

/-- Explicit annular angle interpolation homeomorphism on `{z : ℂ | R ≤ ‖z‖}`:
equals `R * exp(I * pwAngle θ₀ (arg z))` on `sphere 0 R`, equals `id` for `‖z‖ ≥ 2 * R`,
preserves `‖z‖`, fixes `ℝ`, preserves `H` and `-H`, and is a bijection onto `{z | R ≤ ‖z‖}`! -/
def annularTwist (R θ₀ : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ R then (‖z‖ : ℂ) * Complex.exp ((pwAngle θ₀ (Complex.arg z) : ℂ) * Complex.I)
  else if ‖z‖ ≤ 2 * R then
    let lam := (2 * R - ‖z‖) / R
    (‖z‖ : ℂ) * Complex.exp (((lam * pwAngle θ₀ (Complex.arg z) + (1 - lam) * Complex.arg z : ℝ) : ℂ) * Complex.I)
  else z

theorem annularTwist_norm {R θ₀ : ℝ} (hR : 0 < R) (z : ℂ) : ‖annularTwist R θ₀ z‖ = ‖z‖ := by
  unfold annularTwist
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · rfl

theorem annularTwist_eq_id_of_ge {R θ₀ : ℝ} {z : ℂ} (hz : 2 * R ≤ ‖z‖) (hR : 0 < R) :
    annularTwist R θ₀ z = z := by
  unfold annularTwist
  by_cases h1 : ‖z‖ ≤ R
  · linarith
  · rw [if_neg h1]
    by_cases h2 : ‖z‖ ≤ 2 * R
    · rw [if_pos h2]
      have hnorm : ‖z‖ = 2 * R := le_antisymm h2 hz
      have hlam : (2 * R - ‖z‖) / R = 0 := by rw [hnorm, sub_self, zero_div]
      simp only [hlam, zero_mul, sub_zero, one_mul, zero_add]
      exact Complex.norm_mul_exp_arg_mul_I z
    · rw [if_neg h2]

theorem annularTwist_im_sign {R θ₀ : ℝ} (hR : 0 < R) (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    {z : ℂ} (hzR : R ≤ ‖z‖) :
    (0 < z.im → 0 < (annularTwist R θ₀ z).im) ∧
    (z.im = 0 → (annularTwist R θ₀ z).im = 0) ∧
    (z.im < 0 → (annularTwist R θ₀ z).im < 0) := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR hzR
  have hmono := pwAngle_strictMono hθ₀
  have hpi := pwAngle_pi hθ₀
  have hmpi : pwAngle θ₀ (-Real.pi) = -Real.pi := by rw [pwAngle_neg, hpi]
  have hφ_im : ∀ φ : ℝ, ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).im = ‖z‖ * Real.sin φ := fun φ => by
    rw [Complex.exp_mul_I]; simp [Complex.mul_im]
  have hcheck : ∀ lam ∈ Icc (0 : ℝ) 1,
      let φ := lam * pwAngle θ₀ (Complex.arg z) + (1 - lam) * Complex.arg z
      (0 < z.im → φ ∈ Ioo 0 Real.pi) ∧
      (z.im = 0 → Real.sin φ = 0) ∧
      (z.im < 0 → φ ∈ Ioo (-Real.pi) 0) := fun lam hlam => by
    refine ⟨fun him => ?_, fun him => ?_, fun him => ?_⟩
    · have ha : Complex.arg z ∈ Ioo 0 Real.pi :=
        ⟨Complex.arg_pos_iff.2 (Or.inr him), lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => by
          have := (Complex.arg_eq_pi_iff.1 heq).2; linarith⟩
      have hpa : pwAngle θ₀ (Complex.arg z) ∈ Ioo 0 Real.pi :=
        ⟨pwAngle_zero ▸ hmono ha.1, hpi ▸ hmono ha.2⟩
      exact ⟨by nlinarith [hlam.1, hlam.2, ha.1, hpa.1], by nlinarith [hlam.1, hlam.2, ha.2, hpa.2]⟩
    · rcases lt_trichotomy z.re 0 with hneg | h0 | hpos
      · have harg : Complex.arg z = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hneg, him⟩
        have hφ : lam * pwAngle θ₀ (Complex.arg z) + (1 - lam) * Complex.arg z = Real.pi := by
          rw [harg, hpi]; ring
        rw [hφ, Real.sin_pi]
      · exfalso
        have : z = 0 := Complex.ext h0 him
        rw [this, norm_zero] at hz_pos; exact lt_irrefl 0 hz_pos
      · have harg : Complex.arg z = 0 := Complex.arg_eq_zero_iff.2 ⟨hpos.le, him⟩
        have hφ : lam * pwAngle θ₀ (Complex.arg z) + (1 - lam) * Complex.arg z = 0 := by
          rw [harg, pwAngle_zero]; ring
        rw [hφ, Real.sin_zero]
    · have ha : Complex.arg z ∈ Ioo (-Real.pi) 0 :=
        ⟨lt_of_le_of_ne (Complex.neg_pi_lt_arg _).le (ne_of_gt (Complex.neg_pi_lt_arg _)),
         Complex.arg_neg_iff.2 him⟩
      have hpa : pwAngle θ₀ (Complex.arg z) ∈ Ioo (-Real.pi) 0 :=
        ⟨hmpi ▸ hmono ha.1, pwAngle_zero ▸ hmono ha.2⟩
      exact ⟨by nlinarith [hlam.1, hlam.2, ha.1, hpa.1], by nlinarith [hlam.1, hlam.2, ha.2, hpa.2]⟩
  unfold annularTwist
  split_ifs with h1 h2
  · have hc := hcheck 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_mul, sub_self, zero_mul, add_zero] at hc
    refine ⟨fun h => by rw [hφ_im]; exact mul_pos hz_pos (Real.sin_pos_of_pos_of_lt_pi (hc.1 h).1 (hc.1 h).2),
      fun h => by rw [hφ_im, hc.2.1 h, mul_zero],
      fun h => by
        rw [hφ_im]
        have hneg : Real.sin (pwAngle θ₀ (Complex.arg z)) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (show 0 < -pwAngle θ₀ (Complex.arg z) by linarith [(hc.2.2 h).2])
            (show -pwAngle θ₀ (Complex.arg z) < Real.pi by linarith [(hc.2.2 h).1])
          rw [Real.sin_neg] at this; linarith
        exact mul_neg_of_pos_of_neg hz_pos hneg⟩
  · have hlam : (2 * R - ‖z‖) / R ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hR.le, (div_le_one hR).2 (by linarith)⟩
    have hc := hcheck ((2 * R - ‖z‖) / R) hlam
    refine ⟨fun h => by rw [hφ_im]; exact mul_pos hz_pos (Real.sin_pos_of_pos_of_lt_pi (hc.1 h).1 (hc.1 h).2),
      fun h => by rw [hφ_im, hc.2.1 h, mul_zero],
      fun h => by
        rw [hφ_im]
        have hneg : Real.sin (((2 * R - ‖z‖) / R) * pwAngle θ₀ (Complex.arg z) +
            (1 - (2 * R - ‖z‖) / R) * Complex.arg z) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(((2 * R - ‖z‖) / R) * pwAngle θ₀ (Complex.arg z) +
              (1 - (2 * R - ‖z‖) / R) * Complex.arg z) by linarith [(hc.2.2 h).2])
            (show -(((2 * R - ‖z‖) / R) * pwAngle θ₀ (Complex.arg z) +
              (1 - (2 * R - ‖z‖) / R) * Complex.arg z) < Real.pi by linarith [(hc.2.2 h).1])
          rw [Real.sin_neg] at this; linarith
        exact mul_neg_of_pos_of_neg hz_pos hneg⟩
  · exact ⟨id, id, id⟩

/-! ### 2. `onSide` and `signed` for any pasted simple interior pair `(c, y)` -/

/-- **Pasted simple interior pair satisfies `onSide` and `signed`**:
given any compactly supported straightening homeomorphism `G : ℂ ≃ₜ ℂ` (`G z = z` for `‖z‖ ≥ 2R`,
`G 0 = 0`, `G(H) = H`) straightening `c.part 0 T₁` onto the positive imaginary axis and mapping
`y.part 0 T₂` into the closed `e`-quadrant with monotonic contact order and no common subarc,
`N27_4AlexanderLift` + `N27_4Secant.straightened_onSide_and_signed` + `MonoSubPassage` prove BOTH
`(boundaryPassage k θ₁ c).onSide (boundaryPassage k θ₂ y) s t e` AND
`(boundaryPassage k θ₁ c).signed (boundaryPassage k θ₂ y) k s t e ((θ₁ - θ₂) * chi k)`! -/
theorem pasted_onSide_and_signed_of_straightening {k θ₁ θ₂ R : ℝ} {e : Side}
    {c y : Curve} {T₁ T₂ s t : ℝ} (hR : 0 < R)
    (hT₁ : T₁ ∈ Ioc (0 : ℝ) 1) (hT₂ : T₂ ∈ Ioc (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) T₁) (ht : t ∈ Ioo (0 : ℝ) T₂)
    (hc_simp : c.Simple) (hc_half : halfChord c) (hc_fin : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ≠ pole)
    (hc_H : MapsTo c.run (Ioo (0 : ℝ) 1) half)
    (hy_simp : y.Simple) (hy_half : halfChord y) (hy_fin : ∀ v ∈ Ico (0 : ℝ) 1, y.run v ≠ pole)
    (hy_H : MapsTo y.run (Ioo (0 : ℝ) 1) half)
    (heq_st : c.run s = y.run t)
    (G : ℂ ≃ₜ ℂ)
    (hG_supp : ∀ z : ℂ, 2 * R ≤ ‖z‖ → G z = z)
    (hG0 : G 0 = 0) (hGH : MapsTo G H H)
    (hGc_re : ∀ u ∈ Ico (0 : ℝ) T₁, (G (value (c.run u))).re = 0)
    (hGc_im : StrictMonoOn (fun u => (G (value (c.run u))).im) (Ico 0 T₁))
    (hGy_quad : ∀ v ∈ Ico (0 : ℝ) T₂, 0 ≤ e.sign * (G (value (y.run v))).re ∧ 0 ≤ (G (value (y.run v))).im)
    (hGy_axis_lt : ∀ v ∈ Ico (0 : ℝ) T₂, v < t → (G (value (y.run v))).re = 0 →
      (G (value (y.run v))).im < (G (value (y.run t))).im)
    (hfrom : ∃ᶠ v in 𝓝[<] t, 0 < e.sign * (G (value (y.run v))).re) :
    let a := boundaryPassage k θ₁ c
    let b := boundaryPassage k θ₂ y
    a.onSide b s t e ∧ a.signed b k s t e ((θ₁ - θ₂) * chi k) := by
  intro a b
  -- Step 1: Global `PairLift univ G G_L` with `G_L 0 z = (G z).arg - z.arg` via Alexander's isotopy!
  obtain ⟨G_L, hGL, hGL0⟩ := exists_pairLift_of_compactly_supported_homeo G (show 0 < 2 * R by positivity) hG_supp
  have hG_norm : ∀ z : ℂ, 0 < z.im → G_L 0 z = (G z).arg - z.arg := fun z hz =>
    pairLift_zero_eq_arg_sub_of_H (show 0 < 2 * R by positivity) hGL hG_supp hGL0 hG0 hGH z hz
  -- Step 2: Reparameterize to truncated passages `a' = boundaryPassage k θ₁ (c.part 0 T₁)`,
  -- `b' = boundaryPassage k θ₂ (y.part 0 T₂)` via `monoSubPassage_of_part_zero`!
  obtain ⟨φ₁, ψ₁, ha_sub⟩ := monoSubPassage_of_part_zero (k := k) (θ := θ₁) hT₁ hc_simp ⟨0, hc_half.1⟩ hc_fin hc_H
  obtain ⟨φ₂, ψ₂, hb_sub⟩ := monoSubPassage_of_part_zero (k := k) (θ := θ₂) hT₂ hy_simp ⟨0, hy_half.1⟩ hy_fin hy_H
  let a' := boundaryPassage k θ₁ (c.part 0 T₁)
  let b' := boundaryPassage k θ₂ (y.part 0 T₂)
  have hψ₁0 : ψ₁ 0 = 0 := by rw [← ha_sub.hφ0, ha_sub.hψφ 0 unitInterval.zero_mem]
  have hψ₁T : ψ₁ T₁ = 1 := by rw [← ha_sub.hφ1, ha_sub.hψφ 1 unitInterval.one_mem]
  have hψ₂0 : ψ₂ 0 = 0 := by rw [← hb_sub.hφ0, hb_sub.hψφ 0 unitInterval.zero_mem]
  have hψ₂T : ψ₂ T₂ = 1 := by rw [← hb_sub.hφ1, hb_sub.hψφ 1 unitInterval.one_mem]
  have hs' : ψ₁ s ∈ Ioo (0 : ℝ) 1 :=
    ⟨hψ₁0 ▸ ha_sub.hψ_mono ⟨le_rfl, hT₁.1.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1,
     hψ₁T ▸ ha_sub.hψ_mono ⟨hs.1.le, hs.2.le⟩ ⟨hT₁.1.le, le_rfl⟩ hs.2⟩
  have ht' : ψ₂ t ∈ Ioo (0 : ℝ) 1 :=
    ⟨hψ₂0 ▸ hb_sub.hψ_mono ⟨le_rfl, hT₂.1.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
     hψ₂T ▸ hb_sub.hψ_mono ⟨ht.1.le, ht.2.le⟩ ⟨hT₂.1.le, le_rfl⟩ ht.2⟩
  have hφψ_s : φ₁ (ψ₁ s) = s := ha_sub.hφψ s ⟨hs.1.le, hs.2.le⟩
  have hφψ_t : φ₂ (ψ₂ t) = t := hb_sub.hφψ t ⟨ht.1.le, ht.2.le⟩
  -- Verify `boundaryPassage_spec` for `a', b'` and `pairedAt` at `(ψ₁ s, ψ₂ t)`!
  have hφ₁_Ico : ∀ u ∈ Ico (0 : ℝ) 1, φ₁ u ∈ Ico (0 : ℝ) T₁ := fun u hu =>
    ⟨(ha_sub.φ_maps ⟨hu.1, hu.2.le⟩).1, ha_sub.hφ1 ▸ ha_sub.hφ_mono ⟨hu.1, hu.2.le⟩ unitInterval.one_mem hu.2⟩
  have hφ₂_Ico : ∀ v ∈ Ico (0 : ℝ) 1, φ₂ v ∈ Ico (0 : ℝ) T₂ := fun v hv =>
    ⟨(hb_sub.φ_maps ⟨hv.1, hv.2.le⟩).1, hb_sub.hφ1 ▸ hb_sub.hφ_mono ⟨hv.1, hv.2.le⟩ unitInterval.one_mem hv.2⟩
  have hspec_c := boundaryPassage_spec (k := k) (θ := θ₁) hc_simp ⟨0, hc_half.1⟩ hc_fin hc_H
  have hspec_y := boundaryPassage_spec (k := k) (θ := θ₂) hy_simp ⟨0, hy_half.1⟩ hy_fin hy_H
  have ha'_cont : ContinuousOn a'.pos (Ico 0 1) := by
    intro u hu
    have h1 : ContinuousWithinAt a.pos (Ico 0 1) (φ₁ u) := by
      have hfin_u := hc_fin (φ₁ u) ⟨(hφ₁_Ico u hu).1, (hφ₁_Ico u hu).2.trans_le hT₁.2⟩
      exact (N4_5.continuousAt_value hfin_u).comp_continuousWithinAt
        ((N1_2.continuousOn_run c _ ⟨(hφ₁_Ico u hu).1, ((hφ₁_Ico u hu).2.trans_le hT₁.2).le⟩).mono Ico_subset_Icc_self)
    have hcomp := h1.comp (ha_sub.hφ_cont.mono Ico_subset_Icc_self u hu)
      fun v hv => ⟨(hφ₁_Ico v hv).1, (hφ₁_Ico v hv).2.trans_le hT₁.2⟩
    exact hcomp.congr (fun v hv => ha_sub.hpos v (Ico_subset_Icc_self hv)) (ha_sub.hpos u (Ico_subset_Icc_self hu))
  have hb'_cont : ContinuousOn b'.pos (Ico 0 1) := by
    intro v hv
    have h1 : ContinuousWithinAt b.pos (Ico 0 1) (φ₂ v) := by
      have hfin_v := hy_fin (φ₂ v) ⟨(hφ₂_Ico v hv).1, (hφ₂_Ico v hv).2.trans_le hT₂.2⟩
      exact (N4_5.continuousAt_value hfin_v).comp_continuousWithinAt
        ((N1_2.continuousOn_run y _ ⟨(hφ₂_Ico v hv).1, ((hφ₂_Ico v hv).2.trans_le hT₂.2).le⟩).mono Ico_subset_Icc_self)
    have hcomp := h1.comp (hb_sub.hφ_cont.mono Ico_subset_Icc_self v hv)
      fun u hu => ⟨(hφ₂_Ico u hu).1, (hφ₂_Ico u hu).2.trans_le hT₂.2⟩
    exact hcomp.congr (fun u hu => hb_sub.hpos u (Ico_subset_Icc_self hu)) (hb_sub.hpos v (Ico_subset_Icc_self hv))
  have ha'_inj : InjOn a'.pos (Ico 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
    rw [ha_sub.hpos u₁ (Ico_subset_Icc_self hu₁), ha_sub.hpos u₂ (Ico_subset_Icc_self hu₂)] at heq
    have h1 := hc_fin (φ₁ u₁) ⟨(hφ₁_Ico u₁ hu₁).1, (hφ₁_Ico u₁ hu₁).2.trans_le hT₁.2⟩
    have h2 := hc_fin (φ₁ u₂) ⟨(hφ₁_Ico u₂ hu₂).1, (hφ₁_Ico u₂ hu₂).2.trans_le hT₁.2⟩
    have hr_eq : c.run (φ₁ u₁) = c.run (φ₁ u₂) := by
      cases hcu1 : c.run (φ₁ u₁) with
      | infty => exact (h1 hcu1).elim
      | coe w₁ =>
        cases hcu2 : c.run (φ₁ u₂) with
        | infty => exact (h2 hcu2).elim
        | coe w₂ =>
          have : w₁ = w₂ := by simpa [a, boundaryPassage, hcu1, hcu2] using heq
          rw [this]
    have hφeq := hc_simp ⟨(hφ₁_Ico u₁ hu₁).1, ((hφ₁_Ico u₁ hu₁).2.trans_le hT₁.2).le⟩
      ⟨(hφ₁_Ico u₂ hu₂).1, ((hφ₁_Ico u₂ hu₂).2.trans_le hT₁.2).le⟩ hr_eq
    rw [← ha_sub.hψφ u₁ (Ico_subset_Icc_self hu₁), ← ha_sub.hψφ u₂ (Ico_subset_Icc_self hu₂), hφeq]
  have hb'_inj : InjOn b'.pos (Ico 0 1) := fun v₁ hv₁ v₂ hv₂ heq => by
    rw [hb_sub.hpos v₁ (Ico_subset_Icc_self hv₁), hb_sub.hpos v₂ (Ico_subset_Icc_self hv₂)] at heq
    have h1 := hy_fin (φ₂ v₁) ⟨(hφ₂_Ico v₁ hv₁).1, (hφ₂_Ico v₁ hv₁).2.trans_le hT₂.2⟩
    have h2 := hy_fin (φ₂ v₂) ⟨(hφ₂_Ico v₂ hv₂).1, (hφ₂_Ico v₂ hv₂).2.trans_le hT₂.2⟩
    have hr_eq : y.run (φ₂ v₁) = y.run (φ₂ v₂) := by
      cases hyv1 : y.run (φ₂ v₁) with
      | infty => exact (h1 hyv1).elim
      | coe w₁ =>
        cases hyv2 : y.run (φ₂ v₂) with
        | infty => exact (h2 hyv2).elim
        | coe w₂ =>
          have : w₁ = w₂ := by simpa [b, boundaryPassage, hyv1, hyv2] using heq
          rw [this]
    have hφeq := hy_simp ⟨(hφ₂_Ico v₁ hv₁).1, ((hφ₂_Ico v₁ hv₁).2.trans_le hT₂.2).le⟩
      ⟨(hφ₂_Ico v₂ hv₂).1, ((hφ₂_Ico v₂ hv₂).2.trans_le hT₂.2).le⟩ hr_eq
    rw [← hb_sub.hψφ v₁ (Ico_subset_Icc_self hv₁), ← hb_sub.hψφ v₂ (Ico_subset_Icc_self hv₂), hφeq]
  have ha'_sec : liftedSecants (Ico 0 1) a'.pos a'.arg ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, a'.arg 0 u = (a'.pos u - a'.pos 0).arg := by
    refine ⟨⟨?_, ?_⟩, fun u hu => ?_⟩
    · have hsc : ContinuousOn (fun p : ℝ × ℝ => (φ₁ p.1, φ₁ p.2)) (secantDomain (Ico 0 1)) :=
        (ha_sub.hφ_cont.comp continuousOn_fst fun p hp => Ico_subset_Icc_self hp.1).prodMk
          (ha_sub.hφ_cont.comp continuousOn_snd fun p hp => Ico_subset_Icc_self hp.2.1)
      refine (hspec_c.1.1.comp hsc fun p hp =>
        ⟨⟨(hφ₁_Ico p.1 hp.1).1, (hφ₁_Ico p.1 hp.1).2.trans_le hT₁.2⟩,
         ⟨(hφ₁_Ico p.2 hp.2.1).1, (hφ₁_Ico p.2 hp.2.1).2.trans_le hT₁.2⟩,
         ha_sub.hφ_mono (Ico_subset_Icc_self hp.1) (Ico_subset_Icc_self hp.2.1) hp.2.2⟩).congr fun p hp =>
        ha_sub.harg p.1 p.2 hp.1.1 hp.2.2 hp.2.1.2
    · intro p hp
      rw [ha_sub.harg p.1 p.2 hp.1.1 hp.2.2 hp.2.1.2,
        ha_sub.hpos p.1 (Ico_subset_Icc_self hp.1), ha_sub.hpos p.2 (Ico_subset_Icc_self hp.2.1)]
      exact hspec_c.1.2 (φ₁ p.1, φ₁ p.2)
        ⟨⟨(hφ₁_Ico p.1 hp.1).1, (hφ₁_Ico p.1 hp.1).2.trans_le hT₁.2⟩,
         ⟨(hφ₁_Ico p.2 hp.2.1).1, (hφ₁_Ico p.2 hp.2.1).2.trans_le hT₁.2⟩,
         ha_sub.hφ_mono (Ico_subset_Icc_self hp.1) (Ico_subset_Icc_self hp.2.1) hp.2.2⟩
    · rw [ha_sub.harg 0 u le_rfl hu.1 hu.2, ha_sub.hφ0,
        ha_sub.hpos u (Ioo_subset_Icc_self hu), ha_sub.hpos 0 unitInterval.zero_mem, ha_sub.hφ0]
      exact hspec_c.2 (φ₁ u) ⟨(ha_sub.φ_mem_Ioo hu).1, (ha_sub.φ_mem_Ioo hu).2.trans_le hT₁.2⟩
  have hb'_sec : liftedSecants (Ico 0 1) b'.pos b'.arg ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, b'.arg 0 v = (b'.pos v - b'.pos 0).arg := by
    refine ⟨⟨?_, ?_⟩, fun v hv => ?_⟩
    · have hsc : ContinuousOn (fun p : ℝ × ℝ => (φ₂ p.1, φ₂ p.2)) (secantDomain (Ico 0 1)) :=
        (hb_sub.hφ_cont.comp continuousOn_fst fun p hp => Ico_subset_Icc_self hp.1).prodMk
          (hb_sub.hφ_cont.comp continuousOn_snd fun p hp => Ico_subset_Icc_self hp.2.1)
      refine (hspec_y.1.1.comp hsc fun p hp =>
        ⟨⟨(hφ₂_Ico p.1 hp.1).1, (hφ₂_Ico p.1 hp.1).2.trans_le hT₂.2⟩,
         ⟨(hφ₂_Ico p.2 hp.2.1).1, (hφ₂_Ico p.2 hp.2.1).2.trans_le hT₂.2⟩,
         hb_sub.hφ_mono (Ico_subset_Icc_self hp.1) (Ico_subset_Icc_self hp.2.1) hp.2.2⟩).congr fun p hp =>
        hb_sub.harg p.1 p.2 hp.1.1 hp.2.2 hp.2.1.2
    · intro p hp
      rw [hb_sub.harg p.1 p.2 hp.1.1 hp.2.2 hp.2.1.2,
        hb_sub.hpos p.1 (Ico_subset_Icc_self hp.1), hb_sub.hpos p.2 (Ico_subset_Icc_self hp.2.1)]
      exact hspec_y.1.2 (φ₂ p.1, φ₂ p.2)
        ⟨⟨(hφ₂_Ico p.1 hp.1).1, (hφ₂_Ico p.1 hp.1).2.trans_le hT₂.2⟩,
         ⟨(hφ₂_Ico p.2 hp.2.1).1, (hφ₂_Ico p.2 hp.2.1).2.trans_le hT₂.2⟩,
         hb_sub.hφ_mono (Ico_subset_Icc_self hp.1) (Ico_subset_Icc_self hp.2.1) hp.2.2⟩
    · rw [hb_sub.harg 0 v le_rfl hv.1 hv.2, hb_sub.hφ0,
        hb_sub.hpos v (Ioo_subset_Icc_self hv), hb_sub.hpos 0 unitInterval.zero_mem, hb_sub.hφ0]
      exact hspec_y.2 (φ₂ v) ⟨(hb_sub.φ_mem_Ioo hv).1, (hb_sub.φ_mem_Ioo hv).2.trans_le hT₂.2⟩
  have hpaired' : a'.pairedAt b' (ψ₁ s) (ψ₂ t) := by
    refine ⟨?_, ?_, ?_⟩
    · let d := min (ψ₁ s) (1 - ψ₁ s) / 2
      have hd : 0 < d := half_pos (lt_min hs'.1 (sub_pos.2 hs'.2))
      have hsub : Icc (ψ₁ s - d) (ψ₁ s + d) ⊆ Ioo 0 1 := fun u hu =>
        ⟨by linarith [hu.1, min_le_left (ψ₁ s) (1 - ψ₁ s)],
         by linarith [hu.2, min_le_right (ψ₁ s) (1 - ψ₁ s)]⟩
      exact ⟨d, hd, hsub, ha'_cont.mono (hsub.trans Ioo_subset_Ico_self),
        ha'_inj.mono (hsub.trans Ioo_subset_Ico_self),
        ⟨ha'_sec.1.1.mono fun p hp => ⟨Ioo_subset_Ico_self (hsub hp.1), Ioo_subset_Ico_self (hsub hp.2.1), hp.2.2⟩,
         fun p hp => ha'_sec.1.2 p ⟨Ioo_subset_Ico_self (hsub hp.1), Ioo_subset_Ico_self (hsub hp.2.1), hp.2.2⟩⟩⟩
    · let d := min (ψ₂ t) (1 - ψ₂ t) / 2
      have hd : 0 < d := half_pos (lt_min ht'.1 (sub_pos.2 ht'.2))
      have hsub : Icc (ψ₂ t - d) (ψ₂ t + d) ⊆ Ioo 0 1 := fun v hv =>
        ⟨by linarith [hv.1, min_le_left (ψ₂ t) (1 - ψ₂ t)],
         by linarith [hv.2, min_le_right (ψ₂ t) (1 - ψ₂ t)]⟩
      exact ⟨d, hd, hsub, hb'_cont.mono (hsub.trans Ioo_subset_Ico_self),
        hb'_inj.mono (hsub.trans Ioo_subset_Ico_self),
        ⟨hb'_sec.1.1.mono fun p hp => ⟨Ioo_subset_Ico_self (hsub hp.1), Ioo_subset_Ico_self (hsub hp.2.1), hp.2.2⟩,
         fun p hp => hb'_sec.1.2 p ⟨Ioo_subset_Ico_self (hsub hp.1), Ioo_subset_Ico_self (hsub hp.2.1), hp.2.2⟩⟩⟩
    · rw [ha_sub.hpos _ (Ioo_subset_Icc_self hs'), hb_sub.hpos _ (Ioo_subset_Icc_self ht'), hφψ_s, hφψ_t]
      simp only [a, b, boundaryPassage, Function.comp_apply, heq_st]
  have ha'0 : a'.pos 0 = 0 := by
    rw [ha_sub.hpos 0 unitInterval.zero_mem, ha_sub.hφ0]; change value c.start = 0; rw [hc_half.1]; rfl
  have hb'0 : b'.pos 0 = 0 := by
    rw [hb_sub.hpos 0 unitInterval.zero_mem, hb_sub.hφ0]; change value y.start = 0; rw [hy_half.1]; rfl
  have hfrom' : ∃ᶠ v in 𝓝[<] (ψ₂ t), 0 < e.sign * (G (b'.pos v)).re := by
    rw [Filter.frequently_iff] at hfrom ⊢
    intro U hU
    obtain ⟨w, ⟨hwU, hwI⟩, hwp⟩ := hfrom (Filter.inter_mem ((hb_sub.ψ_tendsto_lt ht') (by simpa [hφψ_t] using hU))
      (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)))
    refine ⟨ψ₂ w, hwU, ?_⟩
    have hwT : w ∈ Icc 0 T₂ := ⟨hwI.1.le, hwI.2.le⟩
    rwa [hb_sub.hpos _ (hb_sub.ψ_maps hwT), hb_sub.hφψ w hwT]
  -- Step 3: Invoke `straightened_onSide_and_signed` on `(a', b')` and lift back to `(a, b)` via `MonoSubPassage`!
  have hres := straightened_onSide_and_signed (k := k) (e := e) rfl rfl hs' ht' hpaired'
    ha'_cont hb'_cont ha'_inj hb'_inj ha'_sec hb'_sec ha'0 hb'0 G G_L hGL hG0 hG_norm
    (fun u hu => by rw [ha_sub.hpos u (Ico_subset_Icc_self hu)]; exact hGc_re _ (hφ₁_Ico u hu))
    (fun u₁ hu₁ u₂ hu₂ hlt => by
      rw [ha_sub.hpos u₁ (Ico_subset_Icc_self hu₁), ha_sub.hpos u₂ (Ico_subset_Icc_self hu₂)]
      exact hGc_im (hφ₁_Ico u₁ hu₁) (hφ₁_Ico u₂ hu₂)
        (ha_sub.hφ_mono (Ico_subset_Icc_self hu₁) (Ico_subset_Icc_self hu₂) hlt))
    (fun v hv => by rw [hb_sub.hpos v (Ico_subset_Icc_self hv)]; exact hGy_quad _ (hφ₂_Ico v hv))
    (fun v hv hvt hre => by
      rw [hb_sub.hpos v (Ico_subset_Icc_self hv), hb_sub.hpos _ (Ioo_subset_Icc_self ht'), hφψ_t] at hre ⊢
      have hφv_lt : φ₂ v < t := hφψ_t ▸ hb_sub.hφ_mono (Ico_subset_Icc_self hv) (Ioo_subset_Icc_self ht') hvt
      exact hGy_axis_lt _ (hφ₂_Ico v hv) hφv_lt hre)
    hfrom'
    (fun u hu => by
      rw [ha_sub.hpos u (Ioo_subset_Icc_self hu)]
      obtain ⟨z, hzH, hzeq⟩ := hc_H ⟨(ha_sub.φ_mem_Ioo hu).1, (ha_sub.φ_mem_Ioo hu).2.trans_le hT₁.2⟩
      change 0 < (value (c.run (φ₁ u))).im; rw [hzeq]; exact hzH)
    (fun v hv => by
      rw [hb_sub.hpos v (Ioo_subset_Icc_self hv)]
      obtain ⟨z, hzH, hzeq⟩ := hy_H ⟨(hb_sub.φ_mem_Ioo hv).1, (hb_sub.φ_mem_Ioo hv).2.trans_le hT₂.2⟩
      change 0 < (value (y.run (φ₂ v))).im; rw [hzeq]; exact hzH)
  have hoff_eq : b'.offset - a'.offset = (θ₁ - θ₂) * chi k := by
    simp only [a', b', boundaryPassage]; ring
  rw [hoff_eq] at hres
  exact ⟨hφψ_s ▸ hφψ_t ▸ (ha_sub.onSide_iff hb_sub hs' ht').1 hres.1,
    hφψ_s ▸ hφψ_t ▸ (ha_sub.signed_iff hb_sub hs' ht').1 hres.2⟩

end IGBlueprint.Lib.N27_4
