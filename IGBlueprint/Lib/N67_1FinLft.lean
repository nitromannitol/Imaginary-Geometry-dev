import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N65_2FinEmb
import IGBlueprint.Lib.N67_1FinGo

/-!
# Node 67.1: the translations of the cover, and lifts of one curve

`tr r`: the translation by `r` of the coordinate `wc = -1/x` of the cover. `cover_tr`: the covers for `u` and for `-1/u` are exchanged by a translation (`gap`).
`lift_rel`: two simple curves of the cover with the same image differ by a deck translation. `lift_eq`: they are equal when they start at the same point off `0`,
`lift_fin`: or when they start at `0` and end at the same point. `lift_tr`: the translated curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N33_1Fin (exchange_pt)
open IGBlueprint.Lib.N59_2Fin (wc ex exchange_eq continuousAt_wc coverDisk_ex continuousAt_coverOut)
open IGBlueprint.Lib.N57_2Fin (wp wc_wp wp_wc wp_ne wp_inj wp_cont wp_zero)

variable {r r' : ℝ} {x y : Sph} {u : ℂ}

/-! ### The translations -/

/-- The translation of the cover. -/
def tr (r : ℝ) : SphereMap := exchange ∘ translate (r : ℂ) ∘ exchange

theorem tr_zero (r : ℝ) : tr r (pt 0) = pt 0 := by
  show exchange (translate _ (exchange (pt 0))) = _
  rw [N59_2Fin.exchange_zero, N59_2Fin.translate_pole, N59_2Fin.exchange_pole]

theorem tr_wp (r : ℝ) (w : ℂ) : tr r (wp w) = wp (w + r) := by
  show exchange (translate _ (exchange (exchange (pt w)))) = _
  rw [N3_2.exchange_exchange]; rfl

theorem tr_of (hx : x ≠ pt 0) : tr r x = wp (wc x + r) := by rw [← tr_wp, wp_wc hx]

theorem tr_ne (hx : x ≠ pt 0) : tr r x ≠ pt 0 := by rw [tr_of hx]; exact wp_ne _

theorem wc_tr (hx : x ≠ pt 0) : wc (tr r x) = wc x + r := by rw [tr_of hx, wc_wp]

theorem tr_cont (r : ℝ) : Continuous (tr r) :=
  N17_2Rev.continuous_exchange.comp ((N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange)

theorem tr_tr (r r' : ℝ) (x : Sph) : tr r (tr r' x) = tr (r' + r) x := by
  by_cases hx : x = pt 0
  · rw [hx, tr_zero, tr_zero, tr_zero]
  · rw [tr_of (tr_ne hx), wc_tr hx, tr_of hx]; push_cast; rw [add_assoc]

theorem tr_id (x : Sph) : tr 0 x = x := by
  by_cases hx : x = pt 0
  · rw [hx, tr_zero]
  · rw [tr_of hx, Complex.ofReal_zero, add_zero, wp_wc hx]

theorem tr_inj (r : ℝ) : Function.Injective (tr r) := fun x y h => by
  have h1 := congrArg (tr (-r)) h
  rwa [tr_tr, tr_tr, add_neg_cancel, tr_id, tr_id] at h1

theorem wc_inj (hx : x ≠ pt 0) (hy : y ≠ pt 0) (h : wc x = wc y) : x = y := by rw [← wp_wc hx, ← wp_wc hy, h]

/-- The translation which exchanges the covers for `u` and for `-1/u`. -/
def gap (u : ℂ) (n : ℤ) : ℝ := 2 * u.arg - 2 * π + 2 * π * n

theorem cis_mul (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem inv_uh {u : ℂ} (hu : u ∈ H) : -u⁻¹ ∈ H := inv_up hu

theorem cis_inv (hu : u ∈ H) : cis (2 * (-u⁻¹).arg) * cis (2 * u.arg) = 1 := by
  have h0 := h_ne hu
  have h1 := N59_2Fin.star_mul_cis u
  have h2 := N59_2Fin.star_mul_cis (-u⁻¹)
  have hs : star u ≠ 0 := star_ne_zero.2 h0
  have e : star (-u⁻¹) = -(star u)⁻¹ := by simp [star_neg, star_inv₀]
  rw [e] at h2
  have h3 : cis (2 * u.arg) = u / star u := by rw [eq_div_iff hs]; exact h1
  have h4 : cis (2 * (-u⁻¹).arg) = star u / u := by
    have : cis (2 * (-u⁻¹).arg) * -(star u)⁻¹ = -u⁻¹ := h2
    field_simp at this ⊢
    linear_combination -this
  rw [h3, h4]; field_simp

/-- **The covers for `u` and for `-1/u`.** -/
theorem cover_tr (hu : u ∈ H) (n : ℤ) (hx : x ≠ pt 0) : coverOut (-u⁻¹) (tr (gap u n) x) = exchange (coverOut u x) := by
  have h0 := h_ne hu
  have hs : star u ≠ 0 := star_ne_zero.2 h0
  have e1 : ex (tr (gap u n) x) = cis (2 * u.arg) * ex x := by
    show Complex.exp (Complex.I * wc (tr _ x)) = _ * Complex.exp (Complex.I * wc x)
    rw [wc_tr hx]
    have : Complex.I * (wc x + (gap u n : ℝ)) = ((2 * u.arg : ℝ) : ℂ) * Complex.I + Complex.I * wc x + ((n - 1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
      unfold gap; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
    rfl
  have e2 : coverDisk (-u⁻¹) (tr (gap u n) x) = pt (ex x) := by
    rw [coverDisk_ex _ (tr_ne hx), e1, ← mul_assoc, cis_inv hu, one_mul]
  show exchange (diskToHalf _ (coverDisk _ _)) = exchange (exchange (diskToHalf _ (coverDisk _ _)))
  rw [e2, coverDisk_ex _ hx]
  congr 1
  have hc : cis (2 * u.arg) = u / star u := by rw [eq_div_iff hs]; exact N59_2Fin.star_mul_cis u
  set E := ex x
  have hsv : star (-u⁻¹) = -(star u)⁻¹ := by simp [star_neg, star_inv₀]
  show (if E = 1 then pole else pt ((-u⁻¹ - E * star (-u⁻¹)) / (1 - E))) =
    exchange (if cis (2 * u.arg) * E = 1 then pole else pt ((u - cis (2 * u.arg) * E * star u) / (1 - cis (2 * u.arg) * E)))
  have e3 : u - cis (2 * u.arg) * E * star u = u * (1 - E) := by linear_combination -E * N59_2Fin.star_mul_cis u
  rw [e3, hsv]
  by_cases h1 : E = 1
  · have h2 : cis (2 * u.arg) * E ≠ 1 := by
      rw [h1, mul_one, hc]
      intro h3
      have h4 : u = star u := by field_simp at h3; exact h3
      have h5 := congrArg Complex.im h4
      have h6 : (0 : ℝ) < u.im := hu
      simp at h5; linarith
    rw [ite_eq_left h1, ite_eq_right h2, h1, sub_self, mul_zero, zero_div, N59_2Fin.exchange_zero]
  · have h1' : 1 - E ≠ 0 := fun h => h1 (by linear_combination -h)
    rw [ite_eq_right h1]
    by_cases h2 : cis (2 * u.arg) * E = 1
    · rw [ite_eq_left h2, N59_2Fin.exchange_pole]
      rw [hc] at h2
      have h3 : E = star u / u := by field_simp at h2 ⊢; linear_combination h2
      congr 1
      rw [h3]; field_simp; simp
    · have h2' : 1 - cis (2 * u.arg) * E ≠ 0 := fun h => h2 (by linear_combination -h)
      rw [ite_eq_right h2, exchange_pt (div_ne_zero (mul_ne_zero h0 h1') h2')]
      congr 1
      rw [hc] at h2' ⊢
      field_simp
      ring

end IGBlueprint.Lib.N67_1Fin
