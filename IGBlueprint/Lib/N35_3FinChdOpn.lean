import IGBlueprint.Lib.N35_3FinChdDefs

/-!
# Node 35.3: the opening of the circle word of `v` with the pole at `e`

`pt35 e v = e v / (e - v)` is the point over `v`. The chart of the opening is the chart of `v` after
`y ↦ e y / (e + y)`; its marks are the images of the marks of the word and `-e`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

/-- The point over `v`. -/
def pt35 (e : ℝ) (v : ℂ) : ℂ := (e:ℂ)*v/(e-v)

/-- The opening of the circle word of `v` with the pole at `e`. -/
def opn35 (K : ℝ) (w : Word) (v : ℂ) (e R x : ℝ) : Opening := ⟨w.circular K v, pt35 e v, R, x⟩

theorem cis_two_arg35 {z : ℂ} (hz : z ≠ 0) : cis (2*z.arg) = z/star z := by
  have h1 : (‖z‖:ℂ) * cis z.arg = z := Complex.norm_mul_exp_arg_mul_I z
  have h2 : star z = (‖z‖:ℂ) * star (cis z.arg) := by
    conv_lhs => rw [← h1]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have h3 : cis z.arg * star (cis z.arg) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]; norm_num
  have h4 : star z ≠ 0 := star_ne_zero.2 hz
  have h5 : cis (2*z.arg) = cis z.arg * cis z.arg := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [eq_div_iff h4, h5, h2]
  calc cis z.arg * cis z.arg * ((‖z‖:ℂ) * star (cis z.arg))
      = (‖z‖:ℂ) * cis z.arg * (cis z.arg * star (cis z.arg)) := by ring
    _ = z := by rw [h3, mul_one, h1]

theorem ofReal_sub_ne35 {v : ℂ} (hv : v ∈ H) (x : ℝ) : (x:ℂ) - v ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : 0 < v.im := hv
  simp at h1
  exact h2.ne' h1

theorem ofReal_sub_star_ne35 {v : ℂ} (hv : v ∈ H) (x : ℝ) : (x:ℂ) - star v ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : 0 < v.im := hv
  simp at h1
  exact h2.ne' h1

theorem cis_loc35 {v : ℂ} (hv : v ∈ H) (x : ℝ) : cis (loc v x) = halfChart v x := by
  have h1 := ofReal_sub_ne35 hv x
  have h2 := ofReal_sub_star_ne35 hv x
  have h3 : v - x ≠ 0 := fun h => h1 (by rw [← neg_sub, h, neg_zero])
  have h5 : star v - x ≠ 0 := fun h => h2 (by rw [← neg_sub, h, neg_zero])
  have h4 : star (v - (x:ℂ)) = star v - x := by
    rw [star_sub, Complex.star_def, Complex.conj_ofReal]
  unfold loc halfChart
  rw [cis_two_arg35 h3, h4, div_eq_div_iff h5 h2]
  ring

theorem star_pt35 (e : ℝ) (v : ℂ) : star (pt35 e v) = (e:ℂ)*star v/(e-star v) := by
  unfold pt35
  simp only [Complex.star_def, map_div₀, map_mul, map_sub, Complex.conj_ofReal]

variable {K : ℝ} {w : Word} {v : ℂ} {e R x : ℝ}

theorem pole35 (hv : v ∈ H) (he : 0 < e) : (opn35 K w v e R x).poleImage = halfChart v e := by
  have h0 : v ≠ 0 := fun h => by
    have h2 : 0 < v.im := hv
    rw [h] at h2; exact lt_irrefl _ h2
  have h1 := ofReal_sub_ne35 hv e
  have h2 := ofReal_sub_star_ne35 hv e
  have h3 : star v ≠ 0 := star_ne_zero.2 h0
  have h4 : (e:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he.ne'
  have h5 : cis (w.circular K v).w = v/star v := by
    have h : (w.circular K v).w = loc v 0 := rfl
    rw [h, cis_loc35 hv]
    unfold halfChart
    push_cast
    rw [zero_sub, zero_sub, neg_div_neg_eq]
  show cis (w.circular K v).w * star (pt35 e v) / pt35 e v = _
  rw [h5, star_pt35]
  unfold pt35 halfChart
  field_simp

/-- **The chart of the opening.** -/
theorem chart35 (hv : v ∈ H) (he : 0 < e) (hz : 0 < (pt35 e v).im) {y : ℂ} (hy : 0 ≤ y.im)
    (hye : (e:ℂ) + y ≠ 0) : (opn35 K w v e R x).f y = halfChart v (e*y/(e+y)) := by
  have h1 := ofReal_sub_ne35 hv e
  have h2 := ofReal_sub_star_ne35 hv e
  have h3 : y - star (pt35 e v) ≠ 0 := N35_3Zer.sub_conj_ne' hz hy
  show (opn35 K w v e R x).poleImage * (y - pt35 e v)/(y - star (pt35 e v)) = _
  rw [pole35 hv he]
  rw [star_pt35] at h3 ⊢
  have h4 : y*(e - star v) - e*star v ≠ 0 := fun h => h3 (by
    rw [sub_eq_zero, eq_div_iff h2]; linear_combination h)
  have h5 : (e:ℂ)*y - star v*(e+y) ≠ 0 := fun h => h4 (by linear_combination h)
  have e1 : halfChart v (e*y/(e+y)) = (e*y - v*(e+y))/(e*y - star v*(e+y)) := by
    unfold halfChart
    rw [div_sub' hye, div_sub' hye, div_div_div_cancel_right₀ hye]
    ring
  have e2 : y - (e:ℂ)*star v/(e - star v) = (y*(e - star v) - e*star v)/(e - star v) := by
    field_simp
  have e3 : y - pt35 e v = (y*(e - v) - e*v)/(e - v) := by
    unfold pt35
    field_simp
  rw [e1, e2, e3, show (e:ℂ)*y - v*(e+y) = y*(e - v) - e*v by ring,
    show (e:ℂ)*y - star v*(e+y) = y*(e - star v) - e*star v by ring]
  unfold halfChart
  field_simp

theorem chart_pole35 (hv : v ∈ H) (he : 0 < e) :
    (opn35 K w v e R x).f (-(e:ℂ)) = 1 := by
  have h1 := ofReal_sub_ne35 hv e
  have h2 := ofReal_sub_star_ne35 hv e
  have h4 : (e:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he.ne'
  show (opn35 K w v e R x).poleImage * (-(e:ℂ) - pt35 e v)/(-(e:ℂ) - star (pt35 e v)) = _
  rw [pole35 hv he, star_pt35]
  have e2 : -(e:ℂ) - (e:ℂ)*star v/(e - star v) = -(e^2)/(e - star v) := by
    field_simp; ring
  have e3 : -(e:ℂ) - pt35 e v = -(e^2)/(e - v) := by
    unfold pt35; field_simp; ring
  rw [e2, e3]
  unfold halfChart
  field_simp

end IGBlueprint.Lib.N35_3
