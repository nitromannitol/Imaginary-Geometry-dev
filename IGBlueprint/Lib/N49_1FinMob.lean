import IGBlueprint.Lib.N49_1FinDefs
import IGBlueprint.Lib.RadialFlow

/-!
# Node 49.1, change of the target: the moving Möbius map

A radial flow `y` of the new target in the old coordinates. `Mb b a` is the automorphism of the disk which moves `a` to zero, `mm b a` is a real
lift of it on the circle. `mob_deriv`: with the angle speed `bb` it carries each flow line of the old radial equation to a line of the
radial equation with the driver `mm b a W`, in a clock of speed `rr`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N49_1Fin

/-- The speed of the new clock and of the angle, as functions of `y * cis (-W)`. -/
def rr (p : ℂ) : ℝ := ((1 - Complex.normSq p) / Complex.normSq (1 - p)) ^ 2
def bb (p : ℂ) : ℝ := -(2 / (1 - p) ^ 2).im

def Mb (b : ℝ) (a z : ℂ) : ℂ := cis b * (z - a) / (1 - conj a * z)
def mm (b : ℝ) (a : ℂ) (x : ℝ) : ℝ := b + x + 2 * (1 - a * cis (-x)).arg

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

theorem cis_ne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

theorem cis_neg (x : ℝ) : cis (-x) = (cis x)⁻¹ := by
  unfold cis; rw [← Complex.exp_neg]; push_cast; ring_nf

theorem conj_cis (x : ℝ) : conj (cis x) = cis (-x) := by
  unfold cis; rw [← Complex.exp_conj]; simp

theorem cis_mul_neg (x : ℝ) : cis x * cis (-x) = 1 := by rw [cis_neg, mul_inv_cancel₀ (cis_ne x)]

theorem ne_one {p : ℂ} (h : ‖p‖ < 1) : 1 - p ≠ 0 := fun e => by
  rw [← sub_eq_zero.1 e, norm_one] at h; exact lt_irrefl _ h

/-- `z / conj z` is the square of the direction of `z`. -/
theorem cis_two_arg {z : ℂ} (hz : z ≠ 0) : cis (2 * z.arg) = z / conj z := by
  have h1 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have h2 : z = ‖z‖ * cis z.arg := (Complex.norm_mul_exp_arg_mul_I z).symm
  have h3 : conj z = ‖z‖ * cis (-z.arg) := by
    conv_lhs => rw [h2]
    rw [map_mul, Complex.conj_ofReal, conj_cis]
  have h4 := cis_ne z.arg
  rw [h3, cis_neg, eq_div_iff (mul_ne_zero h1 (inv_ne_zero h4)), two_mul, cis_add]
  refine Eq.trans ?_ h2.symm
  field_simp

theorem norm_mul_cis {a : ℂ} (ha : ‖a‖ < 1) (x : ℝ) : ‖a * cis x‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact ha

/-- The lift on the circle. -/
theorem cis_mm {a : ℂ} (ha : ‖a‖ < 1) (b x : ℝ) : cis (mm b a x) = Mb b a (cis x) := by
  have h1 : 1 - a * cis (-x) ≠ 0 := ne_one (norm_mul_cis ha _)
  have h2 : conj (1 - a * cis (-x)) = 1 - conj a * cis x := by
    rw [map_sub, map_one, map_mul, conj_cis, neg_neg]
  unfold mm Mb
  rw [cis_add, cis_add, cis_two_arg h1, h2, mul_assoc, mul_div_assoc, ← mul_div_assoc]
  congr 2
  rw [mul_sub, mul_one, mul_left_comm, cis_mul_neg, mul_one]

/-! ### The algebra -/

theorem alg {x y v E B : ℂ} (hE : E ≠ 0) (h1 : 1 - x ≠ 0) (h2 : 1 - y ≠ 0) (h3 : 1 - v ≠ 0) (h4 : 1 - v * x ≠ 0) (h5 : 1 - y * v ≠ 0) :
    ((B * (1 / (1 - v) ^ 2 - 1 / (1 - y) ^ 2) * (x * E - y * E) + B * (x * E * ((1 + x) / (1 - x)) - y * E * ((1 + y) / (1 - y)))) *
        (1 - v * E⁻¹ * (x * E)) -
      B * (x * E - y * E) * -(v * E⁻¹ * ((1 + v) / (1 - v)) * (x * E) + v * E⁻¹ * (x * E * ((1 + x) / (1 - x))))) /
      (1 - v * E⁻¹ * (x * E)) ^ 2 =
    ((1 - y * v) / ((1 - y) * (1 - v))) ^ 2 * (B * (x * E - y * E) / (1 - v * E⁻¹ * (x * E))) *
      ((1 + (x - y) * (1 - v) / ((1 - v * x) * (1 - y))) / (1 - (x - y) * (1 - v) / ((1 - v * x) * (1 - y)))) := by
  have e1 : v * E⁻¹ * (x * E) = v * x := by field_simp
  have e2 : v * E⁻¹ * ((1 + v) / (1 - v)) * (x * E) + v * E⁻¹ * (x * E * ((1 + x) / (1 - x))) =
      v * x * ((1 + v) / (1 - v) + (1 + x) / (1 - x)) := by field_simp
  have e3 : 1 - (x - y) * (1 - v) / ((1 - v * x) * (1 - y)) = (1 - x) * (1 - y * v) / ((1 - v * x) * (1 - y)) := by
    rw [eq_div_iff (mul_ne_zero h4 h2), sub_mul, one_mul, div_mul_cancel₀ _ (mul_ne_zero h4 h2)]; ring
  rw [e1, e2, e3]
  field_simp
  ring

/-- **The moving Möbius map carries flow lines to flow lines.** -/
theorem mob_deriv {S : Set ℝ} {s w : ℝ} {x y : ℝ → ℂ} {b : ℝ → ℝ}
    (hx : HasDerivWithinAt x (x s * radQ (x s * cis (-w))) S s) (hy : HasDerivWithinAt y (y s * radQ (y s * cis (-w))) S s)
    (hb : HasDerivWithinAt b (bb (y s * cis (-w))) S s) (hy1 : ‖y s‖ < 1) (hx1 : ‖x s‖ ≤ 1) (hne : x s * cis (-w) ≠ 1) :
    HasDerivWithinAt (fun r => Mb (b r) (y r) (x r))
      (rr (y s * cis (-w)) * Mb (b s) (y s) (x s) * radQ (Mb (b s) (y s) (x s) * cis (-(mm (b s) (y s) w)))) S s := by
  set E := cis w
  have hE : E ≠ 0 := cis_ne w
  have hEi : cis (-w) = E⁻¹ := cis_neg w
  set X := x s * E⁻¹ with hX
  set Y := y s * E⁻¹ with hY
  set V := conj Y with hV
  have x1 : x s = X * E := by rw [hX]; field_simp
  have y1 : y s = Y * E := by rw [hY]; field_simp
  have hcE : conj E = E⁻¹ := by rw [conj_cis, hEi]
  have v1 : conj (y s) = V * E⁻¹ := by rw [y1, map_mul, hcE]
  have nE : ‖E⁻¹‖ = 1 := by rw [← hEi, norm_cis]
  have nY : ‖Y‖ < 1 := by rw [hY, norm_mul, nE, mul_one]; exact hy1
  have nX : ‖X‖ ≤ 1 := by rw [hX, norm_mul, nE, mul_one]; exact hx1
  have nV : ‖V‖ < 1 := by rw [hV, Complex.norm_conj]; exact nY
  have h1 : 1 - X ≠ 0 := fun e => hne (by rw [hEi]; exact (sub_eq_zero.1 e).symm)
  have h2 : 1 - Y ≠ 0 := ne_one nY
  have h3 : 1 - V ≠ 0 := ne_one nV
  have h4 : 1 - V * X ≠ 0 := ne_one (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) nX).trans_lt nV)
  have h5 : 1 - Y * V ≠ 0 := ne_one (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) nV.le).trans_lt nY)
  have hcb : HasDerivWithinAt (fun r => cis (b r)) (cis (b s) * (1 / (1 - V) ^ 2 - 1 / (1 - Y) ^ 2)) S s := by
    have := ((hb.ofReal_comp).mul_const Complex.I).cexp
    refine this.congr_deriv ?_
    show cis (b s) * _ = _
    congr 1
    have h6 : ((bb (y s * cis (-w)) : ℝ) : ℂ) * Complex.I = -(((2 / (1 - Y) ^ 2 : ℂ).im : ℝ) : ℂ) * Complex.I := by
      rw [hEi]; unfold bb; push_cast; rfl
    rw [h6]
    have h7 := Complex.im_eq_sub_conj (2 / (1 - Y) ^ 2)
    have h8 : conj (2 / (1 - Y) ^ 2) = 2 / (1 - V) ^ 2 := by
      rw [map_div₀, map_pow, map_sub, map_one, Complex.conj_ofNat]
    rw [h7, h8]
    have := Complex.I_ne_zero
    field_simp
    ring
  have hcy : HasDerivWithinAt (fun r => conj (y r)) (V * E⁻¹ * ((1 + V) / (1 - V))) S s := by
    have := hy.star
    refine this.congr_deriv ?_
    show conj (y s * radQ (y s * cis (-w))) = _
    rw [map_mul, v1, hEi]
    unfold radQ
    rw [map_div₀, map_add, map_sub, map_one]
  have hx' : HasDerivWithinAt x (X * E * ((1 + X) / (1 - X))) S s := by
    refine hx.congr_deriv ?_; rw [hEi]; unfold radQ; rw [← hX]; conv_lhs => rw [x1]
  have hy' : HasDerivWithinAt y (Y * E * ((1 + Y) / (1 - Y))) S s := by
    refine hy.congr_deriv ?_; rw [hEi]; unfold radQ; rw [← hY]; conv_lhs => rw [y1]
  have hd0 : 1 - conj (y s) * x s ≠ 0 := by
    rw [v1, x1, show V * E⁻¹ * (X * E) = V * X by field_simp]; exact h4
  have hN := hcb.mul (hx'.sub hy')
  have hDn := (hcy.mul hx').const_sub 1
  have hQ := hN.div hDn hd0
  refine hQ.congr_deriv ?_
  have hA := alg (B := cis (b s)) hE h1 h2 h3 h4 h5
  have e1 : ((rr (y s * cis (-w)) : ℝ) : ℂ) = ((1 - Y * V) / ((1 - Y) * (1 - V))) ^ 2 := by
    rw [hEi]; unfold rr
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj, map_sub, map_one]
  have e2 : Mb (b s) (y s) (x s) = cis (b s) * (X * E - Y * E) / (1 - V * E⁻¹ * (X * E)) := by
    unfold Mb; rw [v1, x1, y1]
  have e3 : Mb (b s) (y s) (x s) * cis (-(mm (b s) (y s) w)) = (X - Y) * (1 - V) / ((1 - V * X) * (1 - Y)) := by
    rw [cis_neg, cis_mm hy1, e2]
    unfold Mb
    show _ * (cis (b s) * (E - y s) / (1 - conj (y s) * E))⁻¹ = _
    rw [v1, y1]
    have := cis_ne (b s)
    have k1 : V * E⁻¹ * (X * E) = V * X := by field_simp
    have k2 : V * E⁻¹ * E = V := by field_simp
    have k3 : E - Y * E = (1 - Y) * E := by ring
    rw [k1, k2, k3]
    field_simp
  rw [e1, e3, e2]
  unfold radQ
  rw [← hA]
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [v1, x1, y1]

end IGBlueprint.Lib.N49_1Fin
