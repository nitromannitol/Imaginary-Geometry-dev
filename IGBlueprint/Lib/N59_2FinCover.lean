import IGBlueprint.RealReadings
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N25_6FinCollar

/-!
# Node 59.2: the cover `coverOut u`

In the coordinate `w = exchange v = -1/v` the cover is a Möbius map of `exp (I w)`. On the half-plane
it is `-u⁻¹ + κ I / (exp (I / v) - 1)`, `κ = 2 Im u / |u|²`, and the argument of its derivative is
`coverArgument` (`lift_cover`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_2Fin


/-- The coordinate `-1/v`. -/
def wc (x : Sph) : ℂ := value (exchange x)

theorem exchange_eq {x : Sph} (hx : x ≠ pt 0) : exchange x = pt (wc x) := by
  unfold wc
  induction x using OnePoint.rec with
  | infty => rw [show (OnePoint.infty : Sph) = pole from rfl, exchange_pole]; rfl
  | coe z => 
    rw [show (OnePoint.some z : Sph) = pt z from rfl, exchange_of_ne fun e => hx (by rw [e]; rfl)]; rfl

theorem eq_exchange {x : Sph} (hx : x ≠ pt 0) : x = exchange (pt (wc x)) := by
  rw [← exchange_eq hx, N3_2.exchange_exchange]

theorem wc_pt {v : ℂ} (hv : v ≠ 0) : wc (pt v) = -v⁻¹ := by
  unfold wc; rw [exchange_of_ne hv]; rfl

theorem wc_pole : wc pole = 0 := by unfold wc; rw [exchange_pole]; rfl

theorem continuousAt_value {z : ℂ} : ContinuousAt value (pt z) := by
  have : ContinuousAt (value ∘ (OnePoint.some : ℂ → Sph)) z := continuousAt_id
  exact (OnePoint.continuousAt_coe).2 this

theorem continuousAt_wc {x : Sph} (hx : x ≠ pt 0) : ContinuousAt wc x := by
  refine ContinuousAt.comp (g := value) ?_ N17_2Rev.continuous_exchange.continuousAt
  rw [exchange_eq hx]
  exact continuousAt_value

/-- The exponential of the cover. -/
def ex (x : Sph) : ℂ := Complex.exp (Complex.I * wc x)

theorem continuousAt_ex {x : Sph} (hx : x ≠ pt 0) : ContinuousAt ex x :=
  (continuousAt_const.mul (continuousAt_wc hx)).cexp

theorem ex_pt {v : ℂ} (hv : v ≠ 0) : ex (pt v) = Complex.exp (coverTurn v) := by
  unfold ex coverTurn
  rw [wc_pt hv]
  congr 1
  rw [div_eq_mul_inv]; ring

theorem ex_pole : ex pole = 1 := by unfold ex; rw [wc_pole]; simp

theorem coverDisk_ex (u : ℂ) {x : Sph} (hx : x ≠ pt 0) :
    coverDisk u x = pt (cis (2*u.arg) * ex x) := by
  conv_lhs => rw [eq_exchange hx]
  exact coverDisk_exchange u (wc x)

section
variable {u : ℂ}

theorem ne_zero_of_H (hu : u ∈ H) : u ≠ 0 := by
  rintro rfl
  have : (0 : ℝ) < (0 : ℂ).im := hu
  simp at this

theorem star_mul_cis (u : ℂ) : cis (2*u.arg) * star u = u := by
  have h1 : (starRingEnd ℂ) u = ‖u‖ * Complex.exp (-(u.arg * Complex.I)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have h2 : star u = (starRingEnd ℂ) u := rfl
  rw [h2, h1]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
  unfold cis
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The scale of the cover at infinity. -/
def kap (u : ℂ) : ℝ := 2 * u.im / Complex.normSq u

theorem kap_pos (hu : u ∈ H) : 0 < kap u :=
  div_pos (mul_pos two_pos hu) (Complex.normSq_pos.2 (ne_zero_of_H hu))

theorem kap_mul (hu : u ∈ H) : (kap u : ℂ) * Complex.I * star u = 1 - star u * u⁻¹ := by
  have h0 := ne_zero_of_H hu
  have hs : star u ≠ 0 := star_ne_zero.2 h0
  have h1 : (Complex.normSq u : ℂ) = u * star u := (Complex.mul_conj u).symm
  have h2 : (2 * u.im : ℂ) * Complex.I = u - star u := by
    have := Complex.sub_conj u
    rw [show star u = (starRingEnd ℂ) u from rfl, this]
    push_cast; ring
  unfold kap
  push_cast
  rw [h1]
  field_simp
  linear_combination h2

/-- The Möbius map from the exponential to the half-plane. -/
def mob (u E : ℂ) : ℂ := -u⁻¹ + kap u * Complex.I * (E / (1 - E))

theorem coverOut_of_ne (hu : u ∈ H) {x : Sph} (hx : x ≠ pt 0) (hE : ex x ≠ 1) :
    coverOut u x = pt (mob u (ex x)) := by
  have h0 := ne_zero_of_H hu
  have hs : star u ≠ 0 := star_ne_zero.2 h0
  have hE' : 1 - ex x ≠ 0 := fun h => hE (by linear_combination -h)
  have hc : cis (2*u.arg) = u / star u := by rw [eq_div_iff hs]; exact star_mul_cis u
  show exchange (diskToHalf u (coverDisk u x)) = _
  rw [coverDisk_ex u hx]
  set E := ex x
  have h3 := kap_mul hu
  have h4 : (kap u : ℂ) * Complex.I = (1 - star u * u⁻¹) / star u := by
    rw [← h3]; field_simp
  by_cases h1 : cis (2*u.arg) * E = 1
  · rw [h1]
    have h5 : diskToHalf u (pt 1) = pole := by simp [diskToHalf, pt]
    rw [h5, exchange_pole]
    congr 1
    unfold mob
    rw [h4]
    rw [hc] at h1
    have h6 : E = star u / u := by field_simp at h1 ⊢; linear_combination h1
    have h7 : 1 - star u / u ≠ 0 := by rw [← h6]; exact hE'
    have h8 : u - star u ≠ 0 := by
      intro h; apply h7; field_simp; linear_combination h
    rw [h6]
    field_simp
    ring
  · have h5 : diskToHalf u (pt (cis (2*u.arg) * E)) =
        pt ((u - cis (2*u.arg) * E * star u)/(1 - cis (2*u.arg) * E)) := by
      simp [diskToHalf, pt, h1]
    have h6 : u - cis (2*u.arg) * E * star u = u * (1 - E) := by
      linear_combination -E * star_mul_cis u
    have h7 : 1 - cis (2*u.arg) * E ≠ 0 := fun h => h1 (by linear_combination -h)
    rw [h5, h6, exchange_of_ne (div_ne_zero (mul_ne_zero h0 hE') h7)]
    congr 1
    unfold mob
    rw [h4, hc]
    field_simp
    ring

theorem coverOut_of_eq (hu : u ∈ H) {x : Sph} (hx : x ≠ pt 0) (hE : ex x = 1) :
    coverOut u x = pole := by
  have h0 := ne_zero_of_H hu
  show exchange (diskToHalf u (coverDisk u x)) = _
  rw [coverDisk_ex u hx, hE, mul_one]
  have h1 : cis (2*u.arg) ≠ 1 := by
    intro h
    have h2 := star_mul_cis u
    rw [h, one_mul] at h2
    have h3 := congrArg Complex.im h2
    have h4 : (0 : ℝ) < u.im := hu
    simp at h3
    linarith
  have h5 : diskToHalf u (pt (cis (2*u.arg))) = pt ((u - cis (2*u.arg) * star u)/(1 - cis (2*u.arg))) := by
    simp [diskToHalf, pt, h1]
  rw [h5, star_mul_cis, sub_self, zero_div, exchange_zero]

theorem continuousAt_coverOut (hu : u ∈ H) {x : Sph} (hx : x ≠ pt 0) : ContinuousAt (coverOut u) x := by
  have h1 : ContinuousAt (fun y => pt (cis (2*u.arg) * ex y)) x :=
    OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.mul (continuousAt_ex hx))
  have h2 : ContinuousAt (coverDisk u) x := h1.congr
    (by filter_upwards [isOpen_ne.mem_nhds hx] with y hy using (coverDisk_ex u hy).symm)
  exact (N17_2Rev.continuous_exchange.comp (continuous_diskToHalf u hu)).continuousAt.comp h2

theorem mob_inj (hu : u ∈ H) {E E' : ℂ} (hE : E ≠ 1) (hE' : E' ≠ 1) (h : mob u E = mob u E') :
    E = E' := by
  have h1 : 1 - E ≠ 0 := fun h => hE (by linear_combination -h)
  have h2 : 1 - E' ≠ 0 := fun h => hE' (by linear_combination -h)
  have h3 : (kap u : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (kap_pos hu).ne') Complex.I_ne_zero
  have h4 := mul_left_cancel₀ h3 (add_left_cancel h)
  rw [div_eq_div_iff h1 h2] at h4
  linear_combination h4

/-- The fibres of the cover are the fibres of the exponential. -/
theorem coverOut_eq_iff (hu : u ∈ H) {x y : Sph} (hx : x ≠ pt 0) (hy : y ≠ pt 0) :
    coverOut u x = coverOut u y ↔ ex x = ex y := by
  constructor
  · intro h
    by_cases h1 : ex x = 1
    · by_cases h2 : ex y = 1
      · rw [h1, h2]
      · rw [coverOut_of_eq hu hx h1, coverOut_of_ne hu hy h2] at h
        exact absurd h (OnePoint.infty_ne_coe _)
    · by_cases h2 : ex y = 1
      · rw [coverOut_of_eq hu hy h2, coverOut_of_ne hu hx h1] at h
        exact absurd h (OnePoint.coe_ne_infty _)
      · rw [coverOut_of_ne hu hx h1, coverOut_of_ne hu hy h2] at h
        exact mob_inj hu h1 h2 (OnePoint.coe_injective h)
  · intro h
    show toOut u (coverDisk u x) = toOut u (coverDisk u y)
    rw [coverDisk_ex u hx, coverDisk_ex u hy, h]

end

end IGBlueprint.Lib.N59_2Fin
