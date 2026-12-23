import IGBlueprint.Lib.N46_2FinLocG
import IGBlueprint.Lib.N29_1DyadicBank
import IGBlueprint.Lib.N29_2ClosedA
import IGBlueprint.S24Order

/-!
# Node 46.3, `GoodStep`: the dyadic dilation of a field and a scale at which the section does not change

`dil`: the field seen at scale two. `sc n ψ`: the test function at scale `2^n`. `ae_scale`: for almost every field there is a scale at which adding
`ψ` does not change the section of the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (add ae_add rep_add shift_add_reg)
open IGBlueprint.Lib.N29_1 (scaledRepresentative scaledOffset)

/-! ### The dilation -/

/-- The field at scale two. -/
def dil (p : Seed) (h : PlaneField) : PlaneField := pullAdd ⊤ (fun z : ℂ => 2 * z) (fun _ => -p.b * Real.log 2) h

theorem dil_apply (p : Seed) (h : PlaneField) (φ : Test ⊤) :
    dil p h φ = h (N24_5.push two_ne_zero φ) + -p.b * Real.log 2 * mass φ := N24_5.pullAdd_scale_apply two_ne_zero _ _ _

theorem dil_shift (p : Seed) (h : PlaneField) (c : ℝ) : dil p (shift h c) = shift (dil p h) c := by
  refine N21_2.field_ext fun φ => ?_
  rw [dil_apply, N21_2.shift_apply, N24_5.mass_push, N21_2.shift_apply, dil_apply]
  ring

/-- The test function at scale two. -/
def half (ψ : PlaneTest) : PlaneTest where
  toFun z := ψ (2 * z)
  contDiff' := ψ.contDiff.comp (contDiff_const.mul contDiff_id)
  hasCompactSupport' := ψ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero)
  tsupport_subset' := fun _ _ => trivial

theorem half_apply (ψ : PlaneTest) (z : ℂ) : half ψ z = ψ (2 * z) := rfl

theorem reg_apply (ψ : PlaneTest) (φ : Test ⊤) : regular ⊤ ψ φ = ∫ z, ψ z * φ z :=
  N25_2.regular_apply (ψ.continuous.locallyIntegrable.locallyIntegrableOn _) φ

theorem dil_add (p : Seed) (h : PlaneField) (ψ : PlaneTest) : dil p (h + regular ⊤ ψ) = dil p h + regular ⊤ (half ψ) := by
  refine N21_2.field_ext fun φ => ?_
  show dil p (h + regular ⊤ ψ) φ = dil p h φ + regular ⊤ (half ψ) φ
  rw [dil_apply, dil_apply, reg_apply]
  show h _ + regular ⊤ ψ _ + _ = _
  rw [reg_apply]
  have e : ∫ z, ψ z * N24_5.push two_ne_zero φ z = ∫ z, half ψ z * φ z := by
    have h2 : (∫ z, ψ z * N24_5.push two_ne_zero φ z) = ∫ z, (fun w => ψ (2 * w) * φ w) ((2 : ℂ)⁻¹ * z) * (1 / 4 : ℝ) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show ψ z * N24_5.push two_ne_zero φ z = ψ (2 * (2⁻¹ * z)) * φ (2⁻¹ * z) * (1 / 4)
      rw [N24_5.push_apply, mul_inv_cancel_left₀ two_ne_zero, div_eq_inv_mul]
      norm_num
      ring_nf
    rw [h2, integral_mul_const]
    have h3 : (∫ z : ℂ, (fun w => ψ (2 * w) * φ w) ((2 : ℂ)⁻¹ * z)) = 4 * ∫ w, ψ (2 * w) * φ w := by
      have h4 := Measure.integral_comp_smul (volume : Measure ℂ) (fun w => ψ (2 * w) * φ w) (2⁻¹ : ℝ)
      have h5 : ∀ z : ℂ, (2⁻¹ : ℝ) • z = (2 : ℂ)⁻¹ * z := fun z => by rw [Complex.real_smul]; push_cast; rfl
      simp only [h5, Complex.finrank_real_complex] at h4
      rw [h4]; norm_num
    rw [h3]; show 4 * (∫ w, ψ (2 * w) * φ w) * (1/4) = ∫ w, ψ (2 * w) * φ w
    ring
  rw [e]; ring

/-! ### The dyadic field -/

variable {p : Seed}

theorem dy_eq (y : WPField p.r) : dyadicField p y = reduceField p.r (dil p y.rep) := rfl

/-- The integer of the section at scale two. -/
abbrev mm (p : Seed) (y : WPField p.r) : ℤ := scaledOffset p y

theorem dy_rep (hp : p.good) (y : WPField p.r) : dil p y.rep = shift (dyadicField p y).rep (mm p y * p.r) :=
  (N29_2.rep_actual_shift hp (dil p y.rep)).symm

theorem dy_mp (hp : p.good) : MeasurePreserving (dyadicField p) (wpField p.r) (wpField p.r) :=
  ⟨N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _, N29_2Closed.wpField_map_dyadic hp ((IGBlueprint.n24_4 p hp).1)⟩

theorem dy_add (hp : p.good) (ψ : PlaneTest) (y : WPField p.r) : dyadicField p (add ψ y) = add (half ψ) (dyadicField p y) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨k, hk⟩ := rep_add hr ψ y
  show reduceField p.r (dil p (add ψ y).rep) = reduceField p.r ((dyadicField p y).rep + regular ⊤ (half ψ))
  rw [hk, dil_shift, dil_add, dy_rep hp, ← shift_add_reg, N25_2Pin.shift_shift]
  exact (N25_2Pin.reduce_eq_iff.2 ⟨mm p y + k, by push_cast; rw [add_mul]⟩).symm

/-- The test function at scale `2^n`. -/
def sc (n : ℕ) (ψ : PlaneTest) : PlaneTest := half^[n] ψ

theorem sc_apply (n : ℕ) (ψ : PlaneTest) (z : ℂ) : sc n ψ z = ψ (2 ^ n * z) := by
  induction n generalizing z with
  | zero => simp [sc]
  | succ n ih =>
    unfold sc at ih ⊢
    rw [Function.iterate_succ_apply', half_apply, ih, pow_succ, mul_assoc]

theorem sc_supp (n : ℕ) (ψ : PlaneTest) : tsupport (sc n ψ) = {z | (2 : ℂ) ^ n * z ∈ tsupport ψ} := by
  have h : (sc n ψ : ℂ → ℝ) = ψ ∘ Homeomorph.mulLeft₀ ((2 : ℂ) ^ n) (pow_ne_zero n two_ne_zero) := funext fun z => sc_apply n ψ z
  rw [h, tsupport_comp_eq_preimage]; rfl

theorem dyn_add (hp : p.good) (ψ : PlaneTest) (n : ℕ) (y : WPField p.r) :
    (dyadicField p)^[n] (add ψ y) = add (sc n ψ) ((dyadicField p)^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dy_add hp]
    unfold sc; rw [Function.iterate_succ_apply']

end IGBlueprint.Lib.N46_3Fin
