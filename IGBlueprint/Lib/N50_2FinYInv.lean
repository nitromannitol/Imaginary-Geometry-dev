import IGBlueprint.Lib.N50_2FinYFld
import IGBlueprint.Lib.N50_2FinYTrf

/-!
# Node 50.2, step `LowStep`: the inverse similarity of the field

`back_sP`: almost surely the field `h` is, up to a multiple of the period, the field `bk k a β h` in the coordinate `a z + β`, and the contour of `h` is
the contour of `bk k a β h` in this coordinate. The map `bk k a β` preserves the law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N4_6FieldCompose (pullAdd_comp)

variable {k : ℝ} {a : ℂ}

/-- The field in the coordinate of the inverse similarity. -/
def bk (k : ℝ) (a β : ℂ) (h : PlaneField) : PlaneField := sP k a⁻¹ (-(β / a)) h

theorem bk_law (hk : flowing k) (ha : a ≠ 0) (β : ℂ) : MeasurePreserving (bk k a β) (plaw (sd k)) (plaw (sd k)) := sP_law hk (inv_ne_zero ha) _

theorem per_eq (hk : flowing k) : (sd k).r = period k := N29_11Fin.sd_r hk

theorem ca_eq (hk : flowing k) (a : ℂ) : ca (sd k) a = -chi k * a.arg := by
  have hr := per_eq hk
  show -(0 : ℝ) * Real.log ‖a‖ + (-a.arg) / (2 * π) * (sd k).r = _
  rw [hr]; unfold period
  have := Real.pi_pos.ne'
  field_simp; ring

theorem arg_back (ha : a ≠ 0) : ∃ n : ℤ, a.arg + a⁻¹.arg = n * (2 * π) := by
  by_cases h : a.arg = π
  · exact ⟨1, by rw [Complex.arg_inv, ite_eq_left h, h]; push_cast; ring⟩
  · exact ⟨0, by rw [Complex.arg_inv, ite_eq_right h]; push_cast; ring⟩

/-- **The inverse similarity**, for the field. -/
theorem bk_field (hk : flowing k) (ha : a ≠ 0) (β : ℂ) (h : PlaneField) :
    ∃ m : ℤ, h = shift (pullAdd ⊤ (fun z => a * z) (fun _ => -chi k * a.arg) (moveField ⊤ β 0 (bk k a β h))) (m * period k) := by
  obtain ⟨m, hm⟩ := sP_rep hk (inv_ne_zero ha) (-(β / a)) h
  obtain ⟨n, hn⟩ := arg_back ha
  refine ⟨n - m, ?_⟩
  have lin : ∀ (c d : ℂ), c ≠ 0 → DifferentiableOn ℂ (fun z : ℂ => c * z + d) (points ⊤) ∧ InjOn (fun z : ℂ => c * z + d) (points ⊤) := fun c d hc =>
    ⟨(by fun_prop : Differentiable ℂ fun z : ℂ => c * z + d).differentiableOn, fun x _ y _ e => mul_left_cancel₀ hc (add_right_cancel e)⟩
  have aff : ∀ {c d : ℂ} (_ : c ≠ 0) (s : ℝ) (g : PlaneField), pullAdd ⊤ (fun z => c * z) (fun _ => s) (moveField ⊤ d 0 g) =
      pullAdd ⊤ (fun z => c * z + d) (fun _ => s) g := fun {c d} hc s g => by
    unfold moveField
    rw [pullAdd_comp (U := ⊤) (V := ⊤) (W := ⊤) (by fun_prop) (add_left_injective d).injOn (fun _ _ => mem_univ _) continuousOn_const (by fun_prop)
      (mul_right_injective₀ hc).injOn (fun _ _ => mem_univ _) continuousOn_const]
    simp only [zero_add]; rfl
  obtain ⟨i1, i2⟩ := lin a β ha
  obtain ⟨j1, j2⟩ := lin a⁻¹ (-(β / a)) (inv_ne_zero ha)
  unfold bk
  rw [hm, sQ, ca_eq hk, per_eq hk, aff ha, aff (inv_ne_zero ha), pull_sh (U := ⊤) (V := ⊤) i1 i2 (fun _ _ => mem_univ _) continuousOn_const,
    pullAdd_comp (U := ⊤) (V := ⊤) (W := ⊤) j1 j2 (fun _ _ => mem_univ _) continuousOn_const i1 i2 (fun _ _ => mem_univ _) continuousOn_const,
    sh_pull (U := ⊤) (V := ⊤) (j1.comp i1 fun _ _ => mem_univ _) (j2.comp i2 fun _ _ => mem_univ _) (fun _ _ => mem_univ _) continuousOn_const]
  have e1 : ((fun z : ℂ => a⁻¹ * z + -(β / a)) ∘ fun z => a * z + β) = fun z => z := funext fun z => by
    show a⁻¹ * (a * z + β) + -(β / a) = z
    field_simp; ring
  have e2 : (fun _ : ℂ => -chi k * a⁻¹.arg + (m * period k + -chi k * a.arg) + ((n - m : ℤ) : ℝ) * period k) = fun _ => 0 := funext fun _ => by
    unfold period
    push_cast
    linear_combination -chi k * hn
  rw [e1, e2, id_shift, N25_2Pin.shift_zero]

/-- **The inverse similarity**, for the contour. -/
theorem bk_ctr (hk : flowing k) (ha : a ≠ 0) (β : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∃ τ : ℝ, ∀ t, a * (ctr k h).η t + β = (ctr k (bk k a β h)).η (‖a‖ ^ 2 * t + τ) := by
  filter_upwards [ctr_sP hk (inv_ne_zero ha) (-(β / a))] with h ⟨τ, hτ⟩
  have h0 := norm_ne_zero_iff.2 ha
  refine ⟨-(‖a‖ ^ 2 * τ), fun t => ?_⟩
  have h1 := hτ (‖a‖ ^ 2 * t + -(‖a‖ ^ 2 * τ))
  have e : ‖a⁻¹‖ ^ 2 * (‖a‖ ^ 2 * t + -(‖a‖ ^ 2 * τ)) + τ = t := by rw [norm_inv]; field_simp; ring
  rw [e] at h1
  have hx : ∀ x : ℂ, a * (a⁻¹ * x + -(β / a)) + β = x := fun x => by field_simp; ring
  rw [← h1]
  exact hx _

end IGBlueprint.Lib.N50_2Fin.LowY
