import IGBlueprint.Lib.N24_4ShiftChar

/-! A common iteration formula for the field character and its projection
to the ray. The pushed tests retain their mass at every step. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace IGBlueprint.Lib.N24_4
open N21_2 N24_5

theorem push_product (s t : ℝ) (ψ : PlaneTest) :
    push (exp_ne s) (push (exp_ne t) ψ) = push (exp_ne (s+t)) ψ := by
  refine TestFunction.ext fun w => ?_
  simp only [push_apply,Real.exp_add,Complex.ofReal_mul,norm_mul,mul_pow,div_eq_mul_inv,
    mul_inv_rev]
  ring_nf

theorem chi_iter {p : Seed} {J : Measure (PlanePair p)}
    {d : ℝ} (hT : MeasurePreserving (rescale p d) J J)
    {F : PlaneTest → PlanePair p → ℂ}
    (h : ∀ ψ, resonant p.r ψ → ∀ᵐ x ∂J, F ψ (rescale p d x) =
      F (push (exp_ne d) ψ) x * cis (-p.b*d*mass ψ))
    (ψ : PlaneTest) (hψ : resonant p.r ψ) (n : ℕ) :
    ∀ᵐ x ∂J, F ψ ((rescale p d)^[n] x) =
      F (push (exp_ne (n*d)) ψ) x * cis (-p.b*(n*d)*mass ψ) := by
  induction n with
  | zero =>
    have e : push (exp_ne 0) ψ = ψ := by
      refine TestFunction.ext fun w => ?_
      simp [push_apply]
    simp only [Nat.cast_zero,zero_mul,e]
    simp [cis]
  | succ n ih =>
    have hr : resonant p.r (push (exp_ne (n*d)) ψ) := by
      simpa only [resonant,mass_push] using hψ
    filter_upwards [hT.quasiMeasurePreserving.ae ih,h _ hr] with x hx hy
    rw [Function.iterate_succ_apply,hx,hy,push_product,mass_push,mul_assoc,← N21_2.cis_add,
      Nat.cast_succ,add_mul,one_mul,add_comm ((n : ℝ)*d)]
    ring_nf

end IGBlueprint.Lib.N24_4
