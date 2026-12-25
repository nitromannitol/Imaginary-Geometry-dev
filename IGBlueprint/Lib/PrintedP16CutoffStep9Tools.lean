import IGBlueprint.Lib.PrintedP16CutoffNorm
import IGBlueprint.Lib.N21_3ExtLog

/-!
# Components cut off by the path: the harmonic function of the word in the disk

Used for `Step9`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace)

/-- A function whose exponential is constant on the disk is constant. -/
theorem const_of_exp {g : ℂ → ℂ} {c : ℂ} (hg : DifferentiableOn ℂ g D)
    (h : ∀ x ∈ D, Complex.exp (g x) = c) {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) : g x = g y := by
  have hD : IsOpen D := isOpen_ball
  refine hD.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected hg (fun z hz => ?_) hx hy
  have h1 := (hg.differentiableAt (hD.mem_nhds hz)).hasDerivAt.cexp
  have h2 : HasDerivAt (fun w => Complex.exp (g w)) 0 z :=
    (hasDerivAt_const z c).congr_of_eventuallyEq
      (by filter_upwards [hD.mem_nhds hz] with w hw using h w hw)
  exact (mul_eq_zero.1 (h1.unique h2)).resolve_left (Complex.exp_ne_zero _)

theorem one_sub_mem_slit {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have := Complex.re_le_norm u
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- The harmonic function of the word with one force point. -/
theorem word_harmonic (w v ρ q C : ℝ) (z : ℂ) :
    (CircleWord.reciprocal w v ρ).harmonic q C z = C - (w + ρ * v / 2) / Real.sqrt q -
      2 / Real.sqrt q * (1 - z * cis (-w)).arg - ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  have h1 : ∑ i : (CircleWord.reciprocal w v ρ).Idx,
      (CircleWord.reciprocal w v ρ).ρ i * (CircleWord.reciprocal w v ρ).v i = ρ * v :=
    Fin.sum_univ_one (fun i : Fin 1 => ([(v, ρ, (1 : ℤ))].get i).2.1 * ([(v, ρ, (1 : ℤ))].get i).1)
  have h2 : ∑ i : (CircleWord.reciprocal w v ρ).Idx,
      (CircleWord.reciprocal w v ρ).ρ i / Real.sqrt q *
        (1 - z * cis (-(CircleWord.reciprocal w v ρ).v i)).arg =
      ρ / Real.sqrt q * (1 - z * cis (-v)).arg :=
    Fin.sum_univ_one (fun i : Fin 1 => ([(v, ρ, (1 : ℤ))].get i).2.1 / Real.sqrt q *
      (1 - z * cis (-([(v, ρ, (1 : ℤ))].get i).1)).arg)
  unfold CircleWord.harmonic
  rw [h1, h2]
  rfl

theorem cis_neg_inv (u : ℝ) : (cis (-u))⁻¹ = cis u := by
  unfold cis
  rw [← Complex.exp_neg]
  push_cast
  ring_nf

theorem two_a (p : Seed) (hp : p.good) :
    2 * p.a = 2 * p.σ + (p.ρ + 2) / Real.sqrt p.q := by
  have h1 : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  have h2 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h3 : lam p.q = π / Real.sqrt p.q := rfl
  unfold Seed.a Seed.A Seed.r fullTurn
  rw [h3]
  field_simp
  ring

end IGBlueprint.PrintedIV.Cutoff
