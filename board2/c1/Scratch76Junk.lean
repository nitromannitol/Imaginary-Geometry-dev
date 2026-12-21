import IGBlueprint.Fields
import IGBlueprint.Geometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Board-only check for the 76.1 statement review (not for commit).

Claim: in clause 2 of the frozen `n76_1`, the fields
`g := pullAdd (⊤ : Window) id (fun _ => 0) h` (with `h : Fld dWin`),
`pullAdd (⊤ : Window) star (fun _ => 0) g`, and the coordinate-change field
`pullAdd (⊤ : Window) F (fun z => quantumQ γ * Real.log ‖deriv F z‖) G` for an `F` with a critical
point, are all values of `Classical.epsilon` at an unsatisfiable predicate. So the symmetrized
field `G` is the same distribution for every `h`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Distributions

namespace C1Scratch76
open IGBlueprint

/-- A plane test function not vanishing at a given point. -/
theorem exists_test_ne (z₀ : ℂ) : ∃ φ : Test (⊤ : Window), φ z₀ ≠ 0 := by
  let b : ContDiffBump z₀ := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : Test (⊤ : Window) := ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ => trivial⟩
  refine ⟨φ, ?_⟩
  show b z₀ ≠ 0
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  exact one_ne_zero

/-- `PullAdd` onto the whole plane is unsatisfiable if the chart has a critical point. -/
theorem not_pullAdd_of_deriv_zero {U : Window} {f : ℂ → ℂ} {g : ℂ → ℝ} {h : Fld U} {z₀ : ℂ}
    (hz : deriv f z₀ = 0) : ¬ ∃ k : Fld (⊤ : Window), PullAdd f g h k := by
  rintro ⟨k, hk⟩
  obtain ⟨φ, hφ⟩ := exists_test_ne z₀
  obtain ⟨ψ, -, hψ, -⟩ := hk φ
  apply hφ
  rw [← hψ z₀ trivial, hz]
  simp

/-- Complex conjugation is nowhere complex differentiable. -/
theorem not_differentiableAt_star (z : ℂ) : ¬ DifferentiableAt ℂ (star : ℂ → ℂ) z := by
  intro hd
  set L := fderiv ℂ (star : ℂ → ℂ) z
  have h1 : HasFDerivAt (star : ℂ → ℂ) (L.restrictScalars ℝ) z := hd.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (star : ℂ → ℂ)
      ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z := Complex.conjCLE.hasFDerivAt
  have he := h1.unique h2
  have hI : L Complex.I = -Complex.I := by
    simpa using congrArg (fun M : ℂ →L[ℝ] ℂ => M Complex.I) he
  have h1' : L 1 = 1 := by
    simpa using congrArg (fun M : ℂ →L[ℝ] ℂ => M 1) he
  have key : L Complex.I = Complex.I * L 1 := by
    simpa using L.map_smul Complex.I (1 : ℂ)
  rw [hI, h1'] at key
  simp [Complex.ext_iff] at key
  norm_num at key

theorem deriv_star_eq_zero (z : ℂ) : deriv (star : ℂ → ℂ) z = 0 :=
  deriv_zero_of_not_differentiableAt (not_differentiableAt_star z)

/-- The reflection pullback of clause 2 is unsatisfiable, for every field. -/
theorem not_pullAdd_star {U : Window} (g : ℂ → ℝ) (h : Fld U) :
    ¬ ∃ k : Fld (⊤ : Window), PullAdd star g h k :=
  not_pullAdd_of_deriv_zero (deriv_star_eq_zero 0)

/-- Extending a field on the disk window to the plane by `pullAdd ⊤ id` is unsatisfiable. -/
theorem not_pullAdd_id_dWin (g : ℂ → ℝ) (h : Fld dWin) :
    ¬ ∃ k : Fld (⊤ : Window), PullAdd id g h k := by
  rintro ⟨k, hk⟩
  obtain ⟨φ, hφ⟩ := exists_test_ne 2
  obtain ⟨ψ, -, hψ, -⟩ := hk φ
  have h2 : (2 : ℂ) ∉ ((dWin : Window) : Set ℂ) := by
    intro hm
    have hm' : (2 : ℂ) ∈ D := interior_subset hm
    simp [D, Metric.mem_ball] at hm'
  have hψ0 : ψ 2 = 0 := ψ.zero_on_compl h2
  apply hφ
  rw [← hψ 2 trivial]
  simp [hψ0]

/-- `Classical.epsilon` at an unsatisfiable predicate is the fixed choice. -/
theorem epsilon_eq_choice {α : Type} [i : Nonempty α] {p : α → Prop} (hp : ¬ ∃ x, p x) :
    Classical.epsilon p = Classical.choice i := by
  unfold Classical.epsilon Classical.strongIndefiniteDescription
  rw [dif_neg hp]

/-- The plane field `g` of clause 2 does not depend on `h`. -/
theorem pullAdd_id_dWin_const (h h' : Fld dWin) :
    pullAdd (⊤ : Window) id (fun _ => 0) h = pullAdd (⊤ : Window) id (fun _ => 0) h' := by
  unfold pullAdd
  rw [epsilon_eq_choice (not_pullAdd_id_dWin _ h), epsilon_eq_choice (not_pullAdd_id_dWin _ h')]

/-- The reflected field is the same fixed choice as `g`. -/
theorem pullAdd_star_eq (g' : Fld (⊤ : Window)) (h : Fld dWin) :
    pullAdd (⊤ : Window) star (fun _ => 0) g' = pullAdd (⊤ : Window) id (fun _ => 0) h := by
  unfold pullAdd
  rw [epsilon_eq_choice (not_pullAdd_star _ g'), epsilon_eq_choice (not_pullAdd_id_dWin _ h)]

/-- **The symmetrized field `G` of clause 2 is the same distribution for every `h`**, namely
`√2 • c` for the fixed choice `c`. -/
theorem clause2_G_const (h h' : Fld dWin) :
    (Real.sqrt 2)⁻¹ • (pullAdd (⊤ : Window) id (fun _ => 0) h +
        pullAdd (⊤ : Window) star (fun _ => 0) (pullAdd (⊤ : Window) id (fun _ => 0) h)) =
      (Real.sqrt 2)⁻¹ • (pullAdd (⊤ : Window) id (fun _ => 0) h' +
        pullAdd (⊤ : Window) star (fun _ => 0) (pullAdd (⊤ : Window) id (fun _ => 0) h')) := by
  rw [pullAdd_id_dWin_const h h']

theorem clause2_G_eq (h : Fld dWin) :
    (Real.sqrt 2)⁻¹ • (pullAdd (⊤ : Window) id (fun _ => 0) h +
        pullAdd (⊤ : Window) star (fun _ => 0) (pullAdd (⊤ : Window) id (fun _ => 0) h)) =
      (Real.sqrt 2)⁻¹ • ((2 : ℝ) • pullAdd (⊤ : Window) id (fun _ => 0) h) := by
  rw [pullAdd_star_eq _ h, two_smul]

/-- In the coordinate rule of clause 2, the chart `F z = z ^ 2` (injective, holomorphic and real
on `W = ball (3/4) (1/2)`, with `J = Ioo 0.6 0.9`, `f t = t ^ 2`, `f '' J ⊆ Ioo (-1) 1`) has a
critical point at `0`, so the transformed field `h'` is the fixed choice for every `G`. -/
theorem clause2_h'_junk (w : ℂ → ℝ) (G : Fld (⊤ : Window)) :
    ¬ ∃ k : Fld (⊤ : Window), PullAdd (fun z : ℂ => z ^ 2) w G k :=
  not_pullAdd_of_deriv_zero (z₀ := 0) (by simp)

#print axioms clause2_G_const
#print axioms clause2_G_eq
#print axioms not_pullAdd_star
#print axioms clause2_h'_junk

end C1Scratch76
