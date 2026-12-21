import IGBlueprint.Lib.N3_2FiniteTargetTrace
import InteractingSLE.Spec.ZhanGT4.A1CommonWord
import InteractingSLE.Spec.ZhanGT4.A1SeedFieldPath

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4.A1Common InteractingSLE.ZhanGT4.A1EightSeed

/-- Protection of the terminal mark excludes the continuation threshold,
even when the adjacent seed has just been launched. -/
theorem finite_target_not_threshold_left {k ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : ℝ) (vL : Fin 2 → ℝ) (vR : Fin 0 → ℝ) (h : vL 1 ≠ w) :
    ¬ ForceWord.ThresholdCondition ![ρ,k-6-ρ] (Fin.elim0 : Fin 0 → ℝ) w vL vR := by
  simp only [ForceWord.ThresholdCondition, Finset.sum_filter, Fin.sum_univ_two,
    Finset.univ_eq_empty, Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_one,
    h, ite_false, add_zero, not_or, not_le]
  constructor
  · split_ifs <;> linarith
  · norm_num

theorem finite_target_not_threshold_right {k ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : ℝ) (vL : Fin 0 → ℝ) (vR : Fin 2 → ℝ) (h : vR 1 ≠ w) :
    ¬ ForceWord.ThresholdCondition (Fin.elim0 : Fin 0 → ℝ) ![ρ,k-6-ρ] w vL vR := by
  simp only [ForceWord.ThresholdCondition, Finset.sum_filter, Fin.sum_univ_two,
    Finset.univ_eq_empty, Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_one,
    h, ite_false, add_zero, not_or, not_le]
  constructor
  · norm_num
  · split_ifs <;> linarith

/-- A bounded enclosure away from the finite target gives a strict
pre-lifetime exit for the actual left-seed evolution. -/
theorem finite_target_left_exit {k ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x < 0)
    {w b : ℝ≥0 → ℝ} {vL : Fin 2 → ℝ≥0 → ℝ}
    {vR : Fin 0 → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hP : IsIntegratedSLEPath k ![0,x] (Fin.elim0 : Fin 0 → ℝ)
      ![ρ,k-6-ρ] Fin.elim0 w vL vR b ζ)
    (hb : Continuous b) {E : Set ℂ} {R d : ℝ} (hR : 0 < R)
    (hER : E ⊆ closedBall (0 : ℂ) R) (hE : IsHPHull E)
    (h0E : (0 : ℂ) ∈ closure E) (hd : 0 < d)
    (hpE : Disjoint (ball (x : ℂ) d) E) (N : ℝ≥0) :
    (lifeExit w ζ E N : ℝ≥0∞) < ζ :=
  lifeExit_lt_of_protected_left hP hb hR hER hE h0E
    (j := 1) (fun i => by fin_cases i <;> decide) hd
    (by simpa using hpE) (by simpa using hx.ne)
    (finite_target_not_threshold_left hρ) N

/-- The reflected right-seed evolution has the same protected exit bound. -/
theorem finite_target_right_exit {k ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 < x)
    {w b : ℝ≥0 → ℝ} {vL : Fin 0 → ℝ≥0 → ℝ}
    {vR : Fin 2 → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hP : IsIntegratedSLEPath k (Fin.elim0 : Fin 0 → ℝ) ![0,x]
      Fin.elim0 ![ρ,k-6-ρ] w vL vR b ζ)
    (hb : Continuous b) {E : Set ℂ} {R d : ℝ} (hR : 0 < R)
    (hER : E ⊆ closedBall (0 : ℂ) R) (hE : IsHPHull E)
    (h0E : (0 : ℂ) ∈ closure E) (hd : 0 < d)
    (hpE : Disjoint (ball (x : ℂ) d) E) (N : ℝ≥0) :
    (lifeExit w ζ E N : ℝ≥0∞) < ζ :=
  lifeExit_lt_of_protected hP hb hR hER hE h0E
    (fun i => i.elim0) (fun i => i.elim0)
    (j := 1) (fun i => by fin_cases i <;> decide) hd
    (by simpa using hpE) (by simpa using hx.ne')
    (finite_target_not_threshold_right hρ) N

end IGBlueprint.Lib.N3_2
