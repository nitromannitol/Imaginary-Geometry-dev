import IGBlueprint.Lib.N56_4FinRim
import IGBlueprint.Lib.N56_3Fin
import IGBlueprint.Lib.N56_4FinCht

/-!
# Node 56.4: the dimension of the contacts of the two walls in the charts of the banks

`walls_cl`: 56.3 for the two walls and their translates, on both sides. `side_dim`: the height gap `j r - P/2` has the dimension of the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N40_3Fin (of_plaw)
open IGBlueprint.Lib.N29_12Fin (lf lf_deck)
open IGBlueprint.Lib.N55_1Fin (wa wc half_period lam_dual period_dual dual_pos)

variable {K ρ : ℝ} {p : Seed}

theorem side_dim (hK : 4 < K) (ρ : ℝ) (j : ℕ) :
    oneSidedDimension (dual K) (j * ((ρ + 2) * lam K) - period (dual K) / 2) = circleDimension K ρ j := by
  have h : 0 < lam (dual K) := div_pos Real.pi_pos (Real.sqrt_pos.2 (dual_pos hK))
  have h0 : K ≠ 0 := by linarith
  have e : ((j : ℝ) * ((ρ + 2) * lam K) - period (dual K) / 2) / lam (dual K) = (j * (ρ + 2) - (K / 2 - 2)) * (4 / K) := by
    rw [period_dual hK, lam_dual hK, div_eq_iff h.ne']; ring
  unfold oneSidedDimension circleDimension
  rw [e]
  unfold dual
  field_simp
  ring

/-- **56.3 for the walls.** -/
theorem walls_cl (hp : p.sector K) (hr : period p.q / 2 < p.r) : ∀ᵐ x ∂wpField p.r, ∀ (i : ℤ) (j : ℕ), 1 ≤ j →
    j * p.r - period p.q / 2 < 2 * lp p.q →
    Cl (oneSidedDimension p.q (j * p.r - period p.q / 2)) (deck i ∘ (wc p x.rep).pos) (upSet (deck i ∘ (wc p x.rep).pos))
      (deck (i + j) ∘ (wa p x.rep).pos) ∧
    Cl (oneSidedDimension p.q (j * p.r - period p.q / 2)) (deck i ∘ (wa p x.rep).pos) (downSet (deck i ∘ (wa p x.rep).pos))
      (deck (i - j) ∘ (wc p x.rep).pos) := by
  have hg := hp.2.2.1
  have hk := N40_2Rep.sector_q_lt hp
  have hr0 := N21_2.seed_r_pos hg
  obtain ⟨Φ, S, F, hW⟩ := N54_3Fin.walls_step hg hk
  have := isProb_plaw hg
  filter_upwards [of_plaw hg (N56_3Fin.n56_3 p (plaw p) _ _ _ hg hk (N54_2Fin.frame_pair hg F (3*π/2) (π/2))), hW] with x h1 ⟨e1, e2⟩ i j hj hlt
  have hj' : p.r ≤ j * p.r := le_mul_of_one_le_left hr0.le (by exact_mod_cast hj)
  set Δ := j * p.r - period p.q / 2 with hΔd
  have hΔ0 : 0 < Δ := by linarith
  have ha : ∀ n : ℤ, (sheets p (π/2) (S (π/2) x.rep) n).pos = deck n ∘ (wa p x.rep).pos := fun n => by
    have h2 : (wa p x.rep).pos = lf p S x.rep (π/2) 0 := by unfold lf; rw [e1]; rfl
    rw [h2]; funext u
    show lf p S x.rep (π/2) n u = deck n (lf p S x.rep (π/2) 0 u)
    rw [← lf_deck, zero_add]
  have hc : ∀ n : ℤ, (sheets p (3*π/2) (S (3*π/2) x.rep) n).pos = deck n ∘ (wc p x.rep).pos := fun n => by
    have h2 : (wc p x.rep).pos = lf p S x.rep (3*π/2) 0 := by unfold lf; rw [e2]; rfl
    rw [h2]; funext u
    show lf p S x.rep (3*π/2) n u = deck n (lf p S x.rep (3*π/2) 0 u)
    rw [← lf_deck, zero_add]
  have hoff : ∀ m n : ℤ, (sheets p (3*π/2) (S (3*π/2) x.rep) m).offset - (sheets p (π/2) (S (π/2) x.rep) n).offset =
      (n - m) * p.r - period p.q / 2 := fun m n => by
    rw [half_period]
    show -(3*π/2) * p.σ - (m:ℝ) * p.r - (-(π/2) * p.σ - (n:ℝ) * p.r) = _
    ring
  constructor
  · intro I hI φ hφ
    have h2 := (h1 i (i + j)).1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    have h3 : (sheets p (3*π/2) (S (3*π/2) x.rep) i).offset - (sheets p (π/2) (S (π/2) x.rep) (i + j)).offset = Δ := by
      rw [hoff]; push_cast; ring
    unfold Passage.chartLaw at h2
    simp only [h3, abs_of_pos hΔ0] at h2
    have h4 := h2 ⟨hΔ0, hlt⟩ I univ hI isOpen_univ φ (by
      unfold Passage.bankChart
      rw [ite_eq_left (by linarith)]
      unfold Passage.above
      rw [hc]; exact hφ)
    simpa only [image_univ, ha] using h4
  · intro I hI φ hφ
    have h2 := (h1 (i - j) i).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    have h3 : (sheets p (π/2) (S (π/2) x.rep) i).offset - (sheets p (3*π/2) (S (3*π/2) x.rep) (i - j)).offset = -Δ := by
      rw [← neg_sub, hoff]; push_cast; ring
    unfold Passage.chartLaw at h2
    simp only [h3, abs_neg, abs_of_pos hΔ0] at h2
    have h4 := h2 ⟨hΔ0, hlt⟩ I univ hI isOpen_univ φ (by
      unfold Passage.bankChart
      rw [ite_eq_right (by linarith)]
      unfold Passage.below
      rw [ha]; exact hφ)
    simpa only [image_univ, hc] using h4

end IGBlueprint.Lib.N56_4Fin
