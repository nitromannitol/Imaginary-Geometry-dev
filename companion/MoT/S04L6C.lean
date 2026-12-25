import MoT.S04L6B
import MoT.S03A6B

/-!
# 4.L6, part C: moments per band (text `eq:radialmoment`)

The lateral moments are `S03A6B.band_moments` (3.A6b).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S04L6

open MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03S2

variable {γ α : ℝ}

/-! ## Sides -/

theorem sign_norm (s : Side) (t : ℝ) : ‖s.sign * t‖ = ‖t‖ := by
  cases s <;> simp [Side.sign]

/-- The part of the line whose image on the bank `s` is `B`. -/
theorem bankLen_apply (γ : ℝ) (h : HField) (s : Side) {B : Set ℝ} (mB : MeasurableSet B) :
    bankLen γ h s B = qLen γ h ((fun t => s.sign * t) ⁻¹' (B ∩ Ioi 0)) := by
  unfold bankLen
  rw [Measure.restrict_apply mB, Measure.map_apply (measurable_const_mul _) (mB.inter measurableSet_Ioi)]

/-- The interval `[e^x, e^{x+1}]` on the bank `s`. -/
def side (s : Side) (x : ℝ) : Set ℝ := (fun t => s.sign * t) ⁻¹' (Icc (Real.exp x) (Real.exp (x + 1)) ∩ Ioi 0)

theorem measurableSet_side (s : Side) (x : ℝ) : MeasurableSet (side s x) :=
  measurable_const_mul _ (measurableSet_Icc.inter measurableSet_Ioi)

theorem side_sub (s : Side) (x : ℝ) : side s x ⊆ bnd ℝ x := fun t ht => by
  have h1 : 0 < s.sign * t := ht.2
  have h2 : ‖t‖ = s.sign * t := by rw [← sign_norm s, Real.norm_of_nonneg h1.le]
  show ‖t‖ ∈ Icc (Real.exp x) (Real.exp (x + 1))
  rw [h2]; exact ht.1

theorem bankLen_side (γ : ℝ) (h : HField) (s : Side) (x : ℝ) :
    bankLen γ h s (Icc (Real.exp x) (Real.exp (x + 1))) = qLen γ h (side s x) := bankLen_apply γ h s measurableSet_Icc

/-! ## Moments per band -/

/-- The general bound on the bands `[-j-1,-j]` and `[j,j+1]`. -/
theorem band_moment {E H : Type} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace H]
    {v : ℝ} (hv : 0 ≤ v) {ν : Measure H} [SFinite ν] {M : C(ℝ, ℝ) × H → Measure E} {M₀ : H → Measure E} {lam d p : ℝ}
    (hl : 0 ≤ lam * d) (hp : 0 < p) (h : ∀ᵐ q ∂(radLaw v).prod ν, M q = (M₀ q.2).withDensity (wt lam d q.1))
    {ι : Type} {B : ι → ℝ → Set E} (hB : ∀ i x, B i x ⊆ bnd E x) (mB : ∀ i x, MeasurableSet (B i x))
    {K : ℝ≥0∞} (hK : K < ⊤) (h₀ : ∀ i x, ∫⁻ Y, M₀ Y (B i x) ^ p ∂ν ≤ K) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ j : ℕ, ∫⁻ q, M q (B i (-(j + 1))) ^ p ∂(radLaw v).prod ν ≤
      ENNReal.ofReal (C * Real.exp ((-(p * lam * d) + p ^ 2 * lam ^ 2 * v / 2) * j))) ∧
    ∀ i, ∀ j : ℕ, ∫⁻ q, M q (B i j) ^ p ∂(radLaw v).prod ν < ⊤ := by
  obtain ⟨C, hC, hW⟩ := lintegral_wS hv (p * lam)
  refine ⟨⟨C * K.toReal, by positivity, fun i j => ?_⟩, fun i j => ?_⟩
  · refine (moment_le hl hp h (hB i _) (mB i _)).trans ((mul_le_mul' (hW j).1 (mul_le_mul' le_rfl (h₀ i _))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    rw [show C * Real.exp ((p * lam) ^ 2 * v / 2 * j) * (Real.exp (p * lam * d * (-(j + 1) + 1)) * K.toReal) =
      C * K.toReal * (Real.exp ((p * lam) ^ 2 * v / 2 * j) * Real.exp (p * lam * d * (-(j + 1) + 1))) by ring, ← Real.exp_add]
    congr 2; ring
  · refine (moment_le hl hp h (hB i _) (mB i _)).trans_lt ?_
    exact ENNReal.mul_lt_top ((hW j).2.trans_lt ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((h₀ i _).trans_lt hK))

theorem drift_nonneg (hγ : γ ∈ Ioo 0 2) (hα : α < Q γ) : 0 ≤ γ * (Q γ - α) ∧ 0 ≤ γ / 2 * (Q γ - α) :=
  ⟨mul_nonneg hγ.1.le (by linarith), mul_nonneg (by linarith [hγ.1]) (by linarith)⟩

theorem prob_rad {v : ℝ} (hv : 0 ≤ v) : IsProbabilityMeasure (radLaw v) := (gpath_rad hv).prob

theorem exp_congr {C a b : ℝ} (h : a = b) (j : ℕ) : ENNReal.ofReal (C * Real.exp (a * j)) = ENNReal.ofReal (C * Real.exp (b * j)) := by rw [h]

/-- **Area on `ℍ`.** -/
theorem moment_H (hγ : γ ∈ Ioo 0 2) (hα : α < Q γ) {p : ℝ} (hp : 0 < p) (hp' : p < min 1 (2 / γ ^ 2)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∫⁻ h, qArea γ h (bnd ℂ (-(j + 1))) ^ p ∂modelH α ≤
      ENNReal.ofReal (C * Real.exp ((-(p * γ * (Q γ - α)) + p ^ 2 * γ ^ 2) * j))) ∧
    ∀ j : ℕ, ∫⁻ h, qArea γ h (bnd ℂ j) ^ p ∂modelH α < ⊤ := by
  obtain ⟨K, hK, h⟩ := (S03A6B.band_moments hγ).1 p hp hp'
  obtain ⟨⟨C, hC, h1⟩, h2⟩ := band_moment zero_le_two (M := fun q => qArea γ (insF hWin α q)) (M₀ := fun Y => qArea γ (latField γ Y))
    (drift_nonneg hγ hα).1 hp (area_H hγ α) (ι := Unit) (B := fun _ => bnd ℂ)
    (fun _ _ => Subset.rfl) (fun _ => measurableSet_bnd) hK fun _ => h
  have L := ins_law_H α
  rw [← L.2]
  refine ⟨⟨C, hC, fun j => ((lintegral_map_le _ L.1).trans (h1 () j)).trans_eq (exp_congr (by ring) j)⟩, fun j => (lintegral_map_le _ L.1).trans_lt (h2 () j)⟩

/-- **Area on `ℂ`.** -/
theorem moment_C (hγ : γ ∈ Ioo 0 2) (hα : α < Q γ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∫⁻ h, planeArea γ h (bnd ℂ (-(j + 1))) ^ p ∂modelC α ≤
      ENNReal.ofReal (C * Real.exp ((-(p * γ * (Q γ - α)) + p ^ 2 * γ ^ 2 / 2) * j))) ∧
    ∀ j : ℕ, ∫⁻ h, planeArea γ h (bnd ℂ j) ^ p ∂modelC α < ⊤ := by
  obtain ⟨K, hK, h⟩ := (S03A6B.band_moments hγ).2.1 p hp hp'
  obtain ⟨⟨C, hC, h1⟩, h2⟩ := band_moment zero_le_one (M := fun q => planeArea γ (insF ⊤ α q)) (M₀ := fun Y => planeArea γ (latField γ Y))
    (drift_nonneg hγ hα).1 hp (area_C hγ α) (ι := Unit) (B := fun _ => bnd ℂ)
    (fun _ _ => Subset.rfl) (fun _ => measurableSet_bnd) hK fun _ => h
  have L := ins_law_C α
  rw [← L.2]
  refine ⟨⟨C, hC, fun j => ((lintegral_map_le _ L.1).trans (h1 () j)).trans_eq (exp_congr (by ring) j)⟩, fun j => (lintegral_map_le _ L.1).trans_lt (h2 () j)⟩

theorem rpow_le_one_add {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ≥0∞) : x ^ p ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_one h hp).trans le_self_add
  · exact ((ENNReal.rpow_le_rpow_of_exponent_le h hp').trans_eq (ENNReal.rpow_one x)).trans le_add_self

/-- **Length.** -/
theorem moment_L (hγ : γ ∈ Ioo 0 2) (hα : α < Q γ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Side) (j : ℕ), ∫⁻ h, qLen γ h (side s (-(j + 1))) ^ p ∂modelH α ≤
      ENNReal.ofReal (C * Real.exp ((-(p * (γ / 2) * (Q γ - α)) + p ^ 2 * (γ / 2) ^ 2) * j))) ∧
    ∀ (s : Side) (j : ℕ), ∫⁻ h, qLen γ h (side s j) ^ p ∂modelH α < ⊤ := by
  obtain ⟨K, hK, h⟩ := (S03A6B.band_moments hγ).2.2
  obtain ⟨⟨C, hC, h1⟩, h2⟩ := band_moment zero_le_two (M := fun q => qLen γ (insF hWin α q)) (M₀ := fun Y => qLen γ (latField γ Y))
    (drift_nonneg hγ hα).2 hp (len_H hγ α) (B := side) side_sub measurableSet_side
    (K := 1 + K) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hK⟩) fun s x => by
      refine (lintegral_mono fun Y => rpow_le_one_add hp.le hp' _).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      simp only [← bankLen_side]
      exact add_le_add_right (h s x) _
  have L := ins_law_H α
  rw [← L.2]
  exact ⟨⟨C, hC, fun s j => ((lintegral_map_le _ L.1).trans (h1 s j)).trans_eq (exp_congr (by ring) j)⟩, fun s j => (lintegral_map_le _ L.1).trans_lt (h2 s j)⟩

end MoT.S04L6
