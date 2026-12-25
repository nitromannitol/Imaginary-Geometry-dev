import MoT.S03A6AB

/-!
# 3.A6a, part E: sum over the boxes

"At a free edge cover a band at height comparable to `r = 2^{-j}` by `O(1/r)` boxes of diameter `O(r)`. The power exceeds one if
`1/2 < p < min(1, 2/k)`. Sum over boxes." `Fin` is the finiteness of the moment with a measurable majorant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A6A

open MoT.Anc MoT.S03A1B MoT.S03F1 MoT.S03A5

variable {U : Window} {γ p : ℝ} {μ : Measure (Fld U)}

/-- A measurable majorant with mean at most `b` for the moment of the area of `S`. -/
def Maj (γ p : ℝ) (μ : Measure (Fld U)) (S : Set ℂ) (b : ℝ≥0∞) : Prop :=
  ∃ F : Fld U → ℝ≥0∞, Measurable F ∧ ∫⁻ h, F h ∂μ ≤ b ∧ ∀ᵐ h ∂μ, qArea γ h S ^ p ≤ F h

theorem Maj.mono (hp : 0 < p) {S T : Set ℂ} {b : ℝ≥0∞} (hST : S ⊆ T) (H : Maj γ p μ T b) : Maj γ p μ S b := by
  obtain ⟨F, h1, h2, h3⟩ := H
  exact ⟨F, h1, h2, h3.mono fun h hh => (ENNReal.rpow_le_rpow (measure_mono hST) hp.le).trans hh⟩

theorem Maj.union (hp : 0 < p) (hp1 : p ≤ 1) {S T : Set ℂ} {b c : ℝ≥0∞} (H : Maj γ p μ S b) (H' : Maj γ p μ T c) :
    Maj γ p μ (S ∪ T) (b + c) := by
  obtain ⟨F, h1, h2, h3⟩ := H
  obtain ⟨G, k1, k2, k3⟩ := H'
  refine ⟨fun h => F h + G h, h1.add k1, by rw [lintegral_add_left h1]; exact add_le_add h2 k2, ?_⟩
  filter_upwards [h3, k3] with h a1 a2
  exact ((ENNReal.rpow_le_rpow (measure_union_le _ _) hp.le).trans (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1)).trans (add_le_add a1 a2)

theorem Maj.empty (hp : 0 < p) : Maj γ p μ ∅ 0 :=
  ⟨fun _ => 0, measurable_const, by simp, ae_of_all _ fun h => by simp [ENNReal.zero_rpow_of_pos hp]⟩

theorem Maj.finset (hp : 0 < p) (hp1 : p ≤ 1) {ι : Type} (I : Finset ι) {S : ι → Set ℂ} {b : ℝ≥0∞} (H : ∀ i ∈ I, Maj γ p μ (S i) b) :
    Maj γ p μ (⋃ i ∈ I, S i) (I.card * b) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Maj.empty hp
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi]
    have := (H i (Finset.mem_insert_self _ _)).union hp hp1 (ih fun j hj => H j (Finset.mem_insert_of_mem hj))
    convert this using 1
    push_cast; ring

theorem Maj.iUnion (hp : 0 < p) (hp1 : p ≤ 1) {S : ℕ → Set ℂ} {b : ℕ → ℝ≥0∞} (H : ∀ j, Maj γ p μ (S j) (b j)) :
    Maj γ p μ (⋃ j, S j) (∑' j, b j) := by
  choose F h1 h2 h3 using H
  refine ⟨fun h => ∑' j, F j h, Measurable.tsum h1, ?_, ?_⟩
  · rw [lintegral_tsum fun j => (h1 j).aemeasurable]
    exact ENNReal.tsum_le_tsum h2
  · filter_upwards [ae_all_iff.2 h3] with h hh
    exact ((ENNReal.rpow_le_rpow (measure_iUnion_le _) hp.le).trans (tsum_rpow_le hp hp1 _)).trans (ENNReal.tsum_le_tsum hh)

/-- **Sum over the boxes.** -/
theorem sum_boxes {g : ℂ → ℂ → ℝ} (hg : Cts U g) (hμ : IsGauss U (lk 1 g) μ id)
    (hl : ∀ᵐ h ∂μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)) (hp : 0 < p) (h1 : p < 1) (hf : 1 < fexp γ p)
    {S : Set ℂ} {δ : ℝ} (hδ0 : 0 < δ) {M : ℝ} {c : ℕ → ℤ → ℂ} (hB : ∀ j, ∀ m ∈ ix j, Box U g (c j m) (-Real.log (bx δ j)) M)
    (cover : S ∩ points U ⊆ ⋃ j, ⋃ m ∈ ix j, Metric.ball (c j m) (bx δ j)) : ∃ b < ⊤, Maj γ p μ S b := by
  set r : ℕ → ℝ := bx δ with hr
  have r0 : ∀ j, 0 < r j := bx_pos hδ0
  have e : ∀ j, Real.exp (-(-Real.log (r j))) = r j := fun j => by rw [neg_neg, Real.exp_log (r0 j)]
  obtain ⟨C, hC, H⟩ := box_lim (γ := γ) hp h1 M
  have one : ∀ j, ∀ m ∈ ix j, Maj γ p μ (Metric.ball (c j m) (r j)) (ENNReal.ofReal (C * r j ^ fexp γ p)) := fun j m hm => by
    have := H U g μ hg hμ hl (c j m) _ (hB j m hm)
    rwa [e] at this
  have all := Maj.iUnion hp h1.le fun j => Maj.finset hp h1.le (ix j) (one j)
  have fin : ∑' j, ((ix j).card : ℝ≥0∞) * ENNReal.ofReal (C * r j ^ fexp γ p) < ⊤ := by
    set f := fexp γ p
    set θ : ℝ := 2 * (1 / 2) ^ f with hθ
    have t0 : 0 ≤ θ := by positivity
    have t1 : θ < 1 := by
      have : ((1 : ℝ) / 2) ^ f < (1 / 2) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hf
      rw [Real.rpow_one] at this
      rw [hθ]; linarith
    have bd : ∀ j, ((ix j).card : ℝ≥0∞) * ENNReal.ofReal (C * r j ^ f) ≤ ENNReal.ofReal (5 * C * δ ^ f * θ ^ j) := fun j => by
      have hcard : ((ix j).card : ℝ) ≤ 5 * 2 ^ j := by
        have h0 : (0 : ℤ) < 2 ^ j := by positivity
        have h2 : ((ix j).card : ℤ) = 2 * 2 ^ j + 3 := by
          unfold ix
          rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]; ring
        have h3 : ((ix j).card : ℝ) = 2 * 2 ^ j + 3 := by exact_mod_cast h2
        rw [h3]; linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := j)]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e5 : r j ^ f = δ ^ f * ((1 / 2) ^ f) ^ j := by
        rw [show r j = δ * (1 / 2) ^ j from rfl, Real.mul_rpow hδ0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ)]
      calc _ ≤ 5 * 2 ^ j * (C * r j ^ f) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (Real.rpow_nonneg (r0 j).le _))
        _ = _ := by rw [e5, hθ, mul_pow]; ring
    refine (ENNReal.tsum_le_tsum bd).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) ((summable_geometric_of_lt_one t0 t1).mul_left _)]
    exact ENNReal.ofReal_lt_top

  refine ⟨_, fin, ?_⟩
  · obtain ⟨F, f1, f2, f3⟩ := all
    refine ⟨F, f1, f2, ?_⟩
    filter_upwards [f3, hl] with h h3 h4
    refine le_trans (ENNReal.rpow_le_rpow ?_ hp.le) h3
    calc qArea γ h (S) ≤ qArea γ h ((S ∩ points U) ∪ (points U)ᶜ) := measure_mono fun z hz => by
          by_cases h : z ∈ points U
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr h
      _ ≤ qArea γ h (S ∩ points U) + qArea γ h (points U)ᶜ := measure_union_le _ _
      _ = qArea γ h (S ∩ points U) := by rw [h4.1, add_zero]
      _ ≤ _ := measure_mono cover

end MoT.S03A6A
