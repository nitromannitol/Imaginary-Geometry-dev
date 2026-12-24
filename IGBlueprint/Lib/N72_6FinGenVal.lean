import IGBlueprint.Lib.N72_5FinHgt
import IGBlueprint.Lib.N72_4FinHgt

/-!
# Node 72.6, `GenStep`: the values on the circle

`harm_cis`: the harmonic function of the marked word at a point of the circle off the marks. `ev_val`: the same near such a point, on every sheet, with one partial
sum of the weights. `cover_eq`: with the added function of a cell these values are the heights of the cover.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Gen

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (circleMark markedWord marked_ordered marked_total)
open IGBlueprint.Lib.N72_2Fin.Fo (marked_gap gap_iff sum_le)
open IGBlueprint.Lib.N21_1 (A A_eq_of harmonic_cis)

variable {p : ConeProfile}

theorem K_pos (hp : p.good) : 0 < p.K := by linarith [hp.1]

/-- The strength of the marks. -/
theorem str_eq (p : ConeProfile) : p.circular.strength p.K = chi p.K + (2 + p.c) / (2 * Real.sqrt p.K) := by
  unfold CircleWord.strength; rw [N72_4Fin.circular_total]

/-- The value of the harmonic function at the angle `ψ`, on the sheet `j`, with the partial sum `S`. -/
def valC (p : ConeProfile) (S : ℝ) (b : ℝ) : ℝ :=
  3 * π / 2 * chi (dual p.K) + lam p.K * (1 + S) - b * (p.circular.strength p.K - chi p.K)

/-- **The harmonic function on the circle off the marks.** -/
theorem harm_cis (hp : p.good) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (2 * π)) (hm : ¬circleMark p a) :
    (markedWord p).harmonic p.K p.C (cis a) = valC p (p.clockwiseSum a) a := by
  have hs := Real.sqrt_pos.2 (K_pos hp)
  have h1 := congrFun (harmonic_cis (markedWord p) p.K p.C) a
  simp only [Function.comp_apply] at h1
  have hw : (markedWord p).w = 0 := rfl
  have hA0 : A (a - (markedWord p).w) = a / 2 - π / 2 := by
    rw [hw, A_eq_of (k := 0) (by push_cast; constructor <;> linarith [ha.1, ha.2])]; push_cast; ring
  have hA : ∀ i, A (a - (markedWord p).v i) = (a - (markedWord p).v i) / 2 + π / 2 - if (markedWord p).gap i ≤ a then π else 0 := fun i => by
    have h2 := (marked_ordered hp).2 i
    have h3 : (markedWord p).v i ≠ a := fun e => hm ((gap_iff ha).1 ⟨i, by rw [marked_gap, e]⟩)
    rw [marked_gap] at h2 ⊢
    by_cases h : (markedWord p).v i ≤ a
    · have h4 := lt_of_le_of_ne h h3
      rw [ite_eq_left h, A_eq_of (k := 0) (by push_cast; constructor <;> linarith [h2.1, ha.2])]; push_cast; ring
    · have h4 := not_le.1 h
      rw [ite_eq_right h, A_eq_of (k := -1) (by push_cast; constructor <;> linarith [h2.2, ha.1])]; push_cast; ring
  have h4 : ∑ i, (markedWord p).ρ i / Real.sqrt p.K * A (a - (markedWord p).v i) =
      (p.c * (a / 2 + π / 2) - (∑ i, (markedWord p).ρ i * (markedWord p).v i) / 2 - π * p.clockwiseSum a) / Real.sqrt p.K := by
    rw [← sum_le hp hm, ← marked_total p]
    unfold CircleWord.total
    rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA i]
    split_ifs <;> ring
  rw [h1, h4, hA0, hw]
  unfold valC ConeProfile.C
  rw [str_eq, show lam p.K = π / Real.sqrt p.K from rfl]
  unfold period
  field_simp
  ring

/-- **Near a point off the marks, on every sheet.** -/
theorem ev_val (hp : p.good) {φ a : ℝ} {j : ℤ} (ha : a ∈ Ioo (0 : ℝ) (2 * π)) (hφ : φ = a + 2 * π * j) (hm : ¬circleMark p a) :
    ∀ᶠ ψ in 𝓝 φ, ContinuousAt ((markedWord p).harmonic p.K p.C) (cis ψ) ∧
      (markedWord p).harmonic p.K p.C (cis ψ) = valC p (p.clockwiseSum a) (ψ - 2 * π * j) := by
  have hg : ∀ i, (markedWord p).gap i ≠ a := fun i e => hm ((gap_iff ha).1 ⟨i, e⟩)
  have h1 : ∀ᶠ b in 𝓝 a, b ∈ Ioo (0 : ℝ) (2 * π) ∧ ∀ i, (markedWord p).gap i ≠ b ∧ ((markedWord p).gap i ≤ b ↔ (markedWord p).gap i ≤ a) := by
    have h0 : ∀ᶠ b in 𝓝 a, b ∈ Ioo (0 : ℝ) (2 * π) := Ioo_mem_nhds ha.1 ha.2
    refine h0.and (eventually_all.2 fun i => ?_)
    rcases lt_or_gt_of_ne (hg i) with h | h
    · filter_upwards [lt_mem_nhds h] with b hb using ⟨hb.ne, iff_of_true hb.le h.le⟩
    · filter_upwards [gt_mem_nhds h] with b hb using ⟨hb.ne', iff_of_false hb.not_ge h.not_ge⟩
  have h2 : Tendsto (fun ψ : ℝ => ψ - 2 * π * j) (𝓝 φ) (𝓝 a) := by
    have h3 : Continuous fun ψ : ℝ => ψ - 2 * π * j := by fun_prop
    have h4 := h3.tendsto φ
    rwa [show φ - 2 * π * j = a by rw [hφ]; ring] at h4
  filter_upwards [h2.eventually h1] with ψ ⟨hb, hi⟩
  set b := ψ - 2 * π * j with hbd
  have hmb : ¬circleMark p b := fun h => by
    obtain ⟨i, e⟩ := (gap_iff hb).2 h; exact (hi i).1 e
  have hS : p.clockwiseSum b = p.clockwiseSum a := by
    rw [← sum_le hp hmb, ← sum_le hp hm]
    exact Finset.sum_congr rfl fun i _ => if_congr (hi i).2 rfl rfl
  have hc : cis ψ = cis b := (N21_1.cis_sub_int ψ j).symm
  rw [hc]
  refine ⟨N29_1.harmonic_continuousAt_cis _ _ _ _ ?_ fun i => (N72_2Fin.Fo.tie_marks hp hb hmb i).symm, by rw [harm_cis hp hb hmb, hS]⟩
  intro e
  have := N72_2Fin.Fo.cis_inj hb (y := 0) ⟨le_rfl, by positivity⟩ e
  exact hb.1.ne' this

/-- **The heights of the cover.** `ψ` is the angle on the sheet `j`, `n` a number of turns. -/
theorem cover_eq (hp : p.good) {t φ a : ℝ} {j : ℤ} (ht : t = -1 / φ) (ha : a ∈ Ioo (0 : ℝ) (2 * π)) (hφ : φ = a + 2 * π * j) (h0 : φ ≠ 0) (ψ n : ℝ) :
    chi p.K * (n + ψ - π / 2) - p.circular.strength p.K * ψ - valC p (p.clockwiseSum a) (ψ - 2 * π * j) =
      p.coverHeight t - chi (dual p.K) * (2 * (t : ℂ).arg + n) := by
  rw [N72_5Fin.cover_val (p := p) (a := a) (j := j) ht ha hφ h0]
  obtain ⟨-, k1, k2, -⟩ := N69_4Use.consts hp.1
  have hK := K_pos hp
  have hs := Real.sqrt_pos.2 hK
  have hl : lam p.K = π / Real.sqrt p.K := rfl
  have k3 : p.r = (p.c + 2) * lam p.K := by
    have := N17_1Fin.lam_pos hK
    unfold ConeProfile.c; field_simp; ring
  have k4 := N72_4Fin.chi_neg hK
  have k5 : 2 * π * (p.circular.strength p.K - chi p.K) = p.r := by
    rw [str_eq, k3, hl]; field_simp; ring
  unfold valC
  linear_combination (n - π / 2) * k4 - k1 - (1 / 2) * k2 - (j : ℝ) * k5

end IGBlueprint.Lib.N72_6Fin.Gen
