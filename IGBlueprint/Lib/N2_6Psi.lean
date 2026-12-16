import IGBlueprint.Lib.N2_6Clock

/-!
# Node 2.6: the Lyapunov function with offset and clock terms, and its drift

On the coordinates of a run (`N = V₊ - W`, `M = W - V₋`, `G = N + M`, `x = N/G`, inner right gaps
`D_i = V_i - W ≤ N` with offsets `δ_i = N - D_i`, inner left gaps `D_j = W - V_j ≤ M` with offsets
`ε_j = M - D_j`) take
`Ψ = x^p + Σ_{i ∈ S} (|ρ_i|/2) (δ_i/G)^p - Σ_j (|l_j|/2)(1+θ)^{1-p} (1 - ε_j/G)^p + k log G`,
`k = qpm/8`. The offset terms absorb the corrections of the printed proof pointwise (`offset_le`,
`left_offset_split`), and `log G` has drift exactly the clock rate `2/(NM)`. So the drift of `Ψ` is
`≤ 0` (`psi_drift_le`), and optional stopping bounds `k E[clock]` by the oscillation of the bounded
part of `Ψ`. The right offsets are needed only for marks strictly inside (`S`); for the others
`δ_i = 0` and their correction vanishes.
-/

set_option autoImplicit false
noncomputable section

open Finset

namespace IGBlueprint.Lib.N2_6

/-- **The drift of `Ψ` is nonpositive.** The left side is the drift of `Ψ` along the evolution
written out in the rates: the Jacobi part (`jacobi_drift`), the right corrections
`p x^{p-1} ρ_i (1/D_i - 1/N)/G`, the left corrections `-p x^{p-1} l_j (1/D_j - 1/M)/G`, the drifts
of the right offset terms (`i ∈ S`), of the left offset terms, and of `k log G`. -/
theorem psi_drift_le {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] (S : Finset ιR)
    {q p N M θ : ℝ} (ρ DR : ιR → ℝ) (l DL : ιL → ℝ)
    (hq : 0 < q) (hp : 0 < p) (hp1 : p ≤ 1) (hN : 0 < N) (hM : 0 < M) (hθ : 0 < θ)
    (hpA : p < 1 - 2 * (2 + ∑ i, ρ i) / q) (hB : 0 < 2 * (2 + ∑ j, l j) / q)
    (hJ : 0 < Fintype.card ιL)
    (hθl : ∀ j, 4 * |l j| * (Fintype.card ιL : ℝ) ≤
      θ * (q * min (1 - 2 * (2 + ∑ i, ρ i) / q - p) (2 * (2 + ∑ j, l j) / q)))
    (hDR : ∀ i, 0 < DR i) (hDRN : ∀ i, DR i ≤ N) (hS : ∀ i ∈ S, DR i < N)
    (hSc : ∀ i ∉ S, DR i = N) (hDL : ∀ j, 0 < DL j) (hDLM : ∀ j, DL j ≤ M) :
    p * (N / (N + M)) ^ (p - 1) * (((2 + ∑ i, ρ i) / N - (2 + ∑ j, l j) / M) / (N + M)) +
        q / 2 * (p * (p - 1) * (N / (N + M)) ^ (p - 2)) / (N + M) ^ 2 +
      ∑ i, p * (N / (N + M)) ^ (p - 1) * (ρ i * (1 / DR i - 1 / N) / (N + M)) +
      ∑ j, -(p * (N / (N + M)) ^ (p - 1) * (l j * (1 / DL j - 1 / M) / (N + M))) +
      ∑ i ∈ S, |ρ i| / 2 * (p * ((N - DR i) / (N + M)) ^ (p - 1) *
        ((2 / N - 2 / DR i) / (N + M) - (N - DR i) / (N + M) * (2 / N + 2 / M) / (N + M))) +
      ∑ j, |l j| / 2 * (p * ((1 - (M - DL j) / (N + M)) / (1 + θ)) ^ (p - 1) *
        ((2 / M - 2 / DL j) / (N + M) - (M - DL j) / (N + M) * (2 / N + 2 / M) / (N + M))) +
      q * p * min (1 - 2 * (2 + ∑ i, ρ i) / q - p) (2 * (2 + ∑ j, l j) / q) / 8 *
        (2 / (N * M)) ≤ 0 := by
  set c := ∑ i, ρ i with hc
  set o := ∑ j, l j with ho
  set m := min (1 - 2 * (2 + c) / q - p) (2 * (2 + o) / q) with hmdef
  have hG : 0 < N + M := add_pos hN hM
  have hx0 : 0 < N / (N + M) := div_pos hN hG
  have hx1 : N / (N + M) ≤ 1 := (div_le_one hG).2 (by linarith)
  have hy : 1 ≤ (N / (N + M)) ^ (p - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by linarith)
  have hm : 0 < m := lt_min (by linarith) hB
  have hjac := jacobi_drift (c := c) (o := o) (p := p) hq.ne' hN hM
  set br := (1 - 2 * (2 + c) / q - p) * (1 - N / (N + M)) + 2 * (2 + o) / q * (N / (N + M))
    with hbrdef
  have hbr : m ≤ br := by
    have h1 : m ≤ 1 - 2 * (2 + c) / q - p := min_le_left _ _
    have h2 : m ≤ 2 * (2 + o) / q := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hx1),
      mul_le_mul_of_nonneg_right h2 hx0.le]
  have hNM : 0 < N * M := mul_pos hN hM
  have hpy : 0 ≤ p * (N / (N + M)) ^ (p - 1) := mul_nonneg hp.le (by linarith)
  have hG' : 0 ≤ 2 / N + 2 / M := by positivity
  set J : ℝ := (Fintype.card ιL : ℝ) with hJdef
  have hJ' : 0 < J := by rw [hJdef]; exact_mod_cast hJ
  -- the right marks
  have E2 : ∑ i, p * (N / (N + M)) ^ (p - 1) * (ρ i * (1 / DR i - 1 / N) / (N + M)) +
      ∑ i ∈ S, |ρ i| / 2 * (p * ((N - DR i) / (N + M)) ^ (p - 1) *
        ((2 / N - 2 / DR i) / (N + M) - (N - DR i) / (N + M) * (2 / N + 2 / M) / (N + M))) ≤ 0 := by
    have hzero : ∀ i ∈ (univ : Finset ιR), i ∉ S →
        p * (N / (N + M)) ^ (p - 1) * (ρ i * (1 / DR i - 1 / N) / (N + M)) = 0 := by
      intro i _ hi
      rw [hSc i hi, sub_self, mul_zero, zero_div, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i hi => ?_
    have hu : 0 ≤ 1 / DR i - 1 / N := sub_nonneg.2 (one_div_le_one_div_of_le (hDR i) (hDRN i))
    have h1 : ρ i * (1 / DR i - 1 / N) ≤ |ρ i| * (1 / DR i - 1 / N) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hu
    have hA : p * (N / (N + M)) ^ (p - 1) * (ρ i * (1 / DR i - 1 / N) / (N + M)) ≤
        |ρ i| / 2 * (p * (N / (N + M)) ^ (p - 1) * (-(2 / N - 2 / DR i) / (N + M))) := by
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hG.le) hpy
      have e1 : |ρ i| / 2 * (p * (N / (N + M)) ^ (p - 1) * (-(2 / N - 2 / DR i) / (N + M))) =
          p * (N / (N + M)) ^ (p - 1) * (|ρ i| * (1 / DR i - 1 / N) / (N + M)) := by ring
      rw [e1]
      exact h2
    have hδ : 0 < N - DR i := sub_pos.2 (hS i hi)
    have hδ' : 2 / N - 2 / DR i ≤ 0 :=
      sub_nonpos.2 (div_le_div_of_nonneg_left zero_le_two (hDR i) (hDRN i))
    have h := offset_le (p := p) (δ := N - DR i) (δ' := 2 / N - 2 / DR i) (N := N) (G := N + M)
      (G' := 2 / N + 2 / M) hG hδ (by linarith [hDR i]) hδ' hG' hp.le hp1
    have hB' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ |ρ i| / 2 by positivity)
    linear_combination hA + hB'
  -- the left marks
  have E3 : ∑ j, -(p * (N / (N + M)) ^ (p - 1) * (l j * (1 / DL j - 1 / M) / (N + M))) +
      ∑ j, |l j| / 2 * (p * ((1 - (M - DL j) / (N + M)) / (1 + θ)) ^ (p - 1) *
        ((2 / M - 2 / DL j) / (N + M) - (M - DL j) / (N + M) * (2 / N + 2 / M) / (N + M))) ≤
      q * p / 4 * (N / (N + M)) ^ (p - 1) * br / (N * M) := by
    rw [← Finset.sum_add_distrib]
    have hper : ∀ j ∈ (univ : Finset ιL),
        -(p * (N / (N + M)) ^ (p - 1) * (l j * (1 / DL j - 1 / M) / (N + M))) +
          |l j| / 2 * (p * ((1 - (M - DL j) / (N + M)) / (1 + θ)) ^ (p - 1) *
            ((2 / M - 2 / DL j) / (N + M) - (M - DL j) / (N + M) * (2 / N + 2 / M) / (N + M))) ≤
        q * p / 4 * (N / (N + M)) ^ (p - 1) * (br / J) / (N * M) := by
      intro j _
      have hD := hDL j
      have hε : 0 ≤ M - DL j := sub_nonneg.2 (hDLM j)
      have hmJ : 0 < m / J := div_pos hm hJ'
      have hbrJ : m / J ≤ br / J := div_le_div_of_nonneg_right hbr hJ'.le
      have hθJ : 4 * |l j| ≤ θ * (q * (m / J)) := by
        have h := hθl j
        rw [show θ * (q * (m / J)) = θ * (q * m) / J by ring, le_div_iff₀ hJ']
        exact h
      have h := left_offset_split (q := q) (l := l j) (m := m / J) (br := br / J) (p := p)
        (θ := θ) (N := N) (D := DL j) (ε := M - DL j) (M := M) (G := N + M)
        (G' := 2 / N + 2 / M) hq hmJ hbrJ hp hp1 hθ hθJ hN hD hε hG' (by ring) rfl
      have hv : 0 ≤ 1 / DL j - 1 / M := sub_nonneg.2 (one_div_le_one_div_of_le hD (hDLM j))
      have e3 : (1 / DL j - 1 / M) / (N + M) = (M - DL j) / (DL j * M * (N + M)) := by
        have := hD.ne'
        have := hM.ne'
        have := hG.ne'
        field_simp
      have e4 : (2 / M - 2 / DL j) / (N + M) = -(2 * (M - DL j) / (DL j * M * (N + M))) := by
        have := hD.ne'
        have := hM.ne'
        have := hG.ne'
        field_simp
        ring
      have hCL : -(p * (N / (N + M)) ^ (p - 1) * (l j * (1 / DL j - 1 / M) / (N + M))) ≤
          p * (N / (N + M)) ^ (p - 1) * (|l j| * (M - DL j) / (DL j * M * (N + M))) := by
        have h1 : -(l j * (1 / DL j - 1 / M)) ≤ |l j| * (1 / DL j - 1 / M) := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right (neg_le_abs _) hv
        have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hG.le) hpy
        have e5 : |l j| * (M - DL j) / (DL j * M * (N + M)) =
            |l j| * ((1 / DL j - 1 / M) / (N + M)) := by rw [e3]; ring
        rw [e5]
        have e6 : -(l j * (1 / DL j - 1 / M)) / (N + M) =
            -(l j * (1 / DL j - 1 / M) / (N + M)) := by ring
        rw [e6] at h2
        linear_combination h2
      rw [e4]
      linear_combination hCL + h
    calc _ ≤ ∑ _j : ιL, q * p / 4 * (N / (N + M)) ^ (p - 1) * (br / J) / (N * M) :=
          Finset.sum_le_sum hper
      _ = q * p / 4 * (N / (N + M)) ^ (p - 1) * br / (N * M) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hJdef]
          field_simp
  -- the final count
  have hyb : m ≤ (N / (N + M)) ^ (p - 1) * br := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy) (le_trans hm.le hbr)]
  have E4 : -(q * p / (2 * (N * M))) * (N / (N + M)) ^ (p - 1) * br +
      q * p / 4 * (N / (N + M)) ^ (p - 1) * br / (N * M) + q * p * m / 8 * (2 / (N * M)) ≤ 0 := by
    have e : -(q * p / (2 * (N * M))) * (N / (N + M)) ^ (p - 1) * br +
        q * p / 4 * (N / (N + M)) ^ (p - 1) * br / (N * M) + q * p * m / 8 * (2 / (N * M)) =
        q * p / (4 * (N * M)) * (m - (N / (N + M)) ^ (p - 1) * br) := by
      have := hNM.ne'
      field_simp
      ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linear_combination hjac + E2 + E3 + E4

end IGBlueprint.Lib.N2_6
