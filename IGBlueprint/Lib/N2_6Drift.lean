import IGBlueprint.Lib.N2_6Exit

/-!
# Node 2.6: the drift inequality in the form used for the Itô step

The right offset terms use `ψ_η(e) = 2((e+η)/2)^p`, smooth for `e > -η`, so that marks sitting
on the outer right mark (`δ = 0`) need no separate treatment. Its derivative
`p((e+η)/2)^{p-1}` dominates `p x^{p-1}` as soon as `e ≤ x` and `η ≤ x`; before the exit time
`x ≥ η`. All right marks are allowed (`0 < D_i ≤ N`). The left offset terms are those of
`N2_6Psi`. The statement is written with free variables `G`, `x`, `eR`, `eL` tied by equations,
so that it can be matched syntactically with the generator of the observable.
-/

set_option autoImplicit false
noncomputable section

open Finset

namespace IGBlueprint.Lib.N2_6

/-- One right mark: the correction plus the drift of its offset term is `≤ 0`. -/
theorem right_term_le {p η N D G G' ρ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η)
    (hG : 0 < G) (hD : 0 < D) (hDN : D ≤ N) (hηx : η ≤ N / G) (hG' : 0 ≤ G') :
    p * (N / G) ^ (p - 1) * (ρ * (1 / D - 1 / N) / G) +
      |ρ| / 2 * (p * (((N - D) / G + η) / 2) ^ (p - 1) *
        ((2 / N - 2 / D) / G - (N - D) / G * G' / G)) ≤ 0 := by
  have hN : 0 < N := lt_of_lt_of_le hD hDN
  set y := (N / G) ^ (p - 1) with hydef
  set e := (N - D) / G with hedef
  set z := ((e + η) / 2) ^ (p - 1) with hzdef
  have he0 : 0 ≤ e := div_nonneg (sub_nonneg.2 hDN) hG.le
  have hex : e ≤ N / G := div_le_div_of_nonneg_right (by linarith) hG.le
  have hb : 0 < (e + η) / 2 := by positivity
  have hyz : y ≤ z :=
    Real.rpow_le_rpow_of_nonpos hb (by linarith) (by linarith)
  have hy0 : 0 ≤ y := Real.rpow_nonneg (div_nonneg hN.le hG.le) _
  have hz0 : 0 ≤ z := Real.rpow_nonneg hb.le _
  set u := 1 / D - 1 / N with hudef
  have hu : 0 ≤ u := sub_nonneg.2 (one_div_le_one_div_of_le hD hDN)
  have e1 : 2 / N - 2 / D = -2 * u := by
    rw [hudef]
    ring
  rw [e1]
  have h1 : ρ * u ≤ |ρ| * u := mul_le_mul_of_nonneg_right (le_abs_self _) hu
  have h2 : y * (ρ * u) ≤ z * (|ρ| * u) :=
    (mul_le_mul_of_nonneg_left h1 hy0).trans
      (mul_le_mul_of_nonneg_right hyz (mul_nonneg (abs_nonneg _) hu))
  have h3 : 0 ≤ |ρ| / 2 * p * z * (e * G' / G) := by
    have : 0 ≤ e * G' / G := div_nonneg (mul_nonneg he0 hG') hG.le
    positivity
  have e2 : p * y * (ρ * u / G) + |ρ| / 2 * (p * z * (-2 * u / G - e * G' / G)) =
      p / G * (y * (ρ * u) - z * (|ρ| * u)) - |ρ| / 2 * p * z * (e * G' / G) := by
    ring
  rw [e2]
  have h4 : p / G * (y * (ρ * u) - z * (|ρ| * u)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg hp.le hG.le) (by linarith)
  linarith

/-- The left marks: corrections plus offset drifts are at most half the main drift. -/
theorem left_sum_le {ιL : Type*} [Fintype ιL] {q p N M θ m br : ℝ} (l DL : ιL → ℝ)
    (hq : 0 < q) (hp : 0 < p) (hp1 : p ≤ 1) (hN : 0 < N) (hM : 0 < M) (hθ : 0 < θ)
    (hm : 0 < m) (hbr : m ≤ br) (hJ : 0 < Fintype.card ιL)
    (hθl : ∀ j, 4 * |l j| * (Fintype.card ιL : ℝ) ≤ θ * (q * m))
    (hDL : ∀ j, 0 < DL j) (hDLM : ∀ j, DL j ≤ M) :
    ∑ j, -(p * (N / (N + M)) ^ (p - 1) * (l j * (1 / DL j - 1 / M) / (N + M))) +
      ∑ j, |l j| / 2 * (p * ((1 - (M - DL j) / (N + M)) / (1 + θ)) ^ (p - 1) *
        ((2 / M - 2 / DL j) / (N + M) - (M - DL j) / (N + M) * (2 / N + 2 / M) / (N + M))) ≤
      q * p / 4 * (N / (N + M)) ^ (p - 1) * br / (N * M) := by
  have hG : 0 < N + M := add_pos hN hM
  have hx0 : 0 < N / (N + M) := div_pos hN hG
  have hpy : 0 ≤ p * (N / (N + M)) ^ (p - 1) := mul_nonneg hp.le (Real.rpow_nonneg hx0.le _)
  have hG' : 0 ≤ 2 / N + 2 / M := by positivity
  set J : ℝ := (Fintype.card ιL : ℝ) with hJdef
  have hJ' : 0 < J := by rw [hJdef]; exact_mod_cast hJ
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

/-- **The drift of the observable is nonpositive** (all right marks, `ψ_η` offsets). -/
theorem drift_le {ιR ιL : Type*} [Fintype ιR] [Fintype ιL]
    {q p η θ N M G x : ℝ} (ρ DR eR : ιR → ℝ) (l DL eL : ιL → ℝ)
    (hq : 0 < q) (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) (hN : 0 < N) (hM : 0 < M) (hθ : 0 < θ)
    (hpA : p < 1 - 2 * (2 + ∑ i, ρ i) / q) (hB : 0 < 2 * (2 + ∑ j, l j) / q)
    (hJ : 0 < Fintype.card ιL)
    (hθl : ∀ j, 4 * |l j| * (Fintype.card ιL : ℝ) ≤
      θ * (q * min (1 - 2 * (2 + ∑ i, ρ i) / q - p) (2 * (2 + ∑ j, l j) / q)))
    (hGe : G = N + M) (hxe : x = N / G) (heR : ∀ i, eR i = (N - DR i) / G)
    (heL : ∀ j, eL j = (M - DL j) / G) (hηx : η ≤ x)
    (hDR : ∀ i, 0 < DR i) (hDRN : ∀ i, DR i ≤ N) (hDL : ∀ j, 0 < DL j)
    (hDLM : ∀ j, DL j ≤ M) :
    p * x ^ (p - 1) * (((2 + ∑ i, ρ i) / N - (2 + ∑ j, l j) / M) / G) +
        q / 2 * (p * (p - 1) * x ^ (p - 2)) / G ^ 2 +
      ∑ i, p * x ^ (p - 1) * (ρ i * (1 / DR i - 1 / N) / G) +
      ∑ j, -(p * x ^ (p - 1) * (l j * (1 / DL j - 1 / M) / G)) +
      ∑ i, |ρ i| / 2 * (p * ((eR i + η) / 2) ^ (p - 1) *
        ((2 / N - 2 / DR i) / G - eR i * (2 / N + 2 / M) / G)) +
      ∑ j, |l j| / 2 * (p * ((1 - eL j) / (1 + θ)) ^ (p - 1) *
        ((2 / M - 2 / DL j) / G - eL j * (2 / N + 2 / M) / G)) +
      q * p * min (1 - 2 * (2 + ∑ i, ρ i) / q - p) (2 * (2 + ∑ j, l j) / q) / 8 *
        (2 / (N * M)) ≤ 0 := by
  subst hGe hxe
  simp only [heR, heL]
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
  have hG' : 0 ≤ 2 / N + 2 / M := by positivity
  have E2 : ∑ i, p * (N / (N + M)) ^ (p - 1) * (ρ i * (1 / DR i - 1 / N) / (N + M)) +
      ∑ i, |ρ i| / 2 * (p * (((N - DR i) / (N + M) + η) / 2) ^ (p - 1) *
        ((2 / N - 2 / DR i) / (N + M) - (N - DR i) / (N + M) * (2 / N + 2 / M) / (N + M))) ≤
        0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ => ?_
    have h := right_term_le (ρ := ρ i) hp hp1 hη hG (hDR i) (hDRN i) hηx hG'
    have e : (N - DR i) / (N + M) * (2 / N + 2 / M) / (N + M) =
        (N - DR i) / (N + M) * (2 / N + 2 / M) / (N + M) := rfl
    linear_combination h
  have E3 := left_sum_le l DL hq hp hp1 hN hM hθ hm hbr hJ hθl hDL hDLM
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
