import IGBlueprint.Lib.ExtMillerWuWinA

/-!
# Miller–Wu, intersection dimension: the two-point moment of the weights
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open QuantumZipper QuantumZipper.RS InteractingSLE
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ r η d : ℝ} {m : Prm}

/-- The bound of the norm at a good point. -/
def nB (m : Prm) : ℝ := m.Λ * yU m.T₂ ^ (1 - m.δ)

/-- What is known at a good point. -/
theorem ev_facts (hm : m.Ok κ r η d 6) (h : Gb P B) {x y : ℝ} (hx : 1 ≤ x) (hx5 : x ≤ 5)
    (hy : 0 < y) (hy1 : y ≤ 1) (hK : m.K * y ≤ 1) {ω : Ω} (hω : ω ∈ m.ev κ B (zp x y)) :
    yL m.Λ m.δ m.T₁ m.T₂ ≤ (revMap (drive κ B ω) m.T₂ (zp x y)).im ∧
      ‖revMap (drive κ B ω) m.T₂ (zp x y)‖ ≤ nB m := by
  obtain ⟨n1, n2⟩ := norm_zp hx hx5 hy hy1
  have hz : 0 < (zp x y).im := hy
  have hT : (m.T₁ : ℝ) < m.T₂ := NNReal.coe_lt_coe.2 hm.hTT
  obtain ⟨u, hu, -, -, hG⟩ := Prm.ev_sub hm h hz hy1 (hK.trans hx) n2 hω
  refine ⟨hG.yL_le hu.2 hT, (hG.ang m.T₂ ⟨hu.2.trans hT.le, le_rfl⟩).trans ?_⟩
  have h1 := im_pos' (h.dc κ ω) (show zp x y ∈ H from hz) m.T₂.coe_nonneg
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1.le
    (h.im_le_yU (κ := κ) hz hy1 ω le_rfl) (by linarith [hm.B.hδ1])) (lam_pos hm).le

theorem pair_lt (hm : m.Ok κ r η d 6) (h : Gb P B) (hκ : 0 < κ) (hr : 0 ≤ r)
    (hag : gg κ r < rsLam κ r) {c Cg ε : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4)
    (hC1 : 12 * m.Λ / (1 - m.δ) ≤ Cg) (hC2 : 32 / gC m.Λ m.δ ≤ Cg ^ 2) (hC3 : 2 * yU m.T₂ ≤ Cg)
    (hε : 16 * c ^ 2 * rsLam κ r + (rsLam κ r + 2 * r - gg κ r) * m.δ / (1 - m.δ) ≤ ε)
    {x D y : ℝ} (hx : 1 ≤ x) (hx5 : x + D ≤ 5) (hy : 0 < y) (hy1 : y ≤ 1) (hK : m.K * y ≤ 1)
    (hD : 0 < D) (hD1 : D ≤ 1) (hyD : y ≤ c * D) :
    ∫⁻ ω, ENNReal.ofReal (wI m κ r B y x ω * wI m κ r B y (x + D) ω *
      ek (rsLam κ r) (revMap (drive κ B ω) m.T₂ (zp x y)) (revMap (drive κ B ω) m.T₂ (zp (x + D) y))) ∂P ≤
    ENNReal.ofReal ((1 + (2 * nB m) ^ rsLam κ r) * |cUp κ c r m.Λ m.δ m.T₁ Cg m.T₂| * 6 ^ (2 * r) *
      y ^ 2 * D ^ (-(rsLam κ r - gg κ r + ε))) := by
  have ha : 0 < rsLam κ r := (gg_nonneg hκ.le r).trans_lt hag
  obtain ⟨n1, n2⟩ := norm_zp hx (by linarith) hy hy1
  have hz : 0 < (zp x y).im := hy
  have hz' : 0 < (zp (x + D) y).im := hy
  have hT : (m.T₁ : ℝ) < m.T₂ := NNReal.coe_lt_coe.2 hm.hTT
  have eD : zp x y + D = zp (x + D) y := by apply Complex.ext <;> simp [zp]
  set S := m.ev κ B (zp x y) ∩ m.ev κ B (zp (x + D) y) with hS
  set Ce := 1 + (2 * nB m) ^ rsLam κ r with hCe
  have hnB : 0 ≤ nB m := by
    have := (lam_pos hm).le; have := one_le_yU m.T₂.coe_nonneg; unfold nB; positivity
  have hCe0 : 0 ≤ Ce := by positivity
  have hp := h.pair_upper hκ.le hz hy1 hm.A.hK0 (hK.trans hx) hD hD1 hc hc4 hyD hT (lam_pos hm)
    hm.B.hδ hm.B.hδ1 hC1 hC2 hC3 hr hag hε (S := S) (fun ω hω => ⟨Prm.ev_sub hm h hz hy1 (hK.trans hx) n2 hω.1, by
      rw [eD]
      exact Prm.ev_sub hm h hz' hy1 (hK.trans (by show (1 : ℝ) ≤ x + D; linarith))
        (norm_zp (by linarith) hx5 hy hy1).2 hω.2⟩)
  have hpt : ∀ ω, ENNReal.ofReal (wI m κ r B y x ω * wI m κ r B y (x + D) ω *
      ek (rsLam κ r) (revMap (drive κ B ω) m.T₂ (zp x y)) (revMap (drive κ B ω) m.T₂ (zp (x + D) y))) ≤
      ENNReal.ofReal (Ce * (y ^ (1 + gg κ r)) ^ 2) * S.indicator (fun ω =>
        ENNReal.ofReal (Real.exp (rsLam κ r * ld (drive κ B ω) (zp x y) m.T₂) *
          Real.exp (rsLam κ r * ld (drive κ B ω) (zp x y + D) m.T₂) *
          ddl (drive κ B ω) (zp x y) (zp x y + D) m.T₂ ^ (-rsLam κ r))) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [wI, wI, indicator_of_mem hω.1, indicator_of_mem hω.2, eD]
      have f1 := (ev_facts hm h hx (by linarith) hy hy1 hK hω.1).2
      have f2 := (ev_facts hm h (by linarith) hx5 hy hy1 hK hω.2).2
      set u := revMap (drive κ B ω) m.T₂ (zp x y)
      set v := revMap (drive κ B ω) m.T₂ (zp (x + D) y)
      have e1 : ddl (drive κ B ω) (zp x y) (zp (x + D) y) m.T₂ = ‖u - v‖ := by
        rw [ddl, norm_sub_rev]
      rw [e1]
      have hdpos : 0 < ‖u - v‖ := by
        rw [← e1, dl_eq (h.dc κ ω) (show zp x y ∈ H from hz) (show zp (x + D) y ∈ H from hz') m.T₂.coe_nonneg, ← eD]
        simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
        positivity
      have hdle : ‖u - v‖ ≤ 2 * nB m := (norm_sub_le _ _).trans (by linarith)
      have hek : ek (rsLam κ r) u v ≤ Ce * ‖u - v‖ ^ (-rsLam κ r) := by
        have h0 : 0 ≤ ‖u - v‖ ^ (-rsLam κ r) := by positivity
        refine max_le ?_ ?_
        · have h1 : 1 ≤ (2 * nB m) ^ rsLam κ r * ‖u - v‖ ^ (-rsLam κ r) := by
            rw [Real.rpow_neg hdpos.le, ← div_eq_mul_inv, one_le_div (by positivity)]
            exact Real.rpow_le_rpow hdpos.le hdle ha.le
          rw [hCe, add_mul, one_mul]; linarith
        · refine le_mul_of_one_le_left h0 ?_
          rw [hCe]; have : 0 ≤ (2 * nB m) ^ rsLam κ r := by positivity
          linarith
      set E1 := Real.exp (rsLam κ r * ld (drive κ B ω) (zp x y) m.T₂)
      set E2 := Real.exp (rsLam κ r * ld (drive κ B ω) (zp (x + D) y) m.T₂)
      have hE1 : 0 < E1 := Real.exp_pos _
      have hE2 : 0 < E2 := Real.exp_pos _
      set Y := y ^ (1 + gg κ r)
      have hY : 0 ≤ Y := Real.rpow_nonneg hy.le _
      calc Y * E1 * (Y * E2) * ek (rsLam κ r) u v ≤ Y * E1 * (Y * E2) * (Ce * ‖u - v‖ ^ (-rsLam κ r)) :=
            mul_le_mul_of_nonneg_left hek (by positivity)
        _ = _ := by ring
    · have : wI m κ r B y x ω * wI m κ r B y (x + D) ω = 0 := by
        rcases not_and_or.1 hω with h1 | h1
        · rw [wI, indicator_of_notMem h1]; ring
        · rw [wI, wI, indicator_of_notMem h1]; ring
      rw [this, zero_mul, ENNReal.ofReal_zero]; exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hp).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  show Ce * (y ^ (1 + gg κ r)) ^ 2 * (cUp κ c r m.Λ m.δ m.T₁ Cg m.T₂ * (y ^ (-gg κ r) *
    D ^ (-(rsLam κ r - gg κ r) - ε)) * (y ^ (-gg κ r) * ‖zp x y‖ ^ (2 * r))) ≤ _
  have e2 : y ^ (1 + gg κ r) * y ^ (-gg κ r) = y := by rw [← Real.rpow_add hy]; simp
  have e3 : Ce * (y ^ (1 + gg κ r)) ^ 2 * (cUp κ c r m.Λ m.δ m.T₁ Cg m.T₂ * (y ^ (-gg κ r) *
      D ^ (-(rsLam κ r - gg κ r) - ε)) * (y ^ (-gg κ r) * ‖zp x y‖ ^ (2 * r))) =
      Ce * cUp κ c r m.Λ m.δ m.T₁ Cg m.T₂ * ‖zp x y‖ ^ (2 * r) * y ^ 2 * D ^ (-(rsLam κ r - gg κ r + ε)) := by
    rw [show -(rsLam κ r - gg κ r) - ε = -(rsLam κ r - gg κ r + ε) by ring]
    linear_combination (Ce * cUp κ c r m.Λ m.δ m.T₁ Cg m.T₂ * ‖zp x y‖ ^ (2 * r) *
      D ^ (-(rsLam κ r - gg κ r + ε)) * (y ^ (1 + gg κ r) * y ^ (-gg κ r) + y)) * e2
  rw [e3]
  have h6 : ‖zp x y‖ ^ (2 * r) ≤ 6 ^ (2 * r) := Real.rpow_le_rpow (norm_nonneg _) n2 (by positivity)
  gcongr
  exact le_abs_self _

end IGBlueprint.Lib.ExtMillerWu
