import IGBlueprint.Lib.ExtMillerWuHit

/-!
# Miller–Wu, intersection dimension: how often a point is approached

`P(q_x ≥ Q) ≤ C (Q x)^{-(α-η)}` for the derivative ratio `q_x = g'(x)/(g(x)-V)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The two regimes of the test function. -/
theorem reach_split {A k η p b₁ : ℝ} (hA0 : 0 < A) (hk0 : 0 < k) (hη : 0 < η) (hp : 0 < p)
    (hb1 : 0 < b₁) (hb3 : b₁ ≤ 1) : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∀ w : ℝ, 0 < w →
      (w / (1 + w)) ^ p * -(η * w) + c₁ * ((w / (1 + w)) ^ b₁ * (-k + A * w)) + c₀ * (A * w) ≤ 0 := by
  set w₀ := k / (2 * A) with hw₀
  have hw0 : 0 < w₀ := by positivity
  set u := (w₀ / (1 + w₀)) ^ p with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  set c₁ := η * u / (2 * A) with hc₁
  have hc1 : 0 < c₁ := by positivity
  set c₀ := min (η * u / (2 * A)) (c₁ * k / (2 * A * (1 + w₀))) with hc₀
  have hc0 : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨c₀, c₁, hc0, hc1, fun w hw => ?_⟩
  have hY0 : 0 < (w / (1 + w)) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have hY1 : 0 < (w / (1 + w)) ^ b₁ := Real.rpow_pos_of_pos (by positivity) _
  have hψ1 : w / (1 + w) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hY1' : (w / (1 + w)) ^ b₁ ≤ 1 := Real.rpow_le_one (by positivity) hψ1 hb1.le
  have hηw : 0 < η * w := mul_pos hη hw
  rcases le_total w w₀ with h | h
  · have g1 : -k + A * w ≤ -(k / 2) := by
      have : A * w ≤ A * w₀ := mul_le_mul_of_nonneg_left h hA0.le
      have e : A * w₀ = k / 2 := by rw [hw₀]; field_simp
      linarith
    have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 hY1.le) hc1.le
    have g3 : w / (1 + w₀) ≤ (w / (1 + w)) ^ b₁ := by
      calc w / (1 + w₀) ≤ w / (1 + w) :=
            div_le_div_of_nonneg_left hw.le (by positivity) (by linarith)
        _ = (w / (1 + w)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) hψ1 hb3
    have g4 : c₀ * (A * w) ≤ c₁ * ((w / (1 + w)) ^ b₁ * (k / 2)) := by
      calc c₀ * (A * w) ≤ c₁ * k / (2 * A * (1 + w₀)) * (A * w) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = c₁ * (w / (1 + w₀) * (k / 2)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g3 (by positivity)) hc1.le
    have g5 : 0 < (w / (1 + w)) ^ p * (η * w) := mul_pos hY0 hηw
    linarith
  · have g1 : u ≤ (w / (1 + w)) ^ p := by
      refine Real.rpow_le_rpow (by positivity) ?_ hp.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_comm w w₀]
    have g2 : u * (η * w) ≤ (w / (1 + w)) ^ p * (η * w) :=
      mul_le_mul_of_nonneg_right g1 (by positivity)
    have g3 : c₀ * (A * w) ≤ u * (η * w) / 2 := by
      calc c₀ * (A * w) ≤ η * u / (2 * A) * (A * w) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = _ := by field_simp
    have g4 : c₁ * ((w / (1 + w)) ^ b₁ * (-k + A * w)) ≤ u * (η * w) / 2 := by
      calc c₁ * ((w / (1 + w)) ^ b₁ * (-k + A * w)) ≤ c₁ * (1 * (A * w)) := by
            refine mul_le_mul_of_nonneg_left ?_ hc1.le
            exact (mul_le_mul_of_nonneg_left (show -k + A * w ≤ A * w by linarith) hY1.le).trans
              (mul_le_mul_of_nonneg_right hY1' (by positivity))
        _ = _ := by rw [hc₁]; field_simp
    linarith

/-- The three terms of the test function balance. -/
theorem reach_real {κ n s η be : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hη : 0 < η) (hb : 0 < be)
    (hnb : n = κ * be / 2) :
    ∃ b₀ b₁ c₀ c₁ : ℝ, 0 < b₀ ∧ 0 < b₁ ∧ 0 < c₀ ∧ 0 < c₁ ∧ ∀ w : ℝ, 0 < w →
      (w / (1 + w)) ^ b₀ * (κ * (be - b₀) ^ 2 / 2 - n * (be - b₀) + (s * (be - b₀) - 2 * η) * w) +
      c₁ * ((w / (1 + w)) ^ b₁ * (κ * (be - b₁) ^ 2 / 2 - n * (be - b₁) +
        (s * (be - b₁) - 2 * η) * w)) + c₀ * ((s * be - 2 * η) * w) ≤ 0 := by
  obtain ⟨p₀, hp0, hp1, hp2⟩ : ∃ p₀, 0 < p₀ ∧ s * p₀ ≤ η ∧ p₀ ≤ be / 2 := by
    refine ⟨min (η / s) (be / 2), lt_min (by positivity) (by positivity), ?_, min_le_right _ _⟩
    have : min (η / s) (be / 2) ≤ η / s := min_le_left _ _
    rwa [le_div_iff₀ hs, mul_comm] at this
  obtain ⟨b₁, hb1, hb2, hb3⟩ : ∃ b₁ : ℝ, 0 < b₁ ∧ b₁ ≤ be / 2 ∧ b₁ ≤ 1 :=
    ⟨min (be / 2) 1, lt_min (by positivity) one_pos, min_le_left _ _, min_le_right _ _⟩
  have hbb : 0 < be - b₁ := by linarith
  have hbp : 0 < be - p₀ := by linarith
  have hA0 : 0 < s * be := by positivity
  have hk0 : 0 < κ * (be - b₁) * b₁ / 2 := by positivity
  obtain ⟨c₀, c₁, hc0, hc1, hw⟩ := reach_split hA0 hk0 hη hbp hb1 hb3
  refine ⟨be - p₀, b₁, c₀, c₁, hbp, hb1, hc0, hc1, fun w hw' => ?_⟩
  have e0 : κ * (be - (be - p₀)) ^ 2 / 2 - n * (be - (be - p₀)) = -(κ * p₀ * (be - p₀) / 2) := by
    rw [hnb]; ring
  have e1 : κ * (be - b₁) ^ 2 / 2 - n * (be - b₁) = -(κ * (be - b₁) * b₁ / 2) := by rw [hnb]; ring
  rw [e0, e1, show be - (be - p₀) = p₀ by ring]
  have h0 : 0 < κ * p₀ * (be - p₀) / 2 := by positivity
  have hY0 : 0 < (w / (1 + w)) ^ (be - p₀) := Real.rpow_pos_of_pos (by positivity) _
  have hY1 : 0 < (w / (1 + w)) ^ b₁ := Real.rpow_pos_of_pos (by positivity) _
  have t0 : -(κ * p₀ * (be - p₀) / 2) + (s * p₀ - 2 * η) * w ≤ -(η * w) := by
    have := mul_le_mul_of_nonneg_right hp1 hw'.le
    linarith
  have t1 : -(κ * (be - b₁) * b₁ / 2) + (s * (be - b₁) - 2 * η) * w ≤
      -(κ * (be - b₁) * b₁ / 2) + s * be * w := by
    have h1 : 0 < s * b₁ * w := by positivity
    have h2 : 0 < η * w := by positivity
    linarith
  have t2 : (s * be - 2 * η) * w ≤ s * be * w := by
    have h2 : 0 < η * w := by positivity
    linarith
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t0 hY0.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 hY1.le) hc1.le))
    (mul_le_mul_of_nonneg_left t2 hc0.le)).trans (hw w hw')

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

/-- **How often the derivative ratio reaches `Q`.** -/
theorem Sys.reach (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) {η : ℝ} (hη : 0 < η)
    (hη1 : η < al κ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ} {N : ℝ≥0} {x : ℝ} {τ : Ω → ℝ≥0}, 0 < δ → 0 < x →
      Loc 𝓕 B T V δ N x τ → ∀ {Q : ℝ}, 0 < Q →
      P {ω | Q ≤ qq (dr T V ω) (rd T ω) δ x (τ ω)} ≤ ENNReal.ofReal (C * (Q * x) ^ (-(al κ ρ - η))) := by
  have hs : 0 < ρ + 2 := by linarith [h.hρ]
  have hκ := h.hκ
  obtain ⟨b₀, b₁, c₀, c₁, hb0, hb1, hc0, hc1, hR⟩ := reach_real (n := ρ + 4 - κ / 2) hκ hs hη
    (be_pos hκ hn) (by rw [be]; field_simp)
  set a := al κ ρ - η with ha
  have ha0 : 0 < a := by linarith
  refine ⟨(1 + c₁ + c₀) / c₀, by positivity, fun {δ N x τ} hδ hx hτ Q hQ => ?_⟩
  have hPp := h.bm.isProbabilityMeasure'
  have hxy : x < x + 1 := by linarith
  set e : ℝ → Ex := fun b => mX κ ρ + ⟨-η, 0, be κ ρ - b, η - (be κ ρ - b), 0, 0, 0⟩ with he
  have hval : ∀ ω (s : ℝ), 0 ≤ s → ∀ b, UU (e b) (dr T V ω) (rd T ω) δ x (x + 1) s =
      qq (dr T V ω) (rd T ω) δ x s ^ a * ps (dr T V ω) (rd T ω) δ x s ^ b := fun ω s hs b => by
    have e1 : e b = ⟨a, 0, 0, -a, 0, 0, 0⟩ + ⟨0, 0, -b, - -b, 0, 0, 0⟩ := by
      simp only [he, mX, Ex.add_def, Ex.mk.injEq, ha]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
    rw [e1, (h.pth ω).UU_add hδ _ _ _ _ hs, (h.pth ω).UU_Q hδ hx hxy hs,
      Reg.UU_psi (h.pth ω) hδ hx hxy hs, ps, neg_neg]
  have hdr : ∀ ω, ∀ s ∈ Icc (0 : ℝ) (τ ω), 0 < rd T ω s →
      ∑ i, (![1, c₁, c₀] : Fin 3 → ℝ) i * dU κ ρ ((![e b₀, e b₁, e 0] : Fin 3 → Ex) i) (dr T V ω)
        (rd T ω) δ x (x + 1) s ≤ 0 := fun ω s hs hT => by
    obtain ⟨-, h2, h3, -, -, h6⟩ := (hτ.reg ω).state (h.pth ω) hδ hx hxy hs hT
    have hb := fl_pos (dr T V ω) hδ x s
    have hA := fl_pos (dr T V ω) hδ (x + 1) s
    have hKK : ∀ b, dU κ ρ (e b) (dr T V ω) (rd T ω) δ x (x + 1) s =
        qq (dr T V ω) (rd T ω) δ x s ^ a * (fl (dr T V ω) δ x s ^ 2)⁻¹ *
        (((fl (dr T V ω) δ x s - rd T ω s) / rd T ω s /
          (1 + (fl (dr T V ω) δ x s - rd T ω s) / rd T ω s)) ^ b *
        (κ * (be κ ρ - b) ^ 2 / 2 - (ρ + 4 - κ / 2) * (be κ ρ - b) +
          ((ρ + 2) * (be κ ρ - b) - 2 * η) *
            ((fl (dr T V ω) δ x s - rd T ω s) / rd T ω s))) := fun b => by
      rw [dU, hval ω s hs.1 b, he, KK_X hκ hT hb hA, ps, h3]
      ring
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_mul, hKK]
    have hq : 0 < qq (dr T V ω) (rd T ω) δ x s ^ a := Real.rpow_pos_of_pos (qq_pos _ _ _ _ hx) _
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hq (show 0 < (fl (dr T V ω) δ x s ^ 2)⁻¹ by
      positivity)).le (hR _ h6)
    refine le_of_eq_of_le ?_ this
    rw [Real.rpow_zero, sub_zero]
    have : κ * be κ ρ ^ 2 / 2 - (ρ + 4 - κ / 2) * be κ ρ = 0 := by rw [be]; field_simp; ring
    linear_combination (qq (dr T V ω) (rd T ω) δ x s ^ a * (fl (dr T V ω) δ x s ^ 2)⁻¹ * c₀) * this
  have hsup := h.super hδ hx hxy hτ ![1, c₁, c₀] ![e b₀, e b₁, e 0] (st_zero 𝓕) (fun _ => zero_le)
    (Z := fun _ => 1) measurable_const (C := 1) (fun _ => zero_le_one) (fun _ => le_rfl) hdr
  have i := fun b => h.UU_int hδ hx hxy hτ hτ.st (fun _ => le_rfl) (Z := fun _ => 1)
    measurable_const (C := 1) (fun _ => by simp) (e b)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul, hval _ _ (NNReal.coe_nonneg _), Real.rpow_zero,
    mul_one] at hsup i
  have h0 : ∀ ω, qq (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) = x⁻¹ := fun ω => qq0 _ _ _ _
  have h1 : ∀ ω, ps (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) = 1 := fun ω =>
    (hτ.reg ω).ps0 (h.pth ω) hδ (τ ω).coe_nonneg hx
  simp only [h0, h1, Real.one_rpow, mul_one, integral_const, probReal_univ, one_smul] at hsup
  have i0 : Integrable (fun ω => qq (dr T V ω) (rd T ω) δ x (τ ω) ^ a) P := by
    simpa only [Real.rpow_zero, mul_one] using i 0
  have hq0 : ∀ ω, 0 < qq (dr T V ω) (rd T ω) δ x (τ ω) := fun ω => qq_pos _ _ _ _ hx
  have hp0 : ∀ ω, 0 < ps (dr T V ω) (rd T ω) δ x (τ ω) := fun ω => ps_pos _ _ hδ hx _
  have k1 : c₀ * ∫ ω, qq (dr T V ω) (rd T ω) δ x (τ ω) ^ a ∂P ≤ x⁻¹ ^ a * (1 + c₁ + c₀) := by
    rw [← integral_const_mul]
    refine (integral_mono (i0.const_mul _) (((i b₀).add ((i b₁).const_mul c₁)).add
      (i0.const_mul c₀)) fun ω => ?_).trans (hsup.trans (le_of_eq (by ring)))
    have := Real.rpow_pos_of_pos (hq0 ω) a
    have := Real.rpow_pos_of_pos (hp0 ω) b₀
    have := Real.rpow_pos_of_pos (hp0 ω) b₁
    show c₀ * _ ≤ _ + c₁ * _ + c₀ * _
    have : 0 ≤ qq (dr T V ω) (rd T ω) δ x (τ ω) ^ a * ps (dr T V ω) (rd T ω) δ x (τ ω) ^ b₀ := by
      positivity
    have : 0 ≤ c₁ * (qq (dr T V ω) (rd T ω) δ x (τ ω) ^ a * ps (dr T V ω) (rd T ω) δ x (τ ω) ^ b₁) := by
      positivity
    linarith
  have hQa : 0 < Q ^ a := Real.rpow_pos_of_pos hQ _
  have k2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω =>
    (Real.rpow_pos_of_pos (hq0 ω) a).le) i0 (Q ^ a)
  have hsub : {ω | Q ≤ qq (dr T V ω) (rd T ω) δ x (τ ω)} ⊆
      {ω | Q ^ a ≤ qq (dr T V ω) (rd T ω) δ x (τ ω) ^ a} := fun ω hω =>
    Real.rpow_le_rpow hQ.le hω ha0.le
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have k3 : P.real {ω | Q ^ a ≤ qq (dr T V ω) (rd T ω) δ x (τ ω) ^ a} * (c₀ * Q ^ a) ≤
      x⁻¹ ^ a * (1 + c₁ + c₀) := by
    refine le_trans ?_ k1
    have := mul_le_mul_of_nonneg_left k2 hc0.le
    linarith
  rw [Real.rpow_neg (by positivity), Real.mul_rpow hQ.le hx.le]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx _
  rw [Real.inv_rpow hx.le] at k3
  have e2 : (1 + c₁ + c₀) / c₀ * (Q ^ a * x ^ a)⁻¹ = (x ^ a)⁻¹ * (1 + c₁ + c₀) / (c₀ * Q ^ a) := by
    field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  exact k3

end IGBlueprint.Lib.ExtMillerWu
