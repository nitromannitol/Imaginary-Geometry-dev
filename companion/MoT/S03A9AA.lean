import Mathlib

/-!
# A9a, part A: the negative moments of a variable which dominates two independent copies of itself

"`X ≥ A (X₁ + X₂)` with `X_i` independent copies and `A > 0` independent of them with all negative moments." The text goes through the
recursion `F(t) ≤ C e^{-ct²} + F(3t/4)²`. Shorter: with `U = (X + δ)^{-p}`, `U_i = (X_i + δ)^{-p}`,
`E U ≤ E A^{-p} · E min(U₁, U₂) ≤ E A^{-p} · (T + P(U₁ > T) E U)`; choose `T` so large that the last term is at most `E U / 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S03A9A

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `P(X^{-p} > T) → 0`. -/
theorem exists_level {p : ℝ} {X : Ω → ℝ≥0∞} (hX : Measurable X) (h0 : ∀ᵐ ω ∂P, X ω ≠ 0) (hp : 0 < p) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ P {ω | T < X ω ^ (-p)} ≤ ε := by
  have hm : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ≥0∞) < X ω ^ (-p)} := fun n => measurableSet_lt measurable_const (hX.pow_const _)
  have h1 : Tendsto (fun n : ℕ => P {ω | (n : ℝ≥0∞) < X ω ^ (-p)}) atTop (𝓝 (P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < X ω ^ (-p)}))) := by
    refine tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet) (fun m n hmn ω hω => ?_) ⟨0, measure_ne_top _ _⟩
    have hω' : (n : ℝ≥0∞) < X ω ^ (-p) := hω
    exact lt_of_le_of_lt (Nat.cast_le.2 hmn) hω'
  have h2 : P (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < X ω ^ (-p)}) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h0)
    simp only [mem_iInter, mem_ofPred_eq] at hω
    simp only [mem_ofPred_eq, not_not]
    by_contra h
    have h3 : X ω ^ (-p) ≠ ⊤ := by
      rw [ne_eq, ENNReal.rpow_eq_top_iff]
      push Not
      exact ⟨fun h' => absurd h' h, fun _ => by linarith⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h3
    exact absurd (hω n) (not_lt.2 hn.le)
  rw [h2] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, ENNReal.natCast_ne_top n, hn⟩

theorem neg_antitone {p : ℝ} (hp : 0 < p) {a b : ℝ≥0∞} (h : a ≤ b) : b ^ (-p) ≤ a ^ (-p) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hp.le)

/-- One step, pointwise. -/
theorem step {p : ℝ} (hp : 0 < p) {δ X Y D : ℝ≥0∞} (hδ : δ ≠ 0) (h : ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal (b ^ (-p)) ≤ D ∧ ENNReal.ofReal b * Y ≤ X) :
    (X + δ) ^ (-p) ≤ (1 + D) * (Y + δ) ^ (-p) := by
  obtain ⟨b, hb, h1, h2⟩ := h
  rcases le_total 1 b with hb1 | hb1
  · have h3 : Y ≤ X := by
      refine le_trans ?_ h2
      calc Y = 1 * Y := (one_mul _).symm
        _ ≤ _ := by gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hb1
    calc (X + δ) ^ (-p) ≤ (Y + δ) ^ (-p) := neg_antitone hp (by gcongr)
      _ = 1 * (Y + δ) ^ (-p) := (one_mul _).symm
      _ ≤ _ := by gcongr; exact le_self_add
  · have h3 : ENNReal.ofReal b * (Y + δ) ≤ X + δ := by
      rw [mul_add]
      refine add_le_add h2 ?_
      calc ENNReal.ofReal b * δ ≤ 1 * δ := by gcongr; exact ENNReal.ofReal_le_one.2 hb1
        _ = δ := one_mul _
    calc (X + δ) ^ (-p) ≤ (ENNReal.ofReal b * (Y + δ)) ^ (-p) := neg_antitone hp h3
      _ = ENNReal.ofReal b ^ (-p) * (Y + δ) ^ (-p) :=
          ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.2 hb).ne' (fun h => hδ (add_eq_zero.1 h).2) _
      _ = ENNReal.ofReal (b ^ (-p)) * (Y + δ) ^ (-p) := by rw [ENNReal.ofReal_rpow_of_pos hb]
      _ ≤ _ := by gcongr; exact h1.trans le_add_self

/-- **Two independent copies give all negative moments.** -/
theorem neg_moment {p : ℝ} (hp : 0 < p) {X X₁ X₂ D : Ω → ℝ≥0∞} (hX : Measurable X) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hD : Measurable D) (e₁ : P.map X₁ = P.map X) (e₂ : P.map X₂ = P.map X) (hi : IndepFun X₁ X₂ P)
    (hiD : IndepFun (fun ω => (X₁ ω, X₂ ω)) D P) (hDf : ∫⁻ ω, D ω ∂P ≠ ⊤) (h0 : ∀ᵐ ω ∂P, X ω ≠ 0)
    (h₁ : ∀ᵐ ω ∂P, ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal (b ^ (-p)) ≤ D ω ∧ ENNReal.ofReal b * X₁ ω ≤ X ω)
    (h₂ : ∀ᵐ ω ∂P, ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal (b ^ (-p)) ≤ D ω ∧ ENNReal.ofReal b * X₂ ω ≤ X ω) :
    ∫⁻ ω, X ω ^ (-p) ∂P < ⊤ := by
  set A : ℝ≥0∞ := 1 + ∫⁻ ω, D ω ∂P with hA
  have hA0 : A ≠ 0 := by rw [hA]; exact (lt_of_lt_of_le one_pos le_self_add).ne'
  have hAt : A ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hDf⟩
  obtain ⟨T, hT, hPT⟩ := exists_level (P := P) hX h0 hp (ε := (2 * A)⁻¹) (ENNReal.inv_pos.2 (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hAt))
  have key : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∫⁻ ω, (X ω + δ) ^ (-p) ∂P ≤ 2 * (A * T) := by
    intro δ hδ
    let u : ℝ≥0∞ → ℝ≥0∞ := fun x => (x + δ) ^ (-p)
    have hu : Measurable u := (measurable_id.add_const δ).pow_const _
    set M := ∫⁻ ω, u (X ω) ∂P with hM
    have hMt : M ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := δ ^ (-p)) ?_ ?_
      · rw [ne_eq, ENNReal.rpow_eq_top_iff]
        push Not
        exact ⟨fun h' => absurd h' hδ, fun _ => by linarith⟩
      · calc M ≤ ∫⁻ _, δ ^ (-p) ∂P := lintegral_mono fun ω => neg_antitone hp le_add_self
          _ = _ := by simp
    have hM2 : ∫⁻ ω, u (X₂ ω) ∂P = M := by
      rw [hM, ← lintegral_map hu hX₂, e₂, lintegral_map hu hX]
    let g : ℝ≥0∞ → ℝ≥0∞ := fun x => {x : ℝ≥0∞ | T < x ^ (-p)}.indicator 1 x
    have hS : MeasurableSet {x : ℝ≥0∞ | T < x ^ (-p)} := measurableSet_lt measurable_const (measurable_id.pow_const _)
    have hg : Measurable g := measurable_one.indicator hS
    have hg1 : ∫⁻ ω, g (X₁ ω) ∂P ≤ (2 * A)⁻¹ := by
      rw [← lintegral_map hg hX₁, e₁, lintegral_indicator_one hS, Measure.map_apply hX hS]
      exact hPT
    have hmin : ∀ ω, min (u (X₁ ω)) (u (X₂ ω)) ≤ T + g (X₁ ω) * u (X₂ ω) := fun ω => by
      by_cases h : T < X₁ ω ^ (-p)
      · have : g (X₁ ω) = 1 := indicator_of_mem (s := {x : ℝ≥0∞ | T < x ^ (-p)}) h _
        rw [this, one_mul]
        exact (min_le_right _ _).trans le_add_self
      · exact (min_le_left _ _).trans (((neg_antitone hp le_self_add).trans (not_lt.1 h)).trans le_self_add)
    have hE : ∫⁻ ω, min (u (X₁ ω)) (u (X₂ ω)) ∂P ≤ T + (2 * A)⁻¹ * M := by
      refine (lintegral_mono hmin).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      have hind : IndepFun (fun ω => g (X₁ ω)) (fun ω => u (X₂ ω)) P := hi.comp hg hu
      have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hg.comp hX₁) (hu.comp hX₂) hind
      have e : ∫⁻ ω, g (X₁ ω) * u (X₂ ω) ∂P = (∫⁻ ω, g (X₁ ω) ∂P) * M := by rw [← hM2]; exact this
      rw [e]
      gcongr
    have h3 : M ≤ A * (T + (2 * A)⁻¹ * M) := by
      have h4 : M ≤ ∫⁻ ω, (1 + D ω) * min (u (X₁ ω)) (u (X₂ ω)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [h₁, h₂] with ω a b
        rcases min_choice (u (X₁ ω)) (u (X₂ ω)) with h | h
        · rw [h]; exact step hp hδ a
        · rw [h]; exact step hp hδ b
      have hw : Measurable fun q : ℝ≥0∞ × ℝ≥0∞ => min (u q.1) (u q.2) := (hu.comp measurable_fst).min (hu.comp measurable_snd)
      have hind : IndepFun (fun ω => 1 + D ω) (fun ω => min (u (X₁ ω)) (u (X₂ ω))) P :=
        (hiD.comp hw (measurable_const_add 1)).symm
      have h5 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hD.const_add 1) (hw.comp (hX₁.prodMk hX₂)) hind
      have h6 : ∫⁻ ω, (1 + D ω) ∂P = A := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      calc M ≤ _ := h4
        _ = A * ∫⁻ ω, min (u (X₁ ω)) (u (X₂ ω)) ∂P := by rw [← h6]; exact h5
        _ ≤ _ := by gcongr
    have h7 : A * (T + (2 * A)⁻¹ * M) = A * T + M / 2 := by
      rw [mul_add, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      congr 1
      rw [mul_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hA0 hAt, one_mul, div_eq_mul_inv, mul_comm]
    rw [h7] at h3
    have h8 : M / 2 ≠ ⊤ := ne_top_of_le_ne_top hMt ENNReal.half_le_self
    have h9 : M / 2 ≤ A * T := by
      have : M / 2 + M / 2 ≤ A * T + M / 2 := by rw [ENNReal.add_halves]; exact h3
      exact (ENNReal.add_le_add_iff_right h8).1 this
    calc ∫⁻ ω, (X ω + δ) ^ (-p) ∂P = M / 2 + M / 2 := (ENNReal.add_halves M).symm
      _ ≤ A * T + A * T := add_le_add h9 h9
      _ = _ := (two_mul _).symm
  have hd : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp
  have hlim : ∀ ω, X ω ^ (-p) = liminf (fun n : ℕ => (X ω + ((n : ℝ≥0∞) + 1)⁻¹) ^ (-p)) atTop := fun ω => by
    have h1 : Tendsto (fun n : ℕ => X ω + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (X ω)) := by
      simpa using (tendsto_const_nhds (x := X ω)).add hd
    exact (((ENNReal.continuous_rpow_const (y := -p)).tendsto _).comp h1).liminf_eq.symm
  have hfin : ∫⁻ ω, X ω ^ (-p) ∂P ≤ 2 * (A * T) := by
    simp_rw [hlim]
    refine (lintegral_liminf_le fun n => (hX.add_const _).pow_const _).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => key _ ?_)
    exact ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
  exact hfin.trans_lt (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hAt.lt_top hT.lt_top))

end MoT.S03A9A
