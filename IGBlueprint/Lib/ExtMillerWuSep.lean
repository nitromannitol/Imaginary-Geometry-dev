import IGBlueprint.Lib.ExtMillerWuTwo

/-!
# Miller–Wu, boundary dimension: the shell ratio under the weight of the left point
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

theorem Sys.qq_stop (h : Sys κ ρ P 𝓕 B T V) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Measurable[hσ.measurableSpace] fun ω => qq (dr T V ω) (rd T ω) δ x (σ ω) := by
  have := h.UU_stop_meas hδ ⟨1, 0, 0, -1, 0, 0, 0⟩ x (x + 1) hσ
  simpa only [(h.pth _).UU_Q hδ hx (by linarith : x < x + 1) (NNReal.coe_nonneg _),
    Real.rpow_one] using this

theorem Sys.dd_stop (h : Sys κ ρ P 𝓕 B T V) {δ x y : ℝ} (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Measurable[hσ.measurableSpace] fun ω => dd (dr T V ω) δ x y (σ ω) := by
  have := h.UU_stop_meas hδ ⟨0, 0, 0, 0, 0, 0, 1⟩ x y hσ
  simpa only [(h.pth _).UU_D hδ hx hxy (NNReal.coe_nonneg _), Real.rpow_one] using this

theorem dd_le_self {w : ℝ → ℝ} (hw : Continuous w) {δ x y s : ℝ} (hδ : 0 < δ) (hxy : x < y)
    (hs : 0 ≤ s) : dd w δ x y s ≤ y - x := by
  have := dd_anti hw hδ hxy hs
  rwa [dd0] at this

/-- The three terms of the separation function. -/
theorem Pth.sep_terms {w T V : ℝ → ℝ} {δ x y s κ ρ : ℝ} (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x)
    (hxy : x < y) (hs : 0 ≤ s) (q r η : ℝ) :
    UU (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) w T δ x y s = MM κ ρ w T δ x s * dd w δ x y s ^ (-η) ∧
    UU (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩) w T δ x y s = MM κ ρ w T δ x s * dd w δ x y s ^ (-η) *
      (fl w δ x s / dd w δ x y s) ^ q ∧
    UU (mX κ ρ + ⟨0, 0, q - r, r, 0, 0, -q - η⟩) w T δ x y s =
      MM κ ρ w T δ x s * dd w δ x y s ^ (-η) *
      ((fl w δ x s / dd w δ x y s) ^ q * ps w T δ x s ^ r) := by
  have a1 : UU (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) w T δ x y s =
      MM κ ρ w T δ x s * dd w δ x y s ^ (-η) := by
    rw [hp.UU_add hδ _ _ _ _ hs, hp.UU_mX hδ hx hxy hs, hp.UU_D hδ hx hxy hs]
  have hY : UU ⟨0, 0, -r, r, 0, 0, 0⟩ w T δ x y s = ps w T δ x s ^ r := by
    have := Reg.UU_psi hp hδ hx hxy hs (-r)
    rwa [neg_neg] at this
  refine ⟨a1, ?_, ?_⟩
  · have e : mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩ =
        (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) + ⟨0, 0, q, 0, 0, 0, -q⟩ := by
      simp only [Ex.add_def, mX, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    rw [e, hp.UU_add hδ _ _ _ _ hs, a1, Reg.UU_bD hp hδ hx hxy hs]
  · have e : mX κ ρ + ⟨0, 0, q - r, r, 0, 0, -q - η⟩ =
        (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) + (⟨0, 0, q, 0, 0, 0, -q⟩ + ⟨0, 0, -r, r, 0, 0, 0⟩) := by
      simp only [Ex.add_def, mX, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    rw [e, hp.UU_add hδ _ _ _ _ hs, a1, hp.UU_add hδ _ _ _ _ hs, Reg.UU_bD hp hδ hx hxy hs, hY]

/-- A small exponent exists. -/
theorem exists_small {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ κ * q ≤ m := by
  refine ⟨min 1 (m / κ), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have := mul_le_mul_of_nonneg_left (min_le_right 1 (m / κ)) hκ.le
  rwa [mul_div_cancel₀ _ hκ.ne'] at this

/-- **The shell ratio.** -/
theorem Sys.est_sep (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {δ : ℝ} {N : ℝ≥0} {x : ℝ} {τ : Ω → ℝ≥0}, 0 < δ → 0 < x →
      Loc 𝓕 B T V δ N x τ → ∀ {r : ℝ}, 0 < r → 8 * r ≤ x →
      Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (dd (dr T V ω) δ x (x + 2 * r) (τ ω) / dd (dr T V ω) δ x (x + r) (τ ω)) ^ η) P ∧
      ∫ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (dd (dr T V ω) δ x (x + 2 * r) (τ ω) / dd (dr T V ω) δ x (x + r) (τ ω)) ^ η ∂P ≤
        C * x ^ (-al κ ρ) := by
  have hPp := h.bm.isProbabilityMeasure'
  obtain ⟨t, ht0, ht1, hts⟩ := exists_share h.hρ
  have hn1 : 0 < (ρ + 4 - κ / 2) * (1 - t) / 2 := by
    have : 0 < 1 - t := by linarith
    positivity
  obtain ⟨q, hq0, hq1, hqκ⟩ := exists_small h.hκ hn1
  obtain ⟨η, L, hη, hL0, hL⟩ := drift_sep h.hκ hn ht0 ht1 hts hq0 hqκ
  have hqn : κ * q ≤ ρ + 4 - κ / 2 := by
    refine hqκ.trans ?_
    have : (ρ + 4 - κ / 2) * (1 - t) ≤ (ρ + 4 - κ / 2) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hn.le
    linarith
  obtain ⟨CA, hCA0, hCA⟩ := h.est_angle hn hq0 hqn
  refine ⟨η, 4 ^ η * (2 + 8 * (1 + L) * CA), hη, by positivity, fun {δ N x τ} hδ hx hτ r hr hrx => ?_⟩
  set Q := 1 / (8 * r) with hQ
  have hQ0 : 0 < Q := by positivity
  have hxQ : x⁻¹ ≤ Q := by rw [hQ, ← one_div]; exact one_div_le_one_div_of_le (by positivity) hrx
  set σ := hq T V δ x Q N τ with hσd
  have hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0) := h.hq_st hδ hx hτ.st Q
  have hστ : ∀ ω, σ ω ≤ τ ω := fun ω => min_le_right _ _
  have hqσ : ∀ ω, qq (dr T V ω) (rd T ω) δ x (σ ω) ≤ Q := fun ω => h.hq_le hδ hx hxQ ω
  have h1 : x < x + r := by linarith
  have h2 : x < x + 2 * r := by linarith
  -- the weight
  set A : Set Ω := {ω | Q ≤ qq (dr T V ω) (rd T ω) δ x (σ ω)} with hA
  have hAm : MeasurableSet[hσ.measurableSpace] A :=
    measurableSet_le measurable_const (h.qq_stop hδ hx hσ)
  set Z : Ω → ℝ := A.indicator fun ω => dd (dr T V ω) δ x (x + r) (σ ω) ^ η with hZ
  have hZm : Measurable[hσ.measurableSpace] Z :=
    Measurable.indicator ((h.dd_stop hδ hx h1 hσ).pow_const η) hAm
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω =>
    indicator_nonneg (fun ω _ => Real.rpow_nonneg (dd_pos _ _ _ h1).le _) ω
  have hZC : ∀ ω, Z ω ≤ r ^ η := fun ω => by
    refine indicator_le' (fun ω _ => ?_) (fun ω _ => Real.rpow_nonneg hr.le _) ω
    refine Real.rpow_le_rpow (dd_pos _ _ _ h1).le ?_ hη.le
    have := dd_le_self (h.pth ω).wc hδ h1 (σ ω).coe_nonneg
    linarith
  have hZmm : Measurable Z := hZm.mono hσ.measurableSpace_le le_rfl
  have hZabs : ∀ ω, |Z ω| ≤ r ^ η := fun ω => by rw [abs_of_nonneg (hZ0 ω)]; exact hZC ω
  have hsup := h.super hδ hx h1 hτ (ι := Fin 3) ![1, 1, L]
    ![mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩, mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩,
      mX κ ρ + ⟨0, 0, q - t * q, t * q, 0, 0, -q - η⟩] hσ hστ hZm hZ0 hZC
    (fun ω s hs hT => by
      have := (hτ.reg ω).dr_sep (h.pth ω) hδ h.hκ hx h1 hs hT hq0 hq1 hL
      simpa [Fin.sum_univ_three] using this)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul] at hsup
  have iτ := fun e => h.UU_int hδ hx h1 hτ hτ.st (fun _ => le_rfl) hZmm hZabs e
  have iσ := fun e => h.UU_int hδ hx h1 hτ hσ hστ hZmm hZabs e
  have iM := h.M_int hδ hx hτ hτ.st (fun _ => le_rfl)
  have iMσ := h.M_int hδ hx hτ hσ hστ
  obtain ⟨iA, bA⟩ := hCA hδ hx hτ hσ hστ hxQ hqσ
  -- upper bound at `σ`
  have up : ∀ ω, Z ω * (UU (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) (dr T V ω) (rd T ω) δ x (x + r) (σ ω)
      + UU (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩) (dr T V ω) (rd T ω) δ x (x + r) (σ ω)
      + L * UU (mX κ ρ + ⟨0, 0, q - t * q, t * q, 0, 0, -q - η⟩) (dr T V ω) (rd T ω) δ x (x + r)
        (σ ω)) ≤ MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) + 8 * (1 + L) / Q *
        (MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) * (qq (dr T V ω) (rd T ω) δ x (σ ω) *
          ps (dr T V ω) (rd T ω) δ x (σ ω) ^ (-q))) := fun ω => by
    have hp := h.pth ω
    have hm := hτ.mem hστ ω
    have hMp := MM_pos κ ρ (dr T V ω) (rd T ω) hδ hx (σ ω)
    have hψ := ps_pos (dr T V ω) (rd T ω) hδ hx (σ ω)
    have hqp := qq_pos (dr T V ω) (rd T ω) δ (σ ω) hx
    have hDp := dd_pos (dr T V ω) δ (σ ω) h1
    have hψ1 := (hτ.reg ω).ps_le hp hδ hm
    have rhs0 : 0 ≤ 8 * (1 + L) / Q * (MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) *
        (qq (dr T V ω) (rd T ω) δ x (σ ω) * ps (dr T V ω) (rd T ω) δ x (σ ω) ^ (-q))) := by
      have := Real.rpow_pos_of_pos hψ (-q)
      positivity
    by_cases hω : ω ∈ A
    · have hqe : qq (dr T V ω) (rd T ω) δ x (σ ω) = Q := le_antisymm (hqσ ω) hω
      have hbD := ((hτ.reg ω).at_left hp hδ hx hm hr (hqσ ω)).2 hqe
      have hZω : Z ω = dd (dr T V ω) δ x (x + r) (σ ω) ^ η := indicator_of_mem hω _
      obtain ⟨e1, e2, e3⟩ := hp.sep_terms (κ := κ) (ρ := ρ) hδ hx h1 (σ ω).coe_nonneg q (t * q) η
      rw [e1, e2, e3, hZω, hqe]
      set M := MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω)
      set D := dd (dr T V ω) δ x (x + r) (σ ω)
      set ψ := ps (dr T V ω) (rd T ω) δ x (σ ω)
      set X := (fl (dr T V ω) δ x (σ ω) / D) ^ q with hX
      have hX0 : 0 ≤ X := Real.rpow_nonneg (div_nonneg (fl_pos _ hδ _ _).le hDp.le) _
      have hX1 : X ≤ 8 * ψ ^ (-q) := by
        refine (Real.rpow_le_rpow (div_nonneg (fl_pos _ hδ _ _).le hDp.le) hbD hq0.le).trans ?_
        rw [Real.mul_rpow (by norm_num) (inv_nonneg.2 hψ.le), Real.inv_rpow hψ.le,
          ← Real.rpow_neg hψ.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hψ.le _)
        calc (8 : ℝ) ^ q ≤ 8 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
          _ = 8 := Real.rpow_one _
      have hY : ψ ^ (t * q) ≤ 1 := Real.rpow_le_one hψ.le hψ1 (mul_nonneg ht0 hq0.le)
      have hY0 : 0 ≤ ψ ^ (t * q) := Real.rpow_nonneg hψ.le _
      have hDD : D ^ η * D ^ (-η) = 1 := by
        rw [← Real.rpow_add hDp, add_neg_cancel, Real.rpow_zero]
      have k1 : X + L * (X * ψ ^ (t * q)) ≤ 8 * (1 + L) * ψ ^ (-q) := by
        have a1 : X * ψ ^ (t * q) ≤ X := mul_le_of_le_one_right hX0 hY
        have a2 := mul_le_mul_of_nonneg_left a1 hL0
        have a3 := mul_le_mul_of_nonneg_left hX1 (show 0 ≤ 1 + L by linarith)
        linarith
      calc D ^ η * (M * D ^ (-η) + M * D ^ (-η) * X + L * (M * D ^ (-η) * (X * ψ ^ (t * q))))
          = (D ^ η * D ^ (-η)) * (M * (1 + (X + L * (X * ψ ^ (t * q))))) := by ring
        _ = M * (1 + (X + L * (X * ψ ^ (t * q)))) := by rw [hDD, one_mul]
        _ ≤ M * (1 + 8 * (1 + L) * ψ ^ (-q)) := mul_le_mul_of_nonneg_left (by linarith) hMp.le
        _ = _ := by field_simp
    · have hZω : Z ω = 0 := indicator_of_notMem hω _
      rw [hZω, zero_mul]
      exact add_nonneg hMp.le rhs0
  -- lower bound at `τ`
  have lo : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (dd (dr T V ω) δ x (x + 2 * r) (τ ω) / dd (dr T V ω) δ x (x + r) (τ ω)) ^ η ≤
      4 ^ η * (MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) +
        Z ω * (UU (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) (dr T V ω) (rd T ω) δ x (x + r) (τ ω)
      + UU (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩) (dr T V ω) (rd T ω) δ x (x + r) (τ ω)
      + L * UU (mX κ ρ + ⟨0, 0, q - t * q, t * q, 0, 0, -q - η⟩) (dr T V ω) (rd T ω) δ x (x + r)
        (τ ω))) := fun ω => by
    have hp := h.pth ω
    have hm : (τ ω : ℝ) ∈ Icc (0 : ℝ) (τ ω) := ⟨(τ ω).coe_nonneg, le_rfl⟩
    have hMp := MM_pos κ ρ (dr T V ω) (rd T ω) hδ hx (τ ω)
    have hD1 := dd_pos (dr T V ω) δ (τ ω) h1
    have hD2 := dd_pos (dr T V ω) δ (τ ω) h2
    have hUn := fun e => (UU_pos e (dr T V ω) (rd T ω) δ x (x + r) (τ ω)).le
    have hZt := mul_nonneg (hZ0 ω) (add_nonneg (add_nonneg
      (hUn (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩)) (hUn (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩)))
      (mul_nonneg hL0 (hUn (mX κ ρ + ⟨0, 0, q - t * q, t * q, 0, 0, -q - η⟩))))
    have h4 : (0 : ℝ) < 4 ^ η := Real.rpow_pos_of_pos (by norm_num) _
    rcases le_total (qq (dr T V ω) (rd T ω) δ x (τ ω)) Q with hc | hc
    · have hD := ((hτ.reg ω).at_left hp hδ hx hm hr hc).1
      have : (dd (dr T V ω) δ x (x + 2 * r) (τ ω) / dd (dr T V ω) δ x (x + r) (τ ω)) ^ η ≤ 4 ^ η :=
        Real.rpow_le_rpow (div_nonneg hD2.le hD1.le) ((div_le_iff₀ hD1).2 hD) hη.le
      have k := mul_le_mul_of_nonneg_left this hMp.le
      have k2 := mul_nonneg h4.le hZt
      linarith
    · have hω : ω ∈ A := h.hq_ge hδ hx hQ0 hτ.le hc
      have hZω : Z ω = dd (dr T V ω) δ x (x + r) (σ ω) ^ η := indicator_of_mem hω _
      have hD := ((hτ.reg ω).at_left hp hδ hx (hτ.mem hστ ω) hr (hqσ ω)).1
      have hD' := dd_anti hp.wc hδ h2 (NNReal.coe_le_coe.2 (hστ ω))
      have hDσ := dd_pos (dr T V ω) δ (σ ω) h1
      have e1 := (hp.sep_terms (κ := κ) (ρ := ρ) hδ hx h1 (τ ω).coe_nonneg q (t * q) η).1
      have k : (dd (dr T V ω) δ x (x + 2 * r) (τ ω) / dd (dr T V ω) δ x (x + r) (τ ω)) ^ η ≤
          4 ^ η * (Z ω * dd (dr T V ω) δ x (x + r) (τ ω) ^ (-η)) := by
        rw [hZω, Real.rpow_neg hD1.le, ← mul_assoc, ← Real.mul_rpow (by norm_num) hDσ.le,
          ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hD1.le]
        exact Real.rpow_le_rpow (div_nonneg hD2.le hD1.le)
          (div_le_div_of_nonneg_right (hD'.trans hD) hD1.le) hη.le
      have k' := mul_le_mul_of_nonneg_left k hMp.le
      have k3 : Z ω * UU (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) (dr T V ω) (rd T ω) δ x (x + r) (τ ω) ≤
          Z ω * (UU (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) (dr T V ω) (rd T ω) δ x (x + r) (τ ω)
          + UU (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩) (dr T V ω) (rd T ω) δ x (x + r) (τ ω)
          + L * UU (mX κ ρ + ⟨0, 0, q - t * q, t * q, 0, 0, -q - η⟩) (dr T V ω) (rd T ω) δ x (x + r)
            (τ ω)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hZ0 ω)
        have := hUn (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩)
        have := mul_nonneg hL0 (hUn (mX κ ρ + ⟨0, 0, q - t * q, t * q, 0, 0, -q - η⟩))
        linarith
      rw [e1] at k3
      have k4 := mul_le_mul_of_nonneg_left k3 h4.le
      have k5 := mul_nonneg h4.le hMp.le
      rw [e1]
      rw [mul_add]
      refine le_trans (k'.trans (le_of_eq ?_)) (le_add_of_nonneg_of_le k5 k4)
      ring
  have iS : ∀ ρ' : Ω → ℝ≥0, (∀ e, Integrable (fun ω => Z ω * UU e (dr T V ω) (rd T ω) δ x (x + r)
      (ρ' ω)) P) → Integrable (fun ω => Z ω *
        (UU (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) (dr T V ω) (rd T ω) δ x (x + r) (ρ' ω)
      + UU (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩) (dr T V ω) (rd T ω) δ x (x + r) (ρ' ω)
      + L * UU (mX κ ρ + ⟨0, 0, q - t * q, t * q, 0, 0, -q - η⟩) (dr T V ω) (rd T ω) δ x (x + r)
        (ρ' ω))) P := fun ρ' i => by
    refine (((i (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩)).add (i (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩))).add
      ((i (mX κ ρ + ⟨0, 0, q - t * q, t * q, 0, 0, -q - η⟩)).const_mul L)).congr
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]; ring
  have iR := (iM.add (iS τ iτ)).const_mul (4 ^ η)
  have mE : Measurable fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (dd (dr T V ω) δ x (x + 2 * r) (τ ω) / dd (dr T V ω) δ x (x + r) (τ ω)) ^ η := by
    have m1 := (h.dd_stop hδ hx h1 hτ.st).mono hτ.st.measurableSpace_le le_rfl
    have m2 := (h.dd_stop hδ hx h2 hτ.st).mono hτ.st.measurableSpace_le le_rfl
    have m3 := (h.UU_stop_meas hδ (mX κ ρ) x (x + r) hτ.st).mono hτ.st.measurableSpace_le le_rfl
    simp only [(h.pth _).UU_mX hδ hx h1 (NNReal.coe_nonneg _)] at m3
    exact m3.mul ((m2.div m1).pow_const η)
  have pE : ∀ ω, 0 ≤ MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (dd (dr T V ω) δ x (x + 2 * r) (τ ω) / dd (dr T V ω) δ x (x + r) (τ ω)) ^ η := fun ω =>
    mul_nonneg (MM_pos κ ρ _ _ hδ hx _).le (Real.rpow_nonneg (div_nonneg (dd_pos _ _ _ h2).le
      (dd_pos _ _ _ h1).le) _)
  have iE : Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (dd (dr T V ω) δ x (x + 2 * r) (τ ω) / dd (dr T V ω) δ x (x + r) (τ ω)) ^ η) P :=
    iR.mono' mE.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pE ω)]; exact lo ω)
  refine ⟨iE, (integral_mono iE iR lo).trans ?_⟩
  have u1 := integral_mono (iS σ iσ) (iMσ.add (iA.const_mul (8 * (1 + L) / Q))) up
  simp only [Pi.add_apply] at u1 ⊢
  rw [integral_add iMσ (iA.const_mul _), integral_const_mul, h.M_mean hδ hx hτ hσ hστ] at u1
  rw [integral_const_mul, integral_add iM (iS τ iτ), h.M_mean hδ hx hτ hτ.st fun _ => le_rfl,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
  have u2 := mul_le_mul_of_nonneg_left bA (show 0 ≤ 8 * (1 + L) / Q by positivity)
  have u3 : 8 * (1 + L) / Q * (CA * Q * x ^ (-al κ ρ)) = 8 * (1 + L) * CA * x ^ (-al κ ρ) := by
    field_simp
  linarith

end IGBlueprint.Lib.ExtMillerWu
