import IGBlueprint.Lib.ExtMillerWuSep

/-!
# Miller–Wu, boundary dimension: the derivative ratio past the gap scale, and small distances
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

/-- The three terms of the swallowing function. -/
theorem Pth.eat_terms {w T V : ℝ → ℝ} {δ x y s κ ρ : ℝ} (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x)
    (hxy : x < y) (hs : 0 ≤ s) (p r η : ℝ) :
    UU (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩) w T δ x y s = MM κ ρ w T δ y s * qq w T δ y s ^ η ∧
    UU (mY κ ρ + ⟨0, η, p, 0, 0, -η, -p⟩) w T δ x y s = MM κ ρ w T δ y s * qq w T δ y s ^ η *
      (fl w δ x s / dd w δ x y s) ^ p ∧
    UU (mY κ ρ + ⟨0, η, p - r, r, 0, -η, -p⟩) w T δ x y s =
      MM κ ρ w T δ y s * qq w T δ y s ^ η *
      ((fl w δ x s / dd w δ x y s) ^ p * ps w T δ x s ^ r) := by
  have a1 : UU (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩) w T δ x y s =
      MM κ ρ w T δ y s * qq w T δ y s ^ η := by
    rw [hp.UU_add hδ _ _ _ _ hs, hp.UU_mY hδ hx hxy hs, hp.UU_Qy hδ hx hxy hs]
  have hY : UU ⟨0, 0, -r, r, 0, 0, 0⟩ w T δ x y s = ps w T δ x s ^ r := by
    have := Reg.UU_psi hp hδ hx hxy hs (-r)
    rwa [neg_neg] at this
  refine ⟨a1, ?_, ?_⟩
  · have e : mY κ ρ + ⟨0, η, p, 0, 0, -η, -p⟩ =
        (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩) + ⟨0, 0, p, 0, 0, 0, -p⟩ := by
      simp only [Ex.add_def, mY, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    rw [e, hp.UU_add hδ _ _ _ _ hs, a1, Reg.UU_bD hp hδ hx hxy hs]
  · have e : mY κ ρ + ⟨0, η, p - r, r, 0, -η, -p⟩ =
        (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩) + (⟨0, 0, p, 0, 0, 0, -p⟩ + ⟨0, 0, -r, r, 0, 0, 0⟩) := by
      simp only [Ex.add_def, mY, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    rw [e, hp.UU_add hδ _ _ _ _ hs, a1, hp.UU_add hδ _ _ _ _ hs, Reg.UU_bD hp hδ hx hxy hs, hY]

/-- **The derivative ratio past the gap scale.** -/
theorem Sys.est_eat (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hn2 : ρ + 4 - κ / 2 < 2) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {δ : ℝ} {N : ℝ≥0} {x y : ℝ} {τ : Ω → ℝ≥0}, 0 < δ → 0 < x →
      Loc 𝓕 B T V δ N x τ → x < y → 8 * (y - x) ≤ y →
      Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) *
        ((y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω)) ^ η) P ∧
      ∫ ω, MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) *
        ((y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω)) ^ η ∂P ≤ C * y ^ (-al κ ρ) := by
  have hPp := h.bm.isProbabilityMeasure'
  obtain ⟨t, ht0, ht1, hts⟩ := exists_share h.hρ
  have ht : 0 < 1 - t := by linarith
  have hm : 0 < min (ρ + 4 - κ / 2) (2 - (ρ + 4 - κ / 2)) := lt_min hn (by linarith)
  obtain ⟨p, hp0, hp1, hpκ⟩ := exists_small h.hκ
    (show 0 < min (ρ + 4 - κ / 2) (2 - (ρ + 4 - κ / 2)) * (1 - t) / 2 by positivity)
  obtain ⟨η, L, hη, hL0, hL⟩ := drift_eat h.hκ hn hn2 ht0 ht1 hts hp0 hpκ
  have hpn : κ * p ≤ ρ + 4 - κ / 2 := by
    refine hpκ.trans ?_
    have a1 := min_le_left (ρ + 4 - κ / 2) (2 - (ρ + 4 - κ / 2))
    have a2 : min (ρ + 4 - κ / 2) (2 - (ρ + 4 - κ / 2)) * (1 - t) ≤
      min (ρ + 4 - κ / 2) (2 - (ρ + 4 - κ / 2)) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hm.le
    linarith
  obtain ⟨CA, hCA0, hCA⟩ := h.est_angle hn hp0 hpn
  refine ⟨η, 2 + 16 * (1 + L) * CA, hη, by positivity, fun {δ N x y τ} hδ hx hτ hxy hd => ?_⟩
  have hd0 : 0 < y - x := sub_pos.2 hxy
  have hy := hx.trans hxy
  have hτy := Loc.up h hδ hτ hxy.le
  set Q := 1 / (8 * (y - x)) with hQ
  have hQ0 : 0 < Q := by positivity
  have hyQ : y⁻¹ ≤ Q := by rw [hQ, ← one_div]; exact one_div_le_one_div_of_le (by positivity) hd
  set σ := hq T V δ y Q N τ with hσd
  have hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0) := h.hq_st hδ hy hτ.st Q
  have hστ : ∀ ω, σ ω ≤ τ ω := fun ω => min_le_right _ _
  have hqσ : ∀ ω, qq (dr T V ω) (rd T ω) δ y (σ ω) ≤ Q := fun ω => h.hq_le hδ hy hyQ ω
  set A : Set Ω := {ω | Q ≤ qq (dr T V ω) (rd T ω) δ y (σ ω)} with hA
  have hAm : MeasurableSet[hσ.measurableSpace] A :=
    measurableSet_le measurable_const (h.qq_stop hδ hy hσ)
  have hQη : 0 < Q ^ (-η) := Real.rpow_pos_of_pos hQ0 _
  set Z : Ω → ℝ := A.indicator fun _ => Q ^ (-η) with hZ
  have hZm : Measurable[hσ.measurableSpace] Z := Measurable.indicator measurable_const hAm
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => indicator_nonneg (fun ω _ => hQη.le) ω
  have hZC : ∀ ω, Z ω ≤ Q ^ (-η) := fun ω =>
    indicator_le' (fun ω _ => le_rfl) (fun ω _ => hQη.le) ω
  have hZmm : Measurable Z := hZm.mono hσ.measurableSpace_le le_rfl
  have hZabs : ∀ ω, |Z ω| ≤ Q ^ (-η) := fun ω => by rw [abs_of_nonneg (hZ0 ω)]; exact hZC ω
  have hsup := h.super hδ hx hxy hτ (ι := Fin 3) ![1, 1, L]
    ![mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩, mY κ ρ + ⟨0, η, p, 0, 0, -η, -p⟩,
      mY κ ρ + ⟨0, η, p - t * p, t * p, 0, -η, -p⟩] hσ hστ hZm hZ0 hZC
    (fun ω s hs hT => by
      have := (hτ.reg ω).dr_eat (h.pth ω) hδ h.hκ hx hxy hs hT hp0 hp1 hL
      simpa [Fin.sum_univ_three] using this)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul,
    ((h.pth _).eat_terms hδ hx hxy (NNReal.coe_nonneg _) p (t * p) η).1,
    ((h.pth _).eat_terms hδ hx hxy (NNReal.coe_nonneg _) p (t * p) η).2.1,
    ((h.pth _).eat_terms hδ hx hxy (NNReal.coe_nonneg _) p (t * p) η).2.2] at hsup
  have iM := h.M_int hδ hy hτy hτ.st (fun _ => le_rfl)
  have iMσ := h.M_int hδ hy hτy hσ hστ
  obtain ⟨iA, bA⟩ := hCA hδ hy hτy hσ hστ hyQ hqσ
  set S : Ω → ℝ≥0 → ℝ := fun ω s =>
    MM κ ρ (dr T V ω) (rd T ω) δ y s * qq (dr T V ω) (rd T ω) δ y s ^ η +
    MM κ ρ (dr T V ω) (rd T ω) δ y s * qq (dr T V ω) (rd T ω) δ y s ^ η *
      (fl (dr T V ω) δ x s / dd (dr T V ω) δ x y s) ^ p +
    L * (MM κ ρ (dr T V ω) (rd T ω) δ y s * qq (dr T V ω) (rd T ω) δ y s ^ η *
      ((fl (dr T V ω) δ x s / dd (dr T V ω) δ x y s) ^ p * ps (dr T V ω) (rd T ω) δ x s ^ (t * p)))
    with hS
  have iS : ∀ ρ' : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (ρ' ω : WithTop ℝ≥0)) →
      (∀ ω, ρ' ω ≤ τ ω) → Integrable (fun ω => Z ω * S ω (ρ' ω)) P := fun ρ' h1 h2 => by
    have i := fun e => h.UU_int hδ hx hxy hτ h1 h2 hZmm hZabs e
    refine (((i (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩)).add (i (mY κ ρ + ⟨0, η, p, 0, 0, -η, -p⟩))).add
      ((i (mY κ ρ + ⟨0, η, p - t * p, t * p, 0, -η, -p⟩)).const_mul L)).congr
      (Eventually.of_forall fun ω => ?_)
    obtain ⟨e1, e2, e3⟩ := (h.pth ω).eat_terms (κ := κ) (ρ := ρ) hδ hx hxy (ρ' ω).coe_nonneg p
      (t * p) η
    simp only [Pi.add_apply, hS, e1, e2, e3]; ring
  have up : ∀ ω, Z ω * S ω (σ ω) ≤ MM κ ρ (dr T V ω) (rd T ω) δ y (σ ω) + 16 * (1 + L) / Q *
        (MM κ ρ (dr T V ω) (rd T ω) δ y (σ ω) * (qq (dr T V ω) (rd T ω) δ y (σ ω) *
          ps (dr T V ω) (rd T ω) δ y (σ ω) ^ (-p))) := fun ω => by
    have hp := h.pth ω
    have hm := hτ.mem hστ ω
    have hMp := MM_pos κ ρ (dr T V ω) (rd T ω) hδ hy (σ ω)
    have hψ := ps_pos (dr T V ω) (rd T ω) hδ hy (σ ω)
    have hψx := ps_pos (dr T V ω) (rd T ω) hδ hx (σ ω)
    have hqp := qq_pos (dr T V ω) (rd T ω) δ (σ ω) hy
    have hDp := dd_pos (dr T V ω) δ (σ ω) hxy
    have hψ1 := (hτ.reg ω).ps_le hp hδ hm
    have rhs0 : 0 ≤ 16 * (1 + L) / Q * (MM κ ρ (dr T V ω) (rd T ω) δ y (σ ω) *
        (qq (dr T V ω) (rd T ω) δ y (σ ω) * ps (dr T V ω) (rd T ω) δ y (σ ω) ^ (-p))) := by
      have := Real.rpow_pos_of_pos hψ (-p)
      positivity
    by_cases hω : ω ∈ A
    · have hqe : qq (dr T V ω) (rd T ω) δ y (σ ω) = Q := le_antisymm (hqσ ω) hω
      have hbD := (hτ.reg ω).at_right hp hδ hx hxy hm hqe
      have hZω : Z ω = Q ^ (-η) := indicator_of_mem hω _
      simp only [hS]
      rw [hZω, hqe]
      set M := MM κ ρ (dr T V ω) (rd T ω) δ y (σ ω)
      set ψ := ps (dr T V ω) (rd T ω) δ y (σ ω)
      set Y := ps (dr T V ω) (rd T ω) δ x (σ ω) ^ (t * p)
      have hb0 := div_nonneg (fl_pos (dr T V ω) hδ x (σ ω)).le hDp.le
      set X := (fl (dr T V ω) δ x (σ ω) / dd (dr T V ω) δ x y (σ ω)) ^ p with hX
      have hX0 : 0 ≤ X := Real.rpow_nonneg hb0 _
      have hX1 : X ≤ 16 * ψ ^ (-p) := by
        refine (Real.rpow_le_rpow hb0 hbD hp0.le).trans ?_
        rw [Real.mul_rpow (by norm_num) (inv_nonneg.2 hψ.le), Real.inv_rpow hψ.le,
          ← Real.rpow_neg hψ.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hψ.le _)
        calc (16 : ℝ) ^ p ≤ 16 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
          _ = 16 := Real.rpow_one _
      have hY : Y ≤ 1 := Real.rpow_le_one hψx.le hψ1 (mul_nonneg ht0 hp0.le)
      have hQQ : Q ^ (-η) * Q ^ η = 1 := by
        rw [← Real.rpow_add hQ0, neg_add_cancel, Real.rpow_zero]
      have k1 : X + L * (X * Y) ≤ 16 * (1 + L) * ψ ^ (-p) := by
        have a1 : X * Y ≤ X := mul_le_of_le_one_right hX0 hY
        have a2 := mul_le_mul_of_nonneg_left a1 hL0
        have a3 := mul_le_mul_of_nonneg_left hX1 (show 0 ≤ 1 + L by linarith)
        linarith
      calc Q ^ (-η) * (M * Q ^ η + M * Q ^ η * X + L * (M * Q ^ η * (X * Y)))
          = (Q ^ (-η) * Q ^ η) * (M * (1 + (X + L * (X * Y)))) := by ring
        _ = M * (1 + (X + L * (X * Y))) := by rw [hQQ, one_mul]
        _ ≤ M * (1 + 16 * (1 + L) * ψ ^ (-p)) := mul_le_mul_of_nonneg_left (by linarith) hMp.le
        _ = _ := by field_simp
    · have hZω : Z ω = 0 := indicator_of_notMem hω _
      rw [hZω, zero_mul]
      exact add_nonneg hMp.le rhs0
  have lo : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) *
      ((y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω)) ^ η ≤
      MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) + Z ω * S ω (τ ω) := fun ω => by
    have hMp := MM_pos κ ρ (dr T V ω) (rd T ω) hδ hy (τ ω)
    have hqp := qq_pos (dr T V ω) (rd T ω) δ (τ ω) hy
    have hDp := dd_pos (dr T V ω) δ (τ ω) hxy
    have hψx := ps_pos (dr T V ω) (rd T ω) hδ hx (τ ω)
    have hqη := Real.rpow_nonneg hqp.le η
    have hb0 := Real.rpow_nonneg (div_nonneg (fl_pos (dr T V ω) hδ x (τ ω)).le hDp.le) p
    have hY := Real.rpow_nonneg hψx.le (t * p)
    have hS1 : MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) * qq (dr T V ω) (rd T ω) δ y (τ ω) ^ η ≤
        S ω (τ ω) := by
      simp only [hS]
      have a1 := mul_nonneg (mul_nonneg hMp.le hqη) hb0
      have a2 := mul_nonneg hL0 (mul_nonneg (mul_nonneg hMp.le hqη) (mul_nonneg hb0 hY))
      linarith
    have hS0 : 0 ≤ S ω (τ ω) := (mul_nonneg hMp.le hqη).trans hS1
    rcases le_total (qq (dr T V ω) (rd T ω) δ y (τ ω)) Q with hc | hc
    · have : ((y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω)) ^ η ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hη.le
        have := mul_le_mul_of_nonneg_left hc hd0.le
        have e : (y - x) * Q = 1 / 8 := by rw [hQ]; field_simp
        linarith
      have k := mul_le_of_le_one_right hMp.le this
      have := mul_nonneg (hZ0 ω) hS0
      linarith
    · have hω : ω ∈ A := h.hq_ge hδ hy hQ0 hτ.le hc
      have hZω : Z ω = Q ^ (-η) := indicator_of_mem hω _
      have k : ((y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω)) ^ η ≤
          Q ^ (-η) * qq (dr T V ω) (rd T ω) δ y (τ ω) ^ η := by
        rw [Real.rpow_neg hQ0.le, ← Real.inv_rpow hQ0.le, ← Real.mul_rpow (by positivity) hqp.le]
        refine Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right ?_ hqp.le) hη.le
        rw [hQ, one_div, inv_inv]; linarith
      have k1 := mul_le_mul_of_nonneg_left k hMp.le
      have k2 := mul_le_mul_of_nonneg_left hS1 (hZ0 ω)
      rw [hZω] at k2 ⊢
      linarith
  have iR := iM.add (iS τ hτ.st fun _ => le_rfl)
  have mE : Measurable fun ω => MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) *
      ((y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω)) ^ η := by
    have m1 := (h.qq_stop hδ hy hτ.st).mono hτ.st.measurableSpace_le le_rfl
    have m3 := (h.UU_stop_meas hδ (mY κ ρ) x y hτ.st).mono hτ.st.measurableSpace_le le_rfl
    simp only [(h.pth _).UU_mY hδ hx hxy (NNReal.coe_nonneg _)] at m3
    exact m3.mul ((m1.const_mul _).pow_const η)
  have pE : ∀ ω, 0 ≤ MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) *
      ((y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω)) ^ η := fun ω =>
    mul_nonneg (MM_pos κ ρ _ _ hδ hy _).le (Real.rpow_nonneg (mul_nonneg hd0.le
      (qq_pos _ _ _ _ hy).le) _)
  have iE := iR.mono' mE.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pE ω)]; exact lo ω)
  refine ⟨iE, (integral_mono iE iR lo).trans ?_⟩
  have u1 := integral_mono (iS σ hσ hστ) (iMσ.add (iA.const_mul (16 * (1 + L) / Q))) up
  simp only [Pi.add_apply] at u1 ⊢
  rw [integral_add iMσ (iA.const_mul _), integral_const_mul, h.M_mean hδ hy hτy hσ hστ] at u1
  rw [integral_add iM (iS τ hτ.st fun _ => le_rfl), h.M_mean hδ hy hτy hτ.st fun _ => le_rfl]
  have u2 := mul_le_mul_of_nonneg_left bA (show 0 ≤ 16 * (1 + L) / Q by positivity)
  have u3 : 16 * (1 + L) / Q * (CA * Q * y ^ (-al κ ρ)) = 16 * (1 + L) * CA * y ^ (-al κ ρ) := by
    field_simp
  linarith

/-- **Small distances are rare.** -/
theorem Sys.est_neg (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) :
    ∃ a η : ℝ, 0 < η ∧ 0 < a ∧ ∀ {δ : ℝ} {N : ℝ≥0} {x : ℝ} {τ : Ω → ℝ≥0}, 0 < δ → 0 < x →
      Loc 𝓕 B T V δ N x τ →
      Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (qq (dr T V ω) (rd T ω) δ x (τ ω) ^ (-a) * cc (dr T V ω) (rd T ω) δ x (τ ω) ^ (-η))) P ∧
      ∫ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (qq (dr T V ω) (rd T ω) δ x (τ ω) ^ (-a) * cc (dr T V ω) (rd T ω) δ x (τ ω) ^ (-η)) ∂P ≤
        x ^ (-al κ ρ) * (x⁻¹ ^ (-a) * x ^ (-η)) := by
  have hPp := h.bm.isProbabilityMeasure'
  have hs : 0 < ρ + 2 := by linarith [h.hρ]
  obtain ⟨p, hp0, -, hpκ⟩ := exists_small h.hκ hn
  set η := p * (ρ + 4 - κ / 2) / 4 with hη
  have hη0 : 0 < η := by positivity
  set a := (2 * η + (ρ + 2) * p) / 2 with ha
  refine ⟨a, η, hη0, by positivity, fun {δ N x τ} hδ hx hτ => ?_⟩
  have hxy : x < x + 1 := by linarith
  have hsup := h.super hδ hx hxy hτ (ι := Fin 1) ![1]
    ![mX κ ρ + ⟨-a, 0, p, -η + a - p, 0, 0, 0⟩] (st_zero 𝓕)
    (fun _ => zero_le) (Z := fun _ => 1) measurable_const (C := 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun ω s hs hT => by
      have := (hτ.reg ω).dr_neg (h.pth ω) hδ h.hκ hx hxy hs hT hp0 hpκ
        (show 4 * η ≤ p * (ρ + 4 - κ / 2) by rw [hη]; linarith)
        (show 2 * η + (ρ + 2) * p ≤ 2 * a by rw [ha]; linarith)
      simpa using this)
  have f : ∀ ω (s : ℝ), 0 ≤ s → UU (mX κ ρ + ⟨-a, 0, p, -η + a - p, 0, 0, 0⟩) (dr T V ω) (rd T ω) δ
      x (x + 1) s = MM κ ρ (dr T V ω) (rd T ω) δ x s * (qq (dr T V ω) (rd T ω) δ x s ^ (-a) *
        cc (dr T V ω) (rd T ω) δ x s ^ (-η)) * ps (dr T V ω) (rd T ω) δ x s ^ (-p) :=
    fun ω s hs => by
    have hc := cc_pos (dr T V ω) (rd T ω) δ s hx
    have hb := fl_pos (dr T V ω) hδ x s
    have hg := gp_pos (dr T V ω) δ x s
    have e : (⟨-a, 0, p, -η + a - p, 0, 0, 0⟩ : Ex) =
        ⟨-a, 0, 0, a - η, 0, 0, 0⟩ + ⟨0, 0, p, -p, 0, 0, 0⟩ := by
      simp only [Ex.add_def, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    rw [(h.pth ω).UU_add hδ _ _ _ _ hs, (h.pth ω).UU_mX hδ hx hxy hs, e,
      (h.pth ω).UU_add hδ _ _ _ _ hs, Reg.UU_psi (h.pth ω) hδ hx hxy hs, ← mul_assoc, ps,
      (h.pth ω).UU_eq hδ _ hx hxy hs]
    simp only [Real.rpow_zero, mul_one]
    rw [qq, Real.div_rpow hg.le hc.le, sub_eq_add_neg, Real.rpow_add hc, Real.rpow_neg hc.le a,
      div_inv_eq_mul]
    ring
  have i1 := h.UU_int hδ hx hxy hτ hτ.st (fun _ => le_rfl) (Z := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) (mX κ ρ + ⟨-a, 0, p, -η + a - p, 0, 0, 0⟩)
  simp only [f _ _ (NNReal.coe_nonneg _), one_mul] at i1
  have pE : ∀ ω, 0 ≤ MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (qq (dr T V ω) (rd T ω) δ x (τ ω) ^ (-a) * cc (dr T V ω) (rd T ω) δ x (τ ω) ^ (-η)) :=
    fun ω => mul_nonneg (MM_pos κ ρ _ _ hδ hx _).le (mul_nonneg
      (Real.rpow_nonneg (qq_pos _ _ _ _ hx).le _) (Real.rpow_nonneg (cc_pos _ _ _ _ hx).le _))
  have lo : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (qq (dr T V ω) (rd T ω) δ x (τ ω) ^ (-a) * cc (dr T V ω) (rd T ω) δ x (τ ω) ^ (-η)) ≤
      MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (qq (dr T V ω) (rd T ω) δ x (τ ω) ^ (-a) * cc (dr T V ω) (rd T ω) δ x (τ ω) ^ (-η)) *
        ps (dr T V ω) (rd T ω) δ x (τ ω) ^ (-p) := fun ω => by
    refine le_mul_of_one_le_right (pE ω) (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (ps_pos _ _ hδ hx _) ((hτ.reg ω).ps_le (h.pth ω) hδ (hτ.mem (fun _ => le_rfl) ω))
      (neg_nonpos.2 hp0.le))
  have mE : Measurable fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (qq (dr T V ω) (rd T ω) δ x (τ ω) ^ (-a) * cc (dr T V ω) (rd T ω) δ x (τ ω) ^ (-η)) := by
    have m1 := (h.qq_stop hδ hx hτ.st).mono hτ.st.measurableSpace_le le_rfl
    have m3 := (h.UU_stop_meas hδ (mX κ ρ) x (x + 1) hτ.st).mono hτ.st.measurableSpace_le le_rfl
    have m4 := (h.UU_stop_meas hδ ⟨0, 0, 0, 1, 0, 0, 0⟩ x (x + 1) hτ.st).mono
      hτ.st.measurableSpace_le le_rfl
    simp only [(h.pth _).UU_mX hδ hx hxy (NNReal.coe_nonneg _)] at m3
    simp only [(h.pth _).UU_eq hδ _ hx hxy (NNReal.coe_nonneg _), Real.rpow_zero, Real.rpow_one,
      mul_one, one_mul] at m4
    exact m3.mul ((m1.pow_const _).mul (m4.pow_const _))
  have iE := i1.mono' mE.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pE ω)]; exact lo ω)
  refine ⟨iE, (integral_mono iE i1 lo).trans ?_⟩
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, f _ _ (NNReal.coe_nonneg _)] at hsup
  refine hsup.trans (le_of_eq ?_)
  have h0 : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) *
        (qq (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) ^ (-a) *
        cc (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) ^ (-η)) *
        ps (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) ^ (-p) =
        x ^ (-al κ ρ) * (x⁻¹ ^ (-a) * x ^ (-η)) := fun ω => by
    rw [NNReal.coe_zero, (hτ.reg ω).MM0 (h.pth ω) hδ (τ ω).coe_nonneg hx κ ρ, qq0, cc0,
      (hτ.reg ω).ps0 (h.pth ω) hδ (τ ω).coe_nonneg hx, Real.one_rpow, mul_one]
  simp only [h0, integral_const, probReal_univ, one_smul]

end IGBlueprint.Lib.ExtMillerWu
