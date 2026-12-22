import IGBlueprint.Lib.ExtMillerWuNear
import IGBlueprint.Lib.ExtMillerWuPairs

/-!
# Miller–Wu, intersection dimension: two hits, a pointwise bound
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

theorem rpow_le_one_add {u p q : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) (hpq : p ≤ q) :
    u ^ p ≤ 1 + u ^ q := by
  rcases le_total u 1 with h | h
  · have := Real.rpow_le_one hu h hp
    have := Real.rpow_nonneg hu q
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hpq
    linarith

theorem reach_pow {Q x a η : ℝ} (hQ : 0 < Q) (hx : 0 < x) :
    (Q * x) ^ (-(a - η)) * Q ^ a = x ^ (-a) * (Q * x) ^ η := by
  have h1 : (Q * x) ^ (-(a - η)) = (Q * x) ^ η * (Q ^ (-a) * x ^ (-a)) := by
    rw [← Real.mul_rpow hQ.le hx.le, ← Real.rpow_add (by positivity)]; congr 1; ring
  have h2 : Q ^ (-a) * Q ^ a = 1 := by rw [← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero]
  rw [h1]
  linear_combination ((Q * x) ^ η * x ^ (-a)) * h2

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

/-- **The derivative ratio at a second point**, under the one-point martingale of the first. -/
theorem Sys.est_near (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hκ4 : κ ≤ 4) {η : ℝ}
    (hη : 0 < η) (hη1 : η < al κ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ} {N : ℝ≥0} {x : ℝ} {τ : Ω → ℝ≥0}, 0 < δ → 0 < x →
      Loc 𝓕 B T V δ N x τ → ∀ {D : ℝ}, 0 < D → 8 * D ≤ x →
      Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ) P ∧
      ∫ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ ∂P ≤
        C * (x ^ (-al κ ρ) * (x / D) ^ η) := by
  have hκ := h.hκ
  have hα := al_pos hκ h.hρ hn
  have hg : 0 < ga κ ρ := hα.trans_le (al_le_ga hκ hκ4 hn)
  obtain ⟨C₁, hC1, hC⟩ := h.reach hn hη hη1
  set K := (3 : ℝ) ^ ga κ ρ * 9 ^ be κ ρ * 9 ^ |ρ * be κ ρ / 2| with hK
  have hK0 : 0 < K := by positivity
  refine ⟨3 ^ ga κ ρ + K * C₁ * 8 ^ (-η), by positivity, fun {δ N x τ} hδ hx hτ D hD hDx => ?_⟩
  have hPp := h.bm.isProbabilityMeasure'
  have hxy : x < x + D := by linarith
  have hy := hx.trans hxy
  set Q := 1 / (8 * D) with hQ
  have hQ0 : 0 < Q := by positivity
  have hxQ : x⁻¹ ≤ Q := by rw [hQ, ← one_div]; exact one_div_le_one_div_of_le (by positivity) hDx
  set σ := hq T V δ x Q N τ with hσd
  have hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0) := h.hq_st hδ hx hτ.st Q
  have hστ : ∀ ω, σ ω ≤ τ ω := fun ω => min_le_right _ _
  have hqσ : ∀ ω, qq (dr T V ω) (rd T ω) δ x (σ ω) ≤ Q := fun ω => h.hq_le hδ hx hxQ ω
  set A : Set Ω := {ω | Q ≤ qq (dr T V ω) (rd T ω) δ x (σ ω)} with hA
  have hAm : MeasurableSet[hσ.measurableSpace] A :=
    measurableSet_le measurable_const (h.qq_stop hδ hx hσ)
  have hAm' : MeasurableSet A := hσ.measurableSpace_le _ hAm
  set Z : Ω → ℝ := A.indicator fun _ => 1 with hZ
  have hZm : Measurable[hσ.measurableSpace] Z := measurable_const.indicator hAm
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω
  have hZ1 : ∀ ω, Z ω ≤ 1 := fun ω => indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) ω
  have hZmm : Measurable Z := hZm.mono hσ.measurableSpace_le le_rfl
  have hsup := h.super hδ hx hxy hτ (ι := Fin 1) (fun _ => 1) (fun _ => mX κ ρ + eN κ ρ) hσ hστ hZm
    hZ0 hZ1 (fun ω s hs hT => by
      simp [dU, KK_near hκ hT (fl_pos (dr T V ω) hδ x s) (fl_pos (dr T V ω) hδ (x + D) s)])
  have hval : ∀ ω (s : ℝ), 0 ≤ s → UU (mX κ ρ + eN κ ρ) (dr T V ω) (rd T ω) δ x (x + D) s =
      MM κ ρ (dr T V ω) (rd T ω) δ x s * UU (eN κ ρ) (dr T V ω) (rd T ω) δ x (x + D) s :=
    fun ω s hs => by rw [(h.pth ω).UU_add hδ _ _ _ _ hs, (h.pth ω).UU_mX hδ hx hxy hs]
  have iτ := h.UU_int hδ hx hxy hτ hτ.st (fun _ => le_rfl) hZmm (C := 1)
    (fun ω => by rw [abs_of_nonneg (hZ0 ω)]; exact hZ1 ω) (mX κ ρ + eN κ ρ)
  have iσ := h.UU_int hδ hx hxy hτ hσ hστ hZmm (C := 1)
    (fun ω => by rw [abs_of_nonneg (hZ0 ω)]; exact hZ1 ω) (mX κ ρ + eN κ ρ)
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, one_mul,
    hval _ _ (NNReal.coe_nonneg _)] at hsup iτ iσ
  have hM0 : ∀ ω (s : ℝ), 0 < MM κ ρ (dr T V ω) (rd T ω) δ x s := fun ω s => MM_pos κ ρ _ _ hδ hx s
  have hq0 : ∀ ω (s : ℝ), 0 < qq (dr T V ω) (rd T ω) δ (x + D) s := fun ω s => qq_pos _ _ _ _ hy
  -- pathwise bound at `τ`
  have bd : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ ≤
      3 ^ ga κ ρ * MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) + D ^ ga κ ρ * (Z ω *
        (MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
          UU (eN κ ρ) (dr T V ω) (rd T ω) δ x (x + D) (τ ω))) := fun ω => by
    have hm := hτ.mem (fun _ => le_rfl) ω
    have hU := UU_pos (eN κ ρ) (dr T V ω) (rd T ω) δ x (x + D) (τ ω)
    have hM := hM0 ω (τ ω)
    have hDg := Real.rpow_pos_of_pos hD (ga κ ρ)
    by_cases hω : ω ∈ A
    · have : Z ω = 1 := indicator_of_mem hω _
      rw [this, one_mul, Real.mul_rpow hD.le (hq0 _ _).le]
      have k := (hτ.reg ω).le_eN (h.pth ω) hδ hκ hn hx hD hm
      have := mul_le_mul_of_nonneg_left k (mul_pos hM hDg).le
      have : 0 ≤ (3 : ℝ) ^ ga κ ρ * MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) := by positivity
      linarith
    · have : Z ω = 0 := indicator_of_notMem hω _
      rw [this, zero_mul, mul_zero, add_zero, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hM.le
      refine Real.rpow_le_rpow (mul_pos hD (hq0 _ _)).le ?_ hg.le
      refine (hτ.reg ω).qq_near (h.pth ω) hδ hx hD hm (le_of_lt (not_le.1 fun hge => hω ?_))
      exact h.hq_ge hδ hx hQ0 hτ.le hge
  have iM := h.M_int hδ hx hτ hτ.st (fun _ => le_rfl)
  have iR := (iM.const_mul (3 ^ ga κ ρ)).add (iτ.const_mul (D ^ ga κ ρ))
  have meas : Measurable fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ :=
    ((h.MM_meas hδ hx hτ.st).mono hτ.st.measurableSpace_le le_rfl).mul
      ((((h.qq_stop hδ hy hτ.st).mono hτ.st.measurableSpace_le le_rfl).const_mul D).pow_const _)
  have i0 : Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ) P := by
    refine iR.mono' meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hM0 _ _).le (Real.rpow_nonneg
      (mul_pos hD (hq0 _ _)).le _))]
    exact bd ω
  refine ⟨i0, (integral_mono i0 iR bd).trans ?_⟩
  rw [integral_add' (iM.const_mul _) (iτ.const_mul _), integral_const_mul, integral_const_mul,
    h.M_mean hδ hx hτ hτ.st (fun _ => le_rfl)]
  -- the value at `σ`
  set R := K * (D ^ (-ga κ ρ) * Q ^ al κ ρ) with hR
  have hR0 : 0 < R := by positivity
  have bσ : ∀ ω, Z ω * (MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) *
      UU (eN κ ρ) (dr T V ω) (rd T ω) δ x (x + D) (σ ω)) ≤ A.indicator (fun _ => R) ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, hZ, indicator_of_mem hω, one_mul]
      exact (hτ.reg ω).eN_le (h.pth ω) hδ hκ hn hx hD (hτ.mem hστ ω) hg.le (le_antisymm (hqσ ω) hω)
    · rw [indicator_of_notMem hω, hZ, indicator_of_notMem hω, zero_mul]
  have k1 := hsup.trans (integral_mono iσ ((integrable_const R).indicator hAm') bσ)
  rw [integral_indicator_const _ hAm', smul_eq_mul] at k1
  have k2 : P.real A ≤ C₁ * (Q * x) ^ (-(al κ ρ - η)) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hC hδ hx (hτ.sub hσ hστ) hQ0)
  have k3 : D ^ ga κ ρ * (P.real A * R) ≤ K * C₁ * 8 ^ (-η) * (x ^ (-al κ ρ) * (x / D) ^ η) := by
    have hDg := Real.rpow_pos_of_pos hD (ga κ ρ)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k2 hR0.le) hDg.le).trans
      (le_of_eq ?_)
    have a1 : D ^ ga κ ρ * D ^ (-ga κ ρ) = 1 := by rw [← Real.rpow_add hD, add_neg_cancel, Real.rpow_zero]
    have a2 : (Q * x) ^ (-(al κ ρ - η)) * Q ^ al κ ρ = 8 ^ (-η) * (x ^ (-al κ ρ) * (x / D) ^ η) := by
      have e : x / D = 8 * (Q * x) := by rw [hQ]; field_simp
      rw [e, reach_pow hQ0 hx, Real.mul_rpow (x := 8) (by norm_num) (by positivity)]
      have : (8 : ℝ) ^ (-η) * 8 ^ η = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      linear_combination -(x ^ (-al κ ρ) * (Q * x) ^ η) * this
    calc D ^ ga κ ρ * (C₁ * (Q * x) ^ (-(al κ ρ - η)) * R)
        = K * C₁ * (D ^ ga κ ρ * D ^ (-ga κ ρ)) * ((Q * x) ^ (-(al κ ρ - η)) * Q ^ al κ ρ) := by
          rw [hR]; ring
      _ = _ := by rw [a1, a2]; ring
  have k4 := mul_le_mul_of_nonneg_left k1 (Real.rpow_pos_of_pos hD (ga κ ρ)).le
  have hX := Real.rpow_pos_of_pos hx (-al κ ρ)
  have k5 : (1 : ℝ) ≤ (x / D) ^ η := Real.one_le_rpow ((one_le_div hD).2 (by linarith)) hη.le
  have k6 : (3 : ℝ) ^ ga κ ρ * x ^ (-al κ ρ) ≤ 3 ^ ga κ ρ * (x ^ (-al κ ρ) * (x / D) ^ η) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hX.le k5) (by positivity)
  have : (3 ^ ga κ ρ + K * C₁ * 8 ^ (-η)) * (x ^ (-al κ ρ) * (x / D) ^ η) =
    3 ^ ga κ ρ * (x ^ (-al κ ρ) * (x / D) ^ η) +
      K * C₁ * 8 ^ (-η) * (x ^ (-al κ ρ) * (x / D) ^ η) := by ring
  linarith

/-- The same moment when the second point is far. -/
theorem Sys.est_far (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ} {N : ℝ≥0} {x : ℝ} {τ : Ω → ℝ≥0}, 0 < δ → 0 < x →
      Loc 𝓕 B T V δ N x τ → ∀ {D : ℝ}, 0 < D → x ≤ 8 * D →
      Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ) P ∧
      ∫ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
        (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ ∂P ≤ C * x ^ (-al κ ρ) := by
  have hκ := h.hκ
  have hbe := be_pos hκ hn
  refine ⟨9 ^ be κ ρ * 9 ^ |ρ * be κ ρ / 2|, by positivity, fun {δ N x τ} hδ hx hτ D hD hDx => ?_⟩
  have hPp := h.bm.isProbabilityMeasure'
  have hxy : x < x + D := by linarith
  have hy := hx.trans hxy
  have hsup := h.super hδ hx hxy hτ (ι := Fin 1) (fun _ => 1) (fun _ => mX κ ρ + eN κ ρ)
    (st_zero 𝓕) (fun _ => zero_le) (Z := fun _ => 1) measurable_const (C := 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun ω s hs hT => by
      simp [dU, KK_near hκ hT (fl_pos (dr T V ω) hδ x s) (fl_pos (dr T V ω) hδ (x + D) s)])
  have hval : ∀ ω (s : ℝ), 0 ≤ s → UU (mX κ ρ + eN κ ρ) (dr T V ω) (rd T ω) δ x (x + D) s =
      MM κ ρ (dr T V ω) (rd T ω) δ x s * UU (eN κ ρ) (dr T V ω) (rd T ω) δ x (x + D) s :=
    fun ω s hs => by rw [(h.pth ω).UU_add hδ _ _ _ _ hs, (h.pth ω).UU_mX hδ hx hxy hs]
  have iτ := h.UU_int hδ hx hxy hτ hτ.st (fun _ => le_rfl) (Z := fun _ => 1) measurable_const
    (C := 1) (fun _ => by simp) (mX κ ρ + eN κ ρ)
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, one_mul,
    hval _ _ (NNReal.coe_nonneg _)] at hsup iτ
  have hM0 : ∀ ω (s : ℝ), 0 < MM κ ρ (dr T V ω) (rd T ω) δ x s := fun ω s => MM_pos κ ρ _ _ hδ hx s
  have hq0 : ∀ ω (s : ℝ), 0 < qq (dr T V ω) (rd T ω) δ (x + D) s := fun ω s => qq_pos _ _ _ _ hy
  have bd : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ ≤ D ^ ga κ ρ *
        (MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
          UU (eN κ ρ) (dr T V ω) (rd T ω) δ x (x + D) (τ ω)) := fun ω => by
    rw [Real.mul_rpow hD.le (hq0 _ _).le]
    have k := (hτ.reg ω).le_eN (h.pth ω) hδ hκ hn hx hD (hτ.mem (fun _ => le_rfl) ω)
    have := mul_le_mul_of_nonneg_left k (mul_pos (hM0 ω (τ ω)) (Real.rpow_pos_of_pos hD (ga κ ρ))).le
    linarith
  have meas : Measurable fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ :=
    ((h.MM_meas hδ hx hτ.st).mono hτ.st.measurableSpace_le le_rfl).mul
      ((((h.qq_stop hδ hy hτ.st).mono hτ.st.measurableSpace_le le_rfl).const_mul D).pow_const _)
  have i0 : Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) *
      (D * qq (dr T V ω) (rd T ω) δ (x + D) (τ ω)) ^ ga κ ρ) P := by
    refine (iτ.const_mul (D ^ ga κ ρ)).mono' meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hM0 _ _).le (Real.rpow_nonneg
      (mul_pos hD (hq0 _ _)).le _))]
    exact bd ω
  refine ⟨i0, (integral_mono i0 (iτ.const_mul _) bd).trans ?_⟩
  rw [integral_const_mul]
  have h0 : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) *
      UU (eN κ ρ) (dr T V ω) (rd T ω) δ x (x + D) ((0 : ℝ≥0) : ℝ) = x ^ (-al κ ρ) *
        ((x + D) ^ be κ ρ * (x + D) ^ (ρ * be κ ρ / 2) * D ^ (-((ρ + 4 - κ / 2) * be κ ρ))) :=
    fun ω => by
    have hr := (hτ.reg ω).up (h.pth ω).wc hδ hxy.le
    rw [NNReal.coe_zero, (hτ.reg ω).MM0 (h.pth ω) hδ (τ ω).coe_nonneg hx κ ρ,
      (h.pth ω).UU_eN hδ hx hD le_rfl, gp0, cc0, dd0, hr.fl0 (h.pth ω) hδ (τ ω).coe_nonneg,
      Real.one_rpow, one_mul, add_sub_cancel_left]
  simp only [h0, integral_const, probReal_univ, one_smul] at hsup
  have hDg := Real.rpow_pos_of_pos hD (ga κ ρ)
  refine (mul_le_mul_of_nonneg_left hsup hDg.le).trans ?_
  have g1 : 1 ≤ (x + D) / D := (one_le_div hD).2 (by linarith)
  have g2 : (x + D) / D ≤ 9 := (div_le_iff₀ hD).2 (by linarith)
  have g0 : 0 < (x + D) / D := by positivity
  have s2 : (x + D) ^ be κ ρ ≤ 9 ^ be κ ρ * D ^ be κ ρ := by
    rw [← Real.mul_rpow (by norm_num) hD.le]
    exact Real.rpow_le_rpow hy.le (by linarith) hbe.le
  have s3 : (x + D) ^ (ρ * be κ ρ / 2) ≤ 9 ^ |ρ * be κ ρ / 2| * D ^ (ρ * be κ ρ / 2) := by
    have : (x + D) ^ (ρ * be κ ρ / 2) = ((x + D) / D) ^ (ρ * be κ ρ / 2) * D ^ (ρ * be κ ρ / 2) := by
      rw [← Real.mul_rpow g0.le hD.le, div_mul_cancel₀ _ hD.ne']
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hD.le _)
    exact (Real.rpow_le_rpow_of_exponent_le g1 (le_abs_self _)).trans
      (Real.rpow_le_rpow g0.le g2 (abs_nonneg _))
  have q1 : D ^ ga κ ρ * D ^ be κ ρ * D ^ (ρ * be κ ρ / 2) * D ^ (-((ρ + 4 - κ / 2) * be κ ρ)) = 1 := by
    rw [← Real.rpow_add hD, ← Real.rpow_add hD, ← Real.rpow_add hD, eN_sum hκ, Real.rpow_zero]
  have hX := Real.rpow_pos_of_pos hx (-al κ ρ)
  have hE := Real.rpow_pos_of_pos hD (-((ρ + 4 - κ / 2) * be κ ρ))
  have p := mul_le_mul_of_nonneg_left (mul_le_mul s2 s3 (Real.rpow_pos_of_pos hy _).le
    (by positivity)) (mul_pos (mul_pos hDg hX) hE).le
  calc _ = D ^ ga κ ρ * x ^ (-al κ ρ) * D ^ (-((ρ + 4 - κ / 2) * be κ ρ)) *
        ((x + D) ^ be κ ρ * (x + D) ^ (ρ * be κ ρ / 2)) := by ring
    _ ≤ _ := p
    _ = 9 ^ be κ ρ * 9 ^ |ρ * be κ ρ / 2| * x ^ (-al κ ρ) * (D ^ ga κ ρ * D ^ be κ ρ *
        D ^ (ρ * be κ ρ / 2) * D ^ (-((ρ + 4 - κ / 2) * be κ ρ))) := by ring
    _ = _ := by rw [q1, mul_one]

/-- **Two hits, pointwise.** The hits of `[x', x]` and `[y', y]` with `x' < x ≤ y' < y`. -/
theorem Sys.two_hits (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hκ4 : κ ≤ 4) {η : ℝ}
    (hη : 0 < η) (hη1 : η < al κ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x' x y' y : ℝ, 0 < x' → x' < x → x ≤ y' → y' < y →
      P (Hv T V x' x ∩ Hv T V y' y) ≤ ENNReal.ofReal (C * ((x - x') ^ al κ ρ * (y - y') ^ al κ ρ *
        (y - x) ^ (-al κ ρ) * (x ^ (-al κ ρ) * (1 + (x / (y - x)) ^ η)))) := by
  have hκ := h.hκ
  have hα := al_pos hκ h.hρ hn
  have hag := al_le_ga hκ hκ4 hn
  have hPp := h.bm.isProbabilityMeasure'
  obtain ⟨C₁, hC1, hn1⟩ := h.est_near hn hκ4 hη hη1
  obtain ⟨C₂, hC2, hn2⟩ := h.est_far hn
  set C := C₁ + C₂ with hCd
  have hC0 : 0 < C := by positivity
  refine ⟨1 + C, by positivity, fun x' x y' y hx' hxx hxy' hyy => ?_⟩
  have hx := hx'.trans hxx
  have hD : 0 < y - x := by linarith
  have hs : 0 < x - x' := by linarith
  have hr : 0 < y - y' := by linarith
  set I : ℝ := (y - y') ^ al κ ρ * (y - x) ^ (-al κ ρ) * ((1 + C) * (x ^ (-al κ ρ) *
    (1 + (x / (y - x)) ^ η))) with hI
  have hI0 : 0 < I := by have : 0 < x / (y - x) := by positivity
                         positivity
  -- the weighted later hit at the localizing times of `x'`
  have key : ∀ n, ∫⁻ ω in Hv T V y' y, ENNReal.ofReal (MM κ ρ (dr T V ω) (rd T ω) (dl x' n) x
      (rn B T V x' n ω)) ∂P ≤ ENNReal.ofReal I := fun n => by
    have hδ := dl_pos hx' n
    have hτ := Loc.up h hδ (h.rn_loc hx' n) hxx.le
    obtain ⟨i1, k1⟩ := h.hit_weight hn hδ hx hxy' hyy hτ
    refine k1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hR : 0 < (x / (y - x)) ^ η := by have : 0 < x / (y - x) := by positivity
                                          positivity
    have hX := Real.rpow_pos_of_pos hx (-al κ ρ)
    obtain ⟨i2, k2⟩ : Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) (dl x' n) x
          (rn B T V x' n ω) * ((y - x) *
          qq (dr T V ω) (rd T ω) (dl x' n) (x + (y - x)) (rn B T V x' n ω)) ^ ga κ ρ) P ∧
        ∫ ω, MM κ ρ (dr T V ω) (rd T ω) (dl x' n) x (rn B T V x' n ω) * ((y - x) *
          qq (dr T V ω) (rd T ω) (dl x' n) (x + (y - x)) (rn B T V x' n ω)) ^ ga κ ρ ∂P ≤
        C * (x ^ (-al κ ρ) * (1 + (x / (y - x)) ^ η)) := by
      rcases le_total (8 * (y - x)) x with hc | hc
      · obtain ⟨j1, j2⟩ := hn1 hδ hx hτ hD hc
        refine ⟨j1, j2.trans ?_⟩
        have : 0 < C₂ * (x ^ (-al κ ρ) * (1 + (x / (y - x)) ^ η)) + C₁ * x ^ (-al κ ρ) := by positivity
        rw [hCd]; linarith
      · obtain ⟨j1, j2⟩ := hn2 hδ hx hτ hD hc
        refine ⟨j1, j2.trans ?_⟩
        have : 0 < C₁ * (x ^ (-al κ ρ) * (1 + (x / (y - x)) ^ η)) +
          C₂ * (x ^ (-al κ ρ) * (x / (y - x)) ^ η) := by positivity
        rw [hCd]; linarith
    rw [show x + (y - x) = y by ring] at i2 k2
    have iM := h.M_int hδ hx hτ hτ.st (fun _ => le_rfl)
    have mM := h.M_mean hδ hx hτ hτ.st (fun _ => le_rfl)
    have hc : 0 < (y - y') ^ al κ ρ * (y - x) ^ (-al κ ρ) := by positivity
    refine (integral_mono i1 ((iM.add i2).const_mul ((y - y') ^ al κ ρ * (y - x) ^ (-al κ ρ)))
      fun ω => ?_).trans ?_
    · have hM := MM_pos κ ρ (dr T V ω) (rd T ω) hδ hx (rn B T V x' n ω)
      have hq := qq_pos (dr T V ω) (rd T ω) (dl x' n) (rn B T V x' n ω) (hx.trans (by linarith : x < y))
      set M := MM κ ρ (dr T V ω) (rd T ω) (dl x' n) x (rn B T V x' n ω)
      set q := qq (dr T V ω) (rd T ω) (dl x' n) y (rn B T V x' n ω)
      have e1 : min 1 ((y - y') * q) ^ al κ ρ ≤ (y - y') ^ al κ ρ * (y - x) ^ (-al κ ρ) *
          ((y - x) * q) ^ al κ ρ := by
        refine (Real.rpow_le_rpow (le_min zero_le_one (by positivity)) (min_le_right _ _)
          hα.le).trans (le_of_eq ?_)
        rw [Real.mul_rpow hr.le hq.le, Real.mul_rpow hD.le hq.le, Real.rpow_neg hD.le]
        have := Real.rpow_pos_of_pos hD (al κ ρ)
        field_simp
      have e2 := rpow_le_one_add (mul_pos hD hq).le hα.le hag
      have e3 := e1.trans (mul_le_mul_of_nonneg_left e2 hc.le)
      have := mul_le_mul_of_nonneg_left e3 hM.le
      show M * _ ≤ _ * (M + M * _)
      linarith
    · rw [integral_const_mul]
      have : ∫ ω, ((fun ω => MM κ ρ (dr T V ω) (rd T ω) (dl x' n) x (rn B T V x' n ω)) + fun ω =>
          MM κ ρ (dr T V ω) (rd T ω) (dl x' n) x (rn B T V x' n ω) * ((y - x) *
          qq (dr T V ω) (rd T ω) (dl x' n) y (rn B T V x' n ω)) ^ ga κ ρ) ω ∂P =
          x ^ (-al κ ρ) + ∫ ω, MM κ ρ (dr T V ω) (rd T ω) (dl x' n) x (rn B T V x' n ω) *
          ((y - x) * qq (dr T V ω) (rd T ω) (dl x' n) y (rn B T V x' n ω)) ^ ga κ ρ ∂P := by
        rw [← mM, ← integral_add iM i2]; rfl
      rw [this, hI]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have k5 : (1 : ℝ) ≤ 1 + (x / (y - x)) ^ η := by linarith
      have := le_mul_of_one_le_right (Real.rpow_pos_of_pos hx (-al κ ρ)).le k5
      linarith
  -- pass to the limit
  have hy' := hx.trans_le hxy'
  have hy := hy'.trans hyy
  have m1 := h.meas_Hv hx' hx
  have m2 := h.meas_Hv hy' hy
  have lim : ENNReal.ofReal ((x - x') ^ (-al κ ρ)) * P (Hv T V x' x ∩ Hv T V y' y) ≤
      ENNReal.ofReal I := by
    refine ofReal_mul_le_of_lt (Real.rpow_pos_of_pos hs _) (measure_ne_top _ _) ?_
    intro c hc0 hc
    set G : ℕ → Ω → ℝ≥0∞ := fun n => (Hv T V y' y).indicator fun ω => ENNReal.ofReal
      (MM κ ρ (dr T V ω) (rd T ω) (dl x' n) x (rn B T V x' n ω)) with hG
    have hGm : ∀ n, Measurable (G n) := fun n =>
      (((h.MM_meas (dl_pos hx' n) hx (h.rn_loc hx' n).st).mono
        (h.rn_loc hx' n).st.measurableSpace_le le_rfl).ennreal_ofReal).indicator m2
    calc ENNReal.ofReal c * P (Hv T V x' x ∩ Hv T V y' y)
        = ∫⁻ ω, (Hv T V x' x ∩ Hv T V y' y).indicator (fun _ => ENNReal.ofReal c) ω ∂P := by
          rw [lintegral_indicator_const (m1.inter m2)]
      _ ≤ ∫⁻ ω, liminf (fun n => G n ω) atTop ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ Hv T V x' x ∩ Hv T V y' y
          · rw [indicator_of_mem hω]
            refine le_liminf_of_le (by isBoundedDefault) ?_
            filter_upwards [h.low_at_hit hn hx' hxx hω.1 hc] with n hn'
            simp only [hG, indicator_of_mem hω.2]
            exact ENNReal.ofReal_le_ofReal hn'
          · rw [indicator_of_notMem hω]; exact zero_le
      _ ≤ liminf (fun n => ∫⁻ ω, G n ω ∂P) atTop := lintegral_liminf_le hGm
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal I) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n => by
            simp only [hG]; rw [lintegral_indicator m2]; exact key n)
      _ = _ := liminf_const _
  have e : (x - x') ^ al κ ρ * (x - x') ^ (-al κ ρ) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  have hs0 := Real.rpow_nonneg hs.le (al κ ρ)
  calc P (Hv T V x' x ∩ Hv T V y' y)
      = ENNReal.ofReal ((x - x') ^ al κ ρ) * (ENNReal.ofReal ((x - x') ^ (-al κ ρ)) *
          P (Hv T V x' x ∩ Hv T V y' y)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hs0, e, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal ((x - x') ^ al κ ρ) * ENNReal.ofReal I := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hs0]; congr 1; rw [hI]; ring

end IGBlueprint.Lib.ExtMillerWu
