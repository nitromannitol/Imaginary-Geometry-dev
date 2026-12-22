import IGBlueprint.Lib.ExtMillerWuFour

/-!
# Miller–Wu, boundary dimension: one-point expectations
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

section det

variable {w T V : ℝ → ℝ} {δ x y t : ℝ}

theorem Pth.w0 (hp : Pth w T V) : w 0 = 0 := by
  rw [hp.w_eq 0 le_rfl, hp.V_eq 0 le_rfl, intervalIntegral.integral_same, hp.T0, sub_zero]

theorem Reg.fl0 (hp : Pth w T V) (hδ : 0 < δ) (h : Reg w δ x t) (ht : 0 ≤ t) :
    fl w δ x 0 = x := by
  rw [h.eq hp.wc hδ ⟨le_rfl, ht⟩, hp.w0]; simp

theorem gp0 (w : ℝ → ℝ) (δ x : ℝ) : gp w δ x 0 = 1 := by simp [gp, Id]

theorem cc0 (w T : ℝ → ℝ) (δ x : ℝ) : cc w T δ x 0 = x := by simp [cc, Ic]

theorem dd0 (w : ℝ → ℝ) (δ x y : ℝ) : dd w δ x y 0 = y - x := by simp [dd, Id]

theorem qq0 (w T : ℝ → ℝ) (δ x : ℝ) : qq w T δ x 0 = x⁻¹ := by
  rw [qq, gp0, cc0, one_div]

theorem Reg.ps0 (hp : Pth w T V) (hδ : 0 < δ) (h : Reg w δ x t) (ht : 0 ≤ t) (hx : 0 < x) :
    ps w T δ x 0 = 1 := by
  rw [ps, cc0, h.fl0 hp hδ ht, div_self hx.ne']

theorem Reg.MM0 (hp : Pth w T V) (hδ : 0 < δ) (h : Reg w δ x t) (ht : 0 ≤ t) (hx : 0 < x)
    (κ ρ : ℝ) : MM κ ρ w T δ x 0 = x ^ (-al κ ρ) := by
  rw [MM_eq κ ρ w T hδ hx, qq0, h.ps0 hp hδ ht hx, Real.one_rpow, mul_one, Real.inv_rpow hx.le,
    Real.rpow_neg hx.le]

end det

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ} {δ : ℝ} {N : ℝ≥0} {x y : ℝ} {τ σ : Ω → ℝ≥0}

theorem Loc.up (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hτ : Loc 𝓕 B T V δ N x τ) (hxy : x ≤ y) :
    Loc 𝓕 B T V δ N y τ :=
  ⟨hτ.st, hτ.le, hτ.Bb, fun ω => (hτ.reg ω).up (h.pth ω).wc hδ hxy⟩

theorem Loc.mem (hτ : Loc 𝓕 B T V δ N x τ) (hστ : ∀ ω, σ ω ≤ τ ω) (ω : Ω) :
    (σ ω : ℝ) ∈ Icc (0 : ℝ) (τ ω) := by
  have := hτ.le ω
  exact ⟨(σ ω).coe_nonneg, NNReal.coe_le_coe.2 (hστ ω)⟩

/-- Bounded power functions at stopping times are integrable, also with a bounded weight. -/
theorem Sys.UU_int (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y)
    (hτ : Loc 𝓕 B T V δ N x τ) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hστ : ∀ ω, σ ω ≤ τ ω) {Z : Ω → ℝ} (hZ : Measurable Z) {C : ℝ} (hZC : ∀ ω, |Z ω| ≤ C)
    (e : Ex) : Integrable (fun ω => Z ω * UU e (dr T V ω) (rd T ω) δ x y (σ ω)) P := by
  have := h.bm.isProbabilityMeasure'
  obtain ⟨M, hM⟩ := h.UU_bdd hδ hx hxy hτ e
  refine Integrable.of_bound (hZ.mul ((h.UU_stop_meas hδ e x y hσ).mono hσ.measurableSpace_le
    le_rfl)).aestronglyMeasurable (C * M) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (UU_pos _ _ _ _ _ _ _)]
  exact mul_le_mul (hZC ω) (hM ω _ (hστ ω)) (UU_pos _ _ _ _ _ _ _).le
    ((abs_nonneg _).trans (hZC ω))

theorem st_zero (𝓕 : Filtration ℝ≥0 mΩ) :
    IsStoppingTime 𝓕 fun _ : Ω => (((0 : ℝ≥0)) : WithTop ℝ≥0) := isStoppingTime_const 𝓕 0

/-- The one-point martingale between two stopping times. -/
theorem Sys.M_eq (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x)
    (hτ : Loc 𝓕 B T V δ N x τ) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hστ : ∀ ω, σ ω ≤ τ ω) {Z : Ω → ℝ} (hZ : Measurable[hσ.measurableSpace] Z) {C : ℝ}
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZC : ∀ ω, Z ω ≤ C) :
    ∫ ω, Z ω * MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω) ∂P =
      ∫ ω, Z ω * MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) ∂P := by
  have hxy : x < x + 1 := by linarith
  have key : ∀ c : ℝ, ∫ ω, Z ω * (c * MM κ ρ (dr T V ω) (rd T ω) δ x (τ ω)) ∂P ≤
      ∫ ω, Z ω * (c * MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω)) ∂P := fun c => by
    have := h.super hδ hx hxy hτ (ι := Fin 1) (fun _ => c) (fun _ => mX κ ρ) hσ hστ hZ hZ0 hZC
      (fun ω s hs hT => by simp [dU_mX h.hκ hδ hT])
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at this
    simpa only [(h.pth _).UU_mX hδ hx hxy (NNReal.coe_nonneg _)] using this
  have h1 := key 1
  have h2 := key (-1)
  simp only [one_mul] at h1
  have e : ∀ a b : ℝ, a * (-1 * b) = -(a * b) := fun a b => by ring
  simp only [e, integral_neg] at h2
  exact le_antisymm h1 (by linarith)

theorem Sys.M_mean (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x)
    (hτ : Loc 𝓕 B T V δ N x τ) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hστ : ∀ ω, σ ω ≤ τ ω) : ∫ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) ∂P = x ^ (-al κ ρ) := by
  have := h.bm.isProbabilityMeasure'
  have h1 := h.M_eq hδ hx hτ hσ hστ (Z := fun _ => 1) measurable_const (C := 1)
    (fun _ => zero_le_one) (fun _ => le_rfl)
  have h2 := h.M_eq hδ hx hτ (st_zero 𝓕) (fun _ => zero_le) (Z := fun _ => 1) measurable_const
    (C := 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [one_mul] at h1 h2
  rw [← h1, h2]
  have : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) = x ^ (-al κ ρ) := fun ω => by
    rw [NNReal.coe_zero]
    exact (hτ.reg ω).MM0 (h.pth ω) hδ (τ ω).coe_nonneg hx κ ρ
  simp only [this, integral_const, probReal_univ, one_smul]

theorem Sys.M_int (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x)
    (hτ : Loc 𝓕 B T V δ N x τ) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hστ : ∀ ω, σ ω ≤ τ ω) : Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω)) P := by
  have hxy : x < x + 1 := by linarith
  have := h.UU_int hδ hx hxy hτ hσ hστ (Z := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) (mX κ ρ)
  simpa only [(h.pth _).UU_mX hδ hx hxy (NNReal.coe_nonneg _), one_mul] using this

/-- **The angle at a time where the derivative ratio is at most `Q`.** -/
theorem Sys.est_angle (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) {p : ℝ} (hp : 0 < p)
    (hpκ : κ * p ≤ ρ + 4 - κ / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ} {N : ℝ≥0} {x : ℝ} {τ σ : Ω → ℝ≥0}, 0 < δ → 0 < x →
      Loc 𝓕 B T V δ N x τ → IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) →
      (∀ ω, σ ω ≤ τ ω) → ∀ {Q : ℝ}, x⁻¹ ≤ Q → (∀ ω, qq (dr T V ω) (rd T ω) δ x (σ ω) ≤ Q) →
      Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) *
        (qq (dr T V ω) (rd T ω) δ x (σ ω) * ps (dr T V ω) (rd T ω) δ x (σ ω) ^ (-p))) P ∧
      ∫ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) *
        (qq (dr T V ω) (rd T ω) δ x (σ ω) * ps (dr T V ω) (rd T ω) δ x (σ ω) ^ (-p)) ∂P ≤
        C * Q * x ^ (-al κ ρ) := by
  have hs : 0 < ρ + 2 := by linarith [h.hρ]
  obtain ⟨L, hL0, hL⟩ := drift_angle hs hn hp hpκ
  refine ⟨L + 1, by linarith, fun {δ N x τ σ} hδ hx hτ hσ hστ Q hQ hqσ => ?_⟩
  have hPp := h.bm.isProbabilityMeasure'
  have hxy : x < x + 1 := by linarith
  -- a localizing time at `σ`
  have hτ' : Loc 𝓕 B T V δ N x σ := ⟨hσ, fun ω => (hστ ω).trans (hτ.le ω),
    fun ω t ht => hτ.Bb ω t (ht.trans (hστ ω)),
    fun ω => (hτ.reg ω).mono (NNReal.coe_le_coe.2 (hστ ω))⟩
  have hsup := h.super hδ hx hxy hτ' (ι := Fin 2) ![1, -L]
    ![mX κ ρ + ⟨1, 0, p, -1 - p, 0, 0, 0⟩, mX κ ρ + ⟨1, 0, 0, -1, 0, 0, 0⟩] (st_zero 𝓕)
    (fun _ => zero_le) (Z := fun _ => 1) measurable_const (C := 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun ω s hs hT => by
      have := (hτ'.reg ω).dr_angle (h.pth ω) hδ h.hκ hx hxy hs hT hL
      simpa [Fin.sum_univ_two, sub_eq_add_neg] using this)
  have f1 : ∀ ω (s : ℝ), 0 ≤ s → UU (mX κ ρ + ⟨1, 0, 0, -1, 0, 0, 0⟩) (dr T V ω) (rd T ω) δ x (x + 1) s
      = MM κ ρ (dr T V ω) (rd T ω) δ x s * qq (dr T V ω) (rd T ω) δ x s := fun ω s hs => by
    rw [(h.pth ω).UU_add hδ _ _ _ _ hs, (h.pth ω).UU_mX hδ hx hxy hs, (h.pth ω).UU_Q hδ hx hxy hs,
      Real.rpow_one]
  have f2 : ∀ ω (s : ℝ), 0 ≤ s → UU (mX κ ρ + ⟨1, 0, p, -1 - p, 0, 0, 0⟩) (dr T V ω) (rd T ω) δ x
      (x + 1) s = MM κ ρ (dr T V ω) (rd T ω) δ x s * (qq (dr T V ω) (rd T ω) δ x s *
        ps (dr T V ω) (rd T ω) δ x s ^ (-p)) := fun ω s hs => by
    have e : (⟨1, 0, p, -1 - p, 0, 0, 0⟩ : Ex) = ⟨1, 0, 0, -1, 0, 0, 0⟩ + ⟨0, 0, p, -p, 0, 0, 0⟩ := by
      simp only [Ex.add_def, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    rw [(h.pth ω).UU_add hδ _ _ _ _ hs, (h.pth ω).UU_mX hδ hx hxy hs, e,
      (h.pth ω).UU_add hδ _ _ _ _ hs, (h.pth ω).UU_Q hδ hx hxy hs, Real.rpow_one,
      Reg.UU_psi (h.pth ω) hδ hx hxy hs, ps]
  have i1 := h.UU_int hδ hx hxy hτ hσ hστ (Z := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) (mX κ ρ + ⟨1, 0, 0, -1, 0, 0, 0⟩)
  have i2 := h.UU_int hδ hx hxy hτ hσ hστ (Z := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) (mX κ ρ + ⟨1, 0, p, -1 - p, 0, 0, 0⟩)
  simp only [f1 _ _ (NNReal.coe_nonneg _), f2 _ _ (NNReal.coe_nonneg _), one_mul] at i1 i2
  refine ⟨i2, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    f1 _ _ (NNReal.coe_nonneg _), f2 _ _ (NNReal.coe_nonneg _)] at hsup
  rw [integral_add i2 (i1.const_mul _), integral_const_mul] at hsup
  have h0 : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) *
      (qq (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) * ps (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) ^ (-p))
      + -L * (MM κ ρ (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) *
        qq (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ)) = x ^ (-al κ ρ) * x⁻¹ * (1 - L) := fun ω => by
    rw [NNReal.coe_zero, (hτ.reg ω).MM0 (h.pth ω) hδ (τ ω).coe_nonneg hx κ ρ, qq0,
      (hτ.reg ω).ps0 (h.pth ω) hδ (τ ω).coe_nonneg hx, Real.one_rpow]
    ring
  simp only [h0, integral_const, probReal_univ, one_smul] at hsup
  have hb : ∫ ω, MM κ ρ (dr T V ω) (rd T ω) δ x (σ ω) * qq (dr T V ω) (rd T ω) δ x (σ ω) ∂P ≤
      Q * x ^ (-al κ ρ) := by
    rw [← h.M_mean hδ hx hτ hσ hστ, ← integral_const_mul]
    refine integral_mono i1 ((h.M_int hδ hx hτ hσ hστ).const_mul _) fun ω => ?_
    show MM κ ρ _ _ δ x _ * _ ≤ Q * MM κ ρ _ _ δ x _
    rw [mul_comm Q]
    exact mul_le_mul_of_nonneg_left (hqσ ω) (MM_pos κ ρ _ _ hδ hx _).le
  have hX : 0 < x ^ (-al κ ρ) := Real.rpow_pos_of_pos hx _
  have k1 := mul_le_mul_of_nonneg_left hb hL0
  have k2 : x ^ (-al κ ρ) * x⁻¹ * (1 - L) ≤ x ^ (-al κ ρ) * Q := by
    have a1 : x ^ (-al κ ρ) * x⁻¹ * (1 - L) ≤ x ^ (-al κ ρ) * x⁻¹ :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    exact a1.trans (mul_le_mul_of_nonneg_left hQ hX.le)
  linarith

end IGBlueprint.Lib.ExtMillerWu
