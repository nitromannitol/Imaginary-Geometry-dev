import IGBlueprint.Lib.N21_3FinOcc

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 21.3: the separator angle as a function of the leading coefficient

Near a collision the direction `cis V` is `sg · (j₀(R) + i σ j_h(R) √R)`, `R = sin²(X/2)`, with
smooth `j₀, j_h` and `σ = ±1` the side of the collision. Regularising `√R` gives smooth
functions of `sg`; their generators are `O(1/√R)` and their brackets are bounded and vanish in
the limit. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- The squared modulus as a function of the squared half-gap. -/
def Dn (p : Seed) (r : ℝ) : ℝ := dco p ^ 2 - kap p * r

theorem exists_j {p : Seed} (hp : p.good) (hk : kap p ≠ 0) : ∃ j0 jh : ℝ → ℝ,
    ContDiff ℝ 3 j0 ∧ ContDiff ℝ 3 jh ∧ ∀ r ∈ Icc (0 : ℝ) (3 / 4), 0 < Dn p r ∧
      j0 r = (uco p + cco p * (1 - 2 * r)) / Dn p r ∧
      jh r = 2 * cco p * Real.sqrt (1 - r) / Dn p r := by
  have hd := dco_pos hp
  set η := dco p ^ 2 / |kap p| with hη
  have hη0 : 0 < η := by have := abs_pos.2 hk; positivity
  have hD : ∀ r ∈ Ioo (-η) 1, 0 < Dn p r := by
    intro r hr
    unfold Dn
    rcases lt_or_gt_of_ne hk with h | h
    · have h1 : -(dco p ^ 2) < -kap p * r := by
        have h2 := mul_lt_mul_of_pos_left hr.1 (neg_pos.2 h)
        rw [hη, abs_of_neg h] at h2
        have h3 : -kap p * -(dco p ^ 2 / -kap p) = -(dco p ^ 2) := by
          have := h.ne; field_simp
        linarith
      linarith
    · have h1 : kap p * r < kap p := by nlinarith [hr.2]
      have h2 : kap p ≤ dco p ^ 2 := by
        rw [dco_eq]; unfold kap; nlinarith [sq_nonneg (cco p - uco p)]
      linarith
  have hDc : ∀ r : ℝ, ContDiffAt ℝ 3 (Dn p) r := fun r => by unfold Dn; fun_prop
  have h0 : ∀ r ∈ Ioo (-η) 1, ContDiffAt ℝ 3
      (fun r => (uco p + cco p * (1 - 2 * r)) / Dn p r) r := fun r hr =>
    ContDiffAt.div (by fun_prop) (hDc r) (hD r hr).ne'
  have h1 : ∀ r ∈ Ioo (-η) 1, ContDiffAt ℝ 3
      (fun r => 2 * cco p * Real.sqrt (1 - r) / Dn p r) r := fun r hr =>
    ContDiffAt.div (contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).sqrt
      (by simp only [id]; linarith [hr.2]))) (hDc r) (hD r hr).ne'
  obtain ⟨j0, c0, e0⟩ := smooth_ext (a := -η) (a' := 0) (b' := 3 / 4) (b := 1) (by linarith)
    (by norm_num) h0
  obtain ⟨jh, ch, eh⟩ := smooth_ext (a := -η) (a' := 0) (b' := 3 / 4) (b := 1) (by linarith)
    (by norm_num) h1
  exact ⟨j0, jh, c0, ch, fun r hr => ⟨hD r ⟨by linarith [hr.1], by linarith [hr.2]⟩,
    (e0 r hr).self_of_nhds, (eh r hr).self_of_nhds⟩⟩

/-- The gap to the collision on the side `σ = ±1`. -/
def gapS (σ v : ℝ) (e : PlaneRay) : ℝ := π + σ * (rX v e - π)

theorem continuous_gapS (σ : ℝ) (e : PlaneRay) : Continuous fun v => gapS σ v e :=
  continuous_const.add (continuous_const.mul ((continuous_rX e).sub continuous_const))

/-- The direction `cis V` from the leading coefficient, one real component: `γ` and `γ'` select
the component. -/
def Wv (p : Seed) (j0 jh : ℝ → ℝ) (γ γ' : Fin 2 → ℝ) (s v : ℝ) (e : PlaneRay) : ℝ :=
  aff 0 γ (Yv p v e) * j0 (hs v e ^ 2) + aff 0 γ' (Yv p v e) * (jh (hs v e ^ 2) * s)

/-- Selectors of the real part. -/
def γr : Fin 2 → ℝ := ![1, 0]
/-- Selectors of the real part, twisted. -/
def γr' (σ : ℝ) : Fin 2 → ℝ := ![0, -σ]
/-- Selectors of the imaginary part. -/
def γi : Fin 2 → ℝ := ![0, 1]
/-- Selectors of the imaginary part, twisted. -/
def γi' (σ : ℝ) : Fin 2 → ℝ := ![σ, 0]

/-- **The trigonometric identity**: `cis V` from `sg` and the half-gap. -/
theorem cisV_identity {p : Seed} {j0 jh : ℝ → ℝ}
    (hj : ∀ r ∈ Icc (0 : ℝ) (3 / 4), 0 < Dn p r ∧
      j0 r = (uco p + cco p * (1 - 2 * r)) / Dn p r ∧
      jh r = 2 * cco p * Real.sqrt (1 - r) / Dn p r) {σ V θ : ℝ} (hσ : σ ^ 2 = 1)
    (hc : 0 ≤ σ * Real.cos (θ / 2)) (hr : Real.sin (θ / 2) ^ 2 ≤ 3 / 4) :
    (cco p * Real.cos (V - θ) + uco p * Real.cos V) * j0 (Real.sin (θ / 2) ^ 2) -
        σ * (cco p * Real.sin (V - θ) + uco p * Real.sin V) *
          (jh (Real.sin (θ / 2) ^ 2) * Real.sin (θ / 2)) = Real.cos V ∧
    (cco p * Real.sin (V - θ) + uco p * Real.sin V) * j0 (Real.sin (θ / 2) ^ 2) +
        σ * (cco p * Real.cos (V - θ) + uco p * Real.cos V) *
          (jh (Real.sin (θ / 2) ^ 2) * Real.sin (θ / 2)) = Real.sin V := by
  obtain ⟨hD, e0, eh⟩ := hj _ ⟨sq_nonneg _, hr⟩
  set h := Real.sin (θ / 2) with hh
  set k := Real.cos (θ / 2) with hkk
  have h1 : h ^ 2 + k ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsq : Real.sqrt (1 - h ^ 2) = σ * k := by
    rw [show 1 - h ^ 2 = (σ * k) ^ 2 by rw [mul_pow, hσ]; linarith, Real.sqrt_sq hc]
  have hct : Real.cos θ = 1 - 2 * h ^ 2 := by
    have := Real.cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    rw [← hkk] at this; linarith
  have hst : Real.sin θ = 2 * h * k := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have h2 := Real.sin_sq_add_cos_sq V
  rw [e0, eh, hsq, Real.cos_sub, Real.sin_sub, hct, hst]
  have hDe : Dn p (h ^ 2) = dco p ^ 2 - kap p * h ^ 2 := rfl
  have hd := dco_eq p
  have hk' : kap p = 4 * cco p * uco p := rfl
  constructor
  · rw [show ∀ A B C : ℝ, A * (B / Dn p (h ^ 2)) - σ * C * (2 * cco p * (σ * k) / Dn p (h ^ 2) * h) =
      (A * B - σ ^ 2 * C * (2 * cco p * k * h)) / Dn p (h ^ 2) from fun A B C => by
        field_simp, div_eq_iff hD.ne', hσ, hDe, hd, hk']
    linear_combination (4 * cco p ^ 2 * h ^ 2 * Real.cos V) * h1
  · rw [show ∀ A B C : ℝ, A * (B / Dn p (h ^ 2)) + σ * C * (2 * cco p * (σ * k) / Dn p (h ^ 2) * h) =
      (A * B + σ ^ 2 * C * (2 * cco p * k * h)) / Dn p (h ^ 2) from fun A B C => by
        field_simp, div_eq_iff hD.ne', hσ, hDe, hd, hk']
    linear_combination (4 * cco p ^ 2 * h ^ 2 * Real.sin V) * h1

end IGBlueprint.Lib.N21_3Fin
