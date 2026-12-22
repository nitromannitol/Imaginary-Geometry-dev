import IGBlueprint.Lib.N21_3FinW3

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 21.3: the separator direction near a collision, limits -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- Near a collision on the side `σ`, the half-gap is at most `π/4` and `σ cos (X/2) > 0`. -/
theorem side_facts {σ v : ℝ} {e : PlaneRay} (hσ : σ = 1 ∨ σ = -1) (h : gapS σ v e ≤ π / 2) :
    hs v e ^ 2 ≤ 1 / 2 ∧ 0 < σ * Real.cos (rX v e / 2) := by
  have hm := rX_mem v e
  have hpi := Real.pi_pos
  have hc : σ * Real.cos (rX v e / 2) = Real.cos (gapS σ v e / 2) := by
    rcases hσ with rfl | rfl
    · unfold gapS; rw [one_mul]; congr 1; ring
    · unfold gapS
      rw [show (π + -1 * (rX v e - π)) / 2 = π - rX v e / 2 by ring, Real.cos_pi_sub]; ring
  have hg0 : 0 ≤ gapS σ v e := by
    unfold gapS
    rcases hσ with rfl | rfl <;> linarith [hm.1, hm.2]
  have h4 : Real.cos (π / 4) ≤ Real.cos (gapS σ v e / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h2 : 0 < Real.cos (π / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h5 : Real.cos (π / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  constructor
  · have h6 : 1 / 2 ≤ Real.cos (rX v e / 2) ^ 2 := by
      have : (σ * Real.cos (rX v e / 2)) ^ 2 = Real.cos (rX v e / 2) ^ 2 := by
        rw [mul_pow, hσ2, one_mul]
      rw [← this, hc, ← h5]
      exact pow_le_pow_left₀ h2.le h4 2
    have h7 := Real.sin_sq_add_cos_sq (rX v e / 2)
    unfold hs; linarith
  · rw [hc]; exact h2.trans_le h4

section Side

variable {p : Seed} {j0 jh : ℝ → ℝ} (hj : ∀ r ∈ Icc (0 : ℝ) (3 / 4), 0 < Dn p r ∧
      j0 r = (uco p + cco p * (1 - 2 * r)) / Dn p r ∧
      jh r = 2 * cco p * Real.sqrt (1 - r) / Dn p r) {σ v : ℝ} {e : PlaneRay}
  (hσ : σ = 1 ∨ σ = -1) (hg : gapS σ v e ≤ π / 2)
include hj hσ hg

/-- **The separator direction from the leading coefficient.** -/
theorem Wv_eq : Wv p j0 jh γr (γr' σ) (hs v e) v e = Real.cos (rU v e + rX v e) ∧
    Wv p j0 jh γi (γi' σ) (hs v e) v e = Real.sin (rU v e + rX v e) := by
  obtain ⟨h1, h2⟩ := side_facts hσ hg
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h := cisV_identity hj (V := rU v e + rX v e) (θ := rX v e) hσ2 h2.le
    (by have : Real.sin (rX v e / 2) ^ 2 = hs v e ^ 2 := rfl
        rw [this]; linarith)
  rw [add_sub_cancel_right] at h
  have e0 := Yv_zero p v e
  have e1 := Yv_one p v e
  constructor
  · rw [← h.1, ← e0, ← e1]
    simp only [Wv, aff, γr, γr', Matrix.cons_val_zero, Matrix.cons_val_one, hs]
    ring
  · rw [← h.2, ← e0, ← e1]
    simp only [Wv, aff, γi, γi', Matrix.cons_val_zero, Matrix.cons_val_one, hs]
    ring

/-- **The bracket direction of the separator vanishes away from collisions.** -/
theorem Ds_zero (hcp : cco p ≠ 0) (c0 : ContDiff ℝ 3 j0) (ch : ContDiff ℝ 3 jh)
    (h0 : 0 < hs v e) :
    Ds p j0 jh γr (γr' σ) (hs v e) v e = 0 ∧ Ds p j0 jh γi (γi' σ) (hs v e) v e = 0 := by
  obtain ⟨h1, h2⟩ := side_facts hσ hg
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨d0, -, -, -⟩ := deriv_props c0
  obtain ⟨dh, -, -, -⟩ := deriv_props ch
  set V := rU v e + rX v e with hV
  set θ := rX v e with hθ
  have hVθ : V - θ = rU v e := by rw [hV]; ring
  -- the identity holds near `θ`
  have hnear : ∀ᶠ t in 𝓝 θ, 0 ≤ σ * Real.cos (t / 2) ∧ Real.sin (t / 2) ^ 2 ≤ 3 / 4 := by
    have a1 : ∀ᶠ t in 𝓝 θ, 0 < σ * Real.cos (t / 2) :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds h2
    have a2 : ∀ᶠ t in 𝓝 θ, Real.sin (t / 2) ^ 2 < 3 / 4 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (by show Real.sin (θ / 2) ^ 2 < 3 / 4
            have : Real.sin (θ / 2) ^ 2 = hs v e ^ 2 := rfl
            rw [this]; linarith)
    filter_upwards [a1, a2] with t h3 h4 using ⟨h3.le, h4.le⟩
  have half : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  have dsn : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    (Real.hasDerivAt_sin _).comp θ half
  have dsq : HasDerivAt (fun t : ℝ => Real.sin (t / 2) ^ 2)
      (Real.sin (θ / 2) * Real.cos (θ / 2)) θ := (dsn.pow 2).congr_deriv (by simp; ring)
  have dj0 : HasDerivAt (fun t : ℝ => j0 (Real.sin (t / 2) ^ 2))
      (deriv j0 (Real.sin (θ / 2) ^ 2) * (Real.sin (θ / 2) * Real.cos (θ / 2))) θ :=
    HasDerivAt.comp θ (h₂ := j0) (d0 _).hasDerivAt dsq
  have djh : HasDerivAt (fun t : ℝ => jh (Real.sin (t / 2) ^ 2))
      (deriv jh (Real.sin (θ / 2) ^ 2) * (Real.sin (θ / 2) * Real.cos (θ / 2))) θ :=
    HasDerivAt.comp θ (h₂ := jh) (dh _).hasDerivAt dsq
  have dVt : HasDerivAt (fun t : ℝ => V - t) (-1) θ := (hasDerivAt_id θ).const_sub V
  have dcos : HasDerivAt (fun t : ℝ => cco p * Real.cos (V - t) + uco p * Real.cos V)
      (cco p * Real.sin (V - θ)) θ :=
    ((((Real.hasDerivAt_cos _).comp θ dVt).const_mul (cco p)).add_const _).congr_deriv (by ring)
  have dsin : HasDerivAt (fun t : ℝ => cco p * Real.sin (V - t) + uco p * Real.sin V)
      (-(cco p * Real.cos (V - θ))) θ :=
    ((((Real.hasDerivAt_sin _).comp θ dVt).const_mul (cco p)).add_const _).congr_deriv (by ring)
  have E1 := (dcos.mul dj0).sub ((dsin.const_mul σ).mul (djh.mul dsn))
  have E2 := (dsin.mul dj0).add ((dcos.const_mul σ).mul (djh.mul dsn))
  have Z1 : HasDerivAt (fun _ : ℝ => Real.cos V) _ θ := E1.congr_of_eventuallyEq (by
    filter_upwards [hnear] with t ht
    exact ((cisV_identity hj (V := V) (θ := t) hσ2 ht.1 ht.2).1).symm)
  have Z2 : HasDerivAt (fun _ : ℝ => Real.sin V) _ θ := E2.congr_of_eventuallyEq (by
    filter_upwards [hnear] with t ht
    exact ((cisV_identity hj (V := V) (θ := t) hσ2 ht.1 ht.2).2).symm)
  have k1 := Z1.unique (hasDerivAt_const θ _)
  have k2 := Z2.unique (hasDerivAt_const θ _)
  simp only [Pi.mul_apply] at k1 k2
  have e0 := Yv_zero p v e
  have e1 := Yv_one p v e
  rw [← hθ, ← hV] at e0 e1
  rw [hVθ] at k1 k2
  rw [← e0, ← e1] at k1 k2
  have hhs : Real.sin (θ / 2) = hs v e := rfl
  rw [hhs] at k1 k2
  have hsin : Real.sin θ = 2 * hs v e * Real.cos (θ / 2) := sin_eq v e
  have hh := h0.ne'
  constructor
  · have e2 : Ds p j0 jh γr (γr' σ) (hs v e) v e * (-cco p) = 0 := by
      rw [← k1]
      simp only [Ds, db, dt2, aff, γr, γr', uY, Matrix.cons_val_zero, Matrix.cons_val_one, ← hθ,
        hsin]
      field_simp
      ring
    exact (mul_eq_zero.1 e2).resolve_right (neg_ne_zero.2 hcp)
  · have e2 : Ds p j0 jh γi (γi' σ) (hs v e) v e * (-cco p) = 0 := by
      rw [← k2]
      simp only [Ds, db, dt2, aff, γi, γi', uY, Matrix.cons_val_zero, Matrix.cons_val_one, ← hθ,
        hsin]
      field_simp
      ring
    exact (mul_eq_zero.1 e2).resolve_right (neg_ne_zero.2 hcp)

end Side

/-- The formulas are continuous in the regularised half-gap. -/
theorem continuousAt_Gs (p : Seed) (j0 jh : ℝ → ℝ) (γ γ' : Fin 2 → ℝ) (v : ℝ) (e : PlaneRay)
    {s : ℝ} (hs0 : 0 < s) : ContinuousAt (fun s => Gs p j0 jh γ γ' s v e) s ∧
      ContinuousAt (fun s => Ds p j0 jh γ γ' s v e) s := by
  have h1 : (2 : ℝ) * s ≠ 0 := by positivity
  have h2 : (4 : ℝ) * s ^ 3 ≠ 0 := by positivity
  constructor
  · unfold Gs gb; fun_prop (disch := assumption)
  · unfold Ds db; fun_prop (disch := assumption)

/-- The limiting generator is continuous in time away from collisions. -/
theorem continuousAt_Gs_time (p : Seed) {j0 jh : ℝ → ℝ} (c0 : ContDiff ℝ 3 j0)
    (ch : ContDiff ℝ 3 jh) (γ γ' : Fin 2 → ℝ) {v : ℝ} {e : PlaneRay} (h0 : 0 < hs v e) :
    ContinuousAt (fun v => Gs p j0 jh γ γ' (hs v e) v e) v := by
  have h1 : 2 * hs v e ≠ 0 := by positivity
  have h2 : 4 * hs v e ^ 3 ≠ 0 := by positivity
  obtain ⟨-, -, d01, d02⟩ := deriv_props c0
  obtain ⟨-, -, dh1, dh2⟩ := deriv_props ch
  have a0 := c0.continuous
  have ah := ch.continuous
  have hh := continuous_hs e
  have hX := continuous_rX e
  have hY : ∀ i, Continuous fun v => Yv p v e i := fun i =>
    (continuous_apply i).comp (continuous_Yv p e)
  have hd : ∀ i, Continuous fun v => dY p v e i := fun i =>
    (continuous_apply i).comp (continuous_dY p e)
  have hu : ∀ i, Continuous fun v => uY v e i := fun i =>
    (continuous_apply i).comp (continuous_uY e)
  have hY0 := hY 0; have hY1 := hY 1; have hd0 := hd 0; have hd1 := hd 1
  have hu0 := hu 0; have hu1 := hu 1
  unfold Gs gb bet dt2 aff
  fun_prop (disch := assumption)

end IGBlueprint.Lib.N21_3Fin
