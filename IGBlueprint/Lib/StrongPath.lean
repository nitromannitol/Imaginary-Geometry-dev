import IGBlueprint.Lib.StrongD
import IGBlueprint.Lib.PathAC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

/-! # The pathwise drift of `e^{-Kt} D` (answer 021-strong, section 2)

With `u = X/S` and `f(u) = 1 + f' u`, `g(u) = g₀ + g' u`,
`e^{-Kt} D = Q₁ + X Q₂`, where `Q₁ = e^{-Kt} S^{-α} (Lx + g₀ Ly + η Lz)` and
`Q₂ = e^{-Kt} S^{-α-1} (f' Lx + g' Ly)` have finite variation (`isPrim_Q1`, `isPrim_Q2`).
`drift_eq`: the drift `q₁ + Q₂ μ_X + X q₂` equals `e^{-Kt} (gD - K D)` with
`du = (μ_X - u σ)/S`. `drift_nonpos`: under the bounds of `gen_le` it is `≤ 0`. -/

namespace IGBlueprint.Lib.StrongW

open PathAC

namespace Wts

variable {l r : ℝ} (w : Wts l r)

/-- The conclusion of `gen_le`. -/
def GenBound (K₀ K : ℝ) : Prop :=
  ∀ S u h k Lx Ly Lz dS du dLx dLy dLz : ℝ, 0 < S → u ∈ Icc (0 : ℝ) 1 →
    0 ≤ h → 0 ≤ k → 0 ≤ Lx → 0 ≤ Ly → 0 ≤ Lz →
    4 / S ^ 2 ≤ u * h + (1 - u) * k →
    |u * h / (u * h + (1 - u) * k) - (1 - u)| ≤ w.δ →
    dLx ≤ -(2 + l) * h * Lx + |r| * k * Ly + K₀ * (Lx + Ly + Lz) →
    dLy ≤ |l| * h * Lx - (2 + r) * k * Ly + K₀ * (Lx + Ly + Lz) →
    dLz ≤ |l| * h * Lx + |r| * k * Ly + K₀ * (Lx + Ly + Lz) →
    |dS - 2 * S * (u * h + (1 - u) * k)| ≤ K₀ →
    |du - (u * h + (1 - u) * k) * J l r u (u * h / (u * h + (1 - u) * k))| ≤ K₀ / S →
    w.gD S u Lx Ly Lz dS du dLx dLy dLz ≤ K * w.D S u Lx Ly Lz

theorem exists_genBound (hl : -2 < l) (hr : -2 < r) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ K, 0 ≤ K ∧ w.GenBound K₀ K :=
  w.gen_le hl hr hK₀

/-- `g₀ = p/A`. -/
def g0 : ℝ := (2 + l) / w.A

theorem f_eq (u : ℝ) : w.f u = 1 + w.f' * u := rfl

theorem g_eq (u : ℝ) : w.g u = w.g0 + w.g' * u := rfl

/-- The first factor. -/
def Q1 (K : ℝ) (S Lx Ly Lz : ℝ → ℝ) (v : ℝ) : ℝ :=
  Real.exp (-K * v) * S v ^ (-w.α) * (Lx v + w.g0 * Ly v + w.η * Lz v)

/-- The second factor. -/
def Q2 (K : ℝ) (S Lx Ly : ℝ → ℝ) (v : ℝ) : ℝ :=
  Real.exp (-K * v) * S v ^ (-w.α - 1) * (w.f' * Lx v + w.g' * Ly v)

/-- The density of `Q₁`. -/
def q1 (K : ℝ) (S σ Lx Ly Lz ℓx ℓy ℓz : ℝ → ℝ) (v : ℝ) : ℝ :=
  ((-K * Real.exp (-K * v)) * S v ^ (-w.α) +
      Real.exp (-K * v) * ((-w.α) * S v ^ (-w.α - 1) * σ v)) *
    (Lx v + w.g0 * Ly v + w.η * Lz v) +
  Real.exp (-K * v) * S v ^ (-w.α) * (ℓx v + w.g0 * ℓy v + w.η * ℓz v)

/-- The density of `Q₂`. -/
def q2 (K : ℝ) (S σ Lx Ly ℓx ℓy : ℝ → ℝ) (v : ℝ) : ℝ :=
  ((-K * Real.exp (-K * v)) * S v ^ (-w.α - 1) +
      Real.exp (-K * v) * ((-w.α - 1) * S v ^ (-w.α - 1 - 1) * σ v)) *
    (w.f' * Lx v + w.g' * Ly v) +
  Real.exp (-K * v) * S v ^ (-w.α - 1) * (w.f' * ℓx v + w.g' * ℓy v)

theorem isPrim_exp (K : ℝ) :
    IsPrim (fun v => Real.exp (-K * v)) (fun v => -K * Real.exp (-K * v)) := by
  refine IsPrim.of_hasDerivAt (fun v => ?_) (by fun_prop)
  have := ((hasDerivAt_id v).const_mul (-K)).exp
  simpa [mul_comm] using this

theorem isPrim_rpow {S σ : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hS : IsPrim S σ) (hSm : ∀ v, m ≤ S v)
    (p : ℝ) : IsPrim (fun v => S v ^ p) (fun v => p * S v ^ (p - 1) * σ v) := by
  refine (hS.comp (φ := fun x => x ^ p) (φ' := fun x => p * x ^ (p - 1)) (m := m)
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (by linarith))) ?_ hSm).congr
    (fun v => rfl) (fun v => rfl)
  refine ContinuousOn.mul continuousOn_const ?_
  exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by
    exact (lt_of_lt_of_le hm hx).ne')

theorem isPrim_Q1 {K : ℝ} {S σ Lx Ly Lz ℓx ℓy ℓz : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hS : IsPrim S σ) (hSm : ∀ v, m ≤ S v) (hx : IsPrim Lx ℓx) (hy : IsPrim Ly ℓy)
    (hz : IsPrim Lz ℓz) :
    IsPrim (w.Q1 K S Lx Ly Lz) (w.q1 K S σ Lx Ly Lz ℓx ℓy ℓz) := by
  have hA := (hx.add (hy.const_mul w.g0)).add (hz.const_mul w.η)
  have := ((isPrim_exp K).mul (isPrim_rpow hm hS hSm (-w.α))).mul hA
  exact this.congr (fun v => rfl) (fun v => by simp only [q1])

theorem isPrim_Q2 {K : ℝ} {S σ Lx Ly ℓx ℓy : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hS : IsPrim S σ) (hSm : ∀ v, m ≤ S v) (hx : IsPrim Lx ℓx) (hy : IsPrim Ly ℓy) :
    IsPrim (w.Q2 K S Lx Ly) (w.q2 K S σ Lx Ly ℓx ℓy) := by
  have hB := (hx.const_mul w.f').add (hy.const_mul w.g')
  have := ((isPrim_exp K).mul (isPrim_rpow hm hS hSm (-w.α - 1))).mul hB
  exact this.congr (fun v => rfl) (fun v => by simp only [q2])

theorem Q_eq (K : ℝ) (S X Lx Ly Lz : ℝ → ℝ) (v : ℝ) (hS : 0 < S v) :
    w.Q1 K S Lx Ly Lz v + X v * w.Q2 K S Lx Ly v =
      Real.exp (-K * v) * w.D (S v) (X v / S v) (Lx v) (Ly v) (Lz v) := by
  unfold Q1 Q2 D Lw
  rw [w.f_eq, w.g_eq, Real.rpow_sub_one hS.ne']
  field_simp
  ring

/-- **The drift identity.** -/
theorem drift_eq (K : ℝ) (S σ X μX Lx Ly Lz ℓx ℓy ℓz : ℝ → ℝ) (v : ℝ) (hS : 0 < S v) :
    w.q1 K S σ Lx Ly Lz ℓx ℓy ℓz v + w.Q2 K S Lx Ly v * μX v +
        X v * w.q2 K S σ Lx Ly ℓx ℓy v =
      Real.exp (-K * v) * (w.gD (S v) (X v / S v) (Lx v) (Ly v) (Lz v) (σ v)
        ((μX v - X v / S v * σ v) / S v) (ℓx v) (ℓy v) (ℓz v) -
        K * w.D (S v) (X v / S v) (Lx v) (Ly v) (Lz v)) := by
  unfold q1 q2 Q2 gD D Lw
  rw [w.f_eq, w.g_eq, Real.rpow_sub_one hS.ne', Real.rpow_sub_one hS.ne',
    Real.rpow_sub_one hS.ne']
  have hS' := hS.ne'
  field_simp
  ring

/-- **The drift is nonpositive** under the bounds of `gen_le`. -/
theorem drift_nonpos {K₀ K : ℝ} (hK : w.GenBound K₀ K) (S σ X μX Lx Ly Lz ℓx ℓy ℓz : ℝ → ℝ)
    (v h k : ℝ) (hS : 0 < S v) (hu : X v / S v ∈ Icc (0 : ℝ) 1) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hLx : 0 ≤ Lx v) (hLy : 0 ≤ Ly v) (hLz : 0 ≤ Lz v)
    (hH : 4 / S v ^ 2 ≤ X v / S v * h + (1 - X v / S v) * k)
    (hR : |X v / S v * h / (X v / S v * h + (1 - X v / S v) * k) - (1 - X v / S v)| ≤ w.δ)
    (hdx : ℓx v ≤ -(2 + l) * h * Lx v + |r| * k * Ly v + K₀ * (Lx v + Ly v + Lz v))
    (hdy : ℓy v ≤ |l| * h * Lx v - (2 + r) * k * Ly v + K₀ * (Lx v + Ly v + Lz v))
    (hdz : ℓz v ≤ |l| * h * Lx v + |r| * k * Ly v + K₀ * (Lx v + Ly v + Lz v))
    (hdS : |σ v - 2 * S v * (X v / S v * h + (1 - X v / S v) * k)| ≤ K₀)
    (hdu : |(μX v - X v / S v * σ v) / S v - (X v / S v * h + (1 - X v / S v) * k) *
      J l r (X v / S v) (X v / S v * h / (X v / S v * h + (1 - X v / S v) * k))| ≤ K₀ / S v) :
    w.q1 K S σ Lx Ly Lz ℓx ℓy ℓz v + w.Q2 K S Lx Ly v * μX v +
        X v * w.q2 K S σ Lx Ly ℓx ℓy v ≤ 0 := by
  rw [w.drift_eq K S σ X μX Lx Ly Lz ℓx ℓy ℓz v hS]
  have := hK (S v) (X v / S v) h k (Lx v) (Ly v) (Lz v) (σ v) _ (ℓx v) (ℓy v) (ℓz v) hS hu hh hk
    hLx hLy hLz hH hR hdx hdy hdz hdS hdu
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)

end Wts

end IGBlueprint.Lib.StrongW
