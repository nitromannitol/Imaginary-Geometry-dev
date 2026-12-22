import IGBlueprint.Lib.ExtMillerWuGen
import IGBlueprint.Lib.SemimartExit
import InteractingSLE.Spec.ZhanGT4.A1AsmG0

/-!
# Miller–Wu, boundary dimension: the power functions along the process

`Sys` is a one-force process from `0⁺` on a filtered space, with every path good. `UU` is a product
of powers of the distances and derivatives at two points, `KK` its relative drift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.Ito InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- Real time reading of a process. -/
def rd {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ) : ℝ := X s.toNNReal ω

/-- The driver `V - T` in real time. -/
def dr {Ω : Type*} (T V : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ) : ℝ := rd V ω s - rd T ω s

/-- A one-force process seen from `0⁺`, all paths good. -/
structure Sys (κ ρ : ℝ) {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (B T V : ℝ≥0 → Ω → ℝ) : Prop where
  hκ : 0 < κ
  hρ : -2 < ρ
  bm : IsFilteredBrownianReal 𝓕 B P
  Bc : ∀ ω, Continuous (B · ω)
  Ta : ∀ t, Measurable[𝓕 t] (T t)
  pth : ∀ ω, Pth (dr T V ω) (rd T ω) (rd V ω)
  rel : ∀ t ω, T t ω = (ρ + 2) / 2 * V t ω - √κ * B t ω

/-- The exponents of `g'(x), g'(y), g(x)-W, g(x)-V, g(y)-W, g(y)-V, g(y)-g(x)`. -/
structure Ex where
  a₁ : ℝ
  a₂ : ℝ
  p : ℝ
  q : ℝ
  e₁ : ℝ
  e₂ : ℝ
  e₃ : ℝ

/-- The density of the finite variation part of the logarithm. -/
def lamL (e : Ex) (w T : ℝ → ℝ) (δ x y s : ℝ) : ℝ :=
  -e.a₁ * (2 / (fl w δ x s * fl w δ x s)) - e.a₂ * (2 / (fl w δ y s * fl w δ y s))
    - e.q * (2 / (fl w δ x s * T s)) - e.e₂ * (2 / (fl w δ y s * T s))
    - e.e₃ * (2 / (fl w δ x s * fl w δ y s))

/-- The initial value of the finite variation part of the logarithm. -/
def ell0 (e : Ex) (x y : ℝ) : ℝ :=
  e.q * Real.log x + e.e₂ * Real.log y + e.e₃ * Real.log (y - x)

/-- The product of powers. -/
def UU (e : Ex) (w T : ℝ → ℝ) (δ x y s : ℝ) : ℝ :=
  Real.exp (ell0 e x y + (∫ u in (0 : ℝ)..s, lamL e w T δ x y u) + e.p * Real.log (fl w δ x s)
    + e.e₁ * Real.log (fl w δ y s))

/-- The relative drift of the product, at gap `τ` and distances `b < A`. -/
def KK (κ ρ : ℝ) (e : Ex) (τ b A : ℝ) : ℝ :=
  -e.a₁ * (2 / (b * b)) - e.a₂ * (2 / (A * A)) - e.q * (2 / (b * τ)) - e.e₂ * (2 / (A * τ))
    - e.e₃ * (2 / (b * A)) + e.p * (2 / b + ρ / τ) / b + e.e₁ * (2 / A + ρ / τ) / A
    + κ / 2 * (e.p * (e.p - 1) / b ^ 2 + 2 * e.p * e.e₁ / (b * A) + e.e₁ * (e.e₁ - 1) / A ^ 2)

section det

variable {w T V : ℝ → ℝ} {δ x y s : ℝ} {e : Ex}

theorem Pth.ii_lamL (hp : Pth w T V) (hδ : 0 < δ) (e : Ex) (x y : ℝ) (hs : 0 ≤ s) :
    IntervalIntegrable (lamL e w T δ x y) volume 0 s := by
  have hw := hp.wc
  exact ((((ii_of_cont (cont_inv2 hw hδ x x) _ _).const_mul (-e.a₁)).sub
    ((ii_of_cont (cont_inv2 hw hδ y y) _ _).const_mul e.a₂)).sub
    ((hp.ii_bT hδ x hs).const_mul e.q)).sub ((hp.ii_bT hδ y hs).const_mul e.e₂) |>.sub
    ((ii_of_cont (cont_inv2 hw hδ x y) _ _).const_mul e.e₃)

/-- **The product formula.** -/
theorem Pth.UU_eq (hp : Pth w T V) (hδ : 0 < δ) (e : Ex) (hx : 0 < x) (hxy : x < y) (hs : 0 ≤ s) :
    UU e w T δ x y s = gp w δ x s ^ e.a₁ * gp w δ y s ^ e.a₂ * fl w δ x s ^ e.p *
      cc w T δ x s ^ e.q * fl w δ y s ^ e.e₁ * cc w T δ y s ^ e.e₂ * dd w δ x y s ^ e.e₃ := by
  have hw := hp.wc
  have hI : ∫ u in (0 : ℝ)..s, lamL e w T δ x y u = -e.a₁ * Id w δ x x s - e.a₂ * Id w δ y y s
      - e.q * Ic w T δ x s - e.e₂ * Ic w T δ y s - e.e₃ * Id w δ x y s := by
    have i1 := (ii_of_cont (cont_inv2 hw hδ x x) 0 s).const_mul (-e.a₁)
    have i2 := (ii_of_cont (cont_inv2 hw hδ y y) 0 s).const_mul e.a₂
    have i3 := (hp.ii_bT hδ x hs).const_mul e.q
    have i4 := (hp.ii_bT hδ y hs).const_mul e.e₂
    have i5 := (ii_of_cont (cont_inv2 hw hδ x y) 0 s).const_mul e.e₃
    unfold lamL
    rw [intervalIntegral.integral_sub (((i1.sub i2).sub i3).sub i4) i5,
      intervalIntegral.integral_sub ((i1.sub i2).sub i3) i4,
      intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2]
    simp only [intervalIntegral.integral_const_mul]
    rfl
  have hy := hx.trans hxy
  rw [Real.rpow_def_of_pos (gp_pos _ _ _ _), Real.rpow_def_of_pos (gp_pos _ _ _ _),
    Real.rpow_def_of_pos (fl_pos w hδ _ _), Real.rpow_def_of_pos (cc_pos _ _ _ _ hx),
    Real.rpow_def_of_pos (fl_pos w hδ _ _), Real.rpow_def_of_pos (cc_pos _ _ _ _ hy),
    Real.rpow_def_of_pos (dd_pos _ _ _ hxy), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, UU, hI, ell0]
  congr 1
  rw [gp, gp, cc, cc, dd, Real.log_exp, Real.log_exp, Real.log_mul hx.ne' (Real.exp_pos _).ne',
    Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_mul (sub_pos.2 hxy).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp]
  ring

theorem UU_pos (e : Ex) (w T : ℝ → ℝ) (δ x y s : ℝ) : 0 < UU e w T δ x y s := Real.exp_pos _

/-- The finite variation coordinates. -/
def Lam (e : Ex) (ρ : ℝ) (w T : ℝ → ℝ) (δ x y s : ℝ) : Co :=
  (lamL e w T δ x y s, 2 / fl w δ x s + ρ / T s, 2 / fl w δ y s + ρ / T s)

theorem Pth.ii_z (hp : Pth w T V) (hδ : 0 < δ) (ρ x : ℝ) (hs : 0 ≤ s) :
    IntervalIntegrable (fun s => 2 / fl w δ x s + ρ / T s) volume 0 s := by
  refine (ii_of_cont (cont_inv hp.wc hδ x) _ _).add ?_
  refine ((hp.int s hs).const_mul (ρ / 2)).congr fun u _ => ?_
  show ρ / 2 * (2 / T u) = ρ / T u
  ring

theorem Pth.int_z (hp : Pth w T V) (hδ : 0 < δ) (ρ x : ℝ) (hs : 0 ≤ s) :
    ∫ u in (0 : ℝ)..s, (2 / fl w δ x u + ρ / T u) =
      (∫ u in (0 : ℝ)..s, 2 / fl w δ x u) + ρ / 2 * V s := by
  rw [hp.V_eq s hs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (ii_of_cont (cont_inv hp.wc hδ x) _ _) ((hp.int s hs).const_mul (ρ / 2))]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show _ + ρ / T u = _ + ρ / 2 * (2 / T u)
  ring

theorem Pth.ii_Lam (hp : Pth w T V) (hδ : 0 < δ) (e : Ex) (ρ x y : ℝ) (hs : 0 ≤ s) :
    IntervalIntegrable (Lam e ρ w T δ x y) volume 0 s := by
  have h1 := hp.ii_lamL hδ e x y hs
  have h2 := hp.ii_z hδ ρ x hs
  have h3 := hp.ii_z hδ ρ y hs
  exact ⟨h1.1.prodMk (h2.1.prodMk h3.1), h1.2.prodMk (h2.2.prodMk h3.2)⟩

theorem Pth.int_Lam (hp : Pth w T V) (hδ : 0 < δ) (e : Ex) (ρ x y : ℝ) (hs : 0 ≤ s) :
    ∫ u in (0 : ℝ)..s, Lam e ρ w T δ x y u = (∫ u in (0 : ℝ)..s, lamL e w T δ x y u,
      ∫ u in (0 : ℝ)..s, (2 / fl w δ x u + ρ / T u), ∫ u in (0 : ℝ)..s, (2 / fl w δ y u + ρ / T u)) := by
  have h1 := hp.ii_lamL hδ e x y hs
  have h2 := hp.ii_z hδ ρ x hs
  have h3 := hp.ii_z hδ ρ y hs
  simp only [intervalIntegral.integral_of_le hs]
  unfold Lam
  rw [integral_pair h1.1 (h2.1.prodMk h3.1), integral_pair h2.1 h3.1]

/-- A uniform bound of the density. -/
theorem Pth.norm_Lam_le (hp : Pth w T V) (hδ : 0 < δ) (e : Ex) (ρ x y u : ℝ) :
    ‖Lam e ρ w T δ x y u‖ ≤ ((|e.a₁| + |e.a₂| + |e.e₃|) * (2 / (δ * δ)) + 2 / δ) +
      ((|e.q| + |e.e₂|) / δ + |ρ| / 2) * (2 / T u) := by
  have hT := hp.Tnn u
  have hX : 0 ≤ 2 / T u := div_nonneg zero_le_two hT
  have hb := le_fl w δ x u
  have hA := le_fl w δ y u
  have hb0 := fl_pos w hδ x u
  have hA0 := fl_pos w hδ y u
  have k1 : ∀ {c d : ℝ}, δ ≤ c → δ ≤ d → 0 ≤ 2 / (c * d) ∧ 2 / (c * d) ≤ 2 / (δ * δ) :=
    fun {c d} hc hd => ⟨by have := hδ.trans_le hc; have := hδ.trans_le hd; positivity,
      div_le_div_of_nonneg_left zero_le_two (by positivity) (mul_le_mul hc hd hδ.le (hδ.le.trans hc))⟩
  have k2 : ∀ {c : ℝ}, δ ≤ c → 0 ≤ 2 / (c * T u) ∧ 2 / (c * T u) ≤ 1 / δ * (2 / T u) := fun {c} hc => by
    have hc0 := hδ.trans_le hc
    have : 2 / (c * T u) = 1 / c * (2 / T u) := by rw [div_mul_div_comm]; ring
    rw [this]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hδ hc) hX⟩
  have k3 : ∀ {c : ℝ}, δ ≤ c → |2 / c| ≤ 2 / δ := fun {c} hc => by
    have hc0 := hδ.trans_le hc
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_two hδ hc
  have k4 : |ρ / T u| = |ρ| / 2 * (2 / T u) := by
    rw [abs_div, abs_of_nonneg hT]; ring
  have a1 := abs_nonneg e.a₁
  have a2 := abs_nonneg e.a₂
  have a3 := abs_nonneg e.e₃
  have a4 := abs_nonneg e.q
  have a5 := abs_nonneg e.e₂
  have a6 := abs_nonneg ρ
  have m : ∀ {c d D : ℝ}, 0 ≤ d ∧ d ≤ D → |c * d| ≤ |c| * D := fun {c d D} h => by
    rw [abs_mul, abs_of_nonneg h.1]; exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)
  have g1 : 0 ≤ (|e.a₁| + |e.a₂| + |e.e₃|) * (2 / (δ * δ)) := by positivity
  have g2 : 0 ≤ (|e.q| + |e.e₂|) / δ * (2 / T u) := by positivity
  have g3 : 0 ≤ 2 / δ := by positivity
  have g4 : 0 ≤ |ρ| / 2 * (2 / T u) := by positivity
  have hz : ∀ {c : ℝ}, δ ≤ c → |2 / c + ρ / T u| ≤ 2 / δ + |ρ| / 2 * (2 / T u) := fun {c} hc =>
    (abs_add_le _ _).trans (add_le_add (k3 hc) k4.le)
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · have t1 := m (c := -e.a₁) (k1 hb hb)
    have t2 := m (c := e.a₂) (k1 hA hA)
    have t3 := m (c := e.q) (k2 hb)
    have t4 := m (c := e.e₂) (k2 hA)
    have t5 := m (c := e.e₃) (k1 hb hA)
    rw [abs_neg] at t1
    have : ‖lamL e w T δ x y u‖ ≤ |e.a₁| * (2 / (δ * δ)) + |e.a₂| * (2 / (δ * δ)) +
        |e.q| * (1 / δ * (2 / T u)) + |e.e₂| * (1 / δ * (2 / T u)) + |e.e₃| * (2 / (δ * δ)) := by
      rw [Real.norm_eq_abs, lamL]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3)) t4)) t5)
    refine this.trans ?_
    have e1 : (|e.q| + |e.e₂|) / δ * (2 / T u) =
      |e.q| * (1 / δ * (2 / T u)) + |e.e₂| * (1 / δ * (2 / T u)) := by ring
    linarith
  · exact (Real.norm_eq_abs _).le.trans ((hz hb).trans (by linarith))
  · exact (Real.norm_eq_abs _).le.trans ((hz hA).trans (by linarith))

end det

end IGBlueprint.Lib.ExtMillerWu
