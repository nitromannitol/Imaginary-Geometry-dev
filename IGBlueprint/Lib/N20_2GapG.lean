import IGBlueprint.Lib.N20_2GapF

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Lemma force: the collar bound `inf_{t<τ} s_t e^{E A_t} > 0`

IG.tex 8710-8727 with `s_t = sin(X_t/2)` and `dA_t = dt/(2 s_t²)`: if `κ - e²/4 + E > 0` and
`E > 0`, then almost surely `s_t e^{E A_t}` is bounded below by a positive constant before the
first collision (`LbHyp.ae_collar`). This is the bound `r_* > 0` of the printed proof.

The observable is `h = s^{-λ}`, with `ν = λ E` and `λ = (κ - e²/4 + E)/(e² + 1)`. Its generator is
`h λ/(2s²) (-(κ - e²/4 + E) + κ s² + m s cos(y/2) + e² λ cos²(y/2)/4)`: nonpositive when
`s ≤ δ`, bounded when `s ≥ δ` (`gen_hC_le`). -/

namespace IGBlueprint.Lib.N20_2

open InteractingSLE IGBlueprint.Lib.LbHit

/-- The exponent `λ`. -/
def lamC (κ e E : ℝ) : ℝ := (κ - e ^ 2 / 4 + E) / (e ^ 2 + 1)

/-- The observable `sin(y/2)^{-λ}`. -/
def hC (lam y : ℝ) : ℝ := Real.exp (-(lam * Real.log (Real.sin (y / 2))))

/-- Its derivative. -/
def h1C (lam y : ℝ) : ℝ := -(lam / 2) * Real.cot (y / 2) * hC lam y

/-- Its second derivative. -/
def h2C (lam y : ℝ) : ℝ :=
  hC lam y * (lam / (4 * Real.sin (y / 2) ^ 2) + lam ^ 2 * Real.cot (y / 2) ^ 2 / 4)

/-- The threshold `δ`. -/
def δC (κ m e E : ℝ) : ℝ := (κ - e ^ 2 / 4 + E) / (4 * (|κ| + |m| + 1))

/-- The constant `C₀`. -/
def C0C (κ m e E : ℝ) : ℝ :=
  Real.exp (-(lamC κ e E * Real.log (δC κ m e E))) * (lamC κ e E / (2 * δC κ m e E ^ 2)) *
    (|κ| + |m| + (κ - e ^ 2 / 4 + E))

theorem contDiffOn_hC (lam : ℝ) : ContDiffOn ℝ 3 (hC lam) (Ioo 0 (2 * π)) := by
  intro y hy
  have hs := sin_half_pos hy
  have h1 : ContDiffAt ℝ 3 (fun y : ℝ => Real.sin (y / 2)) y :=
    Real.contDiff_sin.contDiffAt.comp y (by fun_prop)
  have hl := (Real.contDiffAt_log.2 (ne_of_gt hs)).comp y h1
  exact (Real.contDiff_exp.contDiffAt.comp y (contDiffAt_const.mul hl).neg).contDiffWithinAt

theorem hasDerivAt_hC (lam : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    HasDerivAt (hC lam) (h1C lam y) y := by
  have h1 := (NmGen.hasDerivAt_log_sin_half (sin_half_pos hy)).const_mul lam
  have := h1.exp
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp only [h1C, hC]; ring
  · simp only [hC]; ring_nf

theorem hasDerivAt_h1C (lam : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    HasDerivAt (h1C lam) (h2C lam y) y := by
  have hs := sin_half_pos hy
  have hc := (GapContraction.hasDerivAt_cot_half (ne_of_gt hs)).const_mul (-(lam / 2))
  have := hc.mul (hasDerivAt_hC lam hy)
  refine this.congr_deriv ?_
  simp only [h1C, h2C]
  field_simp
  ring

theorem hC_pos (lam y : ℝ) : 0 < hC lam y := Real.exp_pos _

theorem lamC_pos {κ e E : ℝ} (hK : 0 < κ - e ^ 2 / 4 + E) : 0 < lamC κ e E := by
  unfold lamC; positivity

theorem δC_pos {κ m e E : ℝ} (hK : 0 < κ - e ^ 2 / 4 + E) : 0 < δC κ m e E := by
  unfold δC; positivity

/-- **The generator identity.** -/
theorem gen_hC_eq (κ m e E lam : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    h1C lam y * (κ * Real.cot (y / 2) - m) + e ^ 2 / 2 * h2C lam y -
      lam * E * (1 / (2 * Real.sin (y / 2) ^ 2)) * hC lam y =
    hC lam y * (lam / (2 * Real.sin (y / 2) ^ 2)) *
      (-κ * Real.cos (y / 2) ^ 2 + m * Real.sin (y / 2) * Real.cos (y / 2) + e ^ 2 / 4 +
        e ^ 2 * lam * Real.cos (y / 2) ^ 2 / 4 - E) := by
  have hs := sin_half_pos hy
  simp only [h1C, h2C, Real.cot_eq_cos_div_sin]
  field_simp
  ring

/-- **The generator bound.** -/
theorem gen_hC_le {κ m e E : ℝ} (hK : 0 < κ - e ^ 2 / 4 + E) {y : ℝ}
    (hy : y ∈ Ioo 0 (2 * π)) :
    h1C (lamC κ e E) y * (κ * Real.cot (y / 2) - m) + e ^ 2 / 2 * h2C (lamC κ e E) y -
      lamC κ e E * E * (1 / (2 * Real.sin (y / 2) ^ 2)) * hC (lamC κ e E) y ≤ C0C κ m e E := by
  rw [gen_hC_eq κ m e E (lamC κ e E) hy]
  set K₁ := κ - e ^ 2 / 4 + E with hK₁
  set lam := lamC κ e E with hlam
  set δ := δC κ m e E with hδ
  set s := Real.sin (y / 2) with hsdef
  set co := Real.cos (y / 2) with hco
  have hs := sin_half_pos hy
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hco1 : |co| ≤ 1 := Real.abs_cos_le_one _
  have hco2 : co ^ 2 = 1 - s ^ 2 := by
    have := Real.sin_sq_add_cos_sq (y / 2); rw [← hsdef, ← hco] at this; linarith
  have hlam0 : 0 < lam := lamC_pos hK
  have hδ0 : 0 < δ := δC_pos hK
  have hlame : lam * e ^ 2 ≤ K₁ := by
    simp only [hlam, lamC, ← hK₁]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg e]
  have hco2le : co ^ 2 ≤ 1 := by nlinarith [abs_mul_abs_self co, sq_abs co]
  -- the bracket
  set Q := -κ * co ^ 2 + m * s * co + e ^ 2 / 4 + e ^ 2 * lam * co ^ 2 / 4 - E with hQ
  have hQ' : Q = -K₁ + κ * s ^ 2 + m * s * co + e ^ 2 * lam * co ^ 2 / 4 := by
    rw [hQ, hco2, hK₁]; ring
  have hmsc : m * s * co ≤ |m| * s := by
    have : |m * s * co| ≤ |m| * s := by
      rw [abs_mul, abs_mul, abs_of_pos hs]
      exact mul_le_of_le_one_right (by positivity) hco1
    exact (le_abs_self _).trans this
  have hks : κ * s ^ 2 ≤ |κ| * s := by
    have : κ * s ^ 2 ≤ |κ| * s ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
    have h2 : s ^ 2 ≤ s := by nlinarith
    nlinarith [abs_nonneg κ]
  have hel : e ^ 2 * lam * co ^ 2 / 4 ≤ K₁ / 4 := by
    have : e ^ 2 * lam * co ^ 2 ≤ e ^ 2 * lam := by
      have := mul_nonneg (sq_nonneg e) hlam0.le
      nlinarith
    linarith
  have hfac : 0 ≤ hC lam y * (lam / (2 * s ^ 2)) := by
    have := hC_pos lam y; positivity
  have hC0 : 0 ≤ C0C κ m e E := by
    unfold C0C
    have := Real.exp_pos (-(lamC κ e E * Real.log (δC κ m e E)))
    have h1 : 0 ≤ lamC κ e E / (2 * δC κ m e E ^ 2) := by
      have := lamC_pos hK; have := δC_pos (m := m) hK; positivity
    have h2 : 0 ≤ |κ| + |m| + (κ - e ^ 2 / 4 + E) := by
      have := abs_nonneg κ; have := abs_nonneg m; linarith
    positivity
  rcases le_or_gt s δ with hsδ | hsδ
  · -- near the ends the bracket is negative
    have hδK : (|κ| + |m|) * δ ≤ K₁ / 4 := by
      simp only [hδ, δC, ← hK₁]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have := abs_nonneg κ; have := abs_nonneg m
      nlinarith
    have hQn : Q ≤ 0 := by
      rw [hQ']
      have : (|κ| + |m|) * s ≤ (|κ| + |m|) * δ :=
        mul_le_mul_of_nonneg_left hsδ (by positivity)
      nlinarith
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hfac hQn) hC0
  · -- away from the ends everything is bounded
    have hQb : Q ≤ |κ| + |m| + K₁ := by
      rw [hQ']
      have : |m| * s ≤ |m| := mul_le_of_le_one_right (abs_nonneg m) hs1
      have : |κ| * s ≤ |κ| := mul_le_of_le_one_right (abs_nonneg κ) hs1
      linarith
    have hh : hC lam y ≤ Real.exp (-(lam * Real.log δ)) := by
      refine Real.exp_le_exp.2 ?_
      have := Real.log_le_log hδ0 hsδ.le
      nlinarith
    have hq : lam / (2 * s ^ 2) ≤ lam / (2 * δ ^ 2) := by
      gcongr
    have hK2 : 0 ≤ |κ| + |m| + K₁ := by
      have := abs_nonneg κ; have := abs_nonneg m; linarith
    calc hC lam y * (lam / (2 * s ^ 2)) * Q
        ≤ hC lam y * (lam / (2 * s ^ 2)) * (|κ| + |m| + K₁) :=
          mul_le_mul_of_nonneg_left hQb hfac
      _ ≤ Real.exp (-(lam * Real.log δ)) * (lam / (2 * δ ^ 2)) * (|κ| + |m| + K₁) := by
          gcongr
      _ = C0C κ m e E := rfl

theorem C0C_nonneg {κ m e E : ℝ} (hK : 0 < κ - e ^ 2 / 4 + E) : 0 ≤ C0C κ m e E := by
  unfold C0C
  have := Real.exp_pos (-(lamC κ e E * Real.log (δC κ m e E)))
  have h1 : 0 ≤ lamC κ e E / (2 * δC κ m e E ^ 2) := by
    have := lamC_pos hK; have := δC_pos (m := m) hK; positivity
  have h2 : 0 ≤ |κ| + |m| + (κ - e ^ 2 / 4 + E) := by
    have := abs_nonneg κ; have := abs_nonneg m; linarith
  positivity

theorem obsHyp_hC {κ m e E : ℝ} (hK : 0 < κ - e ^ 2 / 4 + E) (hE : 0 ≤ E) :
    LbHyp.ObsHyp κ m e (lamC κ e E * E) (C0C κ m e E) (hC (lamC κ e E)) (h1C (lamC κ e E))
      (h2C (lamC κ e E)) where
  hC := contDiffOn_hC _
  hd1 := fun _ hy => hasDerivAt_hC _ hy
  hd2 := fun _ hy => hasDerivAt_h1C _ hy
  hh0 := fun _ _ => (hC_pos _ _).le
  hν := mul_nonneg (lamC_pos hK).le hE
  hC₀ := C0C_nonneg hK
  hgen := fun _ hy => gen_hC_le hK hy

/-- `∫₀ᵀ e^{-ν u/2} du ≤ 2/ν`. -/
theorem integral_exp_le {ν : ℝ} (hν : 0 < ν) (T : ℝ≥0) :
    ∫ u in (0 : ℝ)..T, Real.exp (-(ν * u / 2)) ≤ 2 / ν := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) T, HasDerivAt (fun u : ℝ => -(2 / ν) * Real.exp (-(ν * u / 2)))
      (Real.exp (-(ν * u / 2))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => -(ν * u / 2)) (-(ν / 2)) u := by
      have := ((hasDerivAt_id u).const_mul ν).div_const 2 |>.neg
      refine this.congr_deriv ?_; simp
    refine (h1.exp.const_mul (-(2 / ν))).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u : ℝ => Real.exp (-(ν * u / 2))).intervalIntegrable _ _)]
  have := Real.exp_pos (-(ν * (T : ℝ) / 2))
  have h2 : 0 < 2 / ν := by positivity
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  nlinarith

end IGBlueprint.Lib.N20_2

namespace IGBlueprint.Lib.LbHit.LbHyp

open InteractingSLE IGBlueprint.Lib.N20_2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

variable (hH : LbHyp 𝓗 P κ m e x X B G)
include hH

/-- **The collar bound.** If `E > 0` and `κ - e²/4 + E > 0`, then almost surely
`sin(X_t/2) e^{E A_t}` is bounded below by a positive constant before the first collision. -/
theorem ae_collar [IsProbabilityMeasure P] (hx : x ∈ Ioo 0 (2 * π)) {E : ℝ} (hE : 0 < E)
    (hK : 0 < κ - e ^ 2 / 4 + E) :
    ∀ᵐ ω ∂P, ω ∈ G → ∃ c > 0, ∀ t, (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) →
      c ≤ Real.sin (X t ω / 2) * Real.exp (E * Atr X t ω) := by
  have hO := obsHyp_hC (m := m) hK hE.le
  set lam := lamC κ e E with hlam
  have hlam0 : 0 < lam := lamC_pos hK
  have hν : 0 < lam * E := mul_pos hlam0 hE
  filter_upwards [hH.ae_bdd_all hO hx fun T => integral_exp_le hν T] with ω hω hG
  obtain ⟨Y, hY⟩ := hω hG
  refine ⟨Real.exp (-(Real.log (max Y 1)) / lam), Real.exp_pos _, fun t ht => ?_⟩
  have hb := hY t ht
  have hXt := ht t le_rfl
  have hs := sin_half_pos hXt
  set A := Atr X t ω
  set s := Real.sin (X t ω / 2)
  have hprod : Real.exp (-(lam * E * A)) * hC lam (X t ω) =
      Real.exp (-(lam * (E * A + Real.log s))) := by
    simp only [hC, ← Real.exp_add]; congr 1; ring
  rw [hprod] at hb
  have hb' : Real.exp (-(lam * (E * A + Real.log s))) < max Y 1 := lt_of_lt_of_le hb (le_max_left _ _)
  have hlog : -(lam * (E * A + Real.log s)) < Real.log (max Y 1) := by
    have := Real.log_lt_log (Real.exp_pos _) hb'
    rwa [Real.log_exp] at this
  have hkey : -(Real.log (max Y 1)) / lam ≤ Real.log s + E * A := by
    rw [div_le_iff₀ hlam0]; nlinarith
  calc Real.exp (-(Real.log (max Y 1)) / lam) ≤ Real.exp (Real.log s + E * A) :=
        Real.exp_le_exp.2 hkey
    _ = s * Real.exp (E * A) := by rw [Real.exp_add, Real.exp_log hs]

end IGBlueprint.Lib.LbHit.LbHyp
