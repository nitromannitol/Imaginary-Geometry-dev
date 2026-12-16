import IGBlueprint.Lib.MathlibAll

set_option autoImplicit false
noncomputable section

open Set Filter Topology

/-! # The affine weights for two adjacent forces (answer 021-strong, section 2)

Weights `l, r > -2`, `p = 2 + l`, `β = 2 + r`. For constants `A, C, c, α` put
`f(u) = 1 + (f₁ - 1) u`, `g(u) = g₀ + (g₁ - g₀) u` with `g₀ = p/A`, `f₁ = β/(β+c)`,
`g₁ = C/(β+c)`, `J(u, R) = (p - 2u) R - (r + 2u)(1 - R)` and the singular coefficients
`E₁ = f' J + (-p f₁ + A g₁) R - 2α f`, `E₂ = g' J + (C - β g₀)(1 - R) - 2α g` of (4).

* `E1_at`, `E2_at`: at `R = 1 - u`, `E₁ ≤ (c - 2α) f(u)` and `E₂ ≤ (c - 2α) g(u)` when
  `AC ≤ (p+c)(β+c)`.
* `E1_eq`, `E2_eq`: both are affine in `R`.
* `exists_weights`: constants with `A > |l|`, `C > |r|`, `0 < c < 2α < 2`,
  `AC < (p+c)(β+c)`, and `η > 0` with `|l|(g + η) ≤ A g`, `|r|(f + η) ≤ C f` on `[0,1]`.
* `weights_neg`: some `ε, δ > 0` with `E₁, E₂ ≤ -ε` whenever `|R - (1-u)| ≤ δ`.
* `drift_S`, `drift_u`: the drift identities (3) for the width `S = X + Y` and `u = X/S`. -/

namespace IGBlueprint.Lib.StrongW

/-- The relative-gap drift factor. -/
def J (l r u R : ℝ) : ℝ := (2 + l - 2 * u) * R - (r + 2 * u) * (1 - R)

/-- The weight of `|Δx|`. -/
def fW (r c u : ℝ) : ℝ := 1 + ((2 + r) / (2 + r + c) - 1) * u

/-- The weight of `|Δy|`. -/
def gW (l r A C c u : ℝ) : ℝ := (2 + l) / A + (C / (2 + r + c) - (2 + l) / A) * u

/-- The singular coefficient of `|Δx|`. -/
def E1 (l r A C c α u R : ℝ) : ℝ :=
  ((2 + r) / (2 + r + c) - 1) * J l r u R +
    (-(2 + l) * ((2 + r) / (2 + r + c)) + A * (C / (2 + r + c))) * R - 2 * α * fW r c u

/-- The singular coefficient of `|Δy|`. -/
def E2 (l r A C c α u R : ℝ) : ℝ :=
  (C / (2 + r + c) - (2 + l) / A) * J l r u R + (C - (2 + r) * ((2 + l) / A)) * (1 - R) -
    2 * α * gW l r A C c u

theorem E1_at {l r A C c α u : ℝ} (hβc : 0 < 2 + r + c) (hu : u ∈ Icc (0 : ℝ) 1)
    (hAC : A * C ≤ (2 + l + c) * (2 + r + c)) :
    E1 l r A C c α u (1 - u) ≤ (c - 2 * α) * fW r c u := by
  have key : E1 l r A C c α u (1 - u) - (c - 2 * α) * fW r c u =
      (1 - u) * (A * C - (2 + l + c) * (2 + r + c)) / (2 + r + c) := by
    unfold E1 J fW
    field_simp
    ring
  have : (1 - u) * (A * C - (2 + l + c) * (2 + r + c)) / (2 + r + c) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) (by linarith)) hβc.le
  linarith

theorem E2_at {l r A C c α u : ℝ} (hl : -2 < l) (hA : 0 < A) (hβc : 0 < 2 + r + c)
    (hu : u ∈ Icc (0 : ℝ) 1) (hAC : A * C ≤ (2 + l + c) * (2 + r + c)) :
    E2 l r A C c α u (1 - u) ≤ (c - 2 * α) * gW l r A C c u := by
  have key : E2 l r A C c α u (1 - u) - (c - 2 * α) * gW l r A C c u =
      (1 - u) * (2 + l) * (A * C - (2 + l + c) * (2 + r + c)) / (A * (2 + r + c)) := by
    unfold E2 J gW
    field_simp
    ring
  have : (1 - u) * (2 + l) * (A * C - (2 + l + c) * (2 + r + c)) / (A * (2 + r + c)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith [hu.2]) (by linarith)) (by linarith))
      (mul_pos hA hβc).le
  linarith

/-- The slope of `E₁` in `R`. -/
def k1 (l r A C c : ℝ) : ℝ :=
  ((2 + r) / (2 + r + c) - 1) * (2 + l + r) + (-(2 + l) * ((2 + r) / (2 + r + c)) + A * (C / (2 + r + c)))

/-- The slope of `E₂` in `R`. -/
def k2 (l r A C c : ℝ) : ℝ :=
  (C / (2 + r + c) - (2 + l) / A) * (2 + l + r) - (C - (2 + r) * ((2 + l) / A))

theorem E1_eq (l r A C c α u R : ℝ) :
    E1 l r A C c α u R = E1 l r A C c α u (1 - u) + k1 l r A C c * (R - (1 - u)) := by
  unfold E1 J k1; ring

theorem E2_eq (l r A C c α u R : ℝ) :
    E2 l r A C c α u R = E2 l r A C c α u (1 - u) + k2 l r A C c * (R - (1 - u)) := by
  unfold E2 J k2; ring

/-- An affine function on `[0,1]` is at least the smaller endpoint value. -/
theorem affine_ge_min {a b u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : min a b ≤ a + (b - a) * u := by
  have h1 : a + (b - a) * u = (1 - u) * a + u * b := by ring
  rw [h1]
  have := min_le_left a b
  have := min_le_right a b
  nlinarith [hu.1, hu.2]

theorem fW_ge {r c u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : min 1 ((2 + r) / (2 + r + c)) ≤ fW r c u :=
  affine_ge_min hu

theorem gW_ge {l r A C c u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    min ((2 + l) / A) (C / (2 + r + c)) ≤ gW l r A C c u :=
  affine_ge_min hu

/-- **The admissible constants.** -/
theorem exists_weights {l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    ∃ A C c α η : ℝ, |l| < A ∧ |r| < C ∧ 0 < c ∧ c < 2 * α ∧ α < 1 ∧ 0 < η ∧
      A * C < (2 + l + c) * (2 + r + c) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, |l| * (gW l r A C c u + η) ≤ A * gW l r A C c u ∧
        |r| * (fW r c u + η) ≤ C * fW r c u := by
  have hpl : |l| < 2 + l + 2 := by rw [abs_lt]; constructor <;> linarith
  have hpr : |r| < 2 + r + 2 := by rw [abs_lt]; constructor <;> linarith
  have h2 : |l| * |r| < (2 + l + 2) * (2 + r + 2) :=
    mul_lt_mul'' hpl hpr (abs_nonneg _) (abs_nonneg _)
  -- choose `c ∈ (1, 2)` with `|l||r| < (p+c)(β+c)`
  have hcont : Continuous fun c : ℝ => (2 + l + c) * (2 + r + c) := by fun_prop
  have hev : ∀ᶠ c in 𝓝[<] (2 : ℝ), |l| * |r| < (2 + l + c) * (2 + r + c) ∧ 1 < c :=
    ((hcont.continuousAt.eventually (lt_mem_nhds h2)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num) |> fun h =>
        Filter.mem_of_superset h fun c hc => hc.1)
  obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ := (hev.and self_mem_nhdsWithin).exists
  have hc3' : c < 2 := hc3
  -- choose `A > |l|`, `C > |r|` with `AC < (p+c)(β+c)`
  have hcont2 : Continuous fun z : ℝ × ℝ => z.1 * z.2 := by fun_prop
  have hev2 : ∀ᶠ z in 𝓝 ((|l|, |r|) : ℝ × ℝ), z.1 * z.2 < (2 + l + c) * (2 + r + c) :=
    hcont2.continuousAt.eventually (gt_mem_nhds hc1)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev2
  set A := |l| + ε / 2
  set C := |r| + ε / 2
  have hAC : A * C < (2 + l + c) * (2 + r + c) := by
    have := hball (y := (A, C)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [A, C, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      rw [max_self]; linarith)
    exact this
  have hA : |l| < A := by simp only [A]; linarith
  have hC : |r| < C := by simp only [C]; linarith
  have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg l) hA
  have hC0 : 0 < C := lt_of_le_of_lt (abs_nonneg r) hC
  have hβc : 0 < 2 + r + c := by linarith
  set α := (c / 2 + 1) / 2
  set mf := min 1 ((2 + r) / (2 + r + c))
  set mg := min ((2 + l) / A) (C / (2 + r + c))
  have hmf : 0 < mf := lt_min one_pos (div_pos (by linarith) hβc)
  have hmg : 0 < mg := lt_min (div_pos (by linarith) hA0) (div_pos hC0 hβc)
  set η := min ((A - |l|) * mg / (|l| + 1)) ((C - |r|) * mf / (|r| + 1))
  have hη : 0 < η := lt_min (div_pos (mul_pos (by linarith) hmg) (by positivity))
    (div_pos (mul_pos (by linarith) hmf) (by positivity))
  refine ⟨A, C, c, α, η, hA, hC, by linarith, by simp only [α]; linarith,
    by simp only [α]; linarith, hη, hAC, fun u hu => ⟨?_, ?_⟩⟩
  · have hg := gW_ge (l := l) (r := r) (A := A) (C := C) (c := c) hu
    have hη1 : η * (|l| + 1) ≤ (A - |l|) * mg := by
      have := min_le_left ((A - |l|) * mg / (|l| + 1)) ((C - |r|) * mf / (|r| + 1))
      rwa [le_div_iff₀ (by positivity)] at this
    have : (A - |l|) * mg ≤ (A - |l|) * gW l r A C c u :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    nlinarith [abs_nonneg l]
  · have hf := fW_ge (r := r) (c := c) hu
    have hη1 : η * (|r| + 1) ≤ (C - |r|) * mf := by
      have := min_le_right ((A - |l|) * mg / (|l| + 1)) ((C - |r|) * mf / (|r| + 1))
      rwa [le_div_iff₀ (by positivity)] at this
    have : (C - |r|) * mf ≤ (C - |r|) * fW r c u :=
      mul_le_mul_of_nonneg_left hf (by linarith)
    nlinarith [abs_nonneg r]

/-- **Strict negativity near `R = 1 - u`.** -/
theorem weights_neg {l r A C c α : ℝ} (hl : -2 < l) (hr : -2 < r) (hA : 0 < A) (hC : 0 < C)
    (hc : 0 < c) (hcα : c < 2 * α) (hAC : A * C ≤ (2 + l + c) * (2 + r + c)) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ R : ℝ, |R - (1 - u)| ≤ δ →
      E1 l r A C c α u R ≤ -ε ∧ E2 l r A C c α u R ≤ -ε := by
  have hβc : 0 < 2 + r + c := by linarith
  set mf := min 1 ((2 + r) / (2 + r + c))
  set mg := min ((2 + l) / A) (C / (2 + r + c))
  have hmf : 0 < mf := lt_min one_pos (div_pos (by linarith) hβc)
  have hmg : 0 < mg := lt_min (div_pos (by linarith) hA) (div_pos hC hβc)
  set m := min mf mg
  have hm : 0 < m := lt_min hmf hmg
  set γ := 2 * α - c
  have hγ : 0 < γ := by simp only [γ]; linarith
  set K := |k1 l r A C c| + |k2 l r A C c| + 1
  have hK : 0 < K := by positivity
  refine ⟨γ * m / 2, γ * m / (2 * K), by positivity, by positivity, fun u hu R hR => ?_⟩
  have hKδ : K * |R - (1 - u)| ≤ γ * m / 2 := by
    have := mul_le_mul_of_nonneg_left hR hK.le
    have e : K * (γ * m / (2 * K)) = γ * m / 2 := by field_simp
    linarith
  have hk1 : k1 l r A C c * (R - (1 - u)) ≤ K * |R - (1 - u)| := by
    calc k1 l r A C c * (R - (1 - u)) ≤ |k1 l r A C c| * |R - (1 - u)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ K * |R - (1 - u)| := mul_le_mul_of_nonneg_right (by simp only [K]; linarith [abs_nonneg (k2 l r A C c)]) (abs_nonneg _)
  have hk2 : k2 l r A C c * (R - (1 - u)) ≤ K * |R - (1 - u)| := by
    calc k2 l r A C c * (R - (1 - u)) ≤ |k2 l r A C c| * |R - (1 - u)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ K * |R - (1 - u)| := mul_le_mul_of_nonneg_right (by simp only [K]; linarith [abs_nonneg (k1 l r A C c)]) (abs_nonneg _)
  have hf : m ≤ fW r c u := le_trans (min_le_left _ _) (fW_ge hu)
  have hg : m ≤ gW l r A C c u := le_trans (min_le_right _ _) (gW_ge hu)
  have h1 := E1_at (α := α) (A := A) (C := C) (l := l) hβc hu hAC
  have h2 := E2_at (α := α) (c := c) (r := r) hl hA hβc hu hAC
  rw [E1_eq, E2_eq]
  have hγf : (c - 2 * α) * fW r c u ≤ -(γ * m) := by
    have := mul_le_mul_of_nonneg_left hf hγ.le
    simp only [γ] at this ⊢; linarith
  have hγg : (c - 2 * α) * gW l r A C c u ≤ -(γ * m) := by
    have := mul_le_mul_of_nonneg_left hg hγ.le
    simp only [γ] at this ⊢; linarith
  constructor <;> linarith

/-! ### The drift identities (3) -/

/-- **The width.** If `x₁, x₂, y₁, y₂ > 0` have means `X, Y` and the gaps have drifts
`p/xᵢ - r/yᵢ` and `-l/xᵢ + β/yᵢ`, then `S = X + Y` has drift `2 S H` with
`h = 1/(x₁x₂)`, `k = 1/(y₁y₂)`, `u = X/S`, `H = u h + (1-u) k`. -/
theorem drift_S {l r x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁)
    (hy₂ : 0 < y₂) :
    let X := (x₁ + x₂) / 2
    let Y := (y₁ + y₂) / 2
    let S := X + Y
    let u := X / S
    let H := u * (1 / (x₁ * x₂)) + (1 - u) * (1 / (y₁ * y₂))
    ((2 + l) / x₁ - r / y₁ + (2 + l) / x₂ - r / y₂) / 2 +
      ((-l) / x₁ + (2 + r) / y₁ + (-l) / x₂ + (2 + r) / y₂) / 2 = 2 * S * H := by
  intro X Y S u H
  have hS : 0 < S := by simp only [S, X, Y]; positivity
  simp only [H, u, S, X, Y] at hS ⊢
  field_simp
  ring

/-- **The relative gap.** With the notation of `drift_S`, the drift of `u = X/S` is
`H J(u, R)` with `R = u h / H`. -/
theorem drift_u {l r x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁)
    (hy₂ : 0 < y₂) :
    let X := (x₁ + x₂) / 2
    let Y := (y₁ + y₂) / 2
    let S := X + Y
    let u := X / S
    let h := 1 / (x₁ * x₂)
    let k := 1 / (y₁ * y₂)
    let H := u * h + (1 - u) * k
    let dX := ((2 + l) / x₁ - r / y₁ + (2 + l) / x₂ - r / y₂) / 2
    let dY := ((-l) / x₁ + (2 + r) / y₁ + (-l) / x₂ + (2 + r) / y₂) / 2
    (dX * S - X * (dX + dY)) / S ^ 2 = H * J l r u (u * h / H) := by
  intro X Y S u h k H dX dY
  have hS : 0 < S := by simp only [S, X, Y]; positivity
  have hu0 : 0 < u := by simp only [u, X]; positivity
  have hu1 : 0 < 1 - u := by
    simp only [u]
    rw [sub_pos, div_lt_one hS]
    simp only [S, Y]; linarith [show 0 < (y₁ + y₂) / 2 by positivity]
  have hH : 0 < H := by simp only [H, h, k]; positivity
  have hmx : (1 / x₁ + 1 / x₂) / 2 = X * h := by simp only [X, h]; field_simp; ring
  have hmy : (1 / y₁ + 1 / y₂) / 2 = Y * k := by simp only [Y, k]; field_simp; ring
  have hdX : dX = (2 + l) * (X * h) - r * (Y * k) := by
    rw [← hmx, ← hmy]; simp only [dX]; ring
  have hdY : dY = -l * (X * h) + (2 + r) * (Y * k) := by
    rw [← hmx, ← hmy]; simp only [dY]; ring
  have hXu : X = u * S := by simp only [u]; rw [div_mul_cancel₀ _ hS.ne']
  have hYu : Y = (1 - u) * S := by
    simp only [u]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hS.ne']; simp only [S]; ring
  rw [hdX, hdY, hXu, hYu]
  unfold J
  field_simp
  ring

/-! ### `R → 1 - u` as the relative separation tends to zero -/

theorem one_sub_ratio_mul_le {x₁ x₂ S : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hS : 0 < S) :
    (1 - x₁ * x₂ / ((x₁ + x₂) / 2) ^ 2) * (((x₁ + x₂) / 2) / S) ≤ |x₁ - x₂| / (2 * S) := by
  have hX : 0 < (x₁ + x₂) / 2 := by positivity
  have e : (1 - x₁ * x₂ / ((x₁ + x₂) / 2) ^ 2) * (((x₁ + x₂) / 2) / S) =
      (x₁ - x₂) ^ 2 / (2 * (x₁ + x₂) * S) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (x₁ - x₂) ^ 2 = |x₁ - x₂| * |x₁ - x₂| := by rw [sq, abs_mul_abs_self]
  have h2 : |x₁ - x₂| ≤ x₁ + x₂ := by
    rw [abs_le]; constructor <;> linarith
  rw [h1]
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (x₁ - x₂))
  nlinarith [abs_nonneg (x₁ - x₂)]

theorem ratio_mem {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    0 < x₁ * x₂ / ((x₁ + x₂) / 2) ^ 2 ∧ x₁ * x₂ / ((x₁ + x₂) / 2) ^ 2 ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (x₁ - x₂)]

/-- **`R` is uniformly close to `1 - u` for nearby states.** -/
theorem R_close {δ : ℝ} (hδ : 0 < δ) : ∃ δ' : ℝ, 0 < δ' ∧
    ∀ x₁ x₂ y₁ y₂ : ℝ, 0 < x₁ → 0 < x₂ → 0 < y₁ → 0 < y₂ →
      |x₁ - x₂| + |y₁ - y₂| ≤ δ' * ((x₁ + x₂) / 2 + (y₁ + y₂) / 2) →
      |((x₁ + x₂) / 2 / ((x₁ + x₂) / 2 + (y₁ + y₂) / 2)) * (1 / (x₁ * x₂)) /
          (((x₁ + x₂) / 2 / ((x₁ + x₂) / 2 + (y₁ + y₂) / 2)) * (1 / (x₁ * x₂)) +
            (1 - (x₁ + x₂) / 2 / ((x₁ + x₂) / 2 + (y₁ + y₂) / 2)) * (1 / (y₁ * y₂))) -
        (1 - (x₁ + x₂) / 2 / ((x₁ + x₂) / 2 + (y₁ + y₂) / 2))| ≤ δ := by
  refine ⟨min (1 / 4) (δ / 8), lt_min (by norm_num) (by positivity), fun x₁ x₂ y₁ y₂ hx₁ hx₂
    hy₁ hy₂ hsep => ?_⟩
  set X := (x₁ + x₂) / 2 with hXd
  set Y := (y₁ + y₂) / 2 with hYd
  set S := X + Y with hSd
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have hS : 0 < S := by positivity
  set u := X / S with hud
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hud, div_lt_one hS]; linarith
  set a := x₁ * x₂ / X ^ 2 with had
  set b := y₁ * y₂ / Y ^ 2 with hbd
  obtain ⟨ha0, ha1⟩ := ratio_mem hx₁ hx₂
  obtain ⟨hb0, hb1⟩ := ratio_mem hy₁ hy₂
  have hdx := one_sub_ratio_mul_le hx₁ hx₂ hS
  have hdy := one_sub_ratio_mul_le hy₁ hy₂ hS
  have hYS : Y / S = 1 - u := by
    rw [hud, eq_sub_iff_add_eq, ← add_div, hSd, add_comm, div_self hS.ne']
  rw [← hXd, ← had] at hdx
  rw [← hYd, ← hbd, hYS] at hdy
  -- the identity
  have hx12 : x₁ * x₂ = a * X ^ 2 := by rw [had]; field_simp
  have hy12 : y₁ * y₂ = b * Y ^ 2 := by rw [hbd]; field_simp
  have hXu : X = u * S := by rw [hud, div_mul_cancel₀ _ hS.ne']
  have hYu : Y = (1 - u) * S := by rw [← hYS, div_mul_cancel₀ _ hS.ne']
  have hden : 0 < b * (1 - u) + a * u := by nlinarith
  have key : u * (1 / (x₁ * x₂)) / (u * (1 / (x₁ * x₂)) + (1 - u) * (1 / (y₁ * y₂))) - (1 - u) =
      (b - a) * u * (1 - u) / (b * (1 - u) + a * u) := by
    rw [hx12, hy12, hXu, hYu]
    have h1u : (1 - u) ≠ 0 := by linarith
    have ha' : a ≠ 0 := ha0.ne'
    have hb' : b ≠ 0 := hb0.ne'
    have hS' : S ≠ 0 := hS.ne'
    have hu' : u ≠ 0 := hu0.ne'
    have hden' : b * (1 - u) + a * u ≠ 0 := hden.ne'
    have hH : u * (1 / (a * (u * S) ^ 2)) + (1 - u) * (1 / (b * ((1 - u) * S) ^ 2)) =
        (b * (1 - u) + a * u) / (a * b * u * (1 - u) * S ^ 2) := by
      field_simp
    have hden'' : b - b * u + u * a ≠ 0 := by
      intro h0; apply hden'; linear_combination h0
    rw [hH]
    field_simp
    ring_nf
    have hD := mul_inv_cancel₀ hden''
    linear_combination hD
  rw [key, abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul, abs_mul,
    abs_of_pos hu0, abs_of_pos (by linarith : (0 : ℝ) < 1 - u)]
  -- separation bounds
  have hs : |x₁ - x₂| / (2 * S) + |y₁ - y₂| / (2 * S) ≤ min (1 / 4) (δ / 8) / 2 := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hm1 := min_le_left (1 / 4 : ℝ) (δ / 8)
  have hm2 := min_le_right (1 / 4 : ℝ) (δ / 8)
  have hA : (1 - a) * u ≤ 1 / 8 := by linarith [abs_nonneg (y₁ - y₂), div_nonneg (abs_nonneg (y₁ - y₂)) (by positivity : (0:ℝ) ≤ 2 * S)]
  have hB : (1 - b) * (1 - u) ≤ 1 / 8 := by linarith [div_nonneg (abs_nonneg (x₁ - x₂)) (by positivity : (0:ℝ) ≤ 2 * S)]
  have h1u : 0 < 1 - u := by linarith
  have hden4 : 1 / 4 ≤ b * (1 - u) + a * u := by
    have hau : 0 ≤ a * u := (mul_pos ha0 hu0).le
    have hbu : 0 ≤ b * (1 - u) := (mul_pos hb0 h1u).le
    rcases le_or_gt a (1 / 2) with ha2 | ha2 <;> rcases le_or_gt b (1 / 2) with hb2 | hb2
    · have e1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - a by linarith) hu0.le
      have e2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - b by linarith) h1u.le
      linarith
    · have e1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - a by linarith) hu0.le
      have e2 := mul_le_mul_of_nonneg_right hb2.le h1u.le
      linarith
    · have e2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - b by linarith) h1u.le
      have e1 := mul_le_mul_of_nonneg_right ha2.le hu0.le
      linarith
    · have e1 := mul_le_mul_of_nonneg_right ha2.le hu0.le
      have e2 := mul_le_mul_of_nonneg_right hb2.le h1u.le
      linarith
  have hnum : |b - a| * u * (1 - u) ≤ (1 - a) * u + (1 - b) * (1 - u) := by
    have h1 : |b - a| ≤ (1 - a) + (1 - b) := by rw [abs_le]; constructor <;> linarith
    have hu' : 0 ≤ u * (1 - u) := (mul_pos hu0 h1u).le
    have e1 : (1 - a) * (u * (1 - u)) ≤ (1 - a) * u :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu0.le (by linarith)) (by linarith)
    have e2 : (1 - b) * (u * (1 - u)) ≤ (1 - b) * (1 - u) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h1u.le (by linarith)) (by linarith)
    calc |b - a| * u * (1 - u) = |b - a| * (u * (1 - u)) := by ring
      _ ≤ ((1 - a) + (1 - b)) * (u * (1 - u)) := mul_le_mul_of_nonneg_right h1 hu'
      _ ≤ (1 - a) * u + (1 - b) * (1 - u) := by linarith
  have hsum : (1 - a) * u + (1 - b) * (1 - u) ≤ δ / 16 := by linarith
  have hfin := mul_le_mul_of_nonneg_left hden4 hδ.le
  linarith

end IGBlueprint.Lib.StrongW
