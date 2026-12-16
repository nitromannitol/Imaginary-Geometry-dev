import IGBlueprint.Lib.StrongW

set_option autoImplicit false
noncomputable section

open Set Filter Topology

/-! # The drift bound for `D = S^{-α} L` (answer 021-strong, section 2)

`Wts l r` bundles admissible constants (`exists_wts`). For two solutions with mean width `S`,
relative gap `u`, `h = 1/(x₁x₂)`, `k = 1/(y₁y₂)`, `H = uh + (1-u)k`, and the absolute
differences `Lx = |Δx|`, `Ly = |Δy|`, `Lz = |Δz|₁`, the drift of
`D = S^{-α} (f(u) Lx + g(u) Ly + η Lz)` is
`gD = S^{-α} (f dLx + g dLy + η dLz + (f' Lx + g' Ly) du - α (dS/S) L)`
(no second-order term, since `D` is affine in `u` and the differences have finite variation).
`gen_le`: under the structural bounds of (1) and (3), with an error `K₀`, while the relative
separation is small, `gD ≤ K D`. `H_ge`: `H ≥ 4/S²`. -/

namespace IGBlueprint.Lib.StrongW

/-- Admissible constants for the weights. -/
structure Wts (l r : ℝ) where
  A : ℝ
  C : ℝ
  c : ℝ
  α : ℝ
  η : ℝ
  ε : ℝ
  δ : ℝ
  hA : 0 < A
  hC : 0 < C
  hc : 0 < c
  hcα : c < 2 * α
  hα1 : α < 1
  hη : 0 < η
  hε : 0 < ε
  hδ : 0 < δ
  hAC : A * C < (2 + l + c) * (2 + r + c)
  hwt : ∀ u ∈ Icc (0 : ℝ) 1, |l| * (gW l r A C c u + η) ≤ A * gW l r A C c u ∧
    |r| * (fW r c u + η) ≤ C * fW r c u
  hneg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ R : ℝ, |R - (1 - u)| ≤ δ →
    E1 l r A C c α u R ≤ -ε ∧ E2 l r A C c α u R ≤ -ε

theorem exists_wts {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : Nonempty (Wts l r) := by
  obtain ⟨A, C, c, α, η, hA, hC, hc, hcα, hα1, hη, hAC, hw⟩ := exists_weights hl hr
  have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg l) hA
  have hC0 : 0 < C := lt_of_le_of_lt (abs_nonneg r) hC
  obtain ⟨ε, δ, hε, hδ, hn⟩ := weights_neg hl hr hA0 hC0 hc hcα hAC.le
  exact ⟨⟨A, C, c, α, η, ε, δ, hA0, hC0, hc, hcα, hα1, hη, hε, hδ, hAC, hw, hn⟩⟩

theorem affine_le_max {a b u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : a + (b - a) * u ≤ max a b := by
  have h1 : a + (b - a) * u = (1 - u) * a + u * b := by ring
  rw [h1]
  have := le_max_left a b
  have := le_max_right a b
  nlinarith [hu.1, hu.2]

namespace Wts

variable {l r : ℝ} (w : Wts l r)

/-- The slope of `f`. -/
def f' : ℝ := (2 + r) / (2 + r + w.c) - 1
/-- The slope of `g`. -/
def g' : ℝ := w.C / (2 + r + w.c) - (2 + l) / w.A
/-- The weight `f`. -/
def f (u : ℝ) : ℝ := fW r w.c u
/-- The weight `g`. -/
def g (u : ℝ) : ℝ := gW l r w.A w.C w.c u

/-- `L = f(u) Lx + g(u) Ly + η Lz`. -/
def Lw (u Lx Ly Lz : ℝ) : ℝ := w.f u * Lx + w.g u * Ly + w.η * Lz

/-- The drift of `D`. -/
def gD (S u Lx Ly Lz dS du dLx dLy dLz : ℝ) : ℝ :=
  S ^ (-w.α) * (w.f u * dLx + w.g u * dLy + w.η * dLz + (w.f' * Lx + w.g' * Ly) * du -
    w.α * (dS / S) * w.Lw u Lx Ly Lz)

/-- `D = S^{-α} L`. -/
def D (S u Lx Ly Lz : ℝ) : ℝ := S ^ (-w.α) * w.Lw u Lx Ly Lz

theorem hβc (hr : -2 < r) : 0 < 2 + r + w.c := by linarith [w.hc]

/-- Lower bound for both weights. -/
def mw : ℝ := min (min 1 ((2 + r) / (2 + r + w.c))) (min ((2 + l) / w.A) (w.C / (2 + r + w.c)))

/-- Upper bound for both weights. -/
def Mw : ℝ := max 1 ((2 + r) / (2 + r + w.c)) + max ((2 + l) / w.A) (w.C / (2 + r + w.c))

theorem mw_pos (hl : -2 < l) (hr : -2 < r) : 0 < w.mw := by
  have hβc := w.hβc hr
  unfold mw
  refine lt_min (lt_min one_pos (div_pos (by linarith) hβc))
    (lt_min (div_pos (by linarith) w.hA) (div_pos w.hC hβc))

theorem mw_le_f {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : w.mw ≤ w.f u :=
  le_trans (min_le_left _ _) (fW_ge hu)

theorem mw_le_g {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : w.mw ≤ w.g u :=
  le_trans (min_le_right _ _) (gW_ge hu)

theorem f_le_Mw (hl : -2 < l) (hr : -2 < r) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    w.f u ≤ w.Mw := by
  have h1 : w.f u ≤ max 1 ((2 + r) / (2 + r + w.c)) := affine_le_max hu
  have h2 : 0 ≤ max ((2 + l) / w.A) (w.C / (2 + r + w.c)) :=
    le_trans (div_pos w.hC (w.hβc hr)).le (le_max_right _ _)
  unfold Mw; linarith

theorem g_le_Mw (hr : -2 < r) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : w.g u ≤ w.Mw := by
  have h1 : w.g u ≤ max ((2 + l) / w.A) (w.C / (2 + r + w.c)) := affine_le_max hu
  have h2 : 0 ≤ max 1 ((2 + r) / (2 + r + w.c)) := le_trans zero_le_one (le_max_left _ _)
  unfold Mw; linarith

/-- `-p f + A g` vanishes at `u = 0`. -/
theorem side_x (u : ℝ) : -(2 + l) * w.f u + w.A * w.g u =
    u * (-(2 + l) * ((2 + r) / (2 + r + w.c)) + w.A * (w.C / (2 + r + w.c))) := by
  have hA := w.hA.ne'
  unfold f g fW gW; field_simp; ring

/-- `C f - β g` vanishes at `u = 1`. -/
theorem side_y (hr : -2 < r) (u : ℝ) : w.C * w.f u - (2 + r) * w.g u =
    (1 - u) * (w.C - (2 + r) * ((2 + l) / w.A)) := by
  have hA := w.hA.ne'
  have hb := (w.hβc hr).ne'
  unfold f g fW gW; field_simp; ring

theorem E1_eq_w (u R : ℝ) : E1 l r w.A w.C w.c w.α u R =
    w.f' * J l r u R + (-(2 + l) * ((2 + r) / (2 + r + w.c)) + w.A * (w.C / (2 + r + w.c))) * R -
      2 * w.α * w.f u := rfl

theorem E2_eq_w (u R : ℝ) : E2 l r w.A w.C w.c w.α u R =
    w.g' * J l r u R + (w.C - (2 + r) * ((2 + l) / w.A)) * (1 - R) - 2 * w.α * w.g u := rfl

/-- **The drift bound.** -/
theorem gen_le (hl : -2 < l) (hr : -2 < r) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ S u h k Lx Ly Lz dS du dLx dLy dLz : ℝ, 0 < S → u ∈ Icc (0 : ℝ) 1 →
      0 ≤ h → 0 ≤ k → 0 ≤ Lx → 0 ≤ Ly → 0 ≤ Lz →
      4 / S ^ 2 ≤ u * h + (1 - u) * k →
      |u * h / (u * h + (1 - u) * k) - (1 - u)| ≤ w.δ →
      dLx ≤ -(2 + l) * h * Lx + |r| * k * Ly + K₀ * (Lx + Ly + Lz) →
      dLy ≤ |l| * h * Lx - (2 + r) * k * Ly + K₀ * (Lx + Ly + Lz) →
      dLz ≤ |l| * h * Lx + |r| * k * Ly + K₀ * (Lx + Ly + Lz) →
      |dS - 2 * S * (u * h + (1 - u) * k)| ≤ K₀ →
      |du - (u * h + (1 - u) * k) * J l r u (u * h / (u * h + (1 - u) * k))| ≤ K₀ / S →
      w.gD S u Lx Ly Lz dS du dLx dLy dLz ≤ K * w.D S u Lx Ly Lz := by
  have hm := w.mw_pos hl hr
  have hMw0 : 0 < w.Mw := lt_of_lt_of_le hm (le_trans (w.mw_le_f (u := 0) (by simp))
    (w.f_le_Mw hl hr (by simp)))
  have hα0 : 0 < w.α := by linarith [w.hc, w.hcα]
  set m' := min w.mw w.η with hm'd
  have hm' : 0 < m' := lt_min hm w.hη
  set ε' := min (w.ε / w.Mw) (2 * w.α) with hε'
  have hε'0 : 0 < ε' := lt_min (div_pos w.hε hMw0) (by linarith)
  set K₁ := K₀ * (2 * w.Mw + w.η) / m' with hK₁d
  set K₃ := K₀ * (|w.f'| + |w.g'|) / m' with hK₃d
  set K₂ := K₃ + w.α * K₀ with hK₂d
  have hK₁ : 0 ≤ K₁ := div_nonneg (mul_nonneg hK₀ (by linarith [w.hη])) hm'.le
  have hK₃ : 0 ≤ K₃ := div_nonneg (mul_nonneg hK₀ (by positivity)) hm'.le
  have hK₂ : 0 ≤ K₂ := add_nonneg hK₃ (mul_nonneg hα0.le hK₀)
  refine ⟨K₁ + K₂ ^ 2 / (16 * ε'), add_nonneg hK₁ (by positivity), ?_⟩
  intro S u h k Lx Ly Lz dS du dLx dLy dLz hS hu hh hk hLx hLy hLz hH hR hdx hdy hdz hdS hdu
  set H := u * h + (1 - u) * k with hHd
  set R := u * h / H with hRd
  set t := S⁻¹ with htd
  have ht0 : 0 < t := inv_pos.2 hS
  have hst : S * t = 1 := mul_inv_cancel₀ hS.ne'
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hf0 : 0 ≤ w.f u := le_trans hm.le (w.mw_le_f hu)
  have hg0 : 0 ≤ w.g u := le_trans hm.le (w.mw_le_g hu)
  have hfM := w.f_le_Mw hl hr hu
  have hgM := w.g_le_Mw hr hu
  set Lsum := w.Lw u Lx Ly Lz with hLsum
  have hLsd : Lsum = w.f u * Lx + w.g u * Ly + w.η * Lz := rfl
  have hLs0 : 0 ≤ Lsum := by
    rw [hLsd]
    exact add_nonneg (add_nonneg (mul_nonneg hf0 hLx) (mul_nonneg hg0 hLy))
      (mul_nonneg w.hη.le hLz)
  set Sg := Lx + Ly + Lz with hSgd
  have hLs : m' * Sg ≤ Lsum := by
    have h1 := mul_le_mul_of_nonneg_right (le_trans (min_le_left _ _) (w.mw_le_f hu) :
      m' ≤ w.f u) hLx
    have h2 := mul_le_mul_of_nonneg_right (le_trans (min_le_left _ _) (w.mw_le_g hu) :
      m' ≤ w.g u) hLy
    have h3 := mul_le_mul_of_nonneg_right (min_le_right _ _ : m' ≤ w.η) hLz
    rw [hLsd, hSgd]; linarith
  have hSgle : Sg ≤ Lsum / m' := by rw [le_div_iff₀ hm']; linarith
  -- identities for `R`
  have e_hu : u * h = H * R := by rw [hRd]; field_simp
  have e_k : (1 - u) * k = H * (1 - R) := by
    rw [mul_sub, mul_one, ← e_hu, hHd]; ring
  obtain ⟨hwx, hwy⟩ := w.hwt u hu
  obtain ⟨hE1, hE2⟩ := w.hneg u hu R hR
  rw [w.E1_eq_w] at hE1
  rw [w.E2_eq_w] at hE2
  set cx := -(2 + l) * ((2 + r) / (2 + r + w.c)) + w.A * (w.C / (2 + r + w.c)) with hcx
  set cy := w.C - (2 + r) * ((2 + l) / w.A) with hcy
  set JJ := J l r u R with hJJ
  -- the singular parts
  have Sx : h * Lx * (-(2 + l) * w.f u + |l| * (w.g u + w.η)) ≤ H * R * cx * Lx := by
    calc h * Lx * (-(2 + l) * w.f u + |l| * (w.g u + w.η))
        ≤ h * Lx * (-(2 + l) * w.f u + w.A * w.g u) :=
          mul_le_mul_of_nonneg_left (by unfold f g; linarith) (mul_nonneg hh hLx)
      _ = H * R * cx * Lx := by
          rw [w.side_x u, show h * Lx * (u * cx) = (u * h) * cx * Lx by ring, e_hu]
  have Sy : k * Ly * (|r| * (w.f u + w.η) - (2 + r) * w.g u) ≤ H * (1 - R) * cy * Ly := by
    calc k * Ly * (|r| * (w.f u + w.η) - (2 + r) * w.g u)
        ≤ k * Ly * (w.C * w.f u - (2 + r) * w.g u) :=
          mul_le_mul_of_nonneg_left (by unfold f; linarith) (mul_nonneg hk hLy)
      _ = H * (1 - R) * cy * Ly := by
          rw [w.side_y hr u, show k * Ly * ((1 - u) * cy) = ((1 - u) * k) * cy * Ly by ring, e_k]
  have F1 := mul_le_mul_of_nonneg_left hdx hf0
  have F2 := mul_le_mul_of_nonneg_left hdy hg0
  have F3 := mul_le_mul_of_nonneg_left hdz w.hη.le
  have F4 : (w.f' * Lx + w.g' * Ly) * du ≤
      (w.f' * Lx + w.g' * Ly) * (H * JJ) + (|w.f'| * Lx + |w.g'| * Ly) * (K₀ * t) := by
    have hdu' : |du - H * JJ| ≤ K₀ * t := by rw [← div_eq_mul_inv]; exact hdu
    have h1 : (w.f' * Lx + w.g' * Ly) * (du - H * JJ) ≤
        (|w.f'| * Lx + |w.g'| * Ly) * (K₀ * t) := by
      calc (w.f' * Lx + w.g' * Ly) * (du - H * JJ)
          ≤ |(w.f' * Lx + w.g' * Ly) * (du - H * JJ)| := le_abs_self _
        _ = |w.f' * Lx + w.g' * Ly| * |du - H * JJ| := abs_mul _ _
        _ ≤ (|w.f'| * Lx + |w.g'| * Ly) * (K₀ * t) := by
          apply mul_le_mul _ hdu' (abs_nonneg _) (by positivity)
          calc |w.f' * Lx + w.g' * Ly| ≤ |w.f' * Lx| + |w.g' * Ly| := abs_add_le _ _
            _ = |w.f'| * Lx + |w.g'| * Ly := by
              rw [abs_mul, abs_mul, abs_of_nonneg hLx, abs_of_nonneg hLy]
    linarith
  have F5 : -w.α * (dS * t) * Lsum ≤ -2 * w.α * H * Lsum + w.α * K₀ * t * Lsum := by
    have e : -w.α * (dS * t) * Lsum =
        -2 * w.α * H * Lsum - w.α * (dS - 2 * S * H) * t * Lsum := by
      linear_combination (-2 * w.α * H * Lsum) * hst
    have h1 : -(dS - 2 * S * H) ≤ K₀ := by linarith [neg_abs_le (dS - 2 * S * H)]
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (mul_nonneg hα0.le ht0.le) hLs0 : 0 ≤ w.α * t * Lsum)
    rw [e]; linear_combination h2
  have F7 := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hH0.le hLx)
  have F8 := mul_le_mul_of_nonneg_left hE2 (mul_nonneg hH0.le hLy)
  have F9 : ε' * H * Lsum ≤ w.ε * H * (Lx + Ly) + 2 * w.α * w.η * H * Lz := by
    have a1 : ε' * w.f u ≤ w.ε := by
      calc ε' * w.f u ≤ (w.ε / w.Mw) * w.Mw :=
            mul_le_mul (min_le_left _ _) hfM hf0 (div_pos w.hε hMw0).le
        _ = w.ε := div_mul_cancel₀ _ hMw0.ne'
    have a2 : ε' * w.g u ≤ w.ε := by
      calc ε' * w.g u ≤ (w.ε / w.Mw) * w.Mw :=
            mul_le_mul (min_le_left _ _) hgM hg0 (div_pos w.hε hMw0).le
        _ = w.ε := div_mul_cancel₀ _ hMw0.ne'
    have a3 : ε' * w.η ≤ 2 * w.α * w.η :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) w.hη.le
    have b1 := mul_le_mul_of_nonneg_right a1 (mul_nonneg hH0.le hLx)
    have b2 := mul_le_mul_of_nonneg_right a2 (mul_nonneg hH0.le hLy)
    have b3 := mul_le_mul_of_nonneg_right a3 (mul_nonneg hH0.le hLz)
    rw [hLsd]; linarith
  have hSg0 : 0 ≤ Sg := add_nonneg (add_nonneg hLx hLy) hLz
  have F10 : K₀ * Sg * (w.f u + w.g u + w.η) ≤ K₁ * Lsum := by
    have a1 : K₀ * Sg * (w.f u + w.g u + w.η) ≤ K₀ * Sg * (2 * w.Mw + w.η) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK₀ hSg0)
    have a2 : K₀ * (2 * w.Mw + w.η) * Sg ≤ K₀ * (2 * w.Mw + w.η) * (Lsum / m') :=
      mul_le_mul_of_nonneg_left hSgle (mul_nonneg hK₀ (by linarith [w.hη]))
    have a3 : K₀ * (2 * w.Mw + w.η) * (Lsum / m') = K₁ * Lsum := by
      rw [hK₁d]; field_simp
    linarith
  have F11 : (|w.f'| * Lx + |w.g'| * Ly) * (K₀ * t) ≤ K₃ * t * Lsum := by
    have a1 : |w.f'| * Lx + |w.g'| * Ly ≤ (|w.f'| + |w.g'|) * Sg := by
      have p1 := mul_nonneg (abs_nonneg w.f') (add_nonneg hLy hLz)
      have p2 := mul_nonneg (abs_nonneg w.g') (add_nonneg hLx hLz)
      rw [hSgd]; linarith
    have a2 : (|w.f'| + |w.g'|) * Sg ≤ (|w.f'| + |w.g'|) * (Lsum / m') :=
      mul_le_mul_of_nonneg_left hSgle (by positivity)
    have a3 : (|w.f'| * Lx + |w.g'| * Ly) * (K₀ * t) ≤
        (|w.f'| + |w.g'|) * (Lsum / m') * (K₀ * t) :=
      mul_le_mul_of_nonneg_right (le_trans a1 a2) (mul_nonneg hK₀ ht0.le)
    have a4 : (|w.f'| + |w.g'|) * (Lsum / m') * (K₀ * t) = K₃ * t * Lsum := by
      rw [hK₃d]; field_simp
    linarith
  have F12 : 4 * ε' * t ^ 2 * Lsum ≤ ε' * H * Lsum := by
    have : 4 * t ^ 2 ≤ H := by
      have e : 4 / S ^ 2 = 4 * t ^ 2 := by rw [htd, inv_pow, div_eq_mul_inv]
      rw [← e]; exact hH
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hε'0.le hLs0)
    linarith
  have F13 : (K₂ * t - 4 * ε' * t ^ 2) * Lsum ≤ K₂ ^ 2 / (16 * ε') * Lsum := by
    apply mul_le_mul_of_nonneg_right _ hLs0
    rw [le_div_iff₀ (by linarith)]
    linarith [sq_nonneg (K₂ - 8 * ε' * t)]
  have eK2 : K₂ * t * Lsum = K₃ * t * Lsum + w.α * K₀ * t * Lsum := by rw [hK₂d]; ring
  -- assemble
  have hinner : w.f u * dLx + w.g u * dLy + w.η * dLz + (w.f' * Lx + w.g' * Ly) * du -
      w.α * (dS / S) * Lsum ≤ (K₁ + K₂ ^ 2 / (16 * ε')) * Lsum := by
    rw [div_eq_mul_inv dS S, ← htd]
    have e5 : -(w.α * (dS * t) * Lsum) = -w.α * (dS * t) * Lsum := by ring
    have key : w.f u * dLx + w.g u * dLy + w.η * dLz + (w.f' * Lx + w.g' * Ly) * du -
        w.α * (dS * t) * Lsum ≤
        h * Lx * (-(2 + l) * w.f u + |l| * (w.g u + w.η)) +
        k * Ly * (|r| * (w.f u + w.η) - (2 + r) * w.g u) +
        K₀ * Sg * (w.f u + w.g u + w.η) +
        (w.f' * Lx + w.g' * Ly) * (H * JJ) + (|w.f'| * Lx + |w.g'| * Ly) * (K₀ * t) +
        (-2 * w.α * H * Lsum + w.α * K₀ * t * Lsum) := by
      have E : w.f u * (-(2 + l) * h * Lx + |r| * k * Ly + K₀ * (Lx + Ly + Lz)) +
          w.g u * (|l| * h * Lx - (2 + r) * k * Ly + K₀ * (Lx + Ly + Lz)) +
          w.η * (|l| * h * Lx + |r| * k * Ly + K₀ * (Lx + Ly + Lz)) =
          h * Lx * (-(2 + l) * w.f u + |l| * (w.g u + w.η)) +
          k * Ly * (|r| * (w.f u + w.η) - (2 + r) * w.g u) +
          K₀ * Sg * (w.f u + w.g u + w.η) := by rw [hSgd]; ring
      linarith
    have sing : H * R * cx * Lx + H * (1 - R) * cy * Ly + (w.f' * Lx + w.g' * Ly) * (H * JJ) -
        2 * w.α * H * Lsum = H * Lx * (w.f' * JJ + cx * R - 2 * w.α * w.f u) +
          H * Ly * (w.g' * JJ + cy * (1 - R) - 2 * w.α * w.g u) - 2 * w.α * w.η * H * Lz := by
      rw [hLsd]; ring
    linarith
  -- conclude
  unfold gD D
  rw [show (K₁ + K₂ ^ 2 / (16 * ε')) * (S ^ (-w.α) * w.Lw u Lx Ly Lz) =
    S ^ (-w.α) * ((K₁ + K₂ ^ 2 / (16 * ε')) * Lsum) by rw [hLsum]; ring]
  exact mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hS.le _)

/-- **`H ≥ 4/S²`.** -/
theorem H_ge {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    4 / ((x₁ + x₂) / 2 + (y₁ + y₂) / 2) ^ 2 ≤
      ((x₁ + x₂) / 2 / ((x₁ + x₂) / 2 + (y₁ + y₂) / 2)) * (1 / (x₁ * x₂)) +
        (1 - (x₁ + x₂) / 2 / ((x₁ + x₂) / 2 + (y₁ + y₂) / 2)) * (1 / (y₁ * y₂)) := by
  set X := (x₁ + x₂) / 2 with hXd
  set Y := (y₁ + y₂) / 2 with hYd
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have hS : 0 < X + Y := by positivity
  have hxx : x₁ * x₂ ≤ X ^ 2 := by rw [hXd]; nlinarith [sq_nonneg (x₁ - x₂)]
  have hyy : y₁ * y₂ ≤ Y ^ 2 := by rw [hYd]; nlinarith [sq_nonneg (y₁ - y₂)]
  have h1u : 1 - X / (X + Y) = Y / (X + Y) := by field_simp; ring
  rw [h1u]
  have a1 : X / (X + Y) * (1 / X ^ 2) ≤ X / (X + Y) * (1 / (x₁ * x₂)) :=
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hxx) (by positivity)
  have a2 : Y / (X + Y) * (1 / Y ^ 2) ≤ Y / (X + Y) * (1 / (y₁ * y₂)) :=
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hyy) (by positivity)
  have a3 : 4 / (X + Y) ^ 2 ≤ X / (X + Y) * (1 / X ^ 2) + Y / (X + Y) * (1 / Y ^ 2) := by
    have e : X / (X + Y) * (1 / X ^ 2) + Y / (X + Y) * (1 / Y ^ 2) = 1 / (X * (X + Y)) +
        1 / (Y * (X + Y)) := by field_simp
    have e2 : 1 / (X * (X + Y)) + 1 / (Y * (X + Y)) = 1 / (X * Y) := by field_simp; ring
    rw [e, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (X - Y), mul_pos hX hY]
  linarith

end Wts

end IGBlueprint.Lib.StrongW
