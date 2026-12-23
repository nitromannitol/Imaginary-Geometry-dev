import IGBlueprint.Lib.ExtMillerWuPow

/-!
# Miller–Wu, boundary dimension: the drifts of the four supermartingales
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The one-point martingale `g'^α (g - W)^{-β} (g - V)^{β - α}`. -/
def MM (κ ρ : ℝ) (w T : ℝ → ℝ) (δ x s : ℝ) : ℝ :=
  gp w δ x s ^ al κ ρ * fl w δ x s ^ (-be κ ρ) * cc w T δ x s ^ (be κ ρ - al κ ρ)

/-- The angle `(g - V)/(g - W)`. -/
def ps (w T : ℝ → ℝ) (δ x s : ℝ) : ℝ := cc w T δ x s / fl w δ x s

section det

variable {w T V : ℝ → ℝ} {δ x y t s κ ρ : ℝ}

theorem MM_pos (κ ρ : ℝ) (w T : ℝ → ℝ) (hδ : 0 < δ) (hx : 0 < x) (s : ℝ) :
    0 < MM κ ρ w T δ x s :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (gp_pos _ _ _ _) _)
    (Real.rpow_pos_of_pos (fl_pos w hδ _ _) _)) (Real.rpow_pos_of_pos (cc_pos _ _ _ _ hx) _)

theorem ps_pos (w T : ℝ → ℝ) (hδ : 0 < δ) (hx : 0 < x) (s : ℝ) : 0 < ps w T δ x s :=
  div_pos (cc_pos _ _ _ _ hx) (fl_pos w hδ _ _)

theorem Reg.ps_le (hp : Pth w T V) (hδ : 0 < δ) (h : Reg w δ x t)
    (hs : s ∈ Icc 0 t) : ps w T δ x s ≤ 1 := by
  rw [ps, div_le_one (fl_pos w hδ _ _), h.cc_eq hp hδ hs]
  linarith [hp.Tnn s]

theorem MM_eq (κ ρ : ℝ) (w T : ℝ → ℝ) (hδ : 0 < δ) (hx : 0 < x) (s : ℝ) :
    MM κ ρ w T δ x s = qq w T δ x s ^ al κ ρ * ps w T δ x s ^ be κ ρ := by
  have h1 := cc_pos w T δ s hx
  have h2 := fl_pos w hδ x s
  rw [MM, qq, ps, Real.div_rpow (gp_pos _ _ _ _).le h1.le, Real.div_rpow h1.le h2.le,
    Real.rpow_neg h2.le, Real.rpow_sub h1]
  have := (Real.rpow_pos_of_pos h1 (al κ ρ)).ne'
  field_simp

theorem Pth.UU_mX (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (hs : 0 ≤ s) :
    UU (mX κ ρ) w T δ x y s = MM κ ρ w T δ x s := by
  rw [hp.UU_eq hδ _ hx hxy hs]
  simp only [mX, Real.rpow_zero, mul_one, MM]

theorem Pth.UU_mY (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (hs : 0 ≤ s) :
    UU (mY κ ρ) w T δ x y s = MM κ ρ w T δ y s := by
  rw [hp.UU_eq hδ _ hx hxy hs]
  simp only [mY, Real.rpow_zero, mul_one, one_mul, MM]

theorem dU_mX (hκ : 0 < κ) (hδ : 0 < δ) (hT : 0 < T s) : dU κ ρ (mX κ ρ) w T δ x y s = 0 := by
  have h := KK_X (κ := κ) (ρ := ρ) (a := 0) (p := 0) (q := 0) (e₃ := 0) hκ hT (fl_pos w hδ x s)
    (fl_pos w hδ y s)
  have e : mX κ ρ + ⟨0, 0, 0, 0, 0, 0, 0⟩ = mX κ ρ := by simp [mX, Ex.add_def]
  rw [e] at h
  rw [dU, h]
  simp

theorem Pth.split (hp : Pth w T V) (hδ : 0 < δ) (κ ρ : ℝ) (e f g : Ex) (hs : 0 ≤ s) (h : e = f + g) :
    dU κ ρ e w T δ x y s = UU f w T δ x y s * UU g w T δ x y s *
      KK κ ρ e (T s) (fl w δ x s) (fl w δ y s) := by
  rw [dU, h, hp.UU_add hδ f g x y hs]

/-- Drift of the angle function. -/
theorem Reg.dr_angle (hp : Pth w T V) (hδ : 0 < δ) (hκ : 0 < κ) (hx : 0 < x) (hxy : x < y)
    (h : Reg w δ x t) (hs : s ∈ Icc 0 t) (hT : 0 < T s) {p L : ℝ}
    (hL : ∀ w : ℝ, 0 < w → (w / (1 + w)) ^ (-p) *
      ((2 + (ρ + 2) * p) * w - p * (ρ + 4 - κ / 2) + κ * p ^ 2 / 2) - L * (2 * w) ≤ 0) :
    dU κ ρ (mX κ ρ + ⟨1, 0, p, -1 - p, 0, 0, 0⟩) w T δ x y s
      - L * dU κ ρ (mX κ ρ + ⟨1, 0, 0, -1, 0, 0, 0⟩) w T δ x y s ≤ 0 := by
  obtain ⟨-, h2, h3, -, -, h6⟩ := h.state hp hδ hx hxy hs hT
  have hb := fl_pos w hδ x s
  have hA := fl_pos w hδ y s
  rw [hp.split hδ κ ρ _ (mX κ ρ + ⟨1, 0, 0, -1, 0, 0, 0⟩) ⟨0, 0, p, -p, 0, 0, 0⟩ hs.1 (by
    simp only [Ex.add_def, mX, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring),
    dU, KK_X hκ hT hb hA, KK_X hκ hT hb hA, Reg.UU_psi hp hδ hx hxy hs.1, h3]
  have hU := UU_pos (mX κ ρ + ⟨1, 0, 0, -1, 0, 0, 0⟩) w T δ x y s
  have hb2 : 0 < (fl w δ x s ^ 2)⁻¹ := by positivity
  have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hU hb2).le (hL _ h6)
  refine le_of_eq_of_le ?_ this
  ring

/-- Drift of the separation function. -/
theorem Reg.dr_sep (hp : Pth w T V) (hδ : 0 < δ) (hκ : 0 < κ) (hx : 0 < x) (hxy : x < y)
    (h : Reg w δ x t) (hs : s ∈ Icc 0 t) (hT : 0 < T s) {q r η L : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hL : ∀ φ w X : ℝ, φ ≤ 1 → φ ≤ X → 0 ≤ φ → 0 ≤ w →
      2 * η * φ + X * ((-(q * ((ρ + 4 - κ / 2) + 2)) + κ * q ^ 2 / 2 + ρ * q * w + 2 * (q + η) * φ) +
        L * (w / (1 + w)) ^ r * (-(2 * r) - (q - r) * ((ρ + 4 - κ / 2) + 2)
          + κ * (q - r) ^ 2 / 2 + (ρ * (q - r) - 2 * r) * w + 2 * (q + η) * φ)) ≤ 0) :
    dU κ ρ (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) w T δ x y s
      + dU κ ρ (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩) w T δ x y s
      + L * dU κ ρ (mX κ ρ + ⟨0, 0, q - r, r, 0, 0, -q - η⟩) w T δ x y s ≤ 0 := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := h.state hp hδ hx hxy hs hT
  have hb := fl_pos w hδ x s
  have hA := fl_pos w hδ y s
  have hX := h.phi_le_bD hp.wc hδ hxy hs hq hq1
  have hY : UU ⟨0, 0, -r, r, 0, 0, 0⟩ w T δ x y s = (cc w T δ x s / fl w δ x s) ^ r := by
    have := Reg.UU_psi hp hδ hx hxy hs.1 (-r)
    rwa [neg_neg] at this
  have e1 : dU κ ρ (mX κ ρ + ⟨0, 0, q - r, r, 0, 0, -q - η⟩) w T δ x y s =
      UU (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) w T δ x y s *
      (UU ⟨0, 0, q, 0, 0, 0, -q⟩ w T δ x y s * UU ⟨0, 0, -r, r, 0, 0, 0⟩ w T δ x y s) *
        KK κ ρ (mX κ ρ + ⟨0, 0, q - r, r, 0, 0, -q - η⟩) (T s) (fl w δ x s) (fl w δ y s) := by
    rw [← hp.UU_add hδ _ _ x y hs.1, hp.split hδ κ ρ _ (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩)
      (⟨0, 0, q, 0, 0, 0, -q⟩ + ⟨0, 0, -r, r, 0, 0, 0⟩) hs.1]
    simp only [Ex.add_def, mX, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  rw [e1, hp.split hδ κ ρ (mX κ ρ + ⟨0, 0, q, 0, 0, 0, -q - η⟩) (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩)
    ⟨0, 0, q, 0, 0, 0, -q⟩ hs.1 (by
    simp only [Ex.add_def, mX, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring),
    dU, KK_X hκ hT hb hA, KK_X hκ hT hb hA, KK_X hκ hT hb hA, Reg.UU_bD hp hδ hx hxy hs.1, hY, h3]
  have hU := UU_pos (mX κ ρ + ⟨0, 0, 0, 0, 0, 0, -η⟩) w T δ x y s
  have hb2 : 0 < (fl w δ x s ^ 2)⁻¹ := by positivity
  have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hU hb2).le (hL _ _ _ h4 hX h5 h6.le)
  refine le_of_eq_of_le ?_ this
  ring

/-- Drift of the swallowing function. -/
theorem Reg.dr_eat (hp : Pth w T V) (hδ : 0 < δ) (hκ : 0 < κ) (hx : 0 < x) (hxy : x < y)
    (h : Reg w δ x t) (hs : s ∈ Icc 0 t) (hT : 0 < T s) {p r η L : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hL : ∀ φ w X : ℝ, φ ≤ 1 → φ ≤ X → 0 ≤ φ → 0 ≤ w →
      2 * η * φ * (1 + w) - 2 * η * φ ^ 2 + X * ((p * ((ρ + 4 - κ / 2) - 2) + κ * p ^ 2 / 2
          + ρ * p * w - 2 * (ρ + 4 - κ / 2) * p * φ + 2 * p * φ
          + (2 * η * φ * (1 + w) - 2 * η * φ ^ 2)) +
        L * (w / (1 + w)) ^ r * ((p - r) * ((ρ + 4 - κ / 2) - 2) - 2 * r
          + κ * (p - r) ^ 2 / 2 + (ρ * (p - r) - 2 * r) * w
          - 2 * (ρ + 4 - κ / 2) * (p - r) * φ + 2 * p * φ
          + (2 * η * φ * (1 + w) - 2 * η * φ ^ 2))) ≤ 0) :
    dU κ ρ (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩) w T δ x y s
      + dU κ ρ (mY κ ρ + ⟨0, η, p, 0, 0, -η, -p⟩) w T δ x y s
      + L * dU κ ρ (mY κ ρ + ⟨0, η, p - r, r, 0, -η, -p⟩) w T δ x y s ≤ 0 := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := h.state hp hδ hx hxy hs hT
  have hb := fl_pos w hδ x s
  have hA := fl_pos w hδ y s
  have hX := h.phi_le_bD hp.wc hδ hxy hs hp0 hp1
  have hY : UU ⟨0, 0, -r, r, 0, 0, 0⟩ w T δ x y s = (cc w T δ x s / fl w δ x s) ^ r := by
    have := Reg.UU_psi hp hδ hx hxy hs.1 (-r)
    rwa [neg_neg] at this
  have e1 : dU κ ρ (mY κ ρ + ⟨0, η, p - r, r, 0, -η, -p⟩) w T δ x y s =
      UU (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩) w T δ x y s *
      (UU ⟨0, 0, p, 0, 0, 0, -p⟩ w T δ x y s * UU ⟨0, 0, -r, r, 0, 0, 0⟩ w T δ x y s) *
        KK κ ρ (mY κ ρ + ⟨0, η, p - r, r, 0, -η, -p⟩) (T s) (fl w δ x s) (fl w δ y s) := by
    rw [← hp.UU_add hδ _ _ x y hs.1, hp.split hδ κ ρ _ (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩)
      (⟨0, 0, p, 0, 0, 0, -p⟩ + ⟨0, 0, -r, r, 0, 0, 0⟩) hs.1]
    simp only [Ex.add_def, mY, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  rw [e1, hp.split hδ κ ρ (mY κ ρ + ⟨0, η, p, 0, 0, -η, -p⟩) (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩)
    ⟨0, 0, p, 0, 0, 0, -p⟩ hs.1 (by
    simp only [Ex.add_def, mY, Ex.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring),
    dU, KK_Y hκ hT hb hA, KK_Y hκ hT hb hA, KK_Y hκ hT hb hA, Reg.UU_bD hp hδ hx hxy hs.1, hY, h3]
  have hU := UU_pos (mY κ ρ + ⟨0, η, 0, 0, 0, -η, 0⟩) w T δ x y s
  have hb2 : 0 < (fl w δ x s ^ 2)⁻¹ := by positivity
  have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hU hb2).le (hL _ _ _ h4 hX h5 h6.le)
  refine le_of_eq_of_le ?_ this
  ring

/-- Drift of a negative power of `g - V`. -/
theorem Reg.dr_neg (hp : Pth w T V) (hδ : 0 < δ) (hκ : 0 < κ) (hx : 0 < x) (hxy : x < y)
    (h : Reg w δ x t) (hs : s ∈ Icc 0 t) (hT : 0 < T s) {p η a : ℝ} (hp0 : 0 < p)
    (hpκ : κ * p ≤ ρ + 4 - κ / 2) (hη : 4 * η ≤ p * (ρ + 4 - κ / 2))
    (ha : 2 * η + (ρ + 2) * p ≤ 2 * a) :
    dU κ ρ (mX κ ρ + ⟨-a, 0, p, -η + a - p, 0, 0, 0⟩) w T δ x y s ≤ 0 := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := h.state hp hδ hx hxy hs hT
  have hb := fl_pos w hδ x s
  have hA := fl_pos w hδ y s
  rw [dU, KK_X hκ hT hb hA]
  refine mul_nonpos_of_nonneg_of_nonpos (UU_pos _ _ _ _ _ _ _).le
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
  set u := (fl w δ x s - T s) / T s
  have k1 : (2 * η + (ρ + 2) * p - 2 * a) * u ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) h6.le
  have k2 := mul_le_mul_of_nonneg_left hpκ hp0.le
  linarith

end det

end IGBlueprint.Lib.ExtMillerWu
