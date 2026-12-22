import IGBlueprint.Lib.ExtMillerWuReach

/-!
# Miller–Wu, intersection dimension: two points, a pointwise bound

Under the one-point martingale of `x`, the derivative ratio at `x + D` has moments of the order
expected at distance `D`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The exponent of the derivative at the second point. -/
def ga (κ ρ : ℝ) : ℝ := (ρ + 4 - κ / 2) * (ρ + 6 - κ) / κ

/-- The second factor of the two-point martingale. -/
def eN (κ ρ : ℝ) : Ex :=
  ⟨0, ga κ ρ, 0, 0, be κ ρ, ρ * be κ ρ / 2, -((ρ + 4 - κ / 2) * be κ ρ)⟩

theorem KK_near {κ ρ τ b A : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hb : 0 < b) (hA : 0 < A) :
    KK κ ρ (mX κ ρ + eN κ ρ) τ b A = 0 := by
  simp only [KK, mX, eN, Ex.add_def, al, be, ga]
  field_simp
  ring

theorem eN_sum {κ ρ : ℝ} (hκ : 0 < κ) :
    ga κ ρ + be κ ρ + ρ * be κ ρ / 2 + -((ρ + 4 - κ / 2) * be κ ρ) = 0 := by
  simp only [ga, be]; field_simp; ring

theorem al_le_ga {κ ρ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hn : 0 < ρ + 4 - κ / 2) :
    al κ ρ ≤ ga κ ρ := by
  rw [al, ga]
  refine div_le_div_of_nonneg_right ?_ hκ.le
  nlinarith

section det

variable {w T V : ℝ → ℝ} {δ x D t s κ ρ : ℝ}

theorem Pth.UU_eN (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hD : 0 < D) (hs : 0 ≤ s) :
    UU (eN κ ρ) w T δ x (x + D) s = gp w δ (x + D) s ^ ga κ ρ * fl w δ (x + D) s ^ be κ ρ *
      cc w T δ (x + D) s ^ (ρ * be κ ρ / 2) *
      dd w δ x (x + D) s ^ (-((ρ + 4 - κ / 2) * be κ ρ)) := by
  rw [hp.UU_eq hδ _ hx (by linarith) hs]
  simp only [eN, Real.rpow_zero, one_mul, mul_one]

/-- The second factor dominates the power of the derivative ratio. -/
theorem Reg.le_eN (hp : Pth w T V) (hδ : 0 < δ) (hκ : 0 < κ) (hn : 0 < ρ + 4 - κ / 2) (hx : 0 < x)
    (hD : 0 < D) (h : Reg w δ x t) (hs : s ∈ Icc 0 t) :
    qq w T δ (x + D) s ^ ga κ ρ ≤ UU (eN κ ρ) w T δ x (x + D) s := by
  have hxy : x < x + D := by linarith
  have hy := hx.trans hxy
  have hr := h.up hp.wc hδ hxy.le
  have d := dd_pos w δ s hxy
  have c := cc_pos w T δ s hy
  have f := fl_pos w hδ (x + D) s
  have g := gp_pos w δ (x + D) s
  have e1 := h.cc_eq hp hδ hs
  have e2 := hr.cc_eq hp hδ hs
  have e3 := h.dd_eq hp.wc hδ hxy.le hs
  have c0 := cc_pos w T δ s hx
  have hT := hp.Tnn s
  have hbe := be_pos hκ hn
  rw [hp.UU_eN hδ hx hD hs.1, qq, Real.div_rpow g.le c.le]
  have hsum := eN_sum (κ := κ) (ρ := ρ) hκ
  set m := (ρ + 4 - κ / 2) * be κ ρ with hm
  have hm0 : 0 < m := mul_pos hn hbe
  have k1 : 1 ≤ (fl w δ (x + D) s / cc w T δ (x + D) s) ^ be κ ρ :=
    Real.one_le_rpow ((one_le_div c).2 (by linarith)) hbe.le
  have k2 : 1 ≤ (cc w T δ (x + D) s / dd w δ x (x + D) s) ^ m :=
    Real.one_le_rpow ((one_le_div d).2 (by linarith)) hm0.le
  have k3 := one_le_mul_of_one_le_of_one_le k1 k2
  have hG := Real.rpow_pos_of_pos g (ga κ ρ)
  have hC := Real.rpow_pos_of_pos c (ga κ ρ)
  have k4 := mul_le_mul_of_nonneg_left k3 (div_pos hG hC).le
  rw [mul_one] at k4
  refine k4.trans (le_of_eq ?_)
  rw [Real.div_rpow f.le c.le, Real.div_rpow c.le d.le, Real.rpow_neg d.le]
  have hB := Real.rpow_pos_of_pos c (be κ ρ)
  have hE := Real.rpow_pos_of_pos d m
  have : cc w T δ (x + D) s ^ (ρ * be κ ρ / 2) = cc w T δ (x + D) s ^ m /
      (cc w T δ (x + D) s ^ ga κ ρ * cc w T δ (x + D) s ^ be κ ρ) := by
    rw [eq_div_iff (mul_pos hC hB).ne', ← Real.rpow_add c, ← Real.rpow_add c]
    congr 1; linarith
  rw [this]
  field_simp

/-- The derivative against the distance, before the point `x` is approached at scale `D`. -/
theorem Reg.gp_near (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hD : 0 < D) (h : Reg w δ x t)
    (hs : s ∈ Icc 0 t) (hq : qq w T δ x s ≤ 1 / (8 * D)) :
    gp w δ (x + D) s ≤ 3 / D * dd w δ x (x + D) s := by
  have hxy : x < x + D := by linarith
  have hyz : x + D < x + 2 * D := by linarith
  have hr := h.up hp.wc hδ hxy.le
  have h1 := (h.at_left hp hδ hx hs hD hq).1
  have h2 := hr.le_dd hp.wc hδ hyz hs
  have e1 := h.dd_eq hp.wc hδ hxy.le hs
  have e2 := h.dd_eq hp.wc hδ (hxy.trans hyz).le hs
  have e3 := hr.dd_eq hp.wc hδ hyz.le hs
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  have : (x + 2 * D - (x + D)) * gp w δ (x + D) s = gp w δ (x + D) s * D := by ring
  linarith

theorem Reg.qq_near (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hD : 0 < D) (h : Reg w δ x t)
    (hs : s ∈ Icc 0 t) (hq : qq w T δ x s ≤ 1 / (8 * D)) : D * qq w T δ (x + D) s ≤ 3 := by
  have hxy : x < x + D := by linarith
  have h1 := h.gp_near hp hδ hx hD hs hq
  have c := cc_pos w T δ s (hx.trans hxy)
  have e1 := h.cc_eq hp hδ hs
  have e2 := (h.up hp.wc hδ hxy.le).cc_eq hp hδ hs
  have e3 := h.dd_eq hp.wc hδ hxy.le hs
  have c0 := cc_pos w T δ s hx
  rw [qq, ← mul_div_assoc, div_le_iff₀ c]
  rw [div_mul_eq_mul_div, le_div_iff₀ hD] at h1
  linarith

/-- The second factor at the approach of `x` at scale `D`. -/
theorem Reg.eN_le (hp : Pth w T V) (hδ : 0 < δ) (hκ : 0 < κ) (hn : 0 < ρ + 4 - κ / 2) (hx : 0 < x)
    (hD : 0 < D) (h : Reg w δ x t) (hs : s ∈ Icc 0 t) (ha : 0 ≤ ga κ ρ)
    (hq : qq w T δ x s = 1 / (8 * D)) :
    MM κ ρ w T δ x s * UU (eN κ ρ) w T δ x (x + D) s ≤
      (3 ^ ga κ ρ * 9 ^ be κ ρ * 9 ^ |ρ * be κ ρ / 2|) * (D ^ (-ga κ ρ) * (1 / (8 * D)) ^ al κ ρ) := by
  have hxy : x < x + D := by linarith
  have hy := hx.trans hxy
  have hr := h.up hp.wc hδ hxy.le
  have d := dd_pos w δ s hxy
  have c := cc_pos w T δ s hy
  have f := fl_pos w hδ (x + D) s
  have f0 := fl_pos w hδ x s
  have g := gp_pos w δ (x + D) s
  have e1 := h.cc_eq hp hδ hs
  have e2 := hr.cc_eq hp hδ hs
  have e3 := h.dd_eq hp.wc hδ hxy.le hs
  have c0 := cc_pos w T δ s hx
  have hbe := be_pos hκ hn
  have hψ := ps_pos w T hδ hx s
  have hψ1 := h.ps_le hp hδ hs
  have a1 := (h.at_left hp hδ hx hs hD hq.le).2 hq
  have a2 := h.gp_near hp hδ hx hD hs hq.le
  rw [div_le_iff₀ d] at a1
  have hψi : 1 ≤ (ps w T δ x s)⁻¹ := (one_le_inv₀ hψ).2 hψ1
  set d' := dd w δ x (x + D) s with hd'
  set ψ := ps w T δ x s with hψd
  have b1 : fl w δ (x + D) s ≤ 9 * ψ⁻¹ * d' := by
    have := mul_le_mul_of_nonneg_right hψi d.le
    linarith
  have b2 : cc w T δ (x + D) s ≤ 9 * d' := by
    have : cc w T δ x s = ψ * fl w δ x s := by rw [hψd, ps, div_mul_cancel₀ _ f0.ne']
    have h2 := mul_le_mul_of_nonneg_left a1 hψ.le
    have h3 : ψ * (8 * ψ⁻¹ * d') = 8 * d' := by field_simp
    linarith
  have b3 : d' ≤ cc w T δ (x + D) s := by linarith
  have s1 : gp w δ (x + D) s ^ ga κ ρ ≤ 3 ^ ga κ ρ * D ^ (-ga κ ρ) * d' ^ ga κ ρ := by
    refine (Real.rpow_le_rpow g.le a2 ha).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) d.le, Real.div_rpow (by norm_num) hD.le, Real.rpow_neg hD.le]
    ring
  have s2 : fl w δ (x + D) s ^ be κ ρ ≤ 9 ^ be κ ρ * ψ ^ (-be κ ρ) * d' ^ be κ ρ := by
    refine (Real.rpow_le_rpow f.le b1 hbe.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) d.le, Real.mul_rpow (by norm_num) (by positivity),
      Real.inv_rpow hψ.le, Real.rpow_neg hψ.le]
  have s3 : cc w T δ (x + D) s ^ (ρ * be κ ρ / 2) ≤
      9 ^ |ρ * be κ ρ / 2| * d' ^ (ρ * be κ ρ / 2) := by
    have hu1 : 1 ≤ cc w T δ (x + D) s / d' := (one_le_div d).2 b3
    have hu2 : cc w T δ (x + D) s / d' ≤ 9 := (div_le_iff₀ d).2 b2
    have : cc w T δ (x + D) s ^ (ρ * be κ ρ / 2) =
        (cc w T δ (x + D) s / d') ^ (ρ * be κ ρ / 2) * d' ^ (ρ * be κ ρ / 2) := by
      rw [← Real.mul_rpow (by positivity) d.le, div_mul_cancel₀ _ d.ne']
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg d.le _)
    exact (Real.rpow_le_rpow_of_exponent_le hu1 (le_abs_self _)).trans
      (Real.rpow_le_rpow (by linarith) hu2 (abs_nonneg _))
  rw [hp.UU_eN hδ hx hD hs.1, MM_eq κ ρ w T hδ hx, hq, ← hψd, ← hd']
  have hG := Real.rpow_pos_of_pos g (ga κ ρ)
  have hF := Real.rpow_pos_of_pos f (be κ ρ)
  have hCC := Real.rpow_pos_of_pos c (ρ * be κ ρ / 2)
  have hdm := Real.rpow_pos_of_pos d (-((ρ + 4 - κ / 2) * be κ ρ))
  have hQ : 0 < (1 / (8 * D)) ^ al κ ρ := Real.rpow_pos_of_pos (by positivity) _
  have hψb := Real.rpow_pos_of_pos hψ (be κ ρ)
  have hd1 := Real.rpow_pos_of_pos d (ga κ ρ)
  have hd2 := Real.rpow_pos_of_pos d (be κ ρ)
  have hψn := Real.rpow_pos_of_pos hψ (-be κ ρ)
  have hDg := Real.rpow_pos_of_pos hD (-ga κ ρ)
  have p1 := mul_le_mul (mul_le_mul s1 s2 hF.le (by positivity)) s3 hCC.le (by positivity)
  have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p1 hdm.le)
    (mul_pos hQ hψb).le
  refine p2.trans (le_of_eq ?_)
  have q1 : d' ^ ga κ ρ * d' ^ be κ ρ * d' ^ (ρ * be κ ρ / 2) *
      d' ^ (-((ρ + 4 - κ / 2) * be κ ρ)) = 1 := by
    rw [← Real.rpow_add d, ← Real.rpow_add d, ← Real.rpow_add d, eN_sum hκ, Real.rpow_zero]
  have q2 : ψ ^ be κ ρ * ψ ^ (-be κ ρ) = 1 := by rw [← Real.rpow_add hψ, add_neg_cancel, Real.rpow_zero]
  calc _ = 3 ^ ga κ ρ * 9 ^ be κ ρ * 9 ^ |ρ * be κ ρ / 2| * (D ^ (-ga κ ρ) * (1 / (8 * D)) ^ al κ ρ) *
        (ψ ^ be κ ρ * ψ ^ (-be κ ρ)) * (d' ^ ga κ ρ * d' ^ be κ ρ * d' ^ (ρ * be κ ρ / 2) *
      d' ^ (-((ρ + 4 - κ / 2) * be κ ρ))) := by ring
    _ = _ := by rw [q1, q2, mul_one, mul_one]

end det

end IGBlueprint.Lib.ExtMillerWu
