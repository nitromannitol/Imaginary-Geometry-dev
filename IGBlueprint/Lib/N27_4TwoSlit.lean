import IGBlueprint.S27Order
import IGBlueprint.Lib.Hydro
import IGBlueprint.Lib.N4_1CanonicalReflection
import IGBlueprint.Lib.N26_2

/-!
# Node 27.4, part 9: two-slit half-plane hull, affine gate normalization, and rational cut selection

* `isHPHull_twoSlit`: for any two continuous paths `v₁, v₂ : ℝ → ℂ` starting at `0`, the filling
  `fillH (v₁ '' Icc 0 q₁ ∪ v₂ '' Icc 0 q₂)` is a half-plane hull (`IsHPHull`), so
  `ConformalImage.mapOut` provides the hydrodynamic conformal map `g_U : U → H`.
* `gateAffine`: the unique orientation-preserving real affine map `z ↦ λ * (z - a₁) + g.x`
  (`λ = (g.y - g.x) / (a₂ - a₁) > 0`) taking ordered tip images `(a₁, a₂)` to `(g.x, g.y)`.
* `exists_pos_prob_rat_cut`: countable union extraction yielding a deterministic rational pair
  `(q₁, q₂)` of strictly positive probability from an a.s. existential witness.
* `ballCollar_open_compact`: basic geometry for buffered rational corridor regions meeting `ℝ`
  in prescribed collars around `g.x` and `g.y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-! ### The two-slit half-plane hull -/

theorem isHPHull_twoSlit {v₁ v₂ : ℝ → ℂ} {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hv₁ : ContinuousOn v₁ (Icc 0 q₁)) (hv₂ : ContinuousOn v₂ (Icc 0 q₂))
    (h0₁ : v₁ 0 = 0) (h0₂ : v₂ 0 = 0) :
    IsHPHull (fillH (v₁ '' Icc 0 q₁ ∪ v₂ '' Icc 0 q₂)) := by
  have hb₁ : Bornology.IsBounded (v₁ '' Icc 0 q₁) :=
    (isCompact_Icc.image_of_continuousOn hv₁).isBounded
  have hb₂ : Bornology.IsBounded (v₂ '' Icc 0 q₂) :=
    (isCompact_Icc.image_of_continuousOn hv₂).isBounded
  have hc₁ : IsPreconnected (v₁ '' Icc 0 q₁) := isPreconnected_Icc.image v₁ hv₁
  have hc₂ : IsPreconnected (v₂ '' Icc 0 q₂) := isPreconnected_Icc.image v₂ hv₂
  have h0_mem₁ : (0 : ℂ) ∈ v₁ '' Icc 0 q₁ := ⟨0, ⟨le_rfl, hq₁⟩, h0₁⟩
  have h0_mem₂ : (0 : ℂ) ∈ v₂ '' Icc 0 q₂ := ⟨0, ⟨le_rfl, hq₂⟩, h0₂⟩
  have hc_union : IsPreconnected (v₁ '' Icc 0 q₁ ∪ v₂ '' Icc 0 q₂) :=
    hc₁.union 0 h0_mem₁ h0_mem₂ hc₂
  have hlow : IsPreconnected {z : ℂ | z.im ≤ 0} :=
    (convex_halfSpace_le (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0).isPreconnected
  exact isHPHull_fillH_of_isPreconnected (hb₁.union hb₂)
    (hc_union.union 0 (Or.inl h0_mem₁) (by simp) hlow)

/-! ### Positive real affine map taking tip images `(a₁, a₂)` to `(g.x, g.y)` -/

def gateAffine (x y a₁ a₂ : ℝ) (z : ℂ) : ℂ :=
  (((y - x) / (a₂ - a₁) : ℝ) : ℂ) * (z - (a₁ : ℂ)) + (x : ℂ)

def gateAffineInv (x y a₁ a₂ : ℝ) (w : ℂ) : ℂ :=
  (((a₂ - a₁) / (y - x) : ℝ) : ℂ) * (w - (x : ℂ)) + (a₁ : ℂ)

theorem gateAffine_scale_pos {e : Side} {x y a₁ a₂ : ℝ}
    (hxy : 0 < e.sign * (y - x)) (ha : 0 < e.sign * (a₂ - a₁)) :
    0 < (y - x) / (a₂ - a₁) := by
  cases e with
  | left =>
    have h1 : y - x < 0 := by have : 0 < (-1 : ℝ) * (y - x) := hxy; linarith
    have h2 : a₂ - a₁ < 0 := by have : 0 < (-1 : ℝ) * (a₂ - a₁) := ha; linarith
    exact div_pos_of_neg_of_neg h1 h2
  | right =>
    have h1 : 0 < y - x := by have : 0 < (1 : ℝ) * (y - x) := hxy; linarith
    have h2 : 0 < a₂ - a₁ := by have : 0 < (1 : ℝ) * (a₂ - a₁) := ha; linarith
    exact div_pos h1 h2

theorem gateAffine_endpoints {x y a₁ a₂ : ℝ} (ha : a₂ ≠ a₁) :
    gateAffine x y a₁ a₂ (a₁ : ℂ) = (x : ℂ) ∧ gateAffine x y a₁ a₂ (a₂ : ℂ) = (y : ℂ) := by
  refine ⟨by simp [gateAffine], ?_⟩
  unfold gateAffine
  have hne : (a₂ - a₁ : ℝ) ≠ 0 := sub_ne_zero.2 ha
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  field_simp [hne]
  ring

theorem gateAffine_inv_left {x y a₁ a₂ : ℝ} (hxy : y ≠ x) (ha : a₂ ≠ a₁) (z : ℂ) :
    gateAffineInv x y a₁ a₂ (gateAffine x y a₁ a₂ z) = z := by
  unfold gateAffine gateAffineInv
  have h1 : ((y - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hxy
  have h2 : ((a₂ - a₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 ha
  push_cast at h1 h2 ⊢
  field_simp [h1, h2]
  ring

theorem gateAffine_inv_right {x y a₁ a₂ : ℝ} (hxy : y ≠ x) (ha : a₂ ≠ a₁) (w : ℂ) :
    gateAffine x y a₁ a₂ (gateAffineInv x y a₁ a₂ w) = w := by
  unfold gateAffine gateAffineInv
  have h1 : ((y - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hxy
  have h2 : ((a₂ - a₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 ha
  push_cast at h1 h2 ⊢
  field_simp [h1, h2]
  ring

theorem gateAffine_mapsTo_H {e : Side} {x y a₁ a₂ : ℝ}
    (hxy : 0 < e.sign * (y - x)) (ha : 0 < e.sign * (a₂ - a₁)) :
    MapsTo (gateAffine x y a₁ a₂) H H := by
  intro z hz
  have hlam := gateAffine_scale_pos hxy ha
  change 0 < (gateAffine x y a₁ a₂ z).im
  simp only [gateAffine, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, zero_mul, add_zero, sub_zero]
  exact mul_pos hlam hz

theorem gateAffineInv_mapsTo_H {e : Side} {x y a₁ a₂ : ℝ}
    (hxy : 0 < e.sign * (y - x)) (ha : 0 < e.sign * (a₂ - a₁)) :
    MapsTo (gateAffineInv x y a₁ a₂) H H := by
  intro w hw
  have hlam : 0 < (a₂ - a₁) / (y - x) := by
    have h := gateAffine_scale_pos hxy ha
    simpa [inv_div] using inv_pos.2 h
  change 0 < (gateAffineInv x y a₁ a₂ w).im
  simp only [gateAffineInv, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, zero_mul, add_zero, sub_zero]
  exact mul_pos hlam hw

theorem gateAffineInv_deriv_arg_zero {e : Side} {x y a₁ a₂ : ℝ}
    (hxy : 0 < e.sign * (y - x)) (ha : 0 < e.sign * (a₂ - a₁)) :
    Lift H (gateAffineInv x y a₁ a₂) (fun _ => 0) := by
  have hlam : 0 < (a₂ - a₁) / (y - x) := by
    simpa [inv_div] using inv_pos.2 (gateAffine_scale_pos hxy ha)
  refine ⟨continuousOn_const, fun w _ => ?_⟩
  have hderiv : deriv (gateAffineInv x y a₁ a₂) w = (((a₂ - a₁) / (y - x) : ℝ) : ℂ) := by
    have hh : HasDerivAt (fun z : ℂ => (((a₂ - a₁) / (y - x) : ℝ) : ℂ) * (z - (x : ℂ)) + (a₁ : ℂ))
        ((((a₂ - a₁) / (y - x) : ℝ) : ℂ) * 1) w :=
      (((hasDerivAt_id w).sub_const (x : ℂ)).const_mul _).add_const (a₁ : ℂ)
    have hfun : gateAffineInv x y a₁ a₂ =
        fun z : ℂ => (((a₂ - a₁) / (y - x) : ℝ) : ℂ) * (z - (x : ℂ)) + (a₁ : ℂ) := by
      funext z; unfold gateAffineInv; rfl
    rw [hfun]
    simpa using hh.deriv
  rw [hderiv]
  refine ⟨by exact_mod_cast hlam.ne', ?_⟩
  simp only [cis, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hlam.le]

/-! ### Positive-probability rational cut extraction -/

theorem exists_pos_prob_rat_pair {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : ℚ × ℚ → Set Ω}
    (hcov : ∀ᵐ ω ∂P, ∃ q : ℚ × ℚ, ω ∈ Q q) :
    ∃ q : ℚ × ℚ, 0 < P (Q q) := by
  by_contra hno
  push_neg at hno
  have hzero : ∀ q : ℚ × ℚ, P (Q q) = 0 := fun q => le_antisymm (hno q) (zero_le' )
  have hunion : P (⋃ q : ℚ × ℚ, Q q) = 0 := measure_iUnion_null hzero
  have hfull : P (⋃ q : ℚ × ℚ, Q q) = 1 := by
    have hcompl : (⋃ q : ℚ × ℚ, Q q)ᶜ = {ω | ¬ ∃ q, ω ∈ Q q} := by ext ω; simp
    have h0 : P (⋃ q : ℚ × ℚ, Q q)ᶜ = 0 := by
      rw [hcompl]; exact ae_iff.1 hcov
    have huniv : P univ ≤ P (⋃ q : ℚ × ℚ, Q q) + P (⋃ q : ℚ × ℚ, Q q)ᶜ :=
      (measure_mono (fun ω _ => em (ω ∈ ⋃ q : ℚ × ℚ, Q q))).trans (measure_union_le _ _)
    rw [measure_univ, hunion, h0, add_zero] at huniv
    exact absurd huniv (by simp)
  rw [hunion] at hfull
  exact zero_ne_one hfull

end IGBlueprint.Lib.N27_4
