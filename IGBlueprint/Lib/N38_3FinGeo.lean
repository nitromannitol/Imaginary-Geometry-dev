import IGBlueprint.Lib.N38_3FinDet

/-!
# Node 38.3: the circle in the half-plane chart

`bmap A C a` takes the real line to the circle without `cis a`, against the orientation. It keeps dimensions and takes
segments to arcs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SW (mob mobInv mob_mobInv cis_ne_zero)
open IGBlueprint.Lib.RadialChordal (q_add_I_ne')

/-- The boundary chart, reflected. -/
def bmap (A C a x : ℝ) : ℂ := mobInv A C (cis a) ((-x : ℝ) : ℂ)

/-- Its angle. -/
def bang (A C a x : ℝ) : ℝ := a - π + 2 * Real.arctan ((-x - C) / A)

variable {A C a : ℝ}

theorem bmap_eq (_hA : 0 < A) (x : ℝ) : bmap A C a x = cis (bang A C a x) := by
  set q := (-x - C) / A with hq
  set y := Real.arctan q with hy
  have hc : Real.cos y ≠ 0 := (Real.cos_arctan_pos q).ne'
  have hs : q * Real.cos y = Real.sin y := by
    rw [← Real.tan_arctan q, ← hy, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hc]
  have hne : ((q : ℝ) : ℂ) + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have e : bmap A C a x = cis a * ((q - Complex.I) / (q + Complex.I)) := by
    unfold bmap mobInv
    rw [show (((-x : ℝ) : ℂ) - C) / A = ((q : ℝ) : ℂ) by rw [hq]; push_cast; ring]
  have hsC : (q : ℂ) * Complex.cos y = Complex.sin y := by exact_mod_cast hs
  have hcC : Complex.cos (y : ℂ) ≠ 0 := by exact_mod_cast hc
  have hE1 : Complex.exp (2 * y * Complex.I) = Complex.exp (y * Complex.I) * Complex.exp (y * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hE2 : Complex.exp (y * Complex.I) = Complex.cos y * (1 + q * Complex.I) := by
    rw [Complex.exp_mul_I, ← hsC]; ring
  have hE3 : Complex.exp (y * Complex.I) * (Complex.cos y * (1 - q * Complex.I)) = 1 := by
    have h1 : Complex.cos y * (1 - q * Complex.I) = Complex.exp (-(y * Complex.I)) := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← hsC]; ring
    rw [h1, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1q : (1 : ℂ) - q * Complex.I ≠ 0 := fun h => by
    rw [h, mul_zero, mul_zero] at hE3
    exact zero_ne_one hE3
  rw [e, bang, ← hq, ← hy]
  unfold cis
  rw [show ((a - π + 2 * y : ℝ) : ℂ) * Complex.I = a * Complex.I + 2 * y * Complex.I - π * Complex.I by
    push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_add, mul_div_assoc]
  congr 1
  have h2 : Complex.exp (2 * y * Complex.I) * (1 - q * Complex.I) = 1 + q * Complex.I := by
    rw [hE1]
    refine mul_right_cancel₀ hcC ?_
    calc Complex.exp (y * Complex.I) * Complex.exp (y * Complex.I) * (1 - q * Complex.I) * Complex.cos y
        = Complex.exp (y * Complex.I) * (Complex.exp (y * Complex.I) * (Complex.cos y * (1 - q * Complex.I))) := by ring
      _ = Complex.exp (y * Complex.I) := by rw [hE3, mul_one]
      _ = _ := by rw [hE2]; ring
  rw [div_neg, div_one, div_eq_iff hne]
  linear_combination Complex.I * h2 + Complex.exp (2 * y * Complex.I) * q * Complex.I_sq + q * Complex.I_sq

theorem continuous_bang : Continuous (bang A C a) := by
  unfold bang
  exact continuous_const.add (continuous_const.mul (Real.continuous_arctan.comp
    ((continuous_neg.sub continuous_const).div_const A)))

theorem bang_lt (hA : 0 < A) {x y : ℝ} (h : x < y) : bang A C a y < bang A C a x := by
  have := Real.arctan_strictMono (div_lt_div_of_pos_right (show -y - C < -x - C by linarith) hA)
  unfold bang
  linarith

theorem bang_sub (x y : ℝ) : bang A C a x - bang A C a y < fullTurn := by
  have h1 := Real.arctan_lt_pi_div_two ((-x - C) / A)
  have h2 := Real.neg_pi_div_two_lt_arctan ((-y - C) / A)
  unfold bang fullTurn
  linarith

/-- Segments go to arcs. -/
theorem arc_subset (hA : 0 < A) {x y : ℝ} (hxy : x < y) :
    cis '' Icc (bang A C a y) (bang A C a x) ⊆ bmap A C a '' Icc x y := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc' hxy.le (continuous_bang (A := A) (C := C) (a := a)).continuousOn hu
  exact ⟨v, hv, bmap_eq hA v⟩

theorem bmap_circle (hA : 0 < A) (x : ℝ) : bmap A C a x ∈ circle := by
  rw [bmap_eq hA]
  show cis _ ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_cis]

theorem bmap_ne (hA : 0 < A) (x : ℝ) : cis a - bmap A C a x ≠ 0 := by
  intro h
  have h1 : (((-x : ℝ) : ℂ) - C) / A + Complex.I ≠ 0 := q_add_I_ne' hA (by simp)
  have h2 : bmap A C a x = cis a := (sub_eq_zero.1 h).symm
  have h4 : ((((-x : ℝ) : ℂ) - C) / A - Complex.I) / ((((-x : ℝ) : ℂ) - C) / A + Complex.I) = 1 :=
    mul_left_cancel₀ (cis_ne_zero a) (h2.trans (mul_one _).symm)
  rw [div_eq_one_iff_eq h1] at h4
  have h5 := congrArg Complex.im h4
  simp only [Complex.sub_im, Complex.add_im, Complex.I_im] at h5
  linarith

theorem mob_bmap (hA : 0 < A) (x : ℝ) : mob A C (cis a) (bmap A C a x) = ((-x : ℝ) : ℂ) :=
  mob_mobInv hA.ne' (cis_ne_zero a) (q_add_I_ne' hA (by simp))

theorem bmap_injective (hA : 0 < A) : Function.Injective (bmap A C a) := fun x y h => by
  have h1 := (mob_bmap hA x).symm.trans ((congrArg _ h).trans (mob_bmap hA y))
  have h2 : -x = -y := by exact_mod_cast h1
  linarith

theorem contDiff_bmap (hA : 0 < A) : ContDiff ℝ 1 (bmap A C a) := by
  have h1 : ContDiff ℝ 1 (bang A C a) := by
    unfold bang
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp ((contDiff_neg.sub contDiff_const).div_const A)))
  have h2 : bmap A C a = fun x => Complex.exp ((bang A C a x : ℂ) * Complex.I) := funext fun x => bmap_eq hA x
  rw [h2]
  exact ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp

/-- **The chart keeps dimensions.** -/
theorem dimH_bmap (hA : 0 < A) (S : Set ℝ) : dimH (bmap A C a '' S) = dimH S := by
  refine le_antisymm (((contDiff_bmap hA).differentiable one_ne_zero).differentiableOn.dimH_image_le) ?_
  have h1 : S = (fun z => -(mob A C (cis a) z).re) '' (bmap A C a '' S) := by
    rw [image_image]
    have : (fun x => -(mob A C (cis a) (bmap A C a x)).re) = id := funext fun x => by
      rw [mob_bmap hA, Complex.ofReal_re, neg_neg]; rfl
    rw [this, image_id]
  conv_lhs => rw [h1]
  refine dimH_image_le_of_locally_lipschitzOn ?_
  rintro _ ⟨x, -, rfl⟩
  have hd : ContDiffAt ℂ 1 (mob A C (cis a)) (bmap A C a x) := by
    unfold mob
    refine (contDiffAt_const.mul (ContDiffAt.div (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
      (contDiffAt_const.sub contDiffAt_id) (bmap_ne hA x))).add contDiffAt_const
  have hd2 : ContDiffAt ℝ 1 (fun z => -(mob A C (cis a) z).re) (bmap A C a x) :=
    ((Complex.reCLM.contDiff.contDiffAt).comp _ (hd.restrict_scalars ℝ)).neg
  obtain ⟨K, t, ht, hK⟩ := hd2.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

end IGBlueprint.Lib.N38_3Fin
