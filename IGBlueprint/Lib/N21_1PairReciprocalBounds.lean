import IGBlueprint.Lib.N21_1PairCoupledPrimitive
import IGBlueprint.Lib.N21_1PairMarkedShift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC

/-- A reciprocal primitive in the extended equation is monotone through
each allowed contact, including a zero initial gap. -/
theorem reciprocal_primitive_nonneg {p : ℝ} (hp : 0 ≤ p) {X : Angle} {T s : ℝ≥0}
    (hs : s ≤ T) (hpos : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < X u.toNNReal) :
    0 ≤ ∫ u in (0:ℝ)..s, p/X u.toNNReal := by
  apply intervalIntegral.integral_nonneg_of_ae_restrict s.2
  have h : ∀ᵐ u ∂volume.restrict (Icc 0 (s:ℝ)), 0 < X u.toNNReal :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hs)) le_rfl) hpos
  exact h.mono fun _ hu => div_nonneg hp hu.le

/-- Algebraic normalization of the singular gap equations gives a
uniform reciprocal bound from the two positive Bessel coefficients.
The bound requires no initial lower width. -/
theorem extended_reciprocal_bound {q μ l r M : ℝ} (hl : -2 < l) (hr : -2 < r) (hM : 0 ≤ M)
    {R : ℝ → ℝ} {B X Y W : Angle} {T : ℝ≥0}
    (h : ExtendedPairPath q μ l r R B X Y W T)
    (hXc : Continuous X) (hYc : Continuous Y) (hRc : Continuous R)
    (hN : ∀ s ≤ T, -(M) ≤ Real.sqrt q*B s+q*μ*s+(1+r/2)*(∫ u in (0:ℝ)..s, R (X u.toNNReal))-
      l/2*(∫ u in (0:ℝ)..s, R (Y u.toNNReal)))
    (hE : ∀ s ≤ T, -(M) ≤ -Real.sqrt q*B s-q*μ*s+(1+l/2)*(∫ u in (0:ℝ)..s, R (Y u.toNNReal))-
      r/2*(∫ u in (0:ℝ)..s, R (X u.toNNReal))) :
    let p := r+2
    let q' := l+2
    let c := max (l/q') 0
    let d := max (r/p) 0
    let L := M+Real.sqrt (2*p*(T:ℝ))
    let S := M+Real.sqrt (2*q'*(T:ℝ))
    (∫ u in (0:ℝ)..T, p/X u.toNNReal) ≤ (L+c*S)/(1-c*d) ∧
    (∫ u in (0:ℝ)..T, q'/Y u.toNNReal) ≤ (S+d*L)/(1-c*d) := by
  let p := r+2
  let q' := l+2
  let c := max (l/q') 0
  let d := max (r/p) 0
  let A (s : ℝ≥0) := ∫ u in (0:ℝ)..s, p/X u.toNNReal
  let D (s : ℝ≥0) := ∫ u in (0:ℝ)..s, q'/Y u.toNNReal
  let A' (s : ℝ) := A (min s.toNNReal T)
  let D' (s : ℝ) := D (min s.toNNReal T)
  have hp : 0 < p := by dsimp [p]; linarith
  have hq' : 0 < q' := by dsimp [q']; linarith
  have hc : 0 ≤ c := le_max_right _ _
  have hd : 0 ≤ d := le_max_right _ _
  have hcd : c*d < 1 := radial_cross_product_lt_one hl hr
  have hAi : IntervalIntegrable (fun u : ℝ => p/X u.toNNReal) volume 0 T := by
    simpa only [div_eq_mul_inv] using h.intX.const_mul p
  have hDi : IntervalIntegrable (fun u : ℝ => q'/Y u.toNNReal) volume 0 T := by
    simpa only [div_eq_mul_inv] using h.intY.const_mul q'
  have hAprim : IsPrim A' (cutAt T (posDens fun u => p/X u.toNNReal)) := by
    apply isPrim_stopPath_local hAi
    intro s hs; simp [A]
  have hDprim : IsPrim D' (cutAt T (posDens fun u => q'/Y u.toNNReal)) := by
    apply isPrim_stopPath_local hDi
    intro s hs; simp [D]
  have ha0 : A' 0=0 := by simp [A',A]
  have hd0 : D' 0=0 := by simp [D',D]
  have hAe : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),
      0 ≤ cutAt T (posDens fun v => p/X v.toNNReal) u ∧
      0 ≤ cutAt T (posDens fun v => q'/Y v.toNNReal) u ∧
      X u.toNNReal*cutAt T (posDens fun v => p/X v.toNNReal) u ≤ p ∧
      Y u.toNNReal*cutAt T (posDens fun v => q'/Y v.toNNReal) u ≤ q' := by
    have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    have hT : ∀ᵐ u : ℝ ∂volume, u ≠ (T:ℝ) := by rw [ae_iff]; simp
    filter_upwards [h.pos,ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (h0.and hT)] with u hu hm hn
    have hu0 := lt_of_le_of_ne hm.1 hn.1.symm
    have huT := lt_of_le_of_ne hm.2 hn.2
    simp only [cutAt,if_pos huT,posDens,if_pos hu0]
    exact ⟨div_nonneg hp.le hu.1.le,div_nonneg hq'.le hu.2.le,
      by rw [div_eq_mul_inv,mul_comm p,← mul_assoc,mul_inv_cancel₀ hu.1.ne',one_mul],
      by rw [div_eq_mul_inv,mul_comm q',← mul_assoc,mul_inv_cancel₀ hu.2.ne',one_mul]⟩
  have hsub (s : ℝ≥0) (hs : s ≤ T) : uIcc (0:ℝ) (s:ℝ) ⊆ uIcc 0 (T:ℝ) := by
    rw [uIcc_of_le (show 0 ≤ (s:ℝ) from s.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 hs)
  have hI (s : ℝ≥0) (hs : s ≤ T) :
      (∫ u in (0:ℝ)..s, 2/X u.toNNReal+R (X u.toNNReal)) =
      2/p*A s+∫ u in (0:ℝ)..s, R (X u.toNNReal) := by
    have hi := ((h.intX.mono_set (hsub s hs)).const_mul (2:ℝ))
    rw [show (fun u : ℝ => 2/X u.toNNReal+R (X u.toNNReal))=
      fun u => 2*(X u.toNNReal)⁻¹+R (X u.toNNReal) from funext fun u => by rw [div_eq_mul_inv]]
    have hri : IntervalIntegrable (fun u : ℝ => R (X u.toNNReal)) volume 0 s :=
      (hRc.comp (hXc.comp continuous_real_toNNReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi hri,intervalIntegral.integral_const_mul]
    simp only [A,div_eq_mul_inv,intervalIntegral.integral_const_mul]
    field_simp [hp.ne']
  have hJ (s : ℝ≥0) (hs : s ≤ T) :
      (∫ u in (0:ℝ)..s, 2/Y u.toNNReal+R (Y u.toNNReal)) =
      2/q'*D s+∫ u in (0:ℝ)..s, R (Y u.toNNReal) := by
    have hi := ((h.intY.mono_set (hsub s hs)).const_mul (2:ℝ))
    rw [show (fun u : ℝ => 2/Y u.toNNReal+R (Y u.toNNReal))=
      fun u => 2*(Y u.toNNReal)⁻¹+R (Y u.toNNReal) from funext fun u => by rw [div_eq_mul_inv]]
    have hri : IntervalIntegrable (fun u : ℝ => R (Y u.toNNReal)) volume 0 s :=
      (hRc.comp (hYc.comp continuous_real_toNNReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi hri,intervalIntegral.integral_const_mul]
    simp only [D,div_eq_mul_inv,intervalIntegral.integral_const_mul]
    field_simp [hq'.ne']
  have hX (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) : A' u-M-c*D' u ≤ X u.toNNReal := by
    let s := u.toNNReal
    have hs : s ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have he := (h.eq s hs).1
    rw [hI s hs,hJ s hs] at he
    have hpr : (1+r/2)*(2/p)=1 := by
      rw [show (1+r/2)=p/2 by dsimp [p]; ring]
      field_simp [hp.ne']
    have hqr : l/2*(2/q')=l/q' := by ring
    have he' : X s=X 0+Real.sqrt q*B s+q*μ*s+A s+(1+r/2)*(∫ v in (0:ℝ)..s, R (X v.toNNReal))-
      (l/q')*D s-l/2*(∫ v in (0:ℝ)..s, R (Y v.toNNReal)) := by
      rw [he]
      linear_combination A s*hpr-D s*hqr
    have hDnon : 0 ≤ D s := reciprocal_primitive_nonneg hq'.le hs (h.pos.mono fun _ h => h.2)
    have hcoef := mul_le_mul_of_nonneg_right (le_max_left (l/q') 0) hDnon
    have hz := (h.nonneg 0 zero_le).1
    have hns := hN s hs
    change A (min s T)-M-c*D (min s T) ≤ X s
    rw [min_eq_left hs]
    dsimp [c] at *
    linarith
  have hY (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) : D' u-M-d*A' u ≤ Y u.toNNReal := by
    let s := u.toNNReal
    have hs : s ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have he := (h.eq s hs).2.1
    rw [hI s hs,hJ s hs] at he
    have hpr : (1+l/2)*(2/q')=1 := by
      rw [show (1+l/2)=q'/2 by dsimp [q']; ring]
      field_simp [hq'.ne']
    have hqr : r/2*(2/p)=r/p := by ring
    have he' : Y s=Y 0-Real.sqrt q*B s-q*μ*s+D s+(1+l/2)*(∫ v in (0:ℝ)..s, R (Y v.toNNReal))-
      (r/p)*A s-r/2*(∫ v in (0:ℝ)..s, R (X v.toNNReal)) := by
      rw [he]
      linear_combination D s*hpr-A s*hqr
    have hAnon : 0 ≤ A s := reciprocal_primitive_nonneg hp.le hs (h.pos.mono fun _ h => h.1)
    have hcoef := mul_le_mul_of_nonneg_right (le_max_left (r/p) 0) hAnon
    have hz := (h.nonneg 0 zero_le).2
    have hes := hE s hs
    change D (min s T)-M-d*A (min s T) ≤ Y s
    rw [min_eq_left hs]
    dsimp [d] at *
    linarith
  have hb := coupled_primitive_bound T.2 hp.le hq'.le hc hd hcd hM hAprim hDprim ha0 hd0 hAe hX hY
  have hAt : A' (T:ℝ)=A T := by simp [A',Real.toNNReal_coe]
  have hDt : D' (T:ℝ)=D T := by simp [D',Real.toNNReal_coe]
  change A' (T:ℝ) ≤ (M+Real.sqrt (2*p*((T:ℝ)-0))+c*(M+Real.sqrt (2*q'*((T:ℝ)-0))))/(1-c*d) ∧
    D' (T:ℝ) ≤ (M+Real.sqrt (2*q'*((T:ℝ)-0))+d*(M+Real.sqrt (2*p*((T:ℝ)-0))))/(1-c*d) at hb
  rw [hAt,hDt] at hb
  simpa only [sub_zero,A,D,p,q',c,d] using hb

end IGBlueprint.Lib.N21_1Pair
