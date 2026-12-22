import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: the angle of all secants of the exterior map. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ExteriorPairs {ψ : ℂ → ℂ}
    (hc : ContinuousOn ψ (insert (0 : ℂ) {w : ℂ | 0 < w.re}))
    (hd : DifferentiableOn ℂ ψ {w : ℂ | 0 < w.re})
    (hi : InjOn ψ (insert (0 : ℂ) {w : ℂ | 0 < w.re}))
    (hd0 : ∀ w : ℂ, 0 < w.re → deriv ψ w ≠ 0)
    {R : ℝ} (hR : 0 < R)
    (hpos : ∀ r ∈ Icc 0 R, 0 < (dd ψ (r : ℂ) R).re) :
    ∃ A : ℂ × ℂ → ℝ, (ContinuousOn A ((insert (0 : ℂ) {w : ℂ | 0 < w.re}) ×ˢ {w : ℂ | 0 < w.re}) ∧
      ∀ z ∈ (insert (0 : ℂ) {w : ℂ | 0 < w.re}), ∀ w ∈ {w : ℂ | 0 < w.re}, ArgOf (A (z,w)) (dd ψ z w)) ∧
      A (0,R) = (ψ R - ψ 0).arg ∧ A (R,R) = (deriv ψ R).arg := by
  have hDo : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hDc : Convex ℝ {w : ℂ | 0 < w.re} := convex_halfSpace_re_gt 0
  have hUc : Convex ℝ (insert (0 : ℂ) {w : ℂ | 0 < w.re}) := by
    intro x hx y hy a b ha hb hab
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · left
      simp
    · rcases eq_or_lt_of_le hb with h | h
      · left
        simp [← h]
      · right
        show 0 < (a • (0 : ℂ) + b • y).re
        rw [hre, Complex.zero_re, mul_zero, zero_add]
        exact mul_pos h hy
    · rcases eq_or_lt_of_le ha with h | h
      · left
        simp [← h]
      · right
        show 0 < (a • x + b • (0 : ℂ)).re
        rw [hre, Complex.zero_re, mul_zero, add_zero]
        exact mul_pos h hx
    · exact Or.inr (hDc hx hy ha hb hab)
  have hdd : ContinuousOn (fun p : ℂ × ℂ => dd ψ p.1 p.2)
      (insert (0 : ℂ) {w : ℂ | 0 < w.re} ×ˢ {w : ℂ | 0 < w.re}) := by
    intro p hp
    by_cases h : p.1 = p.2
    · have hm : p ∈ {w : ℂ | 0 < w.re} ×ˢ {w : ℂ | 0 < w.re} := ⟨h ▸ hp.2, hp.2⟩
      exact ((continuousOn_dd hDo hd).continuousAt
        ((hDo.prod hDo).mem_nhds hm)).continuousWithinAt
    · have c1 : ContinuousWithinAt (fun q : ℂ × ℂ => ψ q.1)
          (insert (0 : ℂ) {w : ℂ | 0 < w.re} ×ˢ {w : ℂ | 0 < w.re}) p :=
        (hc p.1 hp.1).comp continuousWithinAt_fst (fun q hq => hq.1)
      have c2 : ContinuousWithinAt (fun q : ℂ × ℂ => ψ q.2)
          (insert (0 : ℂ) {w : ℂ | 0 < w.re} ×ˢ {w : ℂ | 0 < w.re}) p :=
        (hc p.2 (Or.inr hp.2)).comp continuousWithinAt_snd (fun q hq => Or.inr hq.2)
      have h1 := (c1.sub c2).div (continuousWithinAt_fst.sub continuousWithinAt_snd)
        (sub_ne_zero.2 h)
      refine h1.congr_of_eventuallyEq ?_ (if_neg h)
      have : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ≠ q.2 :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun q hq => if_neg hq
  have hne : ∀ p ∈ insert (0 : ℂ) {w : ℂ | 0 < w.re} ×ˢ {w : ℂ | 0 < w.re},
      dd ψ p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases h : z = w
    · rw [show dd ψ z w = deriv ψ w from if_pos h]
      exact hd0 w hw
    · rw [show dd ψ z w = (ψ z - ψ w) / (z - w) from if_neg h]
      exact div_ne_zero (sub_ne_zero.2 fun e => h (hi hz (Or.inr hw) e)) (sub_ne_zero.2 h)
  have hRD : (R : ℂ) ∈ {w : ℂ | 0 < w.re} := by simpa using hR
  have hRR : dd ψ (R : ℂ) R = deriv ψ R := if_pos rfl
  have hbase : ArgOf (deriv ψ R).arg (dd ψ (R : ℂ) R) := by
    rw [hRR]
    exact argOf_arg (hd0 _ hRD)
  obtain ⟨A, hAc, hA0, hA⟩ := N5_3LiftBase.exists_arg_lift_convex (hUc.prod hDc) hdd hne
    (z₀ := ((R : ℂ), (R : ℂ))) ⟨Or.inr hRD, hRD⟩ hbase
  have hmap : MapsTo (fun r : ℝ => ((r : ℂ), (R : ℂ))) (Icc 0 R)
      (insert (0 : ℂ) {w : ℂ | 0 < w.re} ×ˢ {w : ℂ | 0 < w.re}) := by
    intro r hr
    refine ⟨?_, hRD⟩
    rcases eq_or_lt_of_le hr.1 with h | h
    · exact Or.inl (by simp [← h])
    · exact Or.inr (by simpa using h)
  have hseg : ContinuousOn (fun r : ℝ => ((r : ℂ), (R : ℂ))) (Icc 0 R) := by fun_prop
  have hA1 : ContinuousOn (fun r : ℝ => A ((r : ℂ), (R : ℂ))) (Icc 0 R) := hAc.comp hseg hmap
  have hA2 : ContinuousOn (fun r : ℝ => (dd ψ (r : ℂ) R).arg) (Icc 0 R) := by
    intro r hr
    have h1 : ContinuousWithinAt (fun r : ℝ => dd ψ (r : ℂ) R) (Icc 0 R) r :=
      (hdd.comp hseg hmap) r hr
    exact (Complex.continuousAt_arg (Or.inl (hpos r hr))).tendsto.comp h1
  have heq := N5_3LiftBase.arg_lifts_eqOn (f := fun r : ℝ => dd ψ (r : ℂ) R) isPreconnected_Icc
    hA1 hA2 (fun r hr => hA _ (hmap hr)) (fun r hr => argOf_arg (hne _ (hmap hr)))
    (z₀ := R) (right_mem_Icc.2 hR.le) (by rw [hA0, hRR])
  refine ⟨A, ⟨hAc, fun z hz w hw => hA (z, w) ⟨hz, hw⟩⟩, ?_, hA0⟩
  have h0 := heq (left_mem_Icc.2 hR.le)
  dsimp only at h0
  rw [Complex.ofReal_zero] at h0
  rw [h0]
  have h0R : (0 : ℂ) ≠ (R : ℂ) := fun e => hR.ne (Complex.ofReal_injective (by simpa using e))
  have e : dd ψ 0 R = (ψ R - ψ 0) * ((R⁻¹ : ℝ) : ℂ) := by
    rw [show dd ψ 0 R = (ψ 0 - ψ R) / (0 - (R : ℂ)) from if_neg h0R, zero_sub, div_neg,
      ← neg_div, neg_sub, Complex.ofReal_inv, div_eq_mul_inv]
  rw [e, Complex.arg_mul_real (inv_pos.2 hR)]

end IGBlueprint.Lib.N27_1
