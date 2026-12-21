import IGBlueprint.Lib.N3_2ZhanFixedParameter

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N3_2

/-- The exact time-coordinate derivative is continuous on a protected
positive interval. All the denominators are the native surviving force
and image-coordinate gaps. -/
theorem intermediateFixedParameterTime_continuous {W W' a V Q J : ℝ→ℝ} {K : Set ℂ}
    {φ : ℂ→ℂ} {T : ℝ} (h : OwnData W K φ T a W') {b c ζ ζ₀ : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hV : ContinuousOn V (Icc b c)) (hQ : ContinuousOn Q (Icc b c)) (hDc : ContinuousOn J (Icc b c))
    (hm : ContinuousOn (intermediateFixedParameter W W' a V Q J φ ζ ζ₀) (Icc b c))
    (hVW : ∀ t∈Icc b c,V t≠W t) (hQW : ∀ t∈Icc b c,Q t≠W t)
    (hAO : ∀ t∈Icc b c,frzA W W' a φ 0 t≠frzImg W' a ζ₀ t)
    (hAC : ∀ t∈Icc b c,frzA W W' a φ 0 t≠frzImg W' a ζ t)
    (hAB : ∀ t∈Icc b c,frzA W W' a φ 0 t≠(ownExt W W' a φ t (V t)).re) :
    ContinuousOn (intermediateFixedParameterTime W W' a V Q J φ ζ ζ₀) (Icc b c) := by
  let I := Icc b c
  let m := intermediateFixedParameter W W' a V Q J φ ζ ζ₀
  have hm' (i : Fin 10) : ContinuousOn (fun t=>m t i) I := (continuousOn_pi.1 hm i)
  have hW := h.cont.continuousOn.mono (subset_rfl : I⊆I)
  have hA := (h.continuousOn_frzA 0).mono hJ
  have hA1 := (h.continuousOn_frzA 1).mono hJ
  have hVg := hV.sub hW
  have hQg := hQ.sub hW
  have hVg0 (t : ℝ) (ht : t∈I) : V t-W t≠0 := sub_ne_zero.mpr (hVW t ht)
  have hQg0 (t : ℝ) (ht : t∈I) : Q t-W t≠0 := sub_ne_zero.mpr (hQW t ht)
  have hB0 (t : ℝ) (ht : t∈I) : frzA W W' a φ 0 t-m t 8≠0 := sub_ne_zero.mpr (hAB t ht)
  have hC0 (t : ℝ) (ht : t∈I) : frzA W W' a φ 0 t-m t 7≠0 := sub_ne_zero.mpr (hAC t ht)
  have hO0 (t : ℝ) (ht : t∈I) : m t 5-frzA W W' a φ 0 t≠0 := sub_ne_zero.mpr (hAO t ht).symm
  have hC0' (t : ℝ) (ht : t∈I) : m t 7-frzA W W' a φ 0 t≠0 := sub_ne_zero.mpr (hAC t ht).symm
  have hB0' (t : ℝ) (ht : t∈I) : m t 8-frzA W W' a φ 0 t≠0 := sub_ne_zero.mpr (hAB t ht).symm
  have hRate : ContinuousOn (frzRate W W' a φ) I := h.continuousOn_frzRate.mono hJ
  apply continuousOn_pi.2
  intro i
  fin_cases i <;> simp only [intermediateFixedParameterTime,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  · exact continuousOn_const.div hVg hVg0
  · exact continuousOn_const.div hQg hQg0
  · exact ((hV.sub hQ).const_mul (-2)).div (hVg.mul hQg) (fun t ht=>mul_ne_zero (hVg0 t ht) (hQg0 t ht))
  · exact (hDc.const_mul (-2)).div (hQg.pow 2) (fun t ht=>pow_ne_zero _ (hQg0 t ht))
  · exact (hm' 4).mul ((((hA1.div (hA.sub (hm' 8)) hB0).sub (hA1.div (hA.sub (hm' 7)) hC0)).pow 2 |>.const_mul (-2)).add
      (continuousOn_const.div (hVg.pow 2) (fun t ht=>pow_ne_zero _ (hVg0 t ht))))
  · exact ((hA1.pow 2).const_mul 2).div ((hm' 5).sub hA) hO0
  · exact (((hA1.pow 2).const_mul (-2)).mul (hm' 6)).div (((hm' 5).sub hA).pow 2) (fun t ht=>pow_ne_zero _ (hO0 t ht))
  · exact ((hA1.pow 2).const_mul 2).div ((hm' 7).sub hA) hC0'
  · exact ((hA1.pow 2).const_mul 2).div ((hm' 8).sub hA) hB0'
  · exact hRate

end IGBlueprint.Lib.N3_2
