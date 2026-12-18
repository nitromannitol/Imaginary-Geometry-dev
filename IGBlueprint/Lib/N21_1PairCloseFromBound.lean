import IGBlueprint.Lib.N21_1PairOpenClose

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2

/-- A uniformly bounded absolute cotangent primitive on the open
clock defines the continuous terminal angular paths by integrating to
the last clock and stopping there. -/
theorem exists_closed_radial_of_open_bound {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (hT : 0 < T) (h : RawOpen q μ a B z R T)
    (hB : Continuous B)
    (hI : ∀ i : a.Idx, ∀ t < T,
      IntervalIntegrable (fun r : ℝ => Real.cot (R.gap a i r.toNNReal/2)) volume 0 t)
    (hbound : ∀ i : a.Idx, ∃ C : ℝ, ∀ t < T,
      (∫ r in (0:ℝ)..t, |Real.cot (R.gap a i r.toNNReal/2)|) ≤ C)
    (hUnused : ∀ n, a.data.length ≤ n → ∀ t < T, R.V n t=0) :
    ∃ X : Radial, X.frozen a ∧ X.life=⊤ ∧ RawThrough q μ a B z X T ∧
      (∀ t < T, X.W t=R.W t ∧ ∀ i,X.V i t=R.V i t) ∧
      (∀ t≥T, X.W t=X.W T ∧ ∀ i,X.V i t=X.V i T) := by
  have hI₀ (i : a.Idx) : IntervalIntegrable (fun r : ℝ => Real.cot (R.gap a i r.toNNReal/2)) volume 0 T := by
    obtain ⟨C,hC⟩ := hbound i
    apply intervalIntegrable_of_forall_lt (q := 0) (K := C) (by exact_mod_cast hT)
    · intro u h0 hu
      have ht : u.toNNReal<T := (Real.toNNReal_lt_iff_lt_coe h0).2 hu
      simpa only [Real.coe_toNNReal _ h0] using hI i u.toNNReal ht
    · intro u h0 hu
      have ht : u.toNNReal<T := (Real.toNNReal_lt_iff_lt_coe h0).2 hu
      simpa only [Real.coe_toNNReal _ h0] using hC u.toNNReal ht
  let I (i : a.Idx) (t : ℝ≥0) := cotInt (R.gap a i) (min t T)
  have hIc (i : a.Idx) : Continuous (I i) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' (hI₀ i) left_mem_uIcc
    rw [uIcc_of_le (show (0:ℝ) ≤ T from T.2)] at hc
    have hm : Continuous (fun t : ℝ≥0 => ((min t T:ℝ≥0):ℝ)) :=
      NNReal.continuous_coe.comp (continuous_id.min continuous_const)
    have hmap : MapsTo (fun t : ℝ≥0 => ((min t T:ℝ≥0):ℝ)) univ (Icc 0 (T:ℝ)) :=
      fun t _ => ⟨(min t T).2,NNReal.coe_le_coe.2 (min_le_right _ _)⟩
    exact continuousOn_univ.1 (hc.comp hm.continuousOn hmap)
  let W (t : ℝ≥0) := z.1+Real.sqrt q*B (min t T)+q*μ*(min t T:ℝ≥0)-
    (∑ i : a.Idx,a.ρ i*I i t)/2
  let V (n : ℕ) (t : ℝ≥0) := if hn : n<a.data.length then z.2 ⟨n,hn⟩+I ⟨n,hn⟩ t else 0
  have hWc : Continuous W := by
    have hsum : Continuous (fun t : ℝ≥0 => ∑ i : a.Idx,a.ρ i*I i t) :=
      continuous_finset_sum _ (fun i _ => continuous_const.mul (hIc i))
    exact (((continuous_const.add (continuous_const.mul (hB.comp (continuous_id.min continuous_const)))).add
      (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))).sub
      (hsum.div_const _))
  have hVc (n : ℕ) : Continuous (V n) := by
    by_cases hn : n<a.data.length
    · simp only [V,dif_pos hn]
      exact continuous_const.add (hIc ⟨n,hn⟩)
    · simp only [V,dif_neg hn]
      exact continuous_const
  let X : Radial := ⟨W,V,⊤⟩
  have hXf : X.frozen a := by
    refine ⟨hWc,hVc,fun n hn => ?_,fun t ht => ?_⟩
    · funext t
      simp [X,V,not_lt.2 hn]
    · exact (ENNReal.coe_ne_top (top_unique ht)).elim
  have hEq (t : ℝ≥0) (ht : t < T) : X.W t=R.W t ∧ ∀ i,X.V i t=R.V i t := by
    obtain ⟨_,_,hf,hw⟩ := h t ht t le_rfl
    have hww : X.W t=R.W t := by
      change W t=R.W t
      simpa only [W,I,min_eq_left ht.le] using hw.symm
    refine ⟨hww,fun n => ?_⟩
    by_cases hn : n<a.data.length
    · have hh := (hf ⟨n,hn⟩).2
      simp only [X,V,dif_pos hn]
      simpa only [I,min_eq_left ht.le] using hh.symm
    · simp only [X,V,dif_neg hn]
      exact (hUnused n (not_lt.1 hn) t ht).symm
  have hopen : RawOpen q μ a B z X T := by
    intro t ht
    exact (h t ht).congr_on fun u hu => ⟨(hEq u (hu.trans_lt ht)).1.symm,
      fun i => ((hEq u (hu.trans_lt ht)).2 i).symm⟩
  have hXbound (i : a.Idx) : ∃ C : ℝ, ∀ t < T,
      (∫ r in (0:ℝ)..t, |Real.cot (X.gap a i r.toNNReal/2)|) ≤ C := by
    obtain ⟨C,hC⟩ := hbound i
    refine ⟨C,fun t ht => ?_⟩
    have he : (∫ r in (0:ℝ)..t, |Real.cot (X.gap a i r.toNNReal/2)|)=
      ∫ r in (0:ℝ)..t, |Real.cot (R.gap a i r.toNNReal/2)| := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (show (0:ℝ) ≤ t from t.2)] at hr
      have hrt := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans_lt ht
      change |Real.cot (X.gap a i r.toNNReal/2)|=|Real.cot (R.gap a i r.toNNReal/2)|
      have hg : X.gap a i r.toNNReal=R.gap a i r.toNNReal := by
        unfold Radial.gap
        rw [(hEq _ hrt).1,(hEq _ hrt).2]
      rw [hg]
    rw [he]
    exact hC t ht
  refine ⟨X,hXf,rfl,hopen.close hT hXf hB hXbound,hEq,fun t ht => ⟨?_,fun n => ?_⟩⟩
  · simp only [X,W,I,min_eq_right ht,min_self]
  · by_cases hn : n<a.data.length
    · simp only [X,V,dif_pos hn,I,min_eq_right ht,min_self]
    · simp only [X,V,dif_neg hn]

end IGBlueprint.Lib.N21_1Pair
