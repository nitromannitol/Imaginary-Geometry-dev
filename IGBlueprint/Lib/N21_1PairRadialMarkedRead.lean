import IGBlueprint.Lib.N21_1PairRadialMarkedDrift
import IGBlueprint.Lib.N21_1PairGroup

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A frozen radial solution whose two endpoint groups and all other
labels remain in the prescribed initial window solves the full
extended marked system, with exactly the frozen group weights. -/
theorem markedPairPath_of_radial {a : CircleWord} {i₀ i₁ : a.Idx} {q μ : ℝ} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hB0 : B 0=0) (hi₀ : a.gap i₀=0) (hi₁ : a.gap i₁=2*π)
    {T : ℝ≥0} (hT : (T:ℝ≥0∞) ≤ R.life) {rem : ℝ → ℝ}
    (hc : ∀ x ∈ Ioc 0 (1/10:ℝ), 2/x+rem x=Real.cot (x/2))
    (dr : MarkedPairDrifts a.Idx) {ε : ℝ}
    (hF : ∀ v, dr.driver v=-(∑ i : a.Idx, (a.ρ i/2)*dr.marks v i))
    (hG0 : ∀ v i, (a.gap i=0 ∨ a.gap i=2*π) → dr.marks v i=0)
    (hG : ∀ v i, ¬(a.gap i=0 ∨ a.gap i=2*π) → v.2.2.2 i-v.2.2.1 ∈ Icc ε (2*π-ε) →
      dr.marks v i=Real.cot ((v.2.2.2 i-v.2.2.1)/2))
    (hsmall : ∀ t ≤ T, 2*π-R.gap a i₁ t ≤ 1/10 ∧ R.gap a i₀ t ≤ 1/10)
    (hinterior : ∀ i, ¬(a.gap i=0 ∨ a.gap i=2*π) → ∀ t ≤ T, R.gap a i t ∈ Icc ε (2*π-ε)) :
    MarkedPairPath q μ (a.atGap 0) (a.atGap (2*π)) rem dr B (markedRadialState a i₀ i₁ R) T := by
  classical
  let V := markedRadialState a i₀ i₁ R
  have hVc : Continuous V := continuous_markedRadialState hs.1
  have hbefore (t : ℝ≥0) (ht : t ≤ T) : (t:ℝ≥0∞) ≤ R.life := (ENNReal.coe_le_coe.2 ht).trans hT
  have hgap (i : a.Idx) (t : ℝ≥0) (ht : t ≤ T) : R.gap a i t ∈ Icc 0 (2*π) := by
    simpa only [cutLabel_gap] using (hs.2 t (hbefore t ht)).1.2 (cutLabel R a t i)
  have hpx := ((hs.2 T hT).2.2.1 i₁).1
  have hpy := ((hs.2 T hT).2.2.1 i₀).1
  have hxp : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < (V u.toNNReal).1 := by
    filter_upwards [hpx.1] with u hu
    exact sub_pos.2 hu.2
  have hyp : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < (V u.toNNReal).2.1 := hpy.1.mono fun _ hu => hu.1
  refine ⟨fun t ht => ⟨sub_nonneg.2 (hgap i₁ t ht).2,(hgap i₀ t ht).1⟩,hxp.and hyp,hpx.2.2,hpy.2.1,?_⟩
  have he : ∀ᵐ u : ℝ ∂volume, u ∈ Icc 0 (T:ℝ) →
      (2/(V u.toNNReal).1+rem (V u.toNNReal).1=Real.cot ((V u.toNNReal).1/2)) ∧
      (2/(V u.toNNReal).2.1+rem (V u.toNNReal).2.1=Real.cot ((V u.toNNReal).2.1/2)) := by
    apply (ae_restrict_iff' measurableSet_Icc).1
    filter_upwards [hxp,hyp,ae_restrict_mem measurableSet_Icc] with u hu hu' hmem
    have hh := hsmall _ (Real.toNNReal_le_iff_le_coe.2 hmem.2)
    exact ⟨hc _ ⟨hu,hh.1⟩,hc _ ⟨hu',hh.2⟩⟩
  have hV0 : V 0=markedRadialStart a := markedRadialState_zero hi₀ hi₁ hs hB0
  have hGi (i : a.Idx) (t : ℝ≥0) (ht : t ≤ T) :
      dr.marks (V t) i=if a.gap i=0 ∨ a.gap i=2*π then 0 else Real.cot (R.gap a i t/2) := by
    by_cases hi : a.gap i=0 ∨ a.gap i=2*π
    · exact (hG0 _ i hi).trans (by simp [hi])
    · simp only [hi,if_false]
      have he' : (V t).2.2.2 i-(V t).2.2.1=R.gap a i t := by simp [V,markedRadialState,hi,Radial.gap]
      rw [← he']
      exact hG _ i hi (he'.symm ▸ hinterior i hi t ht)
  have hIntG (i : a.Idx) (t : ℝ≥0) (ht : t ≤ T) :
      (∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) i) =
        if a.gap i=0 ∨ a.gap i=2*π then 0 else cotInt (R.gap a i) t := by
    by_cases hi : a.gap i=0 ∨ a.gap i=2*π
    · simp only [hi,if_true]
      calc
        _ = ∫ u in (0:ℝ)..t, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          exact hG0 _ i hi
        _ = _ := by simp
    · simp only [hi,if_false,cotInt]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
      simpa only [hi,if_false] using hGi i u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
  intro t ht
  have hI : (∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+rem (V u.toNNReal).1) = cotInt (fun s => 2*π-R.gap a i₁ s) t := by
    unfold cotInt
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with u hu hmem
    rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hmem
    exact (hu ⟨hmem.1.le,hmem.2.trans (NNReal.coe_le_coe.2 ht)⟩).1
  have hJ : (∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+rem (V u.toNNReal).2.1)=cotInt (R.gap a i₀) t := by
    unfold cotInt
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with u hu hmem
    rw [uIoc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hmem
    exact (hu ⟨hmem.1.le,hmem.2.trans (NNReal.coe_le_coe.2 ht)⟩).2
  have hi (i : a.Idx) : IntervalIntegrable (fun u : ℝ => dr.marks (V u.toNNReal) i) volume 0 t :=
    ((continuous_apply i).comp (dr.marks_lip.continuous.comp (hVc.comp continuous_real_toNNReal))).intervalIntegrable _ _
  have hK : (∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal)) =
      -(∑ i : a.Idx, if a.gap i=0 ∨ a.gap i=2*π then 0 else a.ρ i*cotInt (R.gap a i) t)/2 := by
    simp_rw [hF]
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_finset_sum (fun i _ => (hi i).const_mul (a.ρ i/2))]
    simp_rw [intervalIntegral.integral_const_mul,hIntG _ t ht]
    rw [neg_div,Finset.sum_div]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi' : a.gap i=0 ∨ a.gap i=2*π <;> simp [hi'] <;> ring
  have hZ : (V t).2.2.2=(V 0).2.2.2+∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) := by
    have him : IntervalIntegrable (fun u : ℝ => dr.marks (V u.toNNReal)) volume 0 t :=
      (dr.marks_lip.continuous.comp (hVc.comp continuous_real_toNNReal)).intervalIntegrable _ _
    funext i
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : a.Idx => ℝ) i).intervalIntegral_comp_comm him
    change (∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal) i)=(∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)) i at hp
    rw [Pi.add_apply,← hp,hIntG i t ht,hV0]
    by_cases hh : a.gap i=0 ∨ a.gap i=2*π
    · simp [V,markedRadialState,markedRadialStart,hh]
    · simp only [V,markedRadialState,markedRadialStart,hh,if_false]
      rw [((hs.2 t (hbefore t ht)).2.2.1 i).2]
      ring
  have hg := radial_grouped_equations hs hi₀ hi₁ (hbefore t ht)
  dsimp only at hg ⊢
  rw [hI,hJ,hK]
  change markedRadialState a i₀ i₁ R 0=markedRadialStart a at hV0
  rw [hV0]
  have hZ' : (markedRadialState a i₀ i₁ R t).2.2.2=(markedRadialStart a).2.2.2+
      ∫ u in (0:ℝ)..t, dr.marks (markedRadialState a i₀ i₁ R u.toNNReal) := by
    change (V t).2.2.2=(markedRadialStart a).2.2.2+∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)
    exact hV0 ▸ hZ
  exact ⟨by simpa only [markedRadialStart,markedRadialState,zero_add] using hg.1,
    by simpa only [markedRadialStart,markedRadialState,zero_sub,neg_mul] using hg.2.1,hg.2.2,hZ'⟩

end IGBlueprint.Lib.N21_1Pair
