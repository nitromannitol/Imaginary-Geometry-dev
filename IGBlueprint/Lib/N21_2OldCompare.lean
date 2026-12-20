import IGBlueprint.Lib.N21_2GapCompare
import IGBlueprint.Lib.N21_2Passive

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N21_2
open IGBlueprint

theorem old_cut_contract {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    (h : IGBlueprint.Lib.N21_3.PassiveFrom e.U e.X s) {g : ℝ→ℝ}
    (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u) :
    AntitoneOn (fun u => |g u+e.U u-e.cut u|) (Icc s t) := by
  let T : ℝ≥0 := (t-s).toNNReal
  have hT : (T:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.mpr hst)
  let X (u : ℝ) := g (s+u)+e.U (s+u)
  let Y (u : ℝ) := e.cut (s+u)
  have hmaps : MapsTo (fun u : ℝ => s+u) (Icc 0 (T:ℝ)) (Icc s t) :=
    fun u hu => ⟨by linarith [hu.1],by linarith [hu.2,hT]⟩
  have hgc : ContinuousOn g (Icc s t) := fun u hu => (hg u hu).2.continuousWithinAt
  have hX : ContinuousOn X (Icc 0 (T:ℝ)) :=
    (hgc.add hU.continuousOn).comp (continuous_const.add continuous_id).continuousOn hmaps
  have hY' : Continuous (fun u : ℝ≥0 => e.cut (s+u)) := continuous_const.sub h.1
  have hY : ContinuousOn Y (Icc 0 (T:ℝ)) := by
    apply (hY'.comp continuous_real_toNNReal).continuousOn.congr
    intro u hu
    simp only [Function.comp_apply,Real.coe_toNNReal _ hu.1,Y]
  have hnc := IGBlueprint.Lib.N21_3.noCollisionTime_reflect ((h.2.2 T).2.1)
  have hIntY' := IGBlueprint.Lib.GapContraction.intervalIntegrable_cot hY' hnc
  have hIntY : IntervalIntegrable (fun u => Real.cot (Y u/2)) volume 0 T := by
    refine hIntY'.congr ?_
    intro u hu
    have hu' : u∈Ioc (0:ℝ) (T:ℝ) := by simpa only [uIoc_of_le (show (0:ℝ) ≤ (T:ℝ) from T.2)] using hu
    simp only [PlaneRay.cut,fullTurn,Real.coe_toNNReal _ hu'.1.le,Y]
  have hIntX : IntervalIntegrable (fun u => Real.cot (X u/2)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc T.2
    have hc := hX.div_const 2
    rw [show (fun u => Real.cot (X u/2)) = fun u => Real.cos (X u/2)/Real.sin (X u/2) from funext fun _ => Real.cot_eq_cos_div_sin _]
    exact (Real.continuous_cos.comp_continuousOn hc).div (Real.continuous_sin.comp_continuousOn hc) (fun u hu => by
      have hi := (hg (s+u) (hmaps hu)).1
      unfold fullTurn at hi
      dsimp [X]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hi.1]) (by linarith [hi.2])).ne')
  have hInterior : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),X u∈Ioo 0 (2*π) ∧ Y u∈Ioo 0 (2*π) := by
    have hna := hnc.1
    rw [ae_restrict_iff' measurableSet_Icc] at ⊢ hna
    filter_upwards [hna] with u hu huI
    exact ⟨(hg (s+u) (hmaps huI)).1,by simpa only [Y,PlaneRay.cut,fullTurn,Real.coe_toNNReal _ huI.1] using hu huI⟩
  have hEq (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) :
      X u-Y u=X 0-Y 0+∫ v in (0:ℝ)..u,Real.cot (X v/2)-Real.cot (Y v/2) := by
    have hgu := oldPoint_corrected_integral hst hU hg u.toNNReal (by rw [Real.coe_toNNReal _ hu.1]; exact (hmaps hu).2)
    have hyu := passive_cut_integral h u.toNNReal
    rw [Real.coe_toNNReal _ hu.1] at hgu hyu
    have hcongX : (∫ v in (0:ℝ)..u,Real.cot ((g (s+v.toNNReal)+e.U (s+v.toNNReal))/2))=∫ v in (0:ℝ)..u,Real.cot (X v/2) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      simp only [X,Real.coe_toNNReal _ hv.1]
    have hcongY : (∫ v in (0:ℝ)..u,Real.cot (e.cut (s+v.toNNReal)/2))=∫ v in (0:ℝ)..u,Real.cot (Y v/2) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      simp only [Y,Real.coe_toNNReal _ hv.1]
    rw [hcongX] at hgu
    rw [hcongY] at hyu
    rw [intervalIntegral.integral_sub (hIntX.mono_set (by simpa only [uIcc_of_le hu.1,uIcc_of_le (show (0:ℝ) ≤ (T:ℝ) from T.2)] using (Icc_subset_Icc (a₁ := (0:ℝ)) le_rfl hu.2)))
      (hIntY.mono_set (by simpa only [uIcc_of_le hu.1,uIcc_of_le (show (0:ℝ) ≤ (T:ℝ) from T.2)] using (Icc_subset_Icc (a₁ := (0:ℝ)) le_rfl hu.2)))]
    simp only [X,Y,add_zero]
    linarith
  have hc := abs_gapDiff_antitone T.2 hX hY hInterior (hIntX.sub hIntY) hEq
  intro u hu v hv huv
  have hmem (a : ℝ) (ha : a∈Icc s t) : a-s∈Icc 0 (T:ℝ) :=
    ⟨sub_nonneg.mpr ha.1,by rw [hT]; linarith [ha.2]⟩
  have hc' := hc (hmem u hu) (hmem v hv) (sub_le_sub_right huv s)
  simpa only [X,Y,add_sub_cancel_left,show s+(v-s)=v by ring,show s+(u-s)=u by ring] using hc'
end IGBlueprint.Lib.N21_2
