import IGBlueprint.Lib.N21_1PairRawPrefix

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

theorem noCollisionTime_congr_on {X Y : Angle} {t : ℝ≥0}
    (hEq : ∀ u ≤ t, X u=Y u) (h : noCollisionTime X t) :
    noCollisionTime Y t := by
  have he (u : ℝ) (hu : u∈Icc 0 (t:ℝ)) : X u.toNNReal=Y u.toNNReal :=
    hEq _ (Real.toNNReal_le_iff_le_coe.2 hu.2)
  have hi (u : ℝ) (hu : u∈uIoc 0 (t:ℝ)) : X u.toNNReal=Y u.toNNReal := by
    rw [uIoc_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)] at hu
    exact he u ⟨hu.1.le,hu.2⟩
  refine ⟨?_,h.2.1.congr (fun u hu => congrArg Inv.inv (hi u hu)),
    h.2.2.congr (fun u hu => congrArg (fun x : ℝ => (2*π-x)⁻¹) (hi u hu))⟩
  filter_upwards [h.1,ae_restrict_mem measurableSet_Icc] with u hu hmem
  exact he u hmem ▸ hu

theorem cotInt_congr_on {X Y : Angle} {t : ℝ≥0}
    (hEq : ∀ u ≤ t, X u=Y u) : cotInt X t=cotInt Y t := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)] at hu
  exact congrArg (fun x : ℝ => Real.cot (x/2)) (hEq _ (Real.toNNReal_le_iff_le_coe.2 hu.2))

theorem RawPrefix.congr_on {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X Y : Radial} {T : ℝ≥0} (h : RawPrefix q μ a B z X T)
    (he : ∀ t ≤ T, X.W t=Y.W t ∧ ∀ i, X.V i t=Y.V i t) :
    RawPrefix q μ a B z Y T := by
  intro t ht
  have hgap (i : a.Idx) (u : ℝ≥0) (hu : u ≤ t) : X.gap a i u=Y.gap a i u := by
    unfold Radial.gap
    rw [(he u (hu.trans ht)).1,(he u (hu.trans ht)).2]
  have hc (i : a.Idx) : cotInt (X.gap a i) t=cotInt (Y.gap a i) t :=
    cotInt_congr_on (hgap i)
  have hcut : X.atCut a t=Y.atCut a t := by
    unfold Radial.atCut
    rw [(he t ht).1]
    apply congrArg (CircleWord.mk (Y.W t))
    apply congrArg List.ofFn
    funext i
    rw [(he t ht).2 i.val]
  obtain ⟨ho,hk,hf,hw⟩ := h t ht
  rw [hcut] at ho hk
  refine ⟨ho,hk,fun i => ⟨noCollisionTime_congr_on (hgap i) (hf i).1,?_⟩,?_⟩
  · rw [← (he t ht).2 i.val,← hc i]
    exact (hf i).2
  · rw [← (he t ht).1]
    simpa only [hc] using hw

theorem RawPrefix.no_opposite {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X : Radial} {T : ℝ≥0} (h : RawPrefix q μ a B z X T) (hX : X.frozen a)
    (hT : 0<T) :
    ¬((∃ i : a.Idx, X.gap a i T=0) ∧ (∃ j : a.Idx, X.gap a j T=2*π)) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  have hh := radial_gap_distance_lt_turn_of_forces ⟨hX.1,hX.2.1⟩
    (fun u hu => (h u hu).2.2.1) i j hT
  rw [hi,hj,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 2*π)] at hh
  exact (lt_irrefl _) hh

end IGBlueprint.Lib.N21_1Pair
