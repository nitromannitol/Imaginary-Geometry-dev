import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N1_1Lift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- A multiple visit in the intrinsic curve clock implies two
distinct real capacity visits. No seed visit is possible. -/
theorem exists_ordered_repeat {e : PlaneRay} (hg : e.generated)
    (hn : ∀ t, e.η t ≠ 0) {T : ℝ} {p : Sph} (hp : 1 < (e.prefixTo T).visits p) :
    ∃ s t : ℝ, s < t ∧ t ≤ T ∧ pt (e.η s) = p ∧ pt (e.η t) = p := by
  obtain ⟨f,hf,hval⟩ := prefix_raw_values hg T
  have hf0 : f 0 = pt 0 := by rw [hval]; simp [N24_5Ray.arcFun]
  have hf1 : f 1 = pt (e.η T) := by rw [hval]; norm_num [N24_5Ray.arcFun]
  have hL : 0 < Curve.clock f 1 := by
    apply lt_of_le_of_ne (N4_3Rep.clock_nonneg f 1)
    intro he
    have hc : Curve.clock f 0 = Curve.clock f 1 := by rw [N4_3Rep.clock_zero,← he]
    have hh := N4_3Rep.eq_of_clock_eq f (a := 0) (b := 1) (by simp) hc
    rw [hf0,hf1] at hh
    exact hn T (OnePoint.coe_injective hh).symm
  have hns : ¬ ((e.prefixTo T).times p).Subsingleton := fun h =>
    (not_lt_of_ge (Set.encard_le_one_iff_subsingleton.2 h)) hp
  obtain ⟨a,ha,b,hb,hab⟩ := not_subsingleton_iff.1 hns
  obtain ⟨u,hu⟩ := N4_3Rep.Phi_surj f hL ⟨a,ha.1⟩
  obtain ⟨v,hv⟩ := N4_3Rep.Phi_surj f hL ⟨b,hb.1⟩
  have huv : u ≠ v := fun h => hab (congrArg Subtype.val (hu.symm.trans (h ▸ hv)))
  have hU : f u = p := by
    have he := ha.2
    rw [hf,show a = (⟨a,ha.1⟩ : unitInterval).1 from rfl,N1_2.run_eq_rep,
      ← hu,N1_1.rep_ofRaw_Phi hL] at he
    exact he
  have hV : f v = p := by
    have he := hb.2
    rw [hf,show b = (⟨b,hb.1⟩ : unitInterval).1 from rfl,N1_2.run_eq_rep,
      ← hv,N1_1.rep_ofRaw_Phi hL] at he
    exact he
  have hpos (x y : unitInterval) (hne : x ≠ y) (hx : f x = p) (hy : f y = p) : 0 < (x : ℝ) := by
    by_contra! h
    have hx0 : x = 0 := Subtype.ext (le_antisymm h x.2.1)
    have hy0 : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (fun he => hne (hx0.trans (Subtype.ext he.symm).symm))
    rw [hx0,hf0] at hx
    rw [hval,N24_5Ray.arcFun,if_neg (not_le.2 hy0),← hx] at hy
    exact hn _ (OnePoint.coe_injective hy)
  have hu0 := hpos u v huv hU hV
  have hv0 := hpos v u huv.symm hV hU
  have htime (x : unitInterval) (hx : 0 < (x : ℝ)) : T+Real.log (x : ℝ) ≤ T := by
    linarith [Real.log_nonpos hx.le x.2.2]
  rw [hval,N24_5Ray.arcFun,if_neg (not_le.2 hu0)] at hU
  rw [hval,N24_5Ray.arcFun,if_neg (not_le.2 hv0)] at hV
  rcases lt_or_gt_of_ne huv with h | h
  · exact ⟨T+Real.log (u : ℝ),T+Real.log (v : ℝ),add_lt_add_right (Real.log_lt_log hu0 h) T,
      htime v hv0,hU,hV⟩
  · exact ⟨T+Real.log (v : ℝ),T+Real.log (u : ℝ),add_lt_add_right (Real.log_lt_log hv0 h) T,
      htime u hu0,hV,hU⟩

end IGBlueprint.Lib.N23_1
