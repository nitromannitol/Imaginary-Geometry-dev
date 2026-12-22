import IGBlueprint.Lib.N40_2RepTheta
import IGBlueprint.Lib.N31_1FinN2Ch
import IGBlueprint.Lib.N29_12FinFlow

/-!
# Node 40.2, repaired form: a shift of the plane field in the disk

`exists_theta`: the shift of the disk field is a measurable function of the state. `cut_tilt`: the field in the chart of
`H + f` is the field of `H` and this shift. `trace_lft`: the path in the disk meets the support of the shift only if the ray
meets the support of `f`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N21_3 (puncDisc GoodRay)
open IGBlueprint.Lib.N29_1 (cutExteriorField cutCorrection)

variable {S : List (ℝ × ℤ)} {j : ℕ} {y : St} {e : PlaneRay} {d : Radial}

/-- **The shift in the disk is a measurable function of the state.** -/
theorem exists_theta {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ} (hb : ∀ z, |f z| ≤ C) :
    ∃ Θ : St → DiskField, Measurable Θ ∧ ∀ (S : List (ℝ × ℤ)) (j : ℕ) (y : St) (e : PlaneRay),
      Held S j y e → Θ y = regular dWin (lft e y.2.2.1 f) := by
  classical
  obtain ⟨ψ, hψ, hψ'⟩ := exists_chartR
  let u (y : St) (w : ℂ) : ℝ := if w ∈ (puncDisc : Set ℂ) then f (ψ (y, w)) else 0
  have hum : Measurable fun z : St × ℂ => u z.1 z.2 :=
    Measurable.ite (measurable_snd puncDisc.isOpen.measurableSet) (hf.measurable.comp hψ) measurable_const
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have hub (y : St) (w : ℂ) : ‖u y w‖ ≤ C := by
    show |if _ then _ else _| ≤ C
    split_ifs
    · exact hb _
    · simpa using hC
  have hul (y : St) : LocallyIntegrableOn (u y) (points dWin) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    exact (locallyIntegrable_const C).mono (hum.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun w => (hub y w).trans (le_abs_self _))
  refine ⟨fun y => regular dWin (u y), ?_, fun S j y e h => ?_⟩
  · refine N25_2.measurable_fld_iff.2 fun φ => ?_
    simp only [N25_2.regular_apply (hul _)]
    have h1 : StronglyMeasurable fun z : St × ℂ => u z.1 z.2 * φ z.2 :=
      (hum.mul (φ.contDiff.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact h1.integral_prod_right.measurable
  · show regular dWin (u y) = _
    congr 1
    funext w
    by_cases hw : w ∈ (puncDisc : Set ℂ)
    · rw [lft_eq hw, ← hψ' S j y e h w hw]; exact ite_eq_left hw
    · rw [show lft e y.2.2.1 f w = 0 from ite_eq_right hw]; exact ite_eq_right hw

/-! ### The field in the chart -/

theorem cut_tilt (h : e.generated) (p : Seed) (s : ℝ) (H : PlaneField) {f : ℂ → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ z, |f z| ≤ C) : cutExteriorField p e s (H + regular ⊤ f) =
      cutExteriorField p e s H + restrictField punctured (regular dWin (lft e s f)) := by
  obtain ⟨hd, hi, hm⟩ := N21_2Fin.chart_conf h s
  have hc := N21_2Fin.contOn_chart_back h p s
  have hP : points punctured = (puncDisc : Set ℂ) := PlaneTurn.points_punctured
  have hpl : points punctured ⊆ points dWin := by
    rw [hP, N21_1Pair.points_diskWin]; exact sdiff_subset
  have hlc : ContinuousOn (fun w => f (localCoord (e.inv s) w)) (points punctured) :=
    hf.comp_continuousOn hd.continuousOn
  have hm' : MapsTo (localCoord (e.inv s)) (points punctured) (points (⊤ : Window)) := fun _ _ => trivial
  have h0 : (H : PlaneField) = H + regular ⊤ (fun _ => 0) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [_root_.add_apply, N25_2.regular_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
    simp
  let S₀ : Fld punctured := pullAdd punctured (localCoord (e.inv s)) (fun _ => 0) H
  have hS (φ : Test punctured) : S₀ φ = H (N31_1Fin.psh ⊤ hd hi φ) := by
    have h1 := N31_1Fin.pull_psh (A := punctured) (L := fun _ => (0:ℝ)) hd hi hm' le_rfl continuousOn_const H φ
    show pullAdd _ _ _ H φ = _
    rw [h1]
    simp only [zero_mul, integral_zero, add_zero]
    congr 2
    ext z; exact congrFun (InteractingSLE.GFF.coe_testIncl le_rfl φ) z
  have k1 := N31_1Fin.pull_mean hd hi hm' (A := punctured) le_rfl (L := fun z => -e.chartTerm p s (localCoord (e.inv s) z))
    (M := f) hc hf.continuousOn H hS
  have k2 := N31_1Fin.pull_mean hd hi hm' (A := punctured) le_rfl (L := fun z => -e.chartTerm p s (localCoord (e.inv s) z))
    (M := fun _ => (0:ℝ)) hc continuousOn_const H hS
  rw [← h0] at k2
  show pullAdd punctured (localCoord (e.inv s)) (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) (H + regular ⊤ f) =
    pullAdd punctured (localCoord (e.inv s)) (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) H + _
  have hli : LocallyIntegrable (lft e s f) := by
    classical
    have hm1 : Measurable (lft e s f) := by
      rw [hP] at hlc
      exact hlc.measurable_piecewise (g := fun _ => (0:ℝ)) continuousOn_const puncDisc.isOpen.measurableSet
    refine (locallyIntegrable_const C).mono hm1.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    refine le_trans ?_ (le_abs_self C)
    show |if _ then _ else _| ≤ C
    split_ifs
    · exact hb _
    · simpa using (abs_nonneg _).trans (hb 0)
  have e1 : regular punctured (lft e s f) = regular punctured fun w => f (localCoord (e.inv s) w) :=
    N29_12Fin.regular_congr fun w hw => lft_eq (hP ▸ hw)
  rw [k1, k2, N4_1.restrictField_regular punctured_le (hli.locallyIntegrableOn _), e1, N31_1Fin.reg_add hlc hc]
  simp only [zero_add]
  abel

/-- The continued ray has the past of the ray. -/
theorem glued_past (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) :
    N22_1Fin.SamePast (glued j e y.2.2.1 d) e y.2.2.1 := by
  have hU : EqOn (glued j e y.2.2.1 d).U e.U (Iic y.2.2.1) := fun t ht => cont_U_le (h.W0 hd) ht
  refine ⟨hU, fun t ht => cont_X_le (h.X0 hj hd) ht, fun t ht => ?_⟩
  have hg := h.glued_gen hd
  rw [← N20_0.exteriorTipM_eq_generated hg]
  exact N20_0.exteriorTipM_of_prefix h.gen (N20_0.continuous_of_generated hg).1 fun r hr =>
    congrArg cis (hU (hr.trans ht))

/-- **The path in the disk meets the support of the shift only if the ray meets the support of `f`.** -/
theorem trace_lft (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) {f : ℂ → ℝ} (hf : HasCompactSupport f) {u : ℝ≥0}
    (ht : Disjoint (tsupport f) ((glued j e y.2.2.1 d).trace (y.2.2.1 + u))) :
    Disjoint (tsupport f) (e.trace y.2.2.1) ∧ Disjoint (tsupport (lft e y.2.2.1 f)) (d.trace u) := by
  have h1 : Disjoint (tsupport f) (e.trace y.2.2.1) := by
    refine ht.mono_right (insert_subset_insert ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, (mem_Iic.1 ht).trans (by linarith [u.coe_nonneg]), (glued_past h hj hd).η ht⟩
  refine ⟨h1, disjoint_left.2 ?_⟩
  rintro _ hw ⟨v, hv, rfl⟩
  have h2 := chart_mem h.gen hf h1 hw
  refine disjoint_left.1 ht h2 (mem_insert_of_mem _ ⟨y.2.2.1 + v, ?_, cont_η_add v⟩)
  have : (v : ℝ) ≤ u := hv.2
  exact mem_Iic.2 (by linarith)

end IGBlueprint.Lib.N40_2Rep
