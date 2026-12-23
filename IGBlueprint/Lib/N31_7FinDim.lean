import IGBlueprint.Lib.N31_7FinDefs
import IGBlueprint.Lib.N28_4FinDimD
import IGBlueprint.Lib.N28_4FinRkA
import IGBlueprint.Lib.N9_5FinSob
import IGBlueprint.Lib.N21_2FinRepr

/-!
# Node 31.7: thin sets

`dimStep`: a ray is a thin set (node 28.4). `sobStep`: the field is locally in `H^{-1/8}` (nodes 4.7 and 9.5). `remStep`: a
distribution in `H^{-1/8}` which is a bounded function near each point of a disc off a thin closed set is this function on the
whole disc (node 4.7).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

/-- **Step 6: a ray is a thin set.** -/
theorem dimStep : DimStep := by
  intro k hk F hF θ z
  have h1 := ae_read (good hk) hF z (θ * (sd k).σ) (Q := fun y => dimH (range y.1.η) ≤ ENNReal.ofReal (1 + (sd k).q / 8))
    (Rk.ae_entrance_fst (good hk) (ae_dimH_range (good hk) hk.2))
  filter_upwards [h1] with g hg
  have h2 : range (ln F θ z g) = (fun w => w + z) '' range (ray F θ z g).η := by
    rw [← range_comp]; rfl
  have h3 : dimH (range (ln F θ z g)) = dimH (range (ray F θ z g).η) := by
    rw [h2]; exact (isometry_add_right z).dimH_image _
  have h4 : (sd k).q = k := rfl
  rw [tr, insert_eq, dimH_union, dimH_singleton, h3]
  refine max_lt (by norm_num) (lt_of_le_of_lt hg ?_)
  rw [h4]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith [hk.2])

/-- **Step 7: the regularity of the field.** -/
theorem sobStep : SobStep := fun _ _ h =>
  (N9_5Fin.neg_smooth h.1.2 h.2.2.2).mono fun _ hT => hT _ (by norm_num)

/-- The restriction of a distribution in `H^{-s}` to a smaller window. -/
theorem sob_restrict {U W : Window} (hWU : W ≤ U) {s : ℝ} {T : Fld U} (hT : NegSobolev s T) :
    NegSobolev s (restrictField W T) := by
  intro K hK hKc
  obtain ⟨C, hC, h⟩ := hT K (hK.trans hWU) hKc
  refine ⟨C, hC, fun φ hφ => ?_⟩
  have h1 : (⇑(asTest U φ) : ℂ → ℝ) = φ := funext fun z => N4_7.asTest_apply hWU φ z
  have h2 := h (asTest U φ) (by rw [h1]; exact hφ)
  rw [h1] at h2
  rw [N4_7.restrictField_apply hWU]
  exact h2

/-- **Step 8: no part on a thin set.** -/
theorem remStep : RemStep := by
  intro U T hT o s _ hU S hS hdim g C hg hC hloc
  let W : Window := ⟨ball o s, isOpen_ball⟩
  have hWU : W ≤ U := ball_subset_closedBall.trans hU
  have hgi : LocallyIntegrableOn g (points W) :=
    ((locallyIntegrable_const C).mono hg.aestronglyMeasurable (Eventually.of_forall fun z =>
      (hC z).trans (le_abs_self C))).locallyIntegrableOn _
  -- the two distributions on the disc
  have h1 : restrictField W T = regular W g := by
    refine N4_7.eq_of_dimH_lt (s := 1 / 8) (by norm_num) (by norm_num) (E := S)
      (by rw [hS.closure_eq]; exact inter_subset_left) hdim (sob_restrict hWU hT)
      (N9_5Fin.neg_bdd hg hC (by norm_num)) fun φ hφ => ?_
    have h2 := N21_2Fin.rep_of_local (restrictField W T - regular W g) (U := ball o s \ S) (g := fun _ => 0)
      continuousOn_const (c := 0) (fun z hz => ?_) φ
      fun z hz => ⟨φ.tsupport_subset hz, disjoint_left.1 hφ hz⟩
    · simp only [zero_mul, integral_zero, add_zero] at h2
      exact sub_eq_zero.1 h2
    · obtain ⟨ρ, hρ, hB, hr⟩ := hloc z hz
      refine ⟨ρ, hρ, hB, fun ψ hψ => ?_⟩
      have h3 : (⇑(asTest U ψ) : ℂ → ℝ) = ψ := funext fun z => N4_7.asTest_apply hWU ψ z
      have h4 := hr (asTest U ψ) (by rw [h3]; exact hψ)
      rw [h3, ← N4_7.restrictField_apply hWU] at h4
      simp only [zero_mul, integral_zero, add_zero]
      show restrictField W T ψ - regular W g ψ = 0
      rw [h4, N25_2.regular_apply hgi, sub_self]
  intro φ hφ
  let ψ : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have h2 : asTest U ψ = φ := TestFunction.ext fun z => N4_7.asTest_apply hWU ψ z
  have h3 := N4_7.restrictField_apply hWU T ψ
  rw [h2, h1, N25_2.regular_apply hgi] at h3
  exact h3.symm

end IGBlueprint.Lib.N31_7Fin
