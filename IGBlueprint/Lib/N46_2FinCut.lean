import IGBlueprint.Lib.N22_1FinMean
import IGBlueprint.Lib.N31_1FinC3
import IGBlueprint.Lib.N46_2FinPin

/-!
# Node 46.2: the outside of the pin disk

`site i`: the outside of the half-size disk of the pin disk `i`; it is admissible (`adm_site`). `cutTo`: multiplication of a test
by a smooth function supported in a window gives a test of the window, continuously. `ext`: hence a field on `site i`
gives a field on the plane, the same outside the pin disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real ContDiff Distributions

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

section Cut
variable {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)

/-- The compact set of a product. -/
def capK (η : ℂ → ℝ) (K : Compacts ℂ) : Compacts ℂ := ⟨K ∩ tsupport η, K.isCompact.inter_right (isClosed_tsupport η)⟩

theorem cutK_supp {K : Compacts ℂ} (f : 𝓓_{K}(ℂ, ℝ)) : EqOn (fun z => f z * η z) 0 (capK η K : Set ℂ)ᶜ := fun z hz => by
  show f z * η z = 0
  by_cases h : z ∈ tsupport η
  · rw [f.zero_on_compl fun hK => hz ⟨hK, h⟩]; exact zero_mul _
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

def cutK (K : Compacts ℂ) : 𝓓_{K}(ℂ, ℝ) →L[ℝ] 𝓓_{capK η K}(ℂ, ℝ) where
  toFun f := ⟨fun z => f z * η z, f.contDiff.mul hη, cutK_supp f⟩
  map_add' f g := by ext z; exact add_mul _ _ _
  map_smul' c f := by ext z; exact mul_assoc _ _ _
  cont := by
    rw [ContDiffMapSupportedIn.continuous_iff_comp]
    intro i
    have h := (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (E := ℂ) (F := ℝ) (K := K)).continuous.comp
      (ContDiffMapSupportedIn.bilinLeftCLM (K := K) (ContinuousLinearMap.mul ℝ ℝ) hη).continuous
    refine h.congr fun f => ?_
    ext1 z
    simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
    rfl

/-- Multiplication by a smooth function supported in `O`. -/
def cutTo {O : Window} (hO : tsupport η ⊆ points O) : PlaneTest →L[ℝ] Test O :=
  TestFunction.limitCLM ℝ
    (fun φ => ⟨fun z => φ z * η z, φ.contDiff.mul hη, φ.hasCompactSupport.mul_right, tsupport_mul_subset_right.trans hO⟩)
    (fun K _ => (TestFunction.ofSupportedInCLM ℝ (inter_subset_right.trans hO : ((capK η K : Compacts ℂ) : Set ℂ) ⊆ _)).comp (cutK hη K))
    fun _ _ _ => rfl

theorem cutTo_apply {O : Window} (hO : tsupport η ⊆ points O) (φ : PlaneTest) (z : ℂ) : cutTo hη hO φ z = φ z * η z := rfl

end Cut

/-! ### The outside of a disk -/

/-- The outside of the half-size disk. -/
def site (i : ℕ) : Window := ⟨(Metric.closedBall (pinBasis i).1 ((pinBasis i).2 / 2))ᶜ, Metric.isClosed_closedBall.isOpen_compl⟩

theorem points_site (i : ℕ) : points (site i) = (Metric.closedBall (pinBasis i).1 ((pinBasis i).2 / 2))ᶜ := rfl

theorem adm_site {i : ℕ} (hi : 0 < (pinBasis i).2) : LQGMetric.ZBAdmissible (site i) := by
  set c := (pinBasis i).1
  set ρ := (pinBasis i).2
  have hc : c ∉ points (site i) := fun h => h (Metric.mem_closedBall_self (by positivity))
  have hne : ∀ z ∈ points (site i), z - c ≠ 0 := fun z hz h => hc (sub_eq_zero.1 h ▸ hz)
  let V : Opens ℂ := ⟨Metric.ball 0 (2 / ρ) \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hj : SupercriticalConformalCovariance.IsConformalBijection (fun z => (z - c)⁻¹) (site i) V := by
    refine ⟨fun z hz => ((differentiableAt_id.sub_const c).inv (hne z hz)).differentiableWithinAt, fun z hz => ?_,
      fun x _ y _ h => sub_left_injective (inv_injective h), fun w hw => ⟨w⁻¹ + c, ?_, by simp⟩⟩
    · have h1 : ρ / 2 < ‖z - c‖ := by
        rw [← dist_eq_norm]; exact not_le.1 hz
      refine ⟨?_, inv_ne_zero (hne z hz)⟩
      rw [mem_ball_zero_iff, norm_inv, ← inv_div]
      exact inv_strictAnti₀ (by positivity) h1
    · show ¬ dist (w⁻¹ + c) c ≤ ρ / 2
      have h1 : ‖w‖ < 2 / ρ := mem_ball_zero_iff.1 hw.1
      have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw.2
      rw [dist_eq_norm, add_sub_cancel_right, norm_inv, not_le, ← inv_div]
      exact inv_strictAnti₀ h2 h1
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf hj
    (LQGMetric.zbAdmissible_of_isBounded (Metric.isBounded_ball.subset sdiff_subset))

/-- A cut function of the disk. -/
theorem exists_eta {i : ℕ} (hi : 0 < (pinBasis i).2) : ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ points (site i) ∧
    ∀ z ∉ points (disk i), η z = 1 := by
  set c := (pinBasis i).1
  set ρ := (pinBasis i).2
  let f : ContDiffBump c := ⟨2 * ρ / 3, 3 * ρ / 4, by positivity, by linarith⟩
  refine ⟨fun z => 1 - f z, contDiff_const.sub f.contDiff, ?_, fun z hz => ?_⟩
  · have h : tsupport (fun z => 1 - f z) ⊆ (Metric.ball c (2 * ρ / 3))ᶜ := by
      refine closure_minimal (fun z hz hzb => hz ?_) Metric.isOpen_ball.isClosed_compl
      show 1 - f z = 0
      rw [f.one_of_mem_closedBall (Metric.ball_subset_closedBall hzb), sub_self]
    refine h.trans (compl_subset_compl.2 fun z hz => ?_)
    have h1 : dist z c ≤ ρ / 2 := hz
    exact Metric.mem_ball.2 (by linarith)
  · rw [points_disk] at hz
    have h1 : ρ ≤ dist z c := not_lt.1 hz
    show 1 - f z = 1
    rw [f.zero_of_le_dist (show 3 * ρ / 4 ≤ dist z c by linarith), sub_zero]

/-- A continuous way to give a field on the plane from a field on `site i`. -/
structure Ext (i : ℕ) where
  L : PlaneTest →L[ℝ] Test (site i)
  same : ∀ φ : PlaneTest, ∀ z ∉ points (disk i), L φ z = φ z
  supp : ∀ φ : PlaneTest, tsupport (L φ) ⊆ tsupport φ

theorem exists_ext {i : ℕ} (hi : 0 < (pinBasis i).2) : Nonempty (Ext i) := by
  obtain ⟨η, h1, h2, h3⟩ := exists_eta hi
  exact ⟨⟨cutTo h1 h2, fun φ z hz => by rw [cutTo_apply, h3 z hz, mul_one], fun φ => tsupport_mul_subset_left (f := φ) (g := η)⟩⟩

def Ext.map {i : ℕ} (e : Ext i) (T : Fld (site i)) : PlaneField := T.comp e.L

theorem Ext.measurable {i : ℕ} (e : Ext i) : Measurable e.map :=
  N2_3R.measurable_fld_iff.2 fun φ => N25_2.measurable_eval (e.L φ)

end IGBlueprint.Lib.N46_2Fin
