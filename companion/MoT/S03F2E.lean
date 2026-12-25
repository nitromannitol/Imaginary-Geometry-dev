import MoT.S03F2D
import MoT.S03F1J
import MoT.S03F2C

/-!
# F2, part E: the splitting in the plane
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (IsZeroBoundaryGFF restrictTo IsWholePlaneGFF)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F2

open MoT.S03F1

theorem gauss_wp {σ : Measure ℂ} (hσ : IsPin ⊤ σ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → PlaneField} (hm : Measurable G) (hG : IsGauss ⊤ (pinKer kerC σ) P G) :
    IsWholePlaneGFF G P :=
  (free_plane_iff_aux hm).1 (hG.free (ker_kerC ⊤) (good_pin hσ))

/-- local fields of the pinned field in a family of bounded open sets -/
theorem exists_parts {σ : Measure ℂ} (hσ : IsPin ⊤ σ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → PlaneField} (hm : Measurable G) (hG : IsGauss ⊤ (pinKer kerC σ) P G)
    {ι : Type} [Fintype ι] {V : ι → Window} (hV : ∀ i, Bornology.IsBounded (V i : Set ℂ))
    (h0 : ∀ i, σ (V i : Set ℂ) = 0) (hd : Pairwise fun i j => Disjoint (V i : Set ℂ) (V j)) :
    ∃ Y : ι → Ω → PlaneField, (∀ i, Part P G (V i) (Y i)) ∧
      iIndepFun Y P ∧ IndepFun (fun ω i => Y i ω) (fun ω => G ω - ∑ i, Y i ω) P := by
  have := hG.prob
  choose Y hY using fun i => exists_part (P := P) (gauss_wp hσ hm hG) (hV i)
  exact ⟨Y, hY, parts_indep hσ hG hV h0 hd hY⟩

/-- in the set `V i` only `Y i` counts -/
theorem parts_inside {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → PlaneField}
    {ι : Type} [Fintype ι] {V : ι → Window} (hd : Pairwise fun i j => Disjoint (V i : Set ℂ) (V j))
    {Y : ι → Ω → PlaneField} (hY : ∀ i, Part P G (V i) (Y i)) (i : ι) (ω : Ω) {φ : PlaneTest}
    (hφ : tsupport φ ⊆ (V i : Set ℂ)) : (G ω - ∑ j, Y j ω) φ = (G ω - Y i ω) φ := by
  rw [rest_apply, Finset.sum_eq_single i]
  · rfl
  · intro j _ hj
    refine (hY j).off ω φ (Disjoint.mono_left hφ ?_)
    exact (hd hj.symm).closure_right (V i).isOpen
  · intro h; exact absurd (Finset.mem_univ i) h

theorem split_plane {σ : Measure ℂ} (hσ : IsPin ⊤ σ) {μ : Measure PlaneField}
    (hG : IsGauss ⊤ (pinKer kerC σ) μ id) {ι : Type} [Fintype ι] (C : ι → Cell)
    (hC : ∀ i, (C i).Fits ⊤) (hd : Pairwise fun i j => Disjoint (points (C i).dom) (points (C j).dom))
    (h0 : ∀ i, σ (points (C i).full) = 0) :
    ∃ (Z : ∀ i, PlaneField → Fld (C i).dom) (R : PlaneField → PlaneField), Splits μ id C Z R := by
  have hne : ¬ (⊤ : Window) = hWin := fun h => by
    have h1 : (0 : ℂ) ∈ hWin := h ▸ mem_univ (0 : ℂ)
    exact lt_irrefl (0 : ℝ) h1
  have hex : ∀ i, ∃ z r, C i = .disk z r := fun i => by
    have := hC i
    cases h : C i with
    | disk z r => exact ⟨z, r, rfl⟩
    | half x r => rw [h] at this; exact absurd this hne
  choose z r hzr using hex
  obtain rfl : C = fun i => .disk (z i) (r i) := funext hzr
  obtain ⟨Y, hY, hi, hR⟩ := exists_parts hσ measurable_id hG (V := fun i => ballWin (z i) (r i))
    (fun i => ball_bdd _ _) h0 hd
  have hrm : ∀ V : Window, Measurable (restrictTo V : PlaneField → Fld V) := fun V => by
    have := Lib.N2_3R.measurable_restrictField (U := ⊤) (V := V) le_top
    rwa [funext (restrictField_eq_restrictTo V)] at this
  have hRm : Measurable fun ω : PlaneField => id ω - ∑ i, Y i ω :=
    Lib.N2_3R.measurable_fld_iff.2 fun φ => by
      simp only [rest_apply]
      exact (measurable_eval φ).sub
        (Finset.measurable_sum _ fun i _ => (measurable_eval φ).comp (hY i).meas)
  refine ⟨fun i ω => restrictTo (ballWin (z i) (r i)) (Y i ω), fun ω => id ω - ∑ i, Y i ω,
    fun i => (hY i).zb, ?_, ?_, hRm, fun i => Eventually.of_forall fun ω => ?_, fun i => ?_,
    Eventually.of_forall fun ω φ hφ => ?_, fun i => ⟨_, (hrm _).comp (hY i).meas,
      Eventually.of_forall fun ω => rfl⟩, ⟨_, hRm, Eventually.of_forall fun ω => rfl⟩⟩
  · exact hi.comp (fun i => restrictTo (ballWin (z i) (r i))) fun i => hrm _
  · exact hR.comp (φ := fun y i => restrictTo (ballWin (z i) (r i)) (y i)) (ψ := id)
      (measurable_pi_iff.2 fun i => (hrm _).comp (measurable_pi_apply i)) measurable_id
  · refine DFunLike.ext _ _ fun φ => ?_
    rw [restrictField_eq_restrictTo, restrictField_eq_restrictTo]
    have h1 := parts_inside hd hY i ω (φ := LQGMetric.GM.testIncl _ ⊤ φ)
      (by rw [LQGMetric.GM.coe_testIncl le_top]; exact φ.tsupport_subset)
    change id ω (LQGMetric.GM.testIncl _ ⊤ φ) = Y i ω (LQGMetric.GM.testIncl _ ⊤ φ) +
      (id ω - ∑ j, Y j ω) (LQGMetric.GM.testIncl _ ⊤ φ)
    rw [h1]
    change _ = _ + (id ω _ - Y i ω _)
    ring
  · filter_upwards [(hY i).harm] with ω ⟨g, hg, hgφ⟩
    refine ⟨g, hg, eq_regular fun φ => ?_⟩
    refine Eq.trans ?_ (hgφ φ)
    rw [restrictField_eq_restrictTo]
    exact parts_inside hd hY i ω (φ := LQGMetric.GM.testIncl _ ⊤ φ)
      (by rw [LQGMetric.GM.coe_testIncl le_top]; exact φ.tsupport_subset)
  · rw [rest_apply, Finset.sum_eq_zero fun i _ => (hY i).off ω φ (hφ i), sub_zero]

end MoT.S03F2
