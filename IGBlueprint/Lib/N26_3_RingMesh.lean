import IGBlueprint.Lib.N26_3_RingTest
import IGBlueprint.Lib.N26_3_DenseCells
import IGBlueprint.Lib.N30_2AroundBase

/-! 26.3: a ring mesh over the cells of a compact set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

structure RingMesh (U : Window) (z : ℕ → ℂ) (φ : Test U) (d : ℝ) where
  s : Finset ℕ
  ne : s.Nonempty
  w : ℕ → ℝ
  F : PlaneTest
  a : ℝ
  r : ℝ
  ring : RingTest F 0 a r d
  unit : mass F = 1
  fit : ∀ i ∈ s, Metric.closedBall (z i) r ⊆ points U
  T : ℕ → Test U
  val : ∀ i ∈ s, ∀ x, T i x = F (x-z i)
  total : ∑ i ∈ s, w i = mass φ
  bound : ∑ i ∈ s, |w i| ≤ ∫ x, |φ x|

def RingMesh.approx {U : Window} {z : ℕ → ℂ} {φ : Test U} {d : ℝ}
    (M : RingMesh U z φ d) : Test U := ∑ i ∈ M.s, M.w i • M.T i

theorem sum_test_apply {U : Window} (s : Finset ℕ) (c : ℕ → ℝ) (T : ℕ → Test U) (x : ℂ) :
    (∑ i ∈ s, c i • T i : Test U) x = ∑ i ∈ s, c i * T i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

theorem mesh_cells {U : Window} {z : ℕ → ℂ} {φ : Test U} (hd : denseList U z)
    {K L : Set ℂ} (hc : IsCompact K) (hne : K.Nonempty)
    (hp : tsupport (⇑φ) ⊆ K) (hl : L ⊆ points U)
    {δ a r d : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hb : Metric.cthickening (2*r) K ⊆ L)
    {F : PlaneTest} (hr : RingTest F 0 a r d) (hm : mass F = 1) :
    ∃ (M : RingMesh U z φ d) (E : ℕ → Set ℂ), M.F = F ∧
      tsupport (⇑M.approx) ⊆ L ∧ (M.s : Set ℕ).PairwiseDisjoint E ∧
      (⋃ i ∈ M.s, E i) = K ∧ ∀ i ∈ M.s,
        MeasurableSet (E i) ∧ E i ⊆ Metric.ball (z i) δ ∧ M.w i = ∫ y in E i, φ y := by
  have hr0 : 0 < r := hr.1.trans hr.2.1
  have hKU : K ⊆ points U := (Metric.self_subset_cthickening K).trans (hb.trans hl)
  obtain ⟨s, E, hs, hE, hdisj, hun⟩ := dense_cells hd hc hne hKU hδ
  have hball : ∀ i ∈ s, Metric.closedBall (z i) r ⊆ L := by
    intro i hi w hw
    obtain ⟨y, hyK, hy⟩ := (hE i hi).2.2
    refine hb (Metric.mem_cthickening_of_dist_le w y (2 * r) K hyK ?_)
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball, dist_comm] at hy
    linarith [dist_triangle w (z i) y]
  have hsupp : ∀ i, tsupport (fun x => F (x - z i)) ⊆ Metric.closedBall (z i) r := by
    intro i x hx
    have h1 : (fun x => F (x - z i)) = fun x => F (x + -z i) := by
      funext x
      rw [sub_eq_add_neg]
    rw [h1, N30_2Around.tsupport_translate] at hx
    have h2 := (hr.2.2.1 hx).2
    rw [sub_zero] at h2
    rw [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
    exact h2.le
  have hcs : ∀ i, HasCompactSupport (fun x => F (x - z i)) := fun i => by
    have h := F.hasCompactSupport.comp_isClosedEmbedding
      (Homeomorph.addRight (-z i)).isClosedEmbedding
    exact h
  have hcd : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F (x - z i)) := fun i =>
    F.contDiff.comp (contDiff_id.sub contDiff_const)
  let Ti : ℕ → Test U := fun i => if hi : i ∈ s then
    ⟨fun x => F (x - z i), hcd i, hcs i, (hsupp i).trans ((hball i hi).trans hl)⟩ else 0
  have hval : ∀ i ∈ s, ∀ x, Ti i x = F (x - z i) := by
    intro i hi x
    simp only [Ti, dif_pos hi]
    rfl
  have hφ : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hzero : ∀ x ∉ K, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hp h)
  have hmeas : ∀ i ∈ s, MeasurableSet (E i) := fun i hi => (hE i hi).1
  have htot : (∑ i ∈ s, ∫ y in E i, φ y) = ∫ y, φ y := by
    rw [← integral_biUnion_finset s hmeas hdisj (fun i _ => hφ.integrableOn), hun]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  have hbound : (∑ i ∈ s, |∫ y in E i, φ y|) ≤ ∫ x, |φ x| := by
    have h1 : (∑ i ∈ s, |∫ y in E i, φ y|) ≤ ∑ i ∈ s, ∫ y in E i, |φ y| :=
      Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs
    refine h1.trans (le_of_eq ?_)
    rw [← integral_biUnion_finset s hmeas hdisj (fun i _ => hφ.abs.integrableOn), hun]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hzero x hx, abs_zero]
  let M : RingMesh U z φ d :=
    { s := s, ne := hs, w := fun i => ∫ y in E i, φ y, F := F, a := a, r := r, ring := hr,
      unit := hm, fit := fun i hi => (hball i hi).trans hl, T := Ti, val := hval,
      total := htot, bound := hbound }
  refine ⟨M, E, rfl, ?_, hdisj, hun, fun i hi => ⟨(hE i hi).1, (hE i hi).2.1, rfl⟩⟩
  have hclosed : IsClosed (⋃ i ∈ s, Metric.closedBall (z i) r) :=
    s.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  have hsub : tsupport (⇑M.approx) ⊆ ⋃ i ∈ s, Metric.closedBall (z i) r := by
    refine closure_minimal (fun x hx => ?_) hclosed
    by_contra h
    apply hx
    show (∑ i ∈ s, (∫ y in E i, φ y) • Ti i : Test U) x = 0
    rw [sum_test_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hns : x ∉ tsupport (fun x => F (x - z i)) := fun h' =>
      h (mem_biUnion hi (hsupp i h'))
    have h0 : F (x - z i) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => F (x - z i)) hns
    rw [hval i hi, h0, mul_zero]
  exact hsub.trans (iUnion₂_subset hball)

end IGBlueprint.Lib.N26_3
