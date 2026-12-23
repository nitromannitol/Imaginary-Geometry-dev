import IGBlueprint.Lib.N37_4FinGrpPln
import IGBlueprint.Lib.N30_5FinMixSep

/-!
# Node 37.4, `CutStep`: the cut-off of a shift

`near_windows`: windows `O n` and smooth functions `χ n` for a compact connected set `C`; `χ n` is `1` on `O n ⊇ C` and has its support close to `C`.
`mulT`: the product of two shifts. `bump_near`: a shift which vanishes on `O` does not change the field in `O`, up to the period.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (slide dirFld dirFld_apply)

/-- The product of two smooth functions with compact support. -/
def mulT (f χ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : zsSub ((⊤ : Opens ℂ) : Set ℂ) :=
  ⟨fun z => f.1 z * χ.1 z, f.2.1.mul χ.2.1, f.2.2.1.mul_right, fun _ _ => trivial⟩

theorem supp_mulT (f χ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : tsupport (mulT f χ).1 ⊆ tsupport f.1 ∩ tsupport χ.1 :=
  subset_inter (tsupport_mul_subset_left) (tsupport_mul_subset_right)

theorem connected_near {C : Set ℂ} (hC : IsConnected C) {δ : ℝ} (hδ : 0 < δ) : IsConnected (Metric.thickening δ C) := by
  obtain ⟨x, hx⟩ := hC.nonempty
  have hs := Metric.self_subset_thickening hδ C
  refine ⟨⟨x, hs hx⟩, isPreconnected_of_forall x fun y hy => ?_⟩
  obtain ⟨c, hc, hy⟩ := Metric.mem_thickening_iff.1 hy
  refine ⟨C ∪ Metric.ball c δ, union_subset hs ?_, Or.inl hx, Or.inr hy,
    IsPreconnected.union c hc (Metric.mem_ball_self hδ) hC.isPreconnected (convex_ball c δ).isPreconnected⟩
  rw [Metric.thickening_eq_biUnion_ball]
  exact subset_biUnion_of_mem (u := fun x => Metric.ball x δ) hc

/-- **Small windows and their cut-offs.** -/
theorem near_windows {C V : Set ℂ} (hC : IsCompact C) (hc : IsConnected C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ (O : ℕ → Window) (χ : ℕ → zsSub ((⊤ : Opens ℂ) : Set ℂ)), ∀ n, C ⊆ points (O n) ∧ IsConnected (points (O n)) ∧
      IsCompact (closure (points (O n))) ∧ closure (points (O n)) ⊆ V ∧ (∀ z ∈ points (O n), (χ n).1 z = 1) ∧
        tsupport (χ n).1 ⊆ Metric.thickening (1 / (n + 1 : ℝ)) C := by
  have key : ∀ n : ℕ, ∃ (O : Window) (χ : zsSub ((⊤ : Opens ℂ) : Set ℂ)), C ⊆ points O ∧ IsConnected (points O) ∧
      IsCompact (closure (points O)) ∧ closure (points O) ⊆ V ∧ (∀ z ∈ points O, χ.1 z = 1) ∧
        tsupport χ.1 ⊆ Metric.thickening (1 / (n + 1 : ℝ)) C := fun n => by
    obtain ⟨β, W, a1, a2, a3, a4, a5, a6⟩ := N30_5FinMix.exists_bump hC (Metric.isOpen_thickening (δ := 1 / (n + 1 : ℝ)) (E := C))
      (Metric.self_subset_thickening (by positivity) C)
    obtain ⟨δ, hδ, h1⟩ := hC.exists_cthickening_subset_open (a4.inter hV) (subset_inter a5 hCV)
    have h2 : closure (Metric.thickening δ C) ⊆ Metric.cthickening δ C := Metric.closure_thickening_subset_cthickening δ C
    refine ⟨⟨Metric.thickening δ C, Metric.isOpen_thickening⟩, ⟨β, a1, a2, fun _ _ => trivial⟩, Metric.self_subset_thickening hδ C,
      connected_near hc hδ, hC.cthickening.of_isClosed_subset isClosed_closure h2, (h2.trans h1).trans inter_subset_right,
      fun z hz => a6 z ((Metric.thickening_subset_cthickening δ C).trans h1 hz).1, a3⟩
  choose O χ h using key
  exact ⟨O, χ, h⟩

/-- **A shift which vanishes on `O` does not change the field in `O`**, up to the period. -/
theorem bump_near {p : Seed} (hp : p.good) {U O : Window} {h : Fld U} {g : PlaneField} {ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)}
    (h0 : ∀ z ∈ points O, ψ.1 z = 0) (hg : ∃ N : ℤ, restrictField O h = shift (restrictField O g) (N * p.r)) :
    ∃ N : ℤ, restrictField O h = shift (restrictField O (bump p ψ g)) (N * p.r) := by
  obtain ⟨N, hN⟩ := hg
  obtain ⟨m, hm⟩ := bump_ex hp ψ g
  have h1 : restrictField O (g + dirFld ⊤ ψ 1) = restrictField O g := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2.restrictField_eq le_top, N25_2.restrictField_eq le_top, InteractingSLE.GFF.restrictDist_apply,
      InteractingSLE.GFF.restrictDist_apply]
    show g _ + dirFld ⊤ ψ 1 _ = g _
    rw [dirFld_apply, one_mul, integral_eq_zero_of_ae, add_zero]
    refine ae_of_all _ fun z => ?_
    show (InteractingSLE.GFF.testIncl O ⊤ φ) z * _ = 0
    rw [InteractingSLE.GFF.coe_testIncl le_top]
    by_cases hz : z ∈ points O
    · rw [h0 z hz, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), zero_mul]
  refine ⟨N - m, ?_⟩
  rw [hm, N29_12Fin.restrict_shift le_top, h1, N25_2Pin.shift_shift, hN]
  congr 1
  push_cast; ring

/-- A field which agrees on the larger window agrees on the smaller one. -/
theorem rel_mono {p : Seed} {U O O' : Window} (hO : O ≤ U) (hO' : O' ≤ O) {h : Fld U} {g : PlaneField}
    (hg : ∃ N : ℤ, restrictField O h = shift (restrictField O g) (N * p.r)) :
    ∃ N : ℤ, restrictField O' h = shift (restrictField O' g) (N * p.r) := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨N, ?_⟩
  have h1 := congrArg (restrictField O') hN
  rwa [N29_12Fin.restrict_shift hO', N28_2Fin.restrict_restrict hO' hO, N28_2Fin.restrict_restrict hO' le_top] at h1

end IGBlueprint.Lib.N37_4Fin
