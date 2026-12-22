import IGBlueprint.Lib.N27_1CoverExists
import IGBlueprint.Lib.N4_1Meas

/-! Node 27.1 (board draft, igc-c2): **the nest premises of `CoverExists`, from `Nest.valid`.**

* `closure_im_nonneg`: a valid cap lies in `H` (Lib `N4_1.inside_le_hWin`), so its closure
  lies in the closed upper half-plane;
* `exists_cap_scale`: a valid cap's closure avoids the pole, so its closure in the plane is
  compact (`OnePoint.isClosed_image_coe`) and lies in some `closedBall 0 (3R)`;
* `middle_subset_closure_outer`: from `within` (Lib `N4_1.points_subset_of_onSphere`);
* `exists_cover_of_valid`: the cover of `CoverExists.exists_cover` for any valid nest and any two
  windows, with no further premise. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CoverNest

theorem closure_im_nonneg {A : Cap} (hA : A.valid) :
    ∀ d ∈ closure (points A.inside), 0 ≤ d.im := by
  have hc : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hs : points A.inside ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => by
    have h : 0 < z.im := N4_1.inside_le_hWin hA hz
    exact h.le
  exact fun d hd => closure_minimal hs hc hd

theorem isCompact_preimage_closure {A : Cap} (hA : A.valid) :
    IsCompact ((pt : ℂ → Sph) ⁻¹' closure (onSphere A.inside)) := by
  have hpole : pole ∉ closure (onSphere A.inside) := hA.2.2.2.2.2.2.2
  have hK : (pt : ℂ → Sph) '' (pt ⁻¹' closure (onSphere A.inside)) =
      closure (onSphere A.inside) := by
    refine image_preimage_eq_of_subset fun y hy => ?_
    induction y using OnePoint.rec with
    | infty => exact absurd hy hpole
    | coe z => exact ⟨z, rfl⟩
  have hcl : IsClosed (((↑) : ℂ → OnePoint ℂ) '' (pt ⁻¹' closure (onSphere A.inside))) := by
    have h : IsClosed ((pt : ℂ → Sph) '' (pt ⁻¹' closure (onSphere A.inside))) := by
      rw [hK]
      exact isClosed_closure
    exact h
  exact (OnePoint.isClosed_image_coe.1 hcl).2

theorem exists_cap_scale {A : Cap} (hA : A.valid) :
    ∃ R : ℝ, 0 < R ∧ closure (points A.inside) ⊆ closedBall 0 (3 * R) := by
  obtain ⟨M, hM⟩ := (isCompact_preimage_closure hA).isBounded.subset_closedBall 0
  have hM0 := le_max_right M 0
  have hM1 := le_max_left M 0
  refine ⟨max M 0 / 3 + 1, by linarith, ?_⟩
  have h1 : points A.inside ⊆ (pt : ℂ → Sph) ⁻¹' closure (onSphere A.inside) := fun z hz =>
    subset_closure (show pt z ∈ onSphere A.inside from ⟨z, hz, rfl⟩)
  have h2 : closure (points A.inside) ⊆ closedBall 0 M :=
    closure_minimal (h1.trans hM) isClosed_closedBall
  refine h2.trans (closedBall_subset_closedBall ?_)
  linarith

theorem middle_subset_closure_outer {N : Nest} (hN : N.valid) :
    points N.middle.inside ⊆ closure (points N.outer.inside) :=
  (N4_1.points_subset_of_onSphere hN.2.2.2.2.2.2.1).trans subset_closure

/-- **A valid cover catching every good stop datum, for any valid nest and windows.** -/
theorem exists_cover_of_valid {N : Nest} (hN : N.valid) (V U : Window) :
    ∃ cv : CapSelect.Cover, cv.Valid N V U ∧
      (∀ i, cv.G i = CoverWords.wordSet (cv.T i) ∩ CapChainBare.farSet N (cv.T i)) ∧
      ∀ {Gc : Curve × ℂ → Sph}, FieldRead.PrefixChartRead Gc → ∀ (ρ : ℝ) (x : ℝ × PlaneRay),
        RadCap.Reg x → x.2 ∈ N20_0.planeCont → x.2.η x.1 ∈ points V ∩ points U →
        CoverWords.angle x ∈ Ioo 0 (2 * π) → x ∈ cv.event Gc ρ := by
  obtain ⟨R, hR, hNo⟩ := exists_cap_scale hN.2.2.1
  exact CoverExists.exists_cover hR hNo (closure_im_nonneg hN.2.2.1)
    (middle_subset_closure_outer hN) (V.isOpen.inter U.isOpen)

end CoverNest

end IGBlueprint.Lib.N27_1
