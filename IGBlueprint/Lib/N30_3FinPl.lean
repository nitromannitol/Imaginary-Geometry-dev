import IGBlueprint.Lib.N30_3FinSplit
import IGBlueprint.Lib.N25_1FinCutK
import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.N25_1FinPlaneIso
import IGBlueprint.Lib.N26_1FinPlate

/-!
# Node 30.3: energies of plates

`point_polar`, `plate_form`, `plate_min`: the statements `PointPolar`, `PlateForm`, `PlateMin` of `N30_3FinSplit`. In the
common Hilbert space, `gd v` is the vector of a function `v`, and the projection of `gd v` on the space of the window
`W` is the Riesz vector of `-Δv/2π` (`proj_gd`). Two plates with the same values differ by a function of `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N30_3FinPl

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt
  LQGMetric.MarkovGerm LQGMetric.MarkovAsm QuantumZipper QuantumZipper.K3

/-! ### Points -/

/-- **Points have no energy.** -/
theorem point_polar : N30_3Fin.PointPolar := by
  intro W W' F hF hW
  have hle : W' ≤ W := by
    show points W' ⊆ points W
    rw [hW]; exact sdiff_subset
  refine le_antisymm (rg_mono hle) (rg_le_of_closed (isClosed_rg W') fun f => ?_)
  have hc : ∀ n : ℕ, ∃ g : zsSub (W' : Set ℂ), ‖gd (up f) - gd (up g)‖ ≤ (1 / 2) ^ n := fun n => by
    obtain ⟨f', h1, h2, h3, -⟩ := cut_finite (U := W) 0 hF f (ε := (1 / 2) ^ n) (by positivity)
    refine ⟨⟨f'.1, f'.2.1, f'.2.2.1, fun z hz => ?_⟩, h3⟩
    show z ∈ points W'
    rw [hW]; exact ⟨f'.2.2.2 hz, fun hzF => disjoint_left.1 h2 hzF hz⟩
  choose g hg using hc
  have ht : Tendsto (fun n => gd (up (g n))) atTop (𝓝 (gd (up f))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [norm_sub_rev]; exact hg n
  exact (isClosed_rg W').mem_of_tendsto ht (Eventually.of_forall fun n => gd_mem (g n))

/-! ### Projections -/

variable {U W : Window}

/-- The test `-Δv/2π` on the whole plane. -/
def lp (v : zsSub (U : Set ℂ)) : TestC := (lap0 (up v)).1

theorem coe_lp (v : zsSub (U : Set ℂ)) : (lp v : ℂ → ℝ) = negLap v.1 := by
  unfold lp; rw [← lap0_eq]; exact N26_1Fin.coe_cmTestOn (U := ⊤) (up v)

/-- **The projection of `gd v` is a Riesz vector.** -/
theorem proj_gd (hW : ZBAdmissible W) (v : zsSub (U : Set ℂ)) :
    (rg W).starProjection (gd (up v)) = rv W (lp v) := by
  refine eq_of_inner_gd ((rg W).starProjection_apply_mem _) (rv_mem _ _) fun f => ?_
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (gd_mem f), ← pr_lap (up v)]
  exact inner_pr_of_mem hW _ (gd_mem f)

theorem green_lp (hW : ZBAdmissible W) (v : zsSub (U : Set ℂ)) :
    greenCov (points W) (negLap v.1) (negLap v.1) = ‖(rg W).starProjection (gd (up v))‖ ^ 2 := by
  rw [proj_gd hW, norm_rv_sq hW, coe_lp]; rfl

theorem energy_gd (v : zsSub (U : Set ℂ)) : energy (points U) v.1 = ‖gd (up v)‖ ^ 2 := by
  rw [norm_gd_sq]; exact energy_eq_of_tsupport_subset v.2.2.2

theorem sq_split (S : Submodule ℝ HH) [S.HasOrthogonalProjection] (x : HH) :
    ‖x - S.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ‖S.starProjection x‖ ^ 2 := by
  have h1 : ⟪x, S.starProjection x⟫ = ‖S.starProjection x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, S.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (S.starProjection_apply_mem x)]
  rw [norm_sub_sq_real, h1]; ring

/-- **The energy left outside `W`.** -/
theorem plate_form : N30_3Fin.PlateForm := by
  intro U W K hW hA v
  unfold plateQ plateVar
  rw [← hW, green_lp hA, energy_gd, sq_split]

/-! ### Plates with the same values -/

variable {m : ℕ} {E : Plates m} {a : Charges m}

theorem le_of (hW : points W = points U \ ⋃ i, E i) : W ≤ U := by
  show points W ⊆ points U
  rw [hW]; exact sdiff_subset

/-- The difference of two plates with the same values is a function of `W`. -/
def dif (hW : points W = points U \ ⋃ i, E i) (v w : zsSub (U : Set ℂ)) (hv : plateValues U E a v.1)
    (hw : plateValues U E a w.1) : zsSub (W : Set ℂ) :=
  ⟨(w - v).1, (w - v).2.1, (w - v).2.2.1, fun z hz => by
    show z ∈ points W
    rw [hW]
    refine ⟨(w - v).2.2.2 hz, fun hzE => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzE
    obtain ⟨V, hVo, hV, hVe⟩ := hv.2.2.2 i
    obtain ⟨V', hVo', hV', hVe'⟩ := hw.2.2.2 i
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
    filter_upwards [(hVo.inter hVo').mem_nhds ⟨hV hi, hV' hi⟩] with y hy
    show w.1 y - v.1 y = 0
    rw [hVe hy.1, hVe' hy.2, sub_self]⟩

theorem gd_dif (hW : points W = points U \ ⋃ i, E i) (v w : zsSub (U : Set ℂ)) (hv : plateValues U E a v.1)
    (hw : plateValues U E a w.1) : gd (up (dif hW v w hv hw)) = gd (up w) - gd (up v) := by
  rw [← map_sub]; rfl

/-- A plate minus a function of `W` is a plate with the same values. -/
theorem plate_sub (hW : points W = points U \ ⋃ i, E i) (v : zsSub (U : Set ℂ)) (hv : plateValues U E a v.1)
    (f : zsSub (W : Set ℂ)) : ∃ w : zsSub (U : Set ℂ), plateValues U E a w.1 ∧ gd (up w) = gd (up v) - gd (up f) := by
  let fU : zsSub (U : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans (le_of hW)⟩
  refine ⟨v - fU, ⟨(v - fU).2.1, (v - fU).2.2.1, (v - fU).2.2.2, fun i => ?_⟩, ?_⟩
  · obtain ⟨V, hVo, hV, hVe⟩ := hv.2.2.2 i
    refine ⟨V ∩ (tsupport f.1)ᶜ, hVo.inter (isClosed_tsupport _).isOpen_compl, fun z hz => ⟨hV hz, fun hzf => ?_⟩,
      fun z hz => ?_⟩
    · have h1 : z ∈ points W := f.2.2.2 hzf
      rw [hW] at h1
      exact h1.2 (mem_iUnion.2 ⟨i, hz⟩)
    · show v.1 z - f.1 z = _
      rw [hVe hz.1, image_eq_zero_of_notMem_tsupport hz.2, sub_zero]
  · rw [← map_sub]; rfl

/-- **The cost is the energy left**, and the increment does not depend on the plate. -/
theorem plate_min : N30_3Fin.PlateMin := by
  intro m U W E a v _ hW hA hv
  refine ⟨?_, fun w hw φ => ?_⟩
  · rw [plate_form U W _ hW hA v]
    set q := gd (up v) - (rg W).starProjection (gd (up v)) with hq
    apply le_antisymm
    · obtain ⟨f, hf⟩ := exists_seq_rg ((rg W).starProjection_apply_mem (gd (up v)))
      have ht : Tendsto (fun n => ‖gd (up v) - gd (up (f n))‖ ^ 2) atTop (𝓝 (‖q‖ ^ 2)) :=
        ((tendsto_const_nhds.sub hf).norm).pow 2
      refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
      obtain ⟨w, hw, hwe⟩ := plate_sub hW v hv (f n)
      refine csInf_le ⟨0, ?_⟩ ⟨w.1, hw, ?_⟩
      · rintro x ⟨g, hg, rfl⟩
        rw [energy_gd (U := U) ⟨g, hg.1, hg.2.1, hg.2.2.1⟩]; positivity
      · rw [energy_gd, hwe]
    · refine le_csInf ⟨_, v.1, hv, rfl⟩ ?_
      rintro x ⟨g, hg, rfl⟩
      let w : zsSub (U : Set ℂ) := ⟨g, hg.1, hg.2.1, hg.2.2.1⟩
      have h1 := gd_dif hW v w hv hg
      rw [show g = w.1 from rfl, energy_gd w]
      have h2 : q = gd (up w) - (rg W).starProjection (gd (up w)) := by
        have h3 := Submodule.starProjection_eq_self_iff.2 (gd_mem (dif hW v w hv hg))
        rw [h1, map_sub] at h3
        rw [hq]
        rw [sub_eq_sub_iff_add_eq_add] at h3 ⊢
        rw [add_comm]; exact h3
      rw [h2, sq_split]
      exact sub_le_self _ (sq_nonneg _)
  · set f := dif hW v w hv hw with hf
    have hG : ∀ u : zsSub (U : Set ℂ), greenCov (points W) (cmTestOn u) φ =
        ⟪(rg W).starProjection (gd (up u)), rv W (extC U φ)⟫ := fun u => by
      rw [proj_gd hA, inner_rv_rv hA, coe_lp, coe_extC, N26_1Fin.coe_cmTestOn]; rfl
    have h1 : greenCov (points W) (cmTestOn w) φ - greenCov (points W) (cmTestOn v) φ = ∫ z, φ z * f.1 z := by
      rw [hG, hG, ← inner_sub_left, ← map_sub, ← gd_dif hW v w hv hw,
        Submodule.starProjection_eq_self_iff.2 (gd_mem _), real_inner_comm, inner_rv_gd hA, coe_extC]
    have h2 : ∫ z, φ z * f.1 z = (∫ z, w.1 z * φ z) - ∫ z, v.1 z * φ z := by
      have hi : ∀ u : zsSub (U : Set ℂ), Integrable fun z => u.1 z * φ z := fun u =>
        (u.2.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_left)
      rw [← integral_sub (hi w) (hi v)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show φ z * (w.1 z - v.1 z) = w.1 z * φ z - v.1 z * φ z
      ring
    linarith

end IGBlueprint.Lib.N30_3FinPl
