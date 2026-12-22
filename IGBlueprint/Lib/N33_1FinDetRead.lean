import IGBlueprint.Lib.N33_1FinDetClock
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N17_2Ends

/-!
# Node 33.1: the area parametrization is measurable

On the curves that fill the window and grow, the point at area `t` depends continuously on the curve: if `d` is close to `c`,
then its past at the matching time lies near the past of `c`, so its area is hardly larger; the same holds for the future.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N33_1FinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {ν : Measure Sph} [IsFiniteMeasure ν] [NullSingletonClass ν]

/-- Close curves have close points at the same area. -/
theorem clk_near {c : Curve} (h : Fair ν c) {t : ℝ} (h0 : 0 < t) (ht : t < ν.real univ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (d : Curve) (hd : Fair ν d), dist d c < δ → dist (hd.clk t) (h.clk t) < ε := by
  obtain ⟨η, hη, hr⟩ := Metric.continuous_iff.1 h.clk_cont t (ε / 2) (half_pos hε)
  set η' := min (η / 2) (min (t / 2) ((ν.real univ - t) / 2)) with hη'
  have hp : 0 < η' := lt_min (half_pos hη) (lt_min (half_pos h0) (half_pos (sub_pos.2 ht)))
  have k1 : η' ≤ η / 2 := min_le_left _ _
  have k2 : η' ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : η' ≤ (ν.real univ - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have m1 : t - η' ∈ Icc 0 (ν.real univ) := ⟨by linarith, by linarith⟩
  have m2 : t + η' ∈ Icc 0 (ν.real univ) := ⟨by linarith, by linarith⟩
  set r₁ : I := ⟨h.iso.symm (t - η'), h.iso_mem m1⟩ with hr₁
  set r₂ : I := ⟨h.iso.symm (t + η'), h.iso_mem m2⟩ with hr₂
  have a1 : ar ν c r₁ = t - η' := by rw [← big_mem r₁.2, ← h.iso_apply]; exact h.iso.apply_symm_apply _
  have a2 : ar ν c r₂ = t + η' := by rw [← big_mem r₂.2, ← h.iso_apply]; exact h.iso.apply_symm_apply _
  have s1 : ν.real (c.run '' Icc 0 r₁) < t := by
    have : ν.real (c.run '' Icc 0 r₁) = t - η' := a1
    linarith
  have s2 : ν.real (c.run '' Icc r₂ 1) < ν.real univ - t := by
    rw [h.add r₂.2.1 r₂.2.2 le_rfl, ar_one h, a2]; linarith
  obtain ⟨δ₁, hδ₁, H1⟩ := near_closed (isCompact_Icc.image (N17_2Window.continuous_run c)) s1
  obtain ⟨δ₂, hδ₂, H2⟩ := near_closed (isCompact_Icc.image (N17_2Window.continuous_run c)) s2
  refine ⟨min (ε / 2) (min δ₁ δ₂), lt_min (half_pos hε) (lt_min hδ₁ hδ₂), fun d hd hdc => ?_⟩
  rw [← N17_2Chart.ofRaw_rep c, ← N17_2Chart.ofRaw_rep d, CurveBorel.dist_ofRaw] at hdc
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hdc
  have hclose : ∀ u : I, dist (d.run u) (c.run (e u)) < min (ε / 2) (min δ₁ δ₂) := fun u => by
    rw [N17_2Chart.run_coe, N17_2Chart.run_coe]
    exact (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc _ _ e u).trans_lt he)
  -- the time at which `d` has area `t`
  set v : I := ⟨hd.iso.symm t, hd.iso_mem ⟨h0.le, ht.le⟩⟩ with hv
  have av : ar ν d v = t := by rw [← big_mem v.2, ← hd.iso_apply]; exact hd.iso.apply_symm_apply _
  have lo : r₁ < e v := by
    by_contra hle
    push Not at hle
    have := H1 (d.run '' Icc 0 v) ?_
    · exact absurd av this.ne
    · rintro _ ⟨u, hu, rfl⟩
      have hu' : u ∈ I := ⟨hu.1, hu.2.trans v.2.2⟩
      refine ⟨c.run (e ⟨u, hu'⟩), ⟨_, ⟨(e ⟨u, hu'⟩).2.1, ?_⟩, rfl⟩,
        (hclose ⟨u, hu'⟩).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      exact Subtype.coe_le_coe.2 ((e.monotone (show (⟨u, hu'⟩ : I) ≤ v from hu.2)).trans hle)
  have hi : e v < r₂ := by
    by_contra hle
    push Not at hle
    have := H2 (d.run '' Icc v 1) ?_
    · rw [hd.add v.2.1 v.2.2 le_rfl, ar_one hd, av] at this
      exact lt_irrefl _ this
    · rintro _ ⟨u, hu, rfl⟩
      have hu' : u ∈ I := ⟨v.2.1.trans hu.1, hu.2⟩
      refine ⟨c.run (e ⟨u, hu'⟩), ⟨_, ⟨?_, (e ⟨u, hu'⟩).2.2⟩, rfl⟩,
        (hclose ⟨u, hu'⟩).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      exact Subtype.coe_le_coe.2 (hle.trans (e.monotone (show v ≤ (⟨u, hu'⟩ : I) from hu.1)))
  have b1 : t - η' < h.iso (e v) := h.iso.symm_apply_lt.1 (Subtype.coe_lt_coe.2 lo)
  have b2 : h.iso (e v) < t + η' := h.iso.lt_symm_apply.1 (Subtype.coe_lt_coe.2 hi)
  have b3 := hr (h.iso (e v)) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  rw [show h.clk (h.iso (e v)) = c.run (e v) from h.clk_big _] at b3
  calc dist (hd.clk t) (h.clk t) ≤ dist (d.run v) (c.run (e v)) + dist (c.run (e v)) (h.clk t) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((hclose v).trans_le (min_le_left _ _)) b3
    _ = ε := add_halves ε

/-- The point at area `t` is continuous on the curves that fill and grow. -/
theorem areaPath_continuousOn {U : Window} (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) (t : ℝ) :
    ContinuousOn (fun c : Curve => areaPath U c t) {c | onSphere U ⊆ c.trace ∧ Grows U c} := by
  have := finite_winM hU
  rcases le_or_gt t 0 with ht | ht
  · refine N4_3Start.continuous_start.continuousOn.congr fun c hc => ?_
    show areaPath U c t = _
    rw [areaPath_eq hU hne (fair_of hc.1 hc.2), Fair.clk_low _ ht]
  rcases le_or_gt ((winM U).real univ) t with ht' | ht'
  · refine N17_2Ends.continuous_finish.continuousOn.congr fun c hc => ?_
    show areaPath U c t = _
    rw [areaPath_eq hU hne (fair_of hc.1 hc.2), Fair.clk_high _ ht']
  refine Metric.continuousOn_iff.2 fun c hc ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := clk_near (fair_of hc.1 hc.2) ht ht' hε
  refine ⟨δ, hδ, fun d hd hdc => ?_⟩
  show dist (areaPath U d t) (areaPath U c t) < ε
  rw [areaPath_eq hU hne (fair_of hc.1 hc.2), areaPath_eq hU hne (fair_of hd.1 hd.2)]
  exact h d (fair_of hd.1 hd.2) hdc

/-- **Step 10: the area parametrization is measurable.** -/
theorem _root_.IGBlueprint.Lib.N33_1Fin.readStep : ReadStep := by
  intro U hU hne μ hμ
  obtain ⟨S, hS, hSm, hS0⟩ := exists_measurable_superset_of_null hμ
  refine ⟨Sᶜ.piecewise (areaPath U) fun _ _ => pole, ?_, ?_⟩
  · refine measurable_pi_iff.2 fun t => ?_
    have h1 := (areaPath_continuousOn hU hne t).mono
      (show Sᶜ ⊆ {c | onSphere U ⊆ c.trace ∧ Grows U c} from fun c hc => by by_contra h; exact hc (hS h))
    have h2 := h1.measurable_piecewise (g := fun _ => pole) continuousOn_const hSm.compl
    have h3 : (fun c => Sᶜ.piecewise (areaPath U) (fun _ _ => pole) c t) =
        Sᶜ.piecewise (fun c => areaPath U c t) fun _ => pole := funext fun c => ?_
    · rw [h3]; exact h2
    by_cases hc : c ∈ Sᶜ
    · rw [piecewise_eq_of_mem _ _ _ hc, piecewise_eq_of_mem _ _ _ hc]
    · rw [piecewise_eq_of_notMem _ _ _ hc, piecewise_eq_of_notMem _ _ _ hc]
  · have h3 : ∀ᵐ c ∂μ, c ∈ Sᶜ := measure_eq_zero_iff_ae_notMem.1 hS0
    filter_upwards [h3] with c hc
    exact (piecewise_eq_of_mem _ _ _ hc).symm

end IGBlueprint.Lib.N33_1FinDet
