import IGBlueprint.Lib.N72_4FinHit
import IGBlueprint.Lib.N24_1FinPlane
import IGBlueprint.Lib.N25_6FinThe
import IGBlueprint.Lib.N28_2P3Opn
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.N25_6FinPlc
import IGBlueprint.Lib.N37_4FinTipChr
import IGBlueprint.Lib.N22_1Local

/-!
# Node 72.4: from the plane pair to the pair in the disk

`disk_of_plane`: a property of the restarted pair (inward path, field modulo the period) at the first full turn of the plane ray holds for the disk law of the word
whose mark is one turn below the driver, for one driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)

/-- **From the plane to the disk.** -/
theorem disk_of_plane {q : Seed} (hq : q.good) (hav : q.ρ < avoid q.q) {A : Radial → ModField punctured q.r → Prop}
    (h : ∀ᵐ x ∂entrance q, ∀ t, 0 ≤ t → x.1.X t = fullTurn → (∀ s, 0 ≤ s → s < t → x.1.X s ≠ fullTurn) → A (x.1.inward t) (x.1.rechart q t x.2)) :
    ∃ w : ℝ, ∀ᵐ y ∂diskK q.q q.b q.C (.reciprocal w (w - fullTurn) q.ρ), A y.1 (reduceField q.r (restrictField punctured y.2)) := by
  have hE := N24_1Fin.isEntrance_entrance hq hq.1
  obtain ⟨hcpl, -, -, L, hL, hG⟩ := hE
  have hfst : (entrance q).map Prod.fst = q.rayLaw := hcpl.1
  have hrp : IsProbabilityMeasure q.rayLaw := (N24_5.planeLaw_rayLaw hq).1
  have hprob : IsProbabilityMeasure (entrance q) := by
    constructor
    rw [← preimage_univ (f := (Prod.fst : PlanePair q → PlaneRay)), ← Measure.map_apply measurable_fst MeasurableSet.univ, hfst]
    exact hrp.measure_univ
  have hr : 0 < q.r := N21_3Fin.r_pos hq
  have hc : ∀ᵐ x ∂entrance q, Continuous (N28_1Fin.inn x.1 0).oneGap ∧ x.1.generated := by
    have h1 : ∀ᵐ e ∂q.rayLaw, Continuous (N28_1Fin.inn e 0).oneGap ∧ e.generated := by
      filter_upwards [N21_3.ae_passive q hq, (N24_5.planeLaw_rayLaw hq).2.1] with e h1 h2 using ⟨inn_cont (h1.2 0), h2.1⟩
    rw [← hfst] at h1; exact ae_of_ae_map measurable_fst.aemeasurable h1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, entrance q {x | hs N x.1 < N} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᵐ x ∂entrance q, ∀ N : ℕ, ¬ hs N x.1 < N := ae_all_iff.2 fun N => measure_eq_zero_iff_ae_notMem.1 (hcon N)
    have h2 := ae_turn_hit hq hav
    rw [← hfst] at h2
    obtain ⟨x, h3, N, h4⟩ := (h1.and (ae_of_ae_map measurable_fst.aemeasurable h2)).exists
    exact h3 N h4
  have hg := hG (hs N) (by rw [hfst]; exact stop_hs hq N)
  set F : PlanePair q → Radial × ModField punctured q.r := fun x => (x.1.inward (hs N x.1), x.1.rechart q (hs N x.1) x.2) with hF
  set E : Set (PlanePair q) := {x | hs N x.1 < N} with hEd
  have hFm : AEMeasurable F (entrance q) := hg.2.1
  let A' : Set (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) := {z | z.1 < N}
  have hA' : MeasurableSet A' := measurableSet_lt measurable_fst measurable_const
  have hEn : NullMeasurableSet E (entrance q) := hg.1.nullMeasurable hA'
  have hgood : ∀ᵐ x ∂entrance q, x.1 ∈ N22_1Fin.Good := by
    have : ∀ᵐ e ∂q.rayLaw, e ∈ N22_1Fin.Good := (N22_1Fin.ae_rayLaw_starts hq).mono fun _ h => h.1.1
    rw [← hfst] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have hstd : StdAe (entrance q) := by
    refine N22_1Fin.stdAe_plane hq ?_
    exact hgood
  have hstd' : StdAe (((entrance q).restrict E).map F) := by
    refine N25_6Fin.stdAe_red hr ?_
    refine (ae_map_iff hFm.restrict (measurable_fst N21_3.measurableSet_Cset)).2 (ae_restrict_of_ae ?_)
    filter_upwards [hgood] with x hx using N25_6Fin.cset_inward hx _
  have hp : ∀ᵐ x ∂(entrance q).restrict E, A (F x).1 (F x).2 := by
    refine (ae_restrict_iff'₀ hEn).2 ?_
    filter_upwards [h, hc] with x h1 h2 h3
    have h4 := hs_spec h2.1 h3
    exact h1 _ (hs_nonneg N x.1) h4.1 h4.2
  have h5 := N27_3Fin.ae_map_std' (p := fun y => A y.1 y.2) (N37_4Fin.stdAe_restrict hstd E) hFm.restrict hstd' hp
  set S := toMeasurable (((entrance q).restrict E).map F) {y | ¬ A y.1 y.2} with hSd
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : ((entrance q).restrict E).map F S = 0 := by rw [hSd, measure_toMeasurable]; exact h5
  have h6 := hg.2.2.2.2 A' S hA' hSm
  have h7 : entrance q {x | x.1.record q.ρ (hs N x.1) ∈ A' ∧ F x ∈ S} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hFm.restrict hSm, Measure.restrict_apply₀' hEn] at hS0
    exact measure_mono_null (fun x (hx : x.1.record q.ρ (hs N x.1) ∈ A' ∧ F x ∈ S) => (⟨hx.2, hx.1⟩ : x ∈ F ⁻¹' S ∩ E)) hS0
  rw [h7] at h6
  have hm1 : AEMeasurable (fun x : PlanePair q => ((L (x.1.record q.ρ (hs N x.1)).2.2).map (diskReduction q.r)) S)
      ((entrance q).restrict ((fun x => x.1.record q.ρ (hs N x.1)) ⁻¹' A')) :=
    ((Measure.measurable_coe hSm).comp_aemeasurable (hg.2.2.1.comp_aemeasurable hg.1)).restrict
  have h8 := (lintegral_eq_zero_iff' hm1).1 h6.symm
  have h9 : ∀ᵐ x ∂(entrance q).restrict E, ((L (x.1.record q.ρ (hs N x.1)).2.2).map (diskReduction q.r)) S = 0 := h8
  have hne : (ae ((entrance q).restrict E)).NeBot := by rw [ae_neBot, Ne, Measure.restrict_eq_zero]; exact hN
  have h10 : ∀ᵐ x ∂(entrance q).restrict E, x.1.X (hs N x.1) = fullTurn := by
    refine (ae_restrict_iff'₀ hEn).2 ?_
    filter_upwards [hc] with x h2 h3 using (hs_spec h2.1 h3).1
  obtain ⟨x, h11, h12⟩ := (h9.and h10).exists
  set w := x.1.w (hs N x.1) with hw
  have e1 : (x.1.record q.ρ (hs N x.1)).2.2 = CircleWord.reciprocal w (w - fullTurn) q.ρ := by
    show CircleWord.reciprocal (x.1.w _) (x.1.v _) q.ρ = _
    rw [PlaneRay.v, h12]
  have hleg : (CircleWord.reciprocal w (w - fullTurn) q.ρ).legal := N28_2P3.one_legal hq.2 (by
    show w - 2 * π + 2 * π - w ∈ _
    rw [sub_add_cancel, sub_self]; exact ⟨le_rfl, by positivity⟩)
  have hk := N24_2Fin.not_killed_of_legal hleg
  have e2 : L (CircleWord.reciprocal w (w - fullTurn) q.ρ) = diskK q.q q.b q.C (CircleWord.reciprocal w (w - fullTurn) q.ρ) :=
    RepDisk.data_unique hq.1 hleg.1 hk (RepDisk.data_of_kernels hL hleg.1) (RepDisk.data_of_kernels (RepDisk.diskKernels_diskK hq.1) hleg.1)
  rw [e1, e2, Measure.map_apply (N25_6Fin.measurable_red q.r) hSm] at h11
  refine ⟨w, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h11] with y hy
  by_contra hn
  exact hy (subset_toMeasurable _ _ hn)

end IGBlueprint.Lib.N72_4Fin
