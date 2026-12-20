import IGBlueprint.Lib.N61_1SectionNull
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Chart

/-! A countable family of closed sets suffices for all possible restarted
words. A compact prefix missing the nonzero marks misses a set in the
family containing sufficiently small half-balls about those marks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N61_1
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

open TopologicalSpace

theorem exists_mark_neighborhoods :
    ∃ U : ℕ → Set Sph, (∀ n, IsClosed (U n)) ∧
      ∀ (w : Word) (K : Set Sph), IsClosed K →
      (∀ m ∈ w.marks, m ≠ 0 → realPt m ∉ K) →
      ∃ n, U n ⊆ Kᶜ ∧ ∃ δ > 0, nearMarks w δ ⊆ U n := by
  let B := countableBasis Sph
  haveI : Countable B := (countable_countableBasis Sph).to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat (Finset B)
  let U := fun n => ⋃ b ∈ e n, closure (b : Set Sph)
  refine ⟨U,fun n => isClosed_biUnion_finset (fun _ _ => isClosed_closure),?_⟩
  intro w K hK hsep
  let M := (markSet w).erase 0
  have h (m : M) : ∃ b : B, realPt m ∈ (b : Set Sph) ∧ closure (b : Set Sph) ⊆ Kᶜ := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp m.2
    obtain ⟨V,hV,hx,hc⟩ := (isBasis_countableBasis Sph).exists_closure_subset
      (hK.isOpen_compl.mem_nhds (show realPt m ∈ Kᶜ from hsep m (mem_markSet.mp hm) hne))
    exact ⟨⟨V,hV⟩,hx,hc⟩
  choose b hb hsub using h
  obtain ⟨n,hn⟩ := he (Finset.univ.image b)
  refine ⟨n,?_,?_⟩
  · intro p hp
    obtain ⟨V,hV,hp⟩ := mem_iUnion₂.mp hp
    rw [hn] at hV
    obtain ⟨m,-,rfl⟩ := Finset.mem_image.mp hV
    exact hsub m hp
  · have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ m : M, ∀ z : ℂ, ‖z - (m.val : ℂ)‖ ≤ δ →
        pt z ∈ (b m : Set Sph) := by
      refine eventually_all.mpr fun m => ?_
      have ho : IsOpen (pt ⁻¹' (b m : Set Sph)) :=
        (isOpen_of_mem_countableBasis (b m).2).preimage OnePoint.continuous_coe
      obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho (m.val : ℂ) (hb m)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with δ hδ z hz
      exact hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.trans_lt hδ))
    obtain ⟨δ,hδ,hm⟩ := (eventually_mem_nhdsWithin.and hall).exists
    refine ⟨δ,hδ,?_⟩
    rintro p ⟨-,hne,m,hmark,h0,hmp⟩
    let i : M := ⟨m,Finset.mem_erase.mpr ⟨h0,mem_markSet.mpr hmark⟩⟩
    refine mem_iUnion₂.mpr ⟨b i,?_,?_⟩
    · rw [hn]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · have hp := subset_closure (hm i (value p) hmp)
      rwa [N17_2Chart.pt_value hne] at hp

open IGBlueprint.Lib.StageMarkov

theorem ae_avoid_separated (K : ℝ) (hK : 0 < K) {w : Word} (hw : w.ordered)
    {t : ℝ≥0} (ht : 0 < t) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life → Continuous a.W →
      (a.reword w t).legal → ∀ x ∈ N, x ∈ alive a.toDrive.realDriver t →
      ∀ s r, skips (rpath w t a) s r (bmap a.toDrive.realDriver t x) →
        ¬ (∀ m ∈ (a.reword w t).marks, m ≠ 0 →
          realPt m ∉ (rpath w t a).run '' Icc (0 : ℝ) r) := by
  obtain ⟨U,hU,hcover⟩ := exists_mark_neighborhoods
  have h := ae_all_iff.mpr fun n => ae_avoid_at_cut hK hw ht hN (hU n)
  filter_upwards [h] with a ha hl hW hleg x hx hax s r hs hmiss
  have hclosed : IsClosed ((rpath w t a).run '' Icc (0 : ℝ) r) :=
    (isCompact_Icc.image (N17_2Window.continuous_run (rpath w t a))).isClosed
  obtain ⟨n,hn,hδ⟩ := hcover _ _ hclosed hmiss
  refine ha n hl hW hleg hδ x hx hax s r hs (le_firstTime_of hs.1.2 ?_)
  intro z hz hzr hmem
  exact hn hmem ⟨z,⟨hz.1,hzr.le⟩,rfl⟩

end IGBlueprint.Lib.N61_1
