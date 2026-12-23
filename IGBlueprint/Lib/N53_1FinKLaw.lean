import IGBlueprint.Lib.N48_2FinEnv
import IGBlueprint.Lib.N27_3FinReader

/-!
# Node 53.1, `HostStep`: from the disk of a mark to the half-plane

`ae_rw`, `of_rw`: a property holds for almost every field of the half-plane exactly if it holds for almost every field of a disk at a mark, if the disk exists with
positive probability. `exists_pos`: for two marks, one of the two disks exists with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N36_2Fin.Fie (rw' bas cell given_prod)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

theorem ae_rw (B : Base k u q L R) (j : ℕ) {p : HField → Prop} (h : ∀ᵐ g ∂(plainHeights (dual k)).law, p g) : ∀ᵐ x ∂lawAt k u q j, p (rw' k u q L R j x) := by
  have := N34_5FinDsk.fin_lawAt B j
  have : IsProbabilityMeasure (plainHeights (dual k)).law := N34_5FinDsk.prob_plain k
  have h1 := cell B j
  have h4 : ∀ᵐ p' ∂((lawAt k u q j).map (bas k u q L R j)).prod (plainHeights (dual k)).law, p p'.2 := Measure.quasiMeasurePreserving_snd.ae h
  rw [← given_prod h1] at h4
  exact ae_of_ae_map (h1.1.prodMk h1.2.1) h4

theorem of_rw (B : Base k u q L R) (j : ℕ) (h0 : lawAt k u q j ≠ 0) {p : HField → Prop} (h : ∀ᵐ x ∂lawAt k u q j, p (rw' k u q L R j x)) :
    ∀ᵐ g ∂(plainHeights (dual k)).law, p g := by
  have := N34_5FinDsk.fin_lawAt B j
  have : IsProbabilityMeasure (plainHeights (dual k)).law := N34_5FinDsk.prob_plain k
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 := cell B j
  have h2 := congrArg (Measure.map Prod.snd) (given_prod h1)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (h1.1.prodMk h1.2.1), Measure.map_snd_prod] at h2
  have h3 := N27_3Fin.ae_map_std (N26_1Fin.stdAe_std _) h1.2.1 h
  have h4 : (lawAt k u q j).map (rw' k u q L R j) = ((lawAt k u q j).map (bas k u q L R j)) univ • (plainHeights (dual k)).law := h2
  rw [h4, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h3
  refine ae_iff.2 (h3.resolve_left fun h5 => h0 ?_)
  rw [Measure.map_apply_of_aemeasurable h1.1 MeasurableSet.univ, preimage_univ] at h5
  exact Measure.measure_univ_eq_zero.1 h5

/-- **One of two disks exists with positive probability.** -/
theorem exists_pos (B : ∀ b, Base k (q b) q L R) : ∃ b i, lawAt k (q b) q i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hP := isProb_plaw (good (B 0).flow)
  have key : ∀ b i, ∀ᵐ h ∂plaw (sd k), h ∉ act k (q b) q i := fun b i => by
    have h1 := (ae_act (B b) i (p := fun _ => False)).1 (by rw [hcon b i]; exact ae_zero.symm ▸ Filter.eventually_bot)
    exact h1
  obtain ⟨h, h1, h2, G⟩ := ((key 0 1).and ((key 1 0).and (B 0).geo)).exists
  obtain ⟨e, e', W, F, -⟩ := G.world
  have h3 : (ctr k h).through (q 0) = (ctr k h).through (q 1) := by
    rcases lt_trichotomy ((ctr k h).through (q 0)) ((ctr k h).through (q 1)) with h4 | h4 | h4
    exacts [absurd h4 h2, h4, absurd h4 h1]
  have h5 := congrArg (ctr k h).η h3
  rw [F.thru.val _ (mem_range_self 0), F.thru.val _ (mem_range_self 1)] at h5
  exact zero_ne_one ((B 0).sites.dense.2 h5)

end IGBlueprint.Lib.N53_1Fin
