import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_StageLog
import IGBlueprint.Lib.N27_1_IicSecants
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N25_6SeparatedCuts
import IGBlueprint.Lib.N25_6ProperSeed
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N24_3TraceKernelContinuity

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025

/-- Regularity on the proper branch, at every time up to the exit. -/
theorem exitRegAll {k : ℝ} (hk : flowing k) {U V : Window} {m : ℂ → ℝ}
    {J : Measure (ExitPair U)} (hu : properData U m) (hv : exitWindow V U)
    (hj : ExitPrescription (Seed.flow k 0 0) m V J) :
    ∀ᵐ x ∂J, ∀ T ≤ x.1.exitTime V, Items.ExitReg U x.1 T := by
  have hg : (Seed.flow k 0 0).good := N25_6.ordinary_seed_good hk
  have hq : (Seed.flow k 0 0).q < 4 := hk.2
  have hJ : J = exitJoint (Seed.flow k 0 0) m V U :=
    (N22_1.local_exit_unique _ hg hu hv).unique hj
      (Classical.epsilon_spec (N22_1.local_exit_unique _ hg hu hv).exists)
  have h1 := ProperStage hg hq hu hv
  have h2 := N25_6.proper_rational_separated _ hg hu hv
  rw [← hJ] at h1 h2
  filter_upwards [h1, h2, hj.2.1] with x hs hX hax
  intro T hτ
  have hadm : x.1.admissibleTo (x.1.exitTime V) := hax.2.1
  have had : x.1.admissibleTo T :=
    ⟨N30_1PastGeometry.geometricTo_mono hadm.1 hτ,
      fun s t hst h => hadm.2 s t hst (h.trans hτ)⟩
  obtain ⟨hc, hi, he, hlo⟩ := StageLog hv hs
  have hsub : Iic T ⊆ Iic (x.1.exitTime V) := Iic_subset_Iic.2 hτ
  have hgeo := had.1
  have hηc : ContinuousOn x.1.η (Iic T) := hgeo.2.2.1
  have hmem : ∀ t ≤ T, x.1.η t ∈ closure (points V) := by
    have hbdd : BddBelow {s | x.1.η s ∉ points V} := by
      obtain ⟨a, ha⟩ := eventually_atBot.1 (hgeo.1.eventually (V.2.mem_nhds hv.1))
      exact ⟨a, fun s hs => le_of_lt (lt_of_not_ge fun h => hs (ha s h))⟩
    have hin : ∀ t < x.1.exitTime V, x.1.η t ∈ points V := fun t ht => by
      by_contra h
      exact absurd (csInf_le hbdd h) (not_le.2 ht)
    intro t ht
    have hcl : t ∈ closure (Iio t) := by rw [closure_Iio]; exact self_mem_Iic
    have hcw : ContinuousWithinAt x.1.η (Iio t) t :=
      (hηc t ht).mono fun s hs => le_trans (le_of_lt hs) ht
    refine closure_mono ?_ (hcw.mem_closure_image hcl)
    rintro _ ⟨s, hs, rfl⟩
    exact hin s (lt_of_lt_of_le hs (ht.trans hτ))
  have hsec := logSecants_spec_Iic (hc.mono hsub) (hi.mono hsub) hlo
  refine ⟨had, N24_3.compact_trace_of_continuous_prefix hgeo.1 hηc le_rfl, ?_,
    hc.mono hsub, hi.mono hsub, fun t ht => he t (hsub ht), hlo, hsec.1,
    fun t ht => hsec.2 t ht, fun q h => hX q (h.trans hτ)⟩
  rintro z (rfl | ⟨t, ht, rfl⟩)
  · exact hu.2.2.1
  · exact hv.2.2.2 (hmem t ht)

namespace Items

/-- 7.01: on the proper branch the stopped path is regular. -/
theorem exitRegProper {k : ℝ} (hk : flowing k) {U V : Window} {m : ℂ → ℝ}
    {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ}
    (hu : properData U m) (hv : exitWindow V U)
    (hj : ExitPrescription (Seed.flow k 0 0) m V J) (ht : exitStop V J τ) :
    ∀ᵐ x ∂J, ExitReg U x.1 (τ x.1) := by
  filter_upwards [exitRegAll hk hu hv hj, ht.2] with x h hτ
  exact h _ hτ

end Items

end IGBlueprint.Lib.N27_1.Q025
