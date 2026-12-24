import IGBlueprint.Lib.PrintedP7Banks
import IGBlueprint.Lib.N30_4FinEne

/-!
# P7: the boundary values away from the observed set

The clause of `energyOf` for any run which is a sample, without a compactness premise: the proof of `energyOf` uses of
its premise only that the run is a sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.PrintedP7
open IGBlueprint IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N30_4Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open N30_2MultiplierRiesz N30_2CountableCutoffs N30_4FinEne InteractingSLE.Sobolev

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

/-- **The energy clause of a sample.** -/
theorem energy_of {M : Ω → Fld d.b.U} (hs : d.samples P r.h r.γ) (hM : r.marked P M) (hU : d.b.U ≠ ⊤) :
    ∀ᵐ x ∂P.restrict r.positive,
      ∀ g, plateau (Schedule.union d.b.U d.z (r.γ x) (r.s x)) d.b.U g 1 →
        dirichletMember (r.complement x) (fun z => (1 - g z) * (hvalue (M x) z - d.b.m z)) := by
  obtain ⟨-, -, -, -, -, c6, c7, -⟩ := hM
  have hs := hs.2.2.2
  have hP : IsProbabilityMeasure P := hs.2.1
  obtain ⟨-, U, m₀, hb, h1, h2, -⟩ | ⟨h, -⟩ := N25_1Fin.bg_cases hs.1
  swap
  · exact absurd h hU
  have hlaw : HasLawOn P r.h (gffLaw d.b.U d.b.m) := by
    have h3 := hs.2.2.1
    unfold Background.law at h3
    rwa [ite_eq_right hU] at h3
  have hG : Greenian d.b.U := by rw [hb]; exact h1
  have hm : Harmonic (points d.b.U) d.b.m := by rw [hb]; exact h2
  have hmi : LocallyIntegrableOn d.b.m (points d.b.U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn d.b.U.isOpen.measurableSet
  have hfield : r.field = r.h := funext fun x => by
    have h0 : r.origin x = 0 := by
      unfold SurveyRun.origin Request.origin
      rw [ite_eq_right hU]
    unfold SurveyRun.field
    rw [h0]
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply]; simp
  rw [hfield] at c7
  have hC : ∀ x, r.complement x ≤ d.b.U := fun x z hz => by
    have h3 : z ∈ points (Schedule.outside d.b.U d.z (r.γ x) (r.s x)) := hz
    rw [N25_1Fin.points_outside] at h3
    exact h3.1
  choose f hf using fun j => exists_approx (U := d.b.U) hG.1 hG.2 (distGen d.b.U j)
  have hlim : ∀ᵐ x ∂P.restrict r.positive, ∀ i : CutoffIdx, ∀ j, Tendsto (fun n => (M x - regular d.b.U d.b.m)
      (cutoffTest (fixedCutoff i).ψ (fixedCutoff i).smooth (distGen d.b.U j - cmTestOn (f j n)))) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    obtain ⟨D, hD0, hD⟩ := tv_cut (U := d.b.U) hG.1 hG.2 (fixedCutoff i).smooth (fixedCutoff i).gradCompact zero_le_one
      fun z => by rw [abs_of_nonneg ((fixedCutoff i).bounds z).1]; exact ((fixedCutoff i).bounds z).2
    refine ae_tendsto_mean hG.2 hmi hlaw (N42_1Fin.readSigma_le _) hC c7 (D := D) fun n => (hD _).trans ?_
    exact mul_le_mul_of_nonneg_left (hf j n) hD0
  filter_upwards [hlim, c6] with x h3 h4 g hg
  have he : points d.b.U \ points (r.complement x) = Schedule.union d.b.U d.z (r.γ x) (r.s x) := by
    rw [show r.complement x = Schedule.outside d.b.U d.z (r.γ x) (r.s x) from rfl, N25_1Fin.points_outside,
      Set.sdiff_sdiff_right_self]
    rfl
  exact member_of_limits hG.1 hG.2 (hC x) hm h4 hf h3 (he ▸ hg)

end IGBlueprint.Lib.PrintedP7
