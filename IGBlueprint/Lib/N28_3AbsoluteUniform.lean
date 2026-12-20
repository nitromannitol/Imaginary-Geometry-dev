import IGBlueprint.Lib.N28_3DiskUniform
import IGBlueprint.Lib.N28_3OpeningPairing

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open LQGMetric SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- A single Borel event for the centered full disk field calibrates the
absolute disk field at all valid unforced reciprocal openings, for every
choice of the harmonic mean. -/
theorem exists_uniform_absolute_bank_event :
    ∃ E : Set DiskField, MeasurableSet E ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω → DiskField}, IsZeroBoundaryGFF dWin g P → ∀ᵐ sample ∂P, g sample ∈ E) ∧
      ∀ (p : Seed), p.good → ∀ (U X : ℝ), X ∈ Icc 0 fullTurn → ∀ K : DiskField,
        K - regular dWin ((CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C) ∈ E →
        ∀ o : Opening, o.a = CircleWord.reciprocal (-U) (-(U+X)) p.ρ → o.valid → o.unforced →
        o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured K)) := by
  obtain ⟨E,hE,hEae,hgood⟩ := exists_uniform_disk_noise_bank_event
  refine ⟨E,hE,hEae,?_⟩
  intro p hp U X hX K hK o ho hv hu
  obtain ⟨a,z,R,x⟩ := o
  change a = CircleWord.reciprocal (-U) (-(U+X)) p.ρ at ho
  subst a
  let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
  let m := o.a.harmonic p.q p.C
  have hm : LocallyIntegrableOn m (points dWin) := by
    have hc : ContinuousOn m (points dWin) := by
      rw [show points dWin = IGBlueprint.D from Metric.isOpen_ball.interior_eq]
      exact (IGBlueprint.Lib.N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn
    exact hc.locallyIntegrableOn dWin.isOpen.measurableSet
  obtain ⟨ψ,hpush,hψ,hI,-⟩ := exists_arbitrary_bank_disk_tests_push U X z R x hv
  have hnoise := hgood (K-regular dWin m) hK (-U) (-(U+X)) p.ρ z R x hv
  have hlim : Tendsto (fun n => (K-regular dWin m) (ψ n)) atTop (𝓝 0) := by
    apply hnoise.congr
    intro n
    exact congrArg (fun φ => (K-regular dWin m) φ) (hpush n).symm
  have hcenter : Tendsto (fun n => K (ψ n)-∫ w, m w*ψ n w) atTop (𝓝 0) := by
    refine hlim.congr fun n => ?_
    change K (ψ n)-regular dWin m (ψ n) = _
    rw [N25_2.regular_apply hm]
  exact arbitrary_disk_reads_of_centered_limit hp U X hX z R x hv hu K ψ (fun n => hψ n K) hI hcenter

end IGBlueprint.Lib.N28_3
