import IGBlueprint.S21Radial
import IGBlueprint.Lib.N21_1DiskRestartKernelRead
import IGBlueprint.Lib.N21_1DiskCommonSealed
import IGBlueprint.Lib.N21_1PairValidity
import IGBlueprint.Lib.N21_1PairMarkov
import IGBlueprint.Lib.N21_1PairStrongRecovery
import IGBlueprint.Lib.N21_1

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N2_2Ito
open InteractingSLE.Sec2.Assembly (PCode)
open LQGMetric

/-- The vacuous live-cut identities of an initially killed radial law. -/
theorem diskKernel_killed_stops {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) (hk : a.killed)
    {L : CircleWord → Measure DiskPair} (hCouple : Coupling (L a) (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C))) :
    ∃ M : Radial → ℝ≥0 → DiskField,
      (∀ᵐ r ∂radial q (b/Real.sqrt q) a,r.sealedMeans a q b C (M r)) ∧
      ∀ τ : Radial → ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
        let ν := (L a).restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        let H := fun p : DiskPair => p.1.record a (τ p.1)
        let m := fun p : DiskPair => M p.1 (τ p.1)
        GreenGiven ν (readSigma ν H) Prod.snd m (fun p : DiskPair => p.1.residual (τ p.1)) ∧
        FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞)) (fun p => p.1.poisson) (a.harmonic q C)
          (fun p : DiskPair => p.1.residual (τ p.1)) m ∧
        Given ν H (fun p : DiskPair => (p.1.rest (τ p.1),p.1.rechart (a.strength q) (chi q) b (τ p.1) p.2)) (fun z => L z.2.2) := by
  have hLife : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,r.life=0 := (ae_radial_valid_all hq ha).mono fun r hr => hr.2.2 hk
  refine ⟨fun _ _ => 0,?_,?_⟩
  · filter_upwards [hLife] with r hr t ht
    rw [hr] at ht
    exact (not_lt_zero ht).elim
  · intro τ hτ
    have hLife' : ∀ᵐ p ∂L a,p.1.life=0 := ae_of_ae_map measurable_fst.aemeasurable (hCouple.1.symm ▸ hLife)
    have hZero : (L a).restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}=0 := by
      apply Measure.restrict_eq_zero.2
      apply measure_mono_null (t := {p : DiskPair | p.1.life≠0})
      · intro p hp he
        change (τ p.1:ℝ≥0∞)<p.1.life at hp
        rw [he] at hp
        exact not_lt_zero hp
      · exact ae_iff.1 hLife'
    dsimp only
    rw [hZero]
    refine ⟨⟨aemeasurable_zero_measure,fun B hB => ⟨∅,@MeasurableSet.empty DiskPair (readSigma (0 : Measure DiskPair) (fun p : DiskPair => p.1.record a (τ p.1))),by simp⟩,fun φ => ?_⟩,⟨fun φ ε hε => by simp,fun φ ψ => by simp⟩,?_⟩
    · simp only [EventuallyEq,ae_zero,eventually_bot]
    · exact ⟨aemeasurable_zero_measure,aemeasurable_zero_measure,by simp,by simp,by simp⟩


end IGBlueprint.Lib.N21_1Pair
