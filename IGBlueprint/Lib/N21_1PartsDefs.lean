import IGBlueprint.DiskMean
import IGBlueprint.Lib.N2_2Ito3
import IGBlueprint.Lib.N2_2Integrand
import IGBlueprint.Lib.RMkGiven

/-!
# Node 21.1, disk coupling: the facts still missing

The first conjunct of 21.1 is `N21_1Pair.radial_clauses_all`. The disk kernel of the second
conjunct is the family of joint laws characterized by `DiskTerminal`: the radial marginal, and
the conditional Gaussian character of the field given the *whole* radial path, whose mean is the
initial harmonic profile minus the terminal stochastic integral.

Each `def … : Prop` in the second half is one fact for one prover. `N21_1Parts.n21_1_of_parts`
derives the full disk clause of 21.1 from them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open InteractingSLE (IsFilteredBrownianReal)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.RMk (Rec)

/-! ## Vocabulary -/

/-- The predictable sums of 21.1 for the test `φ`, stopped at `τ`, on the radial path space. -/
def radSum (q b : ℝ) (a : CircleWord) (τ : Radial → ℝ≥0∞) (φ : DiskTest) : ℕ → Radial → ℝ :=
  predictableSum (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t) τ

/-- `J` is a Borel reading of the stochastic integral of `φ` up to the lifetime, for the word `a`. -/
def TerminalRead (q b : ℝ) (a : CircleWord) (φ : DiskTest) (J : Radial → ℝ) : Prop :=
  Measurable J ∧
    TendstoInMeasure (radial q (b/Real.sqrt q) a) (radSum q b a Radial.life φ) atTop J

/-- The variance left after the lifetime. -/
def termCov (r : Radial) (φ : DiskTest) : ℝ :=
  greenCov D φ φ - ∫ u in {u : ℝ | ENNReal.ofReal u < r.life} ∩ Ioi 0,
    against (r.poisson u.toNNReal) φ * against (r.poisson u.toNNReal) φ

/-- The joint law of the radial path and the regular disk field for the word `a`, characterized by
its conditional characters given the whole path. There is at most one such law
(`DiskTerminal.unique`), and one exists for each ordered live word (`exists_diskTerminal`). -/
def DiskTerminal (q b C : ℝ) (a : CircleWord) (P : Measure DiskPair) : Prop :=
  P.map Prod.fst = radial q (b/Real.sqrt q) a ∧
  ∀ φ : DiskTest, ∃ J, TerminalRead q b a φ J ∧ ∀ A : Set Radial, MeasurableSet A →
    ∫ x in Prod.fst ⁻¹' A, cis (x.2 φ) ∂P =
      ∫ r in A, charGaussian (against (a.harmonic q C) φ - J r) (termCov r φ)
        ∂radial q (b/Real.sqrt q) a

/-- A version of the conditional mean field which is simultaneous in the time and in the test. -/
def MeanPath (q b C : ℝ) (a : CircleWord) (M : Radial → ℝ≥0 → DiskField) : Prop :=
  Measurable (fun p : Radial × ℝ≥0 => M p.1 p.2) ∧
  (∀ᵐ r ∂radial q (b/Real.sqrt q) a, ∀ φ : DiskTest, Continuous fun t => M r t φ) ∧
  ∀ τ : Radial → ℝ≥0, RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ → ∀ φ : DiskTest,
    TendstoInMeasure ((radial q (b/Real.sqrt q) a).restrict {r | (τ r : ℝ≥0∞) < r.life})
      (radSum q b a (fun r => τ r) φ) atTop
      (fun r => against (a.harmonic q C) φ - M r (τ r) φ)

/-! ## The seven facts -/

/-- **Fact 1.** The radial law is a Borel function of the ordered word. -/
def RadialKernelBorel (q μ : ℝ) : Prop :=
  ∃ K : CircleWord → Measure Radial, Measurable K ∧ EqOn K (radial q μ) {a | a.ordered}

/-- **Fact 2.** The conditional mean has a version which is a distribution at every time and is
continuous in time against every test. -/
def MeanPathExists (q b C : ℝ) : Prop :=
  ∀ a : CircleWord, a.ordered → ¬a.killed → ∃ M, MeanPath q b C a M

/-- **Fact 3.** Itô's formula for the explicit survivor mean, for one test and one time: the
stochastic integral is the initial mean minus the survivor mean. -/
def SurvivorMean (q b C : ℝ) : Prop :=
  ∀ a : CircleWord, a.ordered → ¬a.killed → ∀ (φ : DiskTest) (t : ℝ≥0),
    TendstoInMeasure ((radial q (b/Real.sqrt q) a).restrict
        {r | (t : ℝ≥0∞) < r.life ∧ tsupport φ ⊆ r.dom t})
      (radSum q b a (fun _ => t) φ) atTop
      (fun r => against (a.harmonic q C) φ - against (r.survivorMean a q b C t) φ)

/-- **Fact 4** is `SurvivorMean q b C → SealedMeans q b C`: a simultaneous version of the mean has
the three pathwise properties of 21.1 for all times and tests at once. -/
def SealedMeans (q b C : ℝ) : Prop :=
  ∀ a : CircleWord, a.ordered → ¬a.killed → ∀ M : Radial → ℝ≥0 → DiskField, MeanPath q b C a M →
    ∀ᵐ r ∂radial q (b/Real.sqrt q) a, r.sealedMeans a q b C (M r)

/-- **Fact 5.** Restarting a stochastic integral at a stopping time. `B` is a filtered Brownian
motion, `I` and `J` are the limits of the block-average sums stopped at `ℓ` and at `T ∧ ℓ`. The
block-average sums of the restarted motion and integrand, stopped at `ℓ - T`, converge to `I - J`. -/
def ShiftLemma : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ),
    IsFilteredBrownianReal F B P → (∀ ω, Continuous (B · ω)) →
    ∀ (ℓ : Ω → ℝ≥0∞) (T : Ω → ℝ≥0), IsStoppingTime (filt F P) ℓ →
      IsStoppingTime (filt F P) (fun ω => (T ω : ℝ≥0∞)) →
      ∀ (g : Ω → ℝ → ℝ) (K : ℝ), IsIntegrand (filt F P) g K →
      ∀ I J : Ω → ℝ, TendstoInMeasure P (predSum (stoppedProcess B ℓ) g) atTop I →
        TendstoInMeasure P
          (predSum (stoppedProcess B (fun ω => min (T ω : ℝ≥0∞) (ℓ ω))) g) atTop J →
        TendstoInMeasure P
          (predSum (stoppedProcess (fun s ω => B (T ω + s) ω - B (T ω) ω)
              (fun ω => ℓ ω - (T ω : ℝ≥0∞)))
            (fun ω u => if (T ω : ℝ≥0∞) < ℓ ω then g ω (T ω + u) else 0)) atTop
          (fun ω => I ω - J ω)

/-- The terminal value of the conditional mean, as a distribution read from the radial path.
It exists for each ordered live word (`exists_endMean`). -/
def EndMean (q b C : ℝ) (a : CircleWord) (N : Radial → DiskField) : Prop :=
  Measurable N ∧ ∀ φ : DiskTest, TendstoInMeasure (radial q (b/Real.sqrt q) a)
    (radSum q b a Radial.life φ) atTop (fun r => against (a.harmonic q C) φ - N r φ)

/-- `J` reads the terminal stochastic integral of the restarted path, for the word at the cut. -/
def CutRead (q b : ℝ) (a : CircleWord) (τ : Radial → ℝ≥0) (φ : DiskTest)
    (J : Rec × Radial → ℝ) : Prop :=
  Measurable J ∧ ∀ᵐ z ∂((radial q (b/Real.sqrt q) a).restrict
      {r | (τ r : ℝ≥0∞) < r.life}).map (fun r => r.record a (τ r)),
    TerminalRead q b z.2.2 φ (fun r => J (z,r))

/-- **Fact 6** is `ShiftLemma → RestartMean q b C`: seen in the new disk, the increment of the mean
from the record stop to the lifetime is the terminal stochastic integral of the restarted path. -/
def RestartMean (q b C : ℝ) : Prop :=
  ∀ a : CircleWord, a.ordered → ¬a.killed →
  ∀ M : Radial → ℝ≥0 → DiskField, MeanPath q b C a M →
  ∀ N : Radial → DiskField, EndMean q b C a N →
  ∀ τ : Radial → ℝ≥0, RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
  ∀ (φ : DiskTest) (J : Rec × Radial → ℝ), CutRead q b a τ φ J →
    ∀ᵐ r ∂(radial q (b/Real.sqrt q) a).restrict {r | (τ r : ℝ≥0∞) < r.life},
      pullAdd dWin (r.inv (τ r)) (fun _ => 0) (M r (τ r) - N r) φ =
        J (r.record a (τ r), r.rest (τ r))

/-- **Fact 7** is `RestartMean q b C → RestartCore q b C`: at each record stop, the field recharted
to the new disk has, given the whole path, the terminal characters of the word at the cut. -/
def RestartCore (q b C : ℝ) : Prop :=
  ∀ a : CircleWord, a.ordered → ¬a.killed →
  ∀ P : Measure DiskPair, DiskTerminal q b C a P →
  ∀ M : Radial → ℝ≥0 → DiskField, MeanPath q b C a M →
    (∀ᵐ r ∂radial q (b/Real.sqrt q) a, r.sealedMeans a q b C (M r)) →
  ∀ N : Radial → DiskField, EndMean q b C a N →
  ∀ τ : Radial → ℝ≥0, RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
    let ν := P.restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life}
    let R := (radial q (b/Real.sqrt q) a).restrict {r | (τ r : ℝ≥0∞) < r.life}
    let h := fun x : DiskPair => x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2
    AEMeasurable h ν ∧
    ∀ (φ : DiskTest) (J : Rec × Radial → ℝ), CutRead q b a τ φ J →
      ∀ S : Set Radial, MeasurableSet S →
        ∫ x in Prod.fst ⁻¹' S, cis (h x φ) ∂ν =
          ∫ r in S, charGaussian
            (against ((r.atCut a (τ r)).harmonic q C) φ - J (r.record a (τ r), r.rest (τ r)))
            (termCov (r.rest (τ r)) φ) ∂R

/-! ## The target -/

/-- The body of the frozen `DiskKernels`, which lives in the statement file of 21.1. -/
def DiskKernelsBody (q b C : ℝ) (L : CircleWord → Measure DiskPair) :=
  ProbKernelOn {a | a.ordered} L ∧
  ∀ a : CircleWord, a.ordered →
    let P := L a
    let μ := b/Real.sqrt q
    Coupling P (radial q μ a) (gffLaw dWin (a.harmonic q C)) ∧
    GFF P (fun x => a.absolute q b x.2) (a.harmonic q C + insertion (a.strength q) b) ∧
    ∃ M : Radial → ℝ≥0 → DiskField,
      (∀ᵐ r ∂radial q μ a, r.sealedMeans a q b C (M r)) ∧
      ∀ τ : Radial → ℝ≥0, RecordStop (radial q μ a) Radial.past τ →
        let ν := P.restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life}
        let H := fun x : DiskPair => x.1.record a (τ x.1)
        let A := fun x : DiskPair => x.1.residual (τ x.1)
        let m := fun x : DiskPair => M x.1 (τ x.1)
        GreenGiven ν (readSigma ν H) Prod.snd m A ∧
        FieldMartAt ν (fun t x => x.1.innovation a q b t)
          (fun x => τ x.1) (fun x => x.1.poisson) (a.harmonic q C) A m ∧
        Given ν H (fun x => (x.1.rest (τ x.1),
          x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2)) (fun z => L z.2.2)

end IGBlueprint.Lib.N21_1Parts
