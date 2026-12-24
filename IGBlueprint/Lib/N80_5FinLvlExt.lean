import IGBlueprint.S22Data
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S76LimitData
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData

/-! # Node 80.5: the words of the open pieces, once

The definitions of the other group's `80.5/Root80_5Growth.lean`, `80.5/Root80_5Reading.lean` and
`80.5/RootExitCoupled.lean` which the texts of `LevelStubs`, `LevelApproach`, `GroundedReading`,
`MeanLimit` (and of the assembly above them) need. The words of `GrowthVersion` are in `N80_5FinLvl`. Names, name space and words are
unchanged; where the files differ (`FieldExtend`, `PathDescent`, `ExteriorMarkov`) the text is the later
one of `RootExitCoupled`, which asks `SlopeLimit` in place of `gaussianSteps`. -/

set_option autoImplicit false

/-! ## The exit law and the pieces of `ExitField` -/

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-- PIECE `ExitField` (the core). On almost every fibre with the disk limit, the path read as above is,
with a field made from the history, the exit pair of the whole-plane path with drift `c`. -/
def ExitField (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∃ (m : ℂ → ℝ) (G : markedHistory M → ExitPair (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m ∧ AEMeasurable G (L c) ∧
        (∀ᵐ x ∂L c, (G x).1.η = (a x).η) ∧
        ExitPrescription (p.seed c) m V ((L c).map G)

/-- `GreenGiven` with the tests restricted to a part `E` of the plane, which may be random. -/
def GreenGivenOn {Ω : Type} [mΩ : MeasurableSpace Ω] {U : Window} (P : Measure Ω)
    (G : MeasurableSpace Ω) (h M : Ω → Fld U) (A E : Ω → Set ℂ) : Prop :=
  letI := mΩ
  AEMeasurable M P ∧ (∀ B : Set (Fld U), MeasurableSet B → Known P G (M ⁻¹' B)) ∧
  ∀ φ : Test U, ∀ᵐ ω ∂P, tsupport φ ⊆ E ω →
    condExp G P (fun ω => cis (h ω φ)) ω = charGaussian (M ω φ) (greenCov (A ω) φ φ)

/-- `ExitPrescription`, word for word, except that the Gaussian clause at a record stop is asked only
for tests supported in the exterior of the trace (the unbounded component of its complement). -/
def ExteriorPrescription (p : Seed) {U : Window} (m : ℂ → ℝ) (V : Window)
    (J : Measure (ExitPair U)) : Prop :=
  GFF J Prod.snd m ∧
  (∀ᵐ x ∂J, let t := x.1.exitTime V;
             x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t)) ∧
  ∀ τ, exitStop V J τ →
    let H := fun x : ExitPair U => (τ x.1,x.1.absolute (τ x.1))
    ∃ M : ExitPair U → Fld U,
      (∀ᵐ x ∂J, x.1.grounded p m (τ x.1) (M x)) ∧
      GreenGivenOn J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))
        (fun x => x.1.exterior (τ x.1))

/-- The exterior form is weaker, so what follows is not vacuous: every exit law of 22.1 has it. -/
theorem exterior_of_exit (p : Seed) {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    (h : ExitPrescription p m V J) : ExteriorPrescription p m V J := by
  refine ⟨h.1, h.2.1, fun τ hτ => ?_⟩
  obtain ⟨M, hM, hG⟩ := h.2.2 τ hτ
  exact ⟨M, hM, hG.1, hG.2.1, fun φ => (hG.2.2 φ).mono fun ω hω _ => hω⟩

/-- The path of a ray at the rational times. -/
def rayQ (e : PlaneRay) : ℚ → ℂ := fun r => e.η r

/-- PIECE `ExteriorExit`. The history gives an exit law in the exterior form whose path has the law of
the path `a`. The hypotheses are those of `ExitField`, word for word. -/
def ExteriorExit (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∃ (m : ℂ → ℝ) (J : Measure (ExitPair (win (pt ⁻¹' M.region)))),
        properData (win (pt ⁻¹' M.region)) m ∧ ExteriorPrescription (p.seed c) m V J ∧
        J.map (fun y => rayQ y.1) = (L c).map (fun x => rayQ (a x))

/-- PIECE `ExteriorRayUnique`. The uniqueness of node 22.1 for the path, when one of the two laws is
only known in the exterior form. The compact `K` with connected complement keeps the holes of the closure
of `V` inside `U`; without it the exterior tests need not reach them. -/
def ExteriorRayUnique : Prop :=
  ∀ p : Seed, p.good → ∀ (U V : Window) (m : ℂ → ℝ), properData U m → exitWindow V U →
    (∃ K : Set ℂ, IsCompact K ∧ closure (points V) ⊆ K ∧ K ⊆ points U ∧ IsConnected Kᶜ) →
    ∀ J J₀ : Measure (ExitPair U), ExteriorPrescription p m V J → ExitPrescription p m V J₀ →
      J.map (fun y => rayQ y.1) = J₀.map (fun y => rayQ y.1)

/-- PIECE `RayLift`. An exit law of 22.1 whose path has the law of `a` is realized on the histories,
with the path `a`. The hypotheses are those of `ExitField`, word for word. -/
def RayLift (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (J₀ : Measure (ExitPair (win (pt ⁻¹' M.region)))),
        properData (win (pt ⁻¹' M.region)) m → ExitPrescription (p.seed c) m V J₀ →
        J₀.map (fun y => rayQ y.1) = (L c).map (fun x => rayQ (a x)) →
        ∃ G : markedHistory M → ExitPair (win (pt ⁻¹' M.region)), AEMeasurable G (L c) ∧
          (∀ᵐ x ∂L c, (G x).1.η = (a x).η) ∧ (L c).map G = J₀

/-- PIECE `CutField`. A marked cut fills the origin, its window is admissible and not empty, and the
law of its field is that of a free field with mean `physicalMean`. -/
def CutField (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked →
    pt 0 ∉ I.region ∧ (points I.window).Nonempty ∧ LQGMetric.ZBAdmissible I.window ∧
      GFF (I.gaussian p) id (I.physicalMean p)

/-- The slopes of the cuts converge and the limit has the law `ζ`: the first two clauses of
`gaussianSteps`. Nothing below the entrance law reads more of the Gaussian steps than this. -/
def SlopeLimit (p : PairParameters) (ζ : Measure ℝ) (R : Measure (ℕ → AnnularCut)) : Prop :=
  (∀ᵐ I ∂R, Tendsto (fun n => (I n).slope p) atTop
      (𝓝 (limUnder atTop (fun n => (I n).slope p)))) ∧
    R.map (fun I => limUnder atTop (fun n => (I n).slope p)) = ζ

/-- PIECE `FieldExtend`. The field of the history lives on the domain without the origin and carries the
singularity `c * log (1 / ‖z‖)`. With `c * log ‖z‖` added it is the restriction of a free field on the
whole domain with a harmonic mean. (Without that term the statement is false for `c ≠ 0`.) -/
def FieldExtend (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∃ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m ∧ Measurable H ∧ GFF (L c) H m ∧
        ∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)

/-- PIECE `PathDescent`. What holds for the path at almost every history holds for almost every path
under the law of the path. -/
def PathDescent (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ᵐ r ∂(L c).map a, r.stoppedAt V ∧ r.admissibleTo (r.exitTime V) ∧
        ((p.seed c).ρ = 0 → r.passiveTo (r.exitTime V))

/-- PIECE `ExteriorMarkov`. The pair of the path `a` and the extended field has the Markov property at
record stops, for tests supported in the exterior. -/
def ExteriorMarkov (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m → Measurable H → GFF (L c) H m →
        (∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ →
          let J := (L c).map (fun x => (a x, H x))
          let K := fun y : ExitPair (win (pt ⁻¹' M.region)) => (τ y.1, y.1.absolute (τ y.1))
          ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
            (∀ᵐ y ∂J, y.1.grounded (p.seed c) m (τ y.1) (N y)) ∧
            GreenGivenOn J (readSigma J K) Prod.snd N
              (fun y => points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1))
              (fun y => y.1.exterior (τ y.1))

end IGBlueprint.Root80_5

end

/-! ## Level cuts -/

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-- A listed cut and a level below its modulus. -/
abbrev LevelIndex (s : ℕ → ℝ) := {i : ℕ × ℚ // 0 < (i.2 : ℝ) ∧ (i.2 : ℝ) < s i.1}

/-- Mean of the extended field, tested by `φ`, outside the cut `J`. -/
def levelMean (p : PairParameters) (c : ℝ) (φ : ℂ → ℝ) (J : AnnularCut) : ℝ :=
  ∫ z, (J.physicalMean p z + c * Real.log ‖z‖) * φ z

/-- Covariance of the field outside the cut `J`, tested by `φ`. -/
def levelCov (φ : ℂ → ℝ) (J : AnnularCut) : ℝ := greenCov (points J.window) φ φ

def levelChar (p : PairParameters) (c : ℝ) (φ : ℂ → ℝ) (J : AnnularCut) : ℂ :=
  charGaussian (levelMean p c φ J) (levelCov φ J)

/-- `K` is a measurable version, under `P`, of the growth of the listed cut to the level. The equality
with the growth is stated on the fibres over the listed cut: the growth of each cut is chosen only up to
a null set of its own field, so it is not a function of the history which can be compared with `K`
almost everywhere. -/
def IsLevelCut (p : PairParameters) {M : OuterObservation} (s : ℕ → ℝ) (P : Measure (markedHistory M))
    (i : LevelIndex s) (K : markedHistory M → AnnularCut) : Prop :=
  Measurable K ∧
  (∀ᵐ x ∂P, (x.1 i.1.1).marked ∧
    (x.1 i.1.1).grows p i.1.2 ((x.1 i.1.1).unselectedGrowth p i.1.2) ∧
    (K x).marked ∧ (K x).window ≤ (x.1 i.1.1).window) ∧
  ∀ κ : AnnularCut → Measure (markedHistory M), Given P (fun x => x.1 i.1.1) id κ →
    (∀ᵐ J ∂P.map (fun x => x.1 i.1.1),
      HasLawOn (κ J) (fun x => restrictField J.window x.2) (J.gaussian p)) →
    ∀ᵐ J ∂P.map (fun x => x.1 i.1.1), ∀ᵐ x ∂κ J,
      K x = J.unselectedGrowth p i.1.2 (restrictField J.window x.2)

/-- PIECE `CutMeasurable`. For a random cut which is almost surely marked, whether its window contains
the support of a test, and the Gaussian value of the test on such windows, agree with measurable
functions of the cut outside a measurable set which the random cut almost surely avoids. Nothing is
claimed for all marked cuts at once. (Stated on a probability space: the marked cuts are not known to
be a measurable set, so the law of the cut need not be carried by them.) -/
def CutMeasurable (p : PairParameters) : Prop :=
  ∀ (c : ℝ) (U : Window) (φ : Test U) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (K : Ω → AnnularCut), Measurable K → (∀ᵐ x ∂P, (K x).marked) →
    ∃ (C Z : Set AnnularCut) (Ψ : AnnularCut → ℂ), MeasurableSet C ∧ MeasurableSet Z ∧
      Measurable Ψ ∧ (∀ᵐ x ∂P, K x ∉ Z) ∧
      ∀ J : AnnularCut, J.marked → J ∉ Z →
        (J ∈ C ↔ tsupport φ ⊆ points J.window) ∧
        (tsupport φ ⊆ points J.window → Ψ J = levelChar p c φ J)

/-- PIECE `LevelGrowth`. The growth of a listed cut to a lower level has a measurable version. The
hypotheses are those of `ExteriorMarkov`, word for word. -/
def LevelGrowth (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    ∀ᵐ c ∂ζ, ∀ i : LevelIndex s, ∃ K : markedHistory M → AnnularCut, IsLevelCut p s (L c) i K

/-- PIECE `LevelReading`. At each record stop there is a measurable grounded mean, and for each test
there are level cuts, chosen from the path up to the stop, whose windows come to contain the test and
whose means and covariances tend to those of the stop. The hypotheses are those of `ExteriorMarkov`
and the premise `T` on the fibres. -/
def LevelReading (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    (∀ᵐ c ∂ζ, T M s (L c)) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m → Measurable H → GFF (L c) H m →
        (∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ →
          let J := (L c).map (fun x => (a x, H x))
          let Kτ := fun y : ExitPair (win (pt ⁻¹' M.region)) => (τ y.1, y.1.absolute (τ y.1))
          ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s (L c) i (K i)) →
          ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
            (∀ᵐ y ∂J, y.1.grounded (p.seed c) m (τ y.1) (N y)) ∧ AEMeasurable N J ∧
            (∀ B : Set (Fld (win (pt ⁻¹' M.region))), MeasurableSet B →
              Known J (readSigma J Kτ) (N ⁻¹' B)) ∧
            (∀ φ : Test (win (pt ⁻¹' M.region)),
              Known J (readSigma J Kτ) {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ∧
              AEStronglyMeasurable[readSigma J Kτ]
                (fun y => greenCov (points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1)) φ φ) J) ∧
            ∀ φ : Test (win (pt ⁻¹' M.region)), ∃ idx : ℕ → markedHistory M → LevelIndex s,
              (∀ n i (T : Set (ExitPair (win (pt ⁻¹' M.region)))), MeasurableSet[readSigma J Kτ] T →
                Known (L c) (MeasurableSpace.comap (K i) inferInstance)
                  {x | (a x, H x) ∈ T ∧ idx n x = i}) ∧
              ∀ᵐ x ∂L c, tsupport φ ⊆ (a x).exterior (τ (a x)) →
                (∀ᶠ n in atTop, tsupport φ ⊆ points (K (idx n x) x).window) ∧
                Tendsto (fun n => levelMean p c φ (K (idx n x) x)) atTop (𝓝 (N (a x, H x) φ)) ∧
                Tendsto (fun n => levelCov φ (K (idx n x) x)) atTop
                  (𝓝 (greenCov (points (win (pt ⁻¹' M.region)) \ (a x).trace (τ (a x))) φ φ))

/-- The cuts `J n` have stubs along one ray which follows `e0` to time `t`, and their times decrease
to `t` from above. -/
def Approaches (M : OuterObservation) (e0 : PlaneRay) (t : ℝ) (J : ℕ → AnnularCut) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ (∀ s ≤ t, e.η s = e0.η s) ∧
    (∀ n, (J n).marked ∧ (J n).outer = M ∧ (J n).stub = e.prefixTo (J n).time ∧ t ≤ (J n).time) ∧
    Tendsto (fun n => (J n).time) atTop (𝓝 t)

/-- The hypotheses of `ExteriorMarkov`, with the extra premise `T` on almost every fibre, in front of
a conclusion on the fibre. -/
def UnderExit (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (Q : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → ℝ →
      (markedHistory M → PlaneRay) → (ℂ → ℝ) →
      (markedHistory M → Fld (win (pt ⁻¹' M.region))) → (PlaneRay → ℝ) → Prop) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst) →
    ∀ L : Kernel ℝ (markedHistory M), IsMarkovKernel L → R = Measure.bind ζ L →
    (∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)))) →
    (∀ᵐ c ∂ζ, T M s (L c)) →
    ∀ᵐ c ∂ζ,
      HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
        ((M.regularDisk p c).map (restrictField (win (D \ {0})))) →
      ∀ (V : Window) (a : markedHistory M → PlaneRay), exitWindow V (win (pt ⁻¹' M.region)) →
      AEMeasurable a (L c) →
      (∀ᵐ x ∂L c, (a x).stoppedAt V ∧ (a x).canonicalTo ((a x).exitTime V) ∧
        (∀ s ≤ (a x).exitTime V, (a x).η s = ((x.1 0).geometricRay).η s) ∧
        ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V) →
      ∀ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m → Measurable H → GFF (L c) H m →
        (∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ → Q M s (L c) c a m H τ

/-- The joint law of the ray and the field. -/
abbrev stopLaw {M : OuterObservation} (P : Measure (markedHistory M)) (a : markedHistory M → PlaneRay)
    (H : markedHistory M → Fld (win (pt ⁻¹' M.region))) :
    Measure (ExitPair (win (pt ⁻¹' M.region))) :=
  P.map (fun x => (a x, H x))

/-- What is read at the stop: the time and the stopped ray. -/
abbrev stopRead {U : Window} (τ : PlaneRay → ℝ) (y : ExitPair U) : ℝ × PlaneRay :=
  (τ y.1, y.1.absolute (τ y.1))

/-- The level cuts at one point: marked, over the same outer observation, at their modulus, and all
initial parts of one stub which follows the listed ray. -/
def StubsAt (M : OuterObservation) (s : ℕ → ℝ) (K : LevelIndex s → markedHistory M → AnnularCut)
    (x : markedHistory M) : Prop :=
  (∀ i, (K i x).marked ∧ (K i x).outer = M ∧ (K i x).modulus = (i.1.2 : ℝ)) ∧
  ∀ i : LevelIndex s, ∃ e : PlaneRay, e.generated ∧
    (∀ t ≤ (x.1 0).time, e.η t = ((x.1 0).geometricRay).η t) ∧
    ∀ j : LevelIndex s, i.1.2 ≤ j.1.2 → (K j x).stub = e.prefixTo (K j x).time

/-- PIECE `LevelStubs` (the only place of `T`): the level cuts are initial parts of one stub. -/
def LevelStubs (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExit p T fun M s P _ _ _ _ _ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
      ∀ᵐ x ∂P, StubsAt M s K x

/-- PIECE `LevelApproach`: levels whose cuts approach the record stop from above, chosen so that on
the event of a level everything read at the stop is known from that level cut. -/
def LevelApproach (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExit p T fun M s P _ a _ H τ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
      ∃ idx : ℕ → markedHistory M → LevelIndex s,
        (∀ n i (E : Set (ExitPair (win (pt ⁻¹' M.region)))),
          MeasurableSet[readSigma (stopLaw P a H) (stopRead τ)] E →
          Known P (MeasurableSpace.comap (K i) inferInstance) {x | (a x, H x) ∈ E ∧ idx n x = i}) ∧
        ∀ᵐ x ∂P, (∀ n, (idx 0 x).1.2 ≤ (idx n x).1.2) ∧
          (∀ n, τ (a x) ≤ (K (idx n x) x).time) ∧
          Tendsto (fun n => (K (idx n x) x).time) atTop (𝓝 (τ (a x)))

/-- PIECE `GroundedReading`: the stop has a grounded mean, and it, the exterior and the covariance
are read from the stopped ray. -/
def GroundedReading (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExit p T fun M _ P c a m H τ =>
    let J := stopLaw P a H
    ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂J, y.1.grounded (p.seed c) m (τ y.1) (N y)) ∧ AEMeasurable N J ∧
      (∀ B : Set (Fld (win (pt ⁻¹' M.region))), MeasurableSet B →
        Known J (readSigma J (stopRead τ)) (N ⁻¹' B)) ∧
      (∀ φ : Test (win (pt ⁻¹' M.region)),
        Known J (readSigma J (stopRead τ)) {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ∧
        AEStronglyMeasurable[readSigma J (stopRead τ)]
          (fun y => greenCov (points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1)) φ φ) J)

/-- PIECE `MeanLimit`: along level cuts which approach the stop, the means tend to the grounded
mean. -/
def MeanLimit (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExit p T fun M s P c a m H τ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
    ∀ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂stopLaw P a H, y.1.grounded (p.seed c) m (τ y.1) (N y)) →
      ∀ φ : Test (win (pt ⁻¹' M.region)), ∀ᵐ x ∂P, ∀ idx : ℕ → LevelIndex s,
        Approaches M (a x) (τ (a x)) (fun n => K (idx n) x) →
        tsupport φ ⊆ (a x).exterior (τ (a x)) →
        Tendsto (fun n => levelMean p c φ (K (idx n) x)) atTop (𝓝 (N (a x, H x) φ))

end IGBlueprint.Root80_5

end

/-! ## The coupled chain and the words of the nodes below -/

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-- Given the whole tail of cuts from `n + 1` on, the cut `n` and the field off the cut `n + 1` are
the growth of a field with the law of the cut `n + 1`, and that field. -/
def TailCoupled (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (R : Measure (markedHistory M)) : Prop :=
  ∀ n, Conditional R (fun x => fun k => x.1 (n + 1 + k)) (fun x => (x.1 n, x.2))
    (fun T Q => HasLawOn Q (fun y => (y.1, restrictField (T 0).window y.2))
      (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h))))

/-- PIECE `ChainCoupling`: from an entrance law whose slopes have Gaussian steps, one gets an
entrance law of the same data, with a slope limit again, that is coupled along its whole tail. -/
def ChainCoupling (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R₀ : Measure (markedHistory M), unselectedEntrance p M s μ R₀ →
    ∀ ζ₀ : Measure ℝ, gaussianSteps p s ζ₀ (R₀.map Prod.fst) →
    ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
      (∃ ζ : Measure ℝ, SlopeLimit p ζ (R.map Prod.fst)) ∧
      (∀ n, Conditional R (fun x => fun k => x.1 (n + k)) id
        (fun T Q => HasLawOn Q (fun x => restrictField (T 0).window x.2) ((T 0).gaussian p))) ∧
      (∀ i n, i < n → Given R (fun x => fun k => x.1 (n + k)) (fun x => x.1 i)
        (fun T => (T 0).growthLaw p (s i))) ∧
      TailCoupled p M s R

/-- PIECE `EdgeAngleBorel`, the words of node 80.4. -/
def EdgeAngleBorel : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, I.marked) →
    ∃ θ : AnnularCut × ℝ → ℝ, Measurable θ ∧ ∀ᵐ I ∂μ, ∀ y, θ (I, y) = I.edgeAngle y

/-- Node 79.1, the words of `Root80_4.lean`. -/
def N79_1 : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p),
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s

/-- PIECE `CoupledExtension`, the words of `80.4/P40_coupledExtension.lean`. -/
def CoupledExtension (p : PairParameters) : Prop :=
  N79_1 → ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → StrictMono s →
    Tendsto s atTop atTop → ∀ Q : Measure (ℕ → AnnularCut), SigmaFinite Q →
    (∀ n, SigmaFinite (Q.map fun I => I n)) →
    (∀ᵐ I ∂Q, (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) ∧
      (⋃ n, (I n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) →
    (∀ i n, i < n → Given Q (fun I => I n) (fun I => I i) (fun J => J.growthLaw p (s i))) →
    (∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) →
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      (∀ n, Conditional R (fun x => fun k => x.1 (n + k)) id
        (fun T P => HasLawOn P (fun x => restrictField (T 0).window x.2) ((T 0).gaussian p))) ∧
      TailCoupled p M s R

def N80_1 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1

def N80_2 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (a : ℝ) (ha : a ∈ Ioo 0 1),
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹

def Entrance : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (R : Measure Ω) (C : ℕ → Ω → ℝ) (u : ℕ → ℝ),
    (∀ n, 0 < u n) → StrictAnti u → Tendsto u atTop (𝓝 0) → (∀ n, AEMeasurable (C n) R) →
    (∀ c : ℝ, R {x | |C 0 x| ≤ c} < ⊤) →
    (∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (C n x, fun i => C i x - C (i+1) x) ∂R =
        ∫⁻ x, ∫⁻ y, f (C n x, y) ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u i - u (i+1)).toNNReal) ∂R) →
    ∃ c : Ω → ℝ, AEMeasurable c R ∧ (∀ᵐ x ∂R, Tendsto (fun n => C n x) atTop (𝓝 (c x))) ∧
      (∀ a : ℝ, R {x | |c x| ≤ a} < ⊤) ∧
      ∀ P : Measure (ℝ≥0 → ℝ),
        (∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω t => B t ω) P) →
        ∀ n (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable f →
          ∫⁻ x, f (c x, fun i => C i x) ∂R = ∫⁻ x, ∫⁻ X, f (c x, fun i => c x + X (u i).toNNReal) ∂P ∂R

/-- PIECE `MeanBorel`: the words of `exists_mean_borel` of group L (`N79_1LwcMen`). -/
def MeanBorel (p : PairParameters) : Prop :=
  ∀ (μ : Measure AnnularCut) [IsFiniteMeasure μ], (∀ᵐ I ∂μ, I.marked) →
    ∃ (M : AnnularCut × ℂ → ℝ) (B : Set (AnnularCut × ℂ)), Measurable M ∧ MeasurableSet B ∧
      ∀ᵐ I ∂μ, I.marked ∧ (∀ z, (I, z) ∈ B ↔ z ∈ points I.window) ∧
        ∀ z ∈ points I.window, M (I, z) = I.physicalMean p z

end IGBlueprint.Root80_5

end
