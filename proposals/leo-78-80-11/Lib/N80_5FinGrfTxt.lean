import IGBlueprint.Lib.N80_5FinFix

/-!
# Node 80.5: the exterior form of the grounded mean, in place of `GroundedReadingF`

`GroundedReadingF` asks of the stopped ray, before its law is known, two things which its premises do not give:
the banks of all closed pockets (`hasBanks`), and a distribution on ALL of the region (also across the trace)
which is the grounded mean in every pocket. The chain above it tests only in the exterior. Here are the words of the
chain with the exterior alone: no pocket, no banks.

* `groundVal`: the number which the grounded mean gives to a test in the exterior.
* `groundedE`: `M` has these values. The hull `(e.exterior s)ᶜ` stands in place of the trace.
* `ExteriorPrescriptionE`, `ExteriorRayUniqueE`, `ExteriorExitE`, `ExteriorMarkovE`: the old words with `groundedE`.
* `MeanLimitE`: the means of the level cuts tend to `groundVal`. It replaces `GroundedReadingF` and `MeanLimitF`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinGrf

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
  IGBlueprint.Lib.N80_5FinFix
open scoped NNReal ENNReal Real Classical

/-- `PlaneRay.sourceTerm` on the exterior alone. -/
def srcE (e : PlaneRay) (p : Seed) (s : ℝ) (m ψ : ℂ → ℝ) : ℂ → ℝ :=
  (e.exterior s).indicator (fun z => -negLap (ψ * (e.extMean p s - m)) z)

/-- The value of the grounded mean at a test in the exterior, with the plateau `ψ`. -/
def groundVal (e : PlaneRay) (p : Seed) (U : Window) (m : ℂ → ℝ) (s : ℝ) (ψ φ : ℂ → ℝ) : ℝ :=
  against (m + ψ * (e.extMean p s - m)) φ + greenCov (points U ∩ e.exterior s) (srcE e p s m ψ) φ

/-- `PlaneRay.grounded` in the exterior: the hull in place of the trace, `extMean` in place of `mean`, no banks. -/
def groundedE (e : PlaneRay) (p : Seed) {U : Window} (m : ℂ → ℝ) (s : ℝ) (M : Fld U) : Prop :=
  ∀ ψ, plateau (e.exterior s)ᶜ U ψ 1 →
    ∀ φ : Test U, tsupport φ ⊆ points U ∩ e.exterior s → M φ = groundVal e p U m s ψ φ

/-- The last clause of `GreenGivenOn`. That `M` is read by `G` is not asked: in the exterior it follows. -/
def GreenGivenE {Ω : Type} [mΩ : MeasurableSpace Ω] {U : Window} (P : Measure Ω)
    (G : MeasurableSpace Ω) (h M : Ω → Fld U) (A E : Ω → Set ℂ) : Prop :=
  letI := mΩ
  ∀ φ : Test U, ∀ᵐ ω ∂P, tsupport φ ⊆ E ω →
    condExp G P (fun ω => cis (h ω φ)) ω = charGaussian (M ω φ) (greenCov (A ω) φ φ)

/-- `ExteriorPrescription` with `groundedE` in place of `grounded`. -/
def ExteriorPrescriptionE (p : Seed) {U : Window} (m : ℂ → ℝ) (V : Window)
    (J : Measure (ExitPair U)) : Prop :=
  GFF J Prod.snd m ∧
  (∀ᵐ x ∂J, let t := x.1.exitTime V;
             x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t)) ∧
  ∀ τ, exitStop V J τ →
    let H := fun x : ExitPair U => (τ x.1,x.1.absolute (τ x.1))
    ∃ M : ExitPair U → Fld U,
      (∀ᵐ x ∂J, groundedE x.1 p m (τ x.1) (M x)) ∧
      GreenGivenE J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))
        (fun x => x.1.exterior (τ x.1))

/-- PIECE `ExteriorRayUniqueE`: `ExteriorRayUnique` with `ExteriorPrescriptionE`. -/
def ExteriorRayUniqueE : Prop :=
  ∀ p : Seed, p.good → ∀ (U V : Window) (m : ℂ → ℝ), properData U m → exitWindow V U →
    (∃ K : Set ℂ, IsCompact K ∧ closure (points V) ⊆ K ∧ K ⊆ points U ∧ IsConnected Kᶜ) →
    ∀ J J₀ : Measure (ExitPair U), ExteriorPrescriptionE p m V J → ExitPrescription p m V J₀ →
      J.map (fun y => rayQ y.1) = J₀.map (fun y => rayQ y.1)

/-- `ExteriorExit` with `ExteriorPrescriptionE`. -/
def ExteriorExitE (p : PairParameters) : Prop :=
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
        properData (win (pt ⁻¹' M.region)) m ∧ ExteriorPrescriptionE (p.seed c) m V J ∧
        J.map (fun y => rayQ y.1) = (L c).map (fun x => rayQ (a x))

/-- PIECE `MeanLimitE`: along level cuts which approach the stop, the means tend to the grounded mean of `m + twist`, less the
remainder, for every test in the exterior and every plateau. No field `N` is asked for. -/
def MeanLimitE (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitF p T fun M s P c a m _ τ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
      ∀ φ : Test (win (pt ⁻¹' M.region)), ∀ᵐ x ∂P, ∀ idx : ℕ → LevelIndex s,
        Approaches M (a x) (τ (a x)) (fun n => K (idx n) x) →
        tsupport φ ⊆ (a x).exterior (τ (a x)) →
        ∀ ψ, plateau ((a x).exterior (τ (a x)))ᶜ (win (pt ⁻¹' M.region)) ψ 1 →
          Tendsto (fun n => levelMean p c φ (K (idx n) x)) atTop
            (𝓝 (groundVal (a x) (p.seed c) (win (pt ⁻¹' M.region)) (fun z => m z + twist p M z) (τ (a x)) ψ φ -
              twistField p M φ))

/-- `ExteriorMarkovWithF` in the exterior form. -/
def ExteriorMarkovE (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitF p T fun M _ P c a m H τ =>
    let J := stopLaw P a H
    ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂J, groundedE y.1 (p.seed c) (fun z => m z + twist p M z) (τ y.1) (N y + twistField p M)) ∧
      GreenGivenE J (readSigma J (stopRead τ)) Prod.snd N
        (fun y => points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1))
        (fun y => y.1.exterior (τ y.1))

/-- PIECE `MarkovStep`: the Markov clause in the exterior from the level cuts. The mean `N` is not given but made, history by
history, from the conditional law of the field. -/
def MarkovStep (p : PairParameters) : Prop :=
  LevelStubs p (TailCoupled p) → LevelApproachF p (TailCoupled p) → MeanLimitE p (TailCoupled p) →
    CutMeasurable p → LevelGrowth p → ExteriorMarkovE p (TailCoupled p)

end IGBlueprint.Lib.N80_5FinGrf

end
