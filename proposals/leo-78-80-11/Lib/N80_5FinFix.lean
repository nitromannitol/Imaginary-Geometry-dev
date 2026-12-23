import IGBlueprint.Lib.N80_5FinLvlExt

/-!
# Node 80.5: the repaired texts of the pieces under `ExteriorMarkovWith`

Two faults of the texts in `N80_5FinLvlExt`:

1. `UnderExit`, `LevelReading`, `ExteriorMarkovWith` fix of the ray `a` only its path `η`. The lift of the driver `U` is free
   (`a.addIndex k`, with `k` any measurable function of the history), but the grounded mean and the stopped ray depend on it.
2. The field `H = x.2 + c log |z|` is the regular field of the DISK read at the physical point `z = F u`. The regular field of the PLANE is
   `H + twist`, where `twist = α Im log (F u / u) + χ Im log F' u`, `α = γ - χ` (IG.tex 36087: "smooth harmonic remainder").

The repair keeps `H`, `m`, `levelMean`, `levelChar`, `FieldExtend`, `CutMeasurable`, `LevelGrowth`, `LevelStubs` as they are. It adds
one premise (`RightLift`) and changes one clause: where the old text says `grounded (p.seed c) m τ N`, the new one says
`grounded (p.seed c) (m + twist) τ (N + twistField)`. So `N` stays the conditional mean of `H`.

Open pieces after the repair: `TwistHarmonic`, `LiftChoice`, `LevelApproachF`, `GroundedReadingF`, `MeanLimitF` (and the old `LevelStubs`).
`N80_5FinFixAsm` proves `LevelReadingF` and `ExteriorMarkovWithF` from them with the old proofs.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinFix

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
open scoped NNReal ENNReal Real Classical

/-! ## The remainder -/

/-- The smooth harmonic remainder at the physical point `z = F u`, `F` the disk chart:
`(γ - χ) Im log (F u / u) + χ Im log F' u`, both logarithms real at `u = 0` (there `F u / u = F' 0 > 0`).
It is 0 at `z = 0`, and identically 0 exactly when `F` is linear. `logRatio` and `logDeriv` are the logarithms of `DiskMean`;
`N21_1Pair.logAt_disk_spec` gives their properties. -/
def twist (p : PairParameters) (M : OuterObservation) (z : ℂ) : ℝ :=
  let F := localCoord M.diskChart
  let t := Real.log (deriv F 0).re
  let u := localCoord (InverseOn M.diskChart disc) z
  (AnnularCut.γ p - chi p.q) * (logRatio D F t u).im + chi p.q * (logDeriv D F t u).im

/-- The remainder as a field on the region. -/
def twistField (p : PairParameters) (M : OuterObservation) : Fld (win (pt ⁻¹' M.region)) :=
  regular (win (pt ⁻¹' M.region)) (twist p M)

/-- SMALL PIECE `TwistHarmonic`: the remainder is harmonic on the whole region (also at 0). -/
def TwistHarmonic (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → Harmonic (points (win (pt ⁻¹' M.region))) (twist p M)

/-! ## The right lift -/

/-- Mean of the regular field of the plane outside the cut `J`: the mean of the cut, the logarithm and the remainder. -/
def cutMean (p : PairParameters) (c : ℝ) (J : AnnularCut) (z : ℂ) : ℝ :=
  J.physicalMean p z + c * Real.log ‖z‖ + twist p J.outer z

/-- The ray `e` carries the stub of `J`, and on both banks of the stub (all heights of the left edge except the two marks) the mean
outside `J` and the prescription of `e` at the time of `J` have the same values. One turn of the driver of `e` changes the
difference by `r`, so at most one lift of `e` has this. -/
def SameLift (p : PairParameters) (c : ℝ) (J : AnnularCut) (e : PlaneRay) : Prop :=
  J.stub = e.prefixTo J.time ∧
  ∀ y : ℝ, (∀ j : ℤ, y ≠ J.driver + fullTurn * j ∧ y ≠ J.force + fullTurn * j) →
    Tendsto (fun w : ℂ => cutMean p c J (value (J.logPoint w)) -
        e.extMean (p.seed c) J.time (value (J.logPoint w)))
      (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 0)

/-- The driver of `a` is on the lift of the listed cuts: at every listed cut which `a` reaches before it is stopped. -/
def RightLift (p : PairParameters) {M : OuterObservation} (P : Measure (markedHistory M)) (c : ℝ)
    (a : markedHistory M → PlaneRay) : Prop :=
  ∀ᵐ x ∂P, ∀ n, (a x).geometricTo (x.1 n).time → SameLift p c (x.1 n) (a x)

/-! ## The premises -/

/-- `UnderExit` with the premise `RightLift`. Nothing else is changed: `H` is still `x.2 + c log |z|`. -/
def UnderExitF (p : PairParameters)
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
      RightLift p (L c) c a →
      ∀ (m : ℂ → ℝ) (H : markedHistory M → Fld (win (pt ⁻¹' M.region))),
        properData (win (pt ⁻¹' M.region)) m → Measurable H → GFF (L c) H m →
        (∀ᵐ x ∂L c, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ → Q M s (L c) c a m H τ

/-- What holds under the old premises holds under the new ones. So `LevelStubs` (which does not read the ray) is used as it is. -/
theorem underExitF_of {p : PairParameters}
    {T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop}
    {Q : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → ℝ →
      (markedHistory M → PlaneRay) → (ℂ → ℝ) →
      (markedHistory M → Fld (win (pt ⁻¹' M.region))) → (PlaneRay → ℝ) → Prop}
    (h : UnderExit p T Q) : UnderExitF p T Q := by
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib hT
  filter_upwards [h M hM hm s μ hs R hR ζ hζ L hL hRL hfib hT] with c hc
  intro hlaw V a hV ha hax _ m H hU hH hG hres τ hτ
  exact hc hlaw V a hV ha hax m H hU hH hG hres τ hτ

/-! ## The pieces -/

/-- PIECE `LevelApproachF`: the words of `LevelApproach`, under the new premises. (Under the old ones it fails: the stopped ray
contains the lift of the driver, which a level cut does not know unless the lift is the one of the cuts.) -/
def LevelApproachF (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitF p T fun M s P _ a _ H τ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
      ∃ idx : ℕ → markedHistory M → LevelIndex s,
        (∀ n i (E : Set (ExitPair (win (pt ⁻¹' M.region)))),
          MeasurableSet[readSigma (stopLaw P a H) (stopRead τ)] E →
          Known P (MeasurableSpace.comap (K i) inferInstance) {x | (a x, H x) ∈ E ∧ idx n x = i}) ∧
        ∀ᵐ x ∂P, (∀ n, (idx 0 x).1.2 ≤ (idx n x).1.2) ∧
          (∀ n, τ (a x) ≤ (K (idx n x) x).time) ∧
          Tendsto (fun n => (K (idx n x) x).time) atTop (𝓝 (τ (a x)))

/-- PIECE `GroundedReadingF`: the words of `GroundedReading`, except that `N + twistField` is grounded for `m + twist`. -/
def GroundedReadingF (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitF p T fun M _ P c a m H τ =>
    let J := stopLaw P a H
    ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂J, y.1.grounded (p.seed c) (fun z => m z + twist p M z) (τ y.1) (N y + twistField p M)) ∧
      AEMeasurable N J ∧
      (∀ B : Set (Fld (win (pt ⁻¹' M.region))), MeasurableSet B →
        Known J (readSigma J (stopRead τ)) (N ⁻¹' B)) ∧
      (∀ φ : Test (win (pt ⁻¹' M.region)),
        Known J (readSigma J (stopRead τ)) {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ∧
        AEStronglyMeasurable[readSigma J (stopRead τ)]
          (fun y => greenCov (points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1)) φ φ) J)

/-- PIECE `MeanLimitF`: the words of `MeanLimit`, under the new premises and with `N + twistField` grounded for `m + twist`.
The means of the cuts are the old `levelMean`. -/
def MeanLimitF (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitF p T fun M s P c a m H τ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
    ∀ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂stopLaw P a H,
        y.1.grounded (p.seed c) (fun z => m z + twist p M z) (τ y.1) (N y + twistField p M)) →
      ∀ φ : Test (win (pt ⁻¹' M.region)), ∀ᵐ x ∂P, ∀ idx : ℕ → LevelIndex s,
        Approaches M (a x) (τ (a x)) (fun n => K (idx n) x) →
        tsupport φ ⊆ (a x).exterior (τ (a x)) →
        Tendsto (fun n => levelMean p c φ (K (idx n) x)) atTop (𝓝 (N (a x, H x) φ))

/-- `LevelReading`, repaired: the premise `RightLift`, and `N + twistField` grounded for `m + twist`. -/
def LevelReadingF (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitF p T fun M s P c a m H τ =>
    let J := stopLaw P a H
    let Kτ := fun y : ExitPair (win (pt ⁻¹' M.region)) => (τ y.1, y.1.absolute (τ y.1))
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
    ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂J, y.1.grounded (p.seed c) (fun z => m z + twist p M z) (τ y.1) (N y + twistField p M)) ∧
      AEMeasurable N J ∧
      (∀ B : Set (Fld (win (pt ⁻¹' M.region))), MeasurableSet B →
        Known J (readSigma J Kτ) (N ⁻¹' B)) ∧
      (∀ φ : Test (win (pt ⁻¹' M.region)),
        Known J (readSigma J Kτ) {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ∧
        AEStronglyMeasurable[readSigma J Kτ]
          (fun y => greenCov (points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1)) φ φ) J) ∧
      ∀ φ : Test (win (pt ⁻¹' M.region)), ∃ idx : ℕ → markedHistory M → LevelIndex s,
        (∀ n i (E : Set (ExitPair (win (pt ⁻¹' M.region)))), MeasurableSet[readSigma J Kτ] E →
          Known P (MeasurableSpace.comap (K i) inferInstance)
            {x | (a x, H x) ∈ E ∧ idx n x = i}) ∧
        ∀ᵐ x ∂P, tsupport φ ⊆ (a x).exterior (τ (a x)) →
          (∀ᶠ n in atTop, tsupport φ ⊆ points (K (idx n x) x).window) ∧
          Tendsto (fun n => levelMean p c φ (K (idx n x) x)) atTop (𝓝 (N (a x, H x) φ)) ∧
          Tendsto (fun n => levelCov φ (K (idx n x) x)) atTop
            (𝓝 (greenCov (points (win (pt ⁻¹' M.region)) \ (a x).trace (τ (a x))) φ φ))

/-- `ExteriorMarkovWith`, repaired: given the stopped ray, `H` is a free field off the trace (tested in the exterior) with mean `N`,
and `N + twistField` is grounded for `m + twist`. So `H + twistField`, with mean `m + twist`, has the Markov property of node 22.1. -/
def ExteriorMarkovWithF (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitF p T fun M _ P c a m H τ =>
    let J := stopLaw P a H
    let K := fun y : ExitPair (win (pt ⁻¹' M.region)) => (τ y.1, y.1.absolute (τ y.1))
    ∃ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂J, y.1.grounded (p.seed c) (fun z => m z + twist p M z) (τ y.1) (N y + twistField p M)) ∧
      GreenGivenOn J (readSigma J K) Prod.snd N
        (fun y => points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1))
        (fun y => y.1.exterior (τ y.1))

/-- PIECE `LiftChoice`: every admitted ray has a measurable turn of its driver to the right lift. (The premises are those of
`UnderExit` up to the ray.) -/
def LiftChoice (p : PairParameters)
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
      ∃ k : markedHistory M → ℤ, Measurable k ∧ RightLift p (L c) c (fun x => (a x).addIndex (k x))

/-! ## The assembly which remains to be written -/

/-- The text of the repaired `exteriorExit_of_coupled`. Its proof is the old one with three additions: the ray chosen from the first
cut is turned by `LiftChoice`; `ExteriorMarkovWithF` is used for the turned ray; the law of `(a, H)` is moved by `H ↦ H + twistField`
and the mean is `m + twist` (harmonic by `TwistHarmonic`). `ExteriorExit` itself is unchanged. -/
def ExteriorExitFromF (p : PairParameters) : Prop :=
  EdgeAngleBorel → ChainCoupling p → TwistHarmonic p → LiftChoice p (TailCoupled p) →
    ExteriorMarkovWithF p (TailCoupled p) → ExteriorExit p

end IGBlueprint.Lib.N80_5FinFix

end
