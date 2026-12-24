import IGBlueprint.Lib.N80_5FinLvl

/-!
# Node 80.5: proposal for the repair of `MeanLimit`

Definitions only. Two changes against `Root80_5.UnderExit`, `levelMean`, `MeanLimit`:

* `twist`: the smooth harmonic remainder of the change from the disk coordinate `u` to the physical coordinate `z = F u`.
  The cuts read their angles in `u`, the ray reads them in `z`. The remainder goes into the extended field and into the means of the cuts.
* `RightLift`: the driver of the ray `a` is on the turn which the means of the cuts have. (`N80_5FinMnlLft.turn_zero`: without it the text fails.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinMnl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 LQGMetric

/-- Logarithm of `F u / u`, real at 0, where `F` is the disk chart. -/
def ratioLog (M : OuterObservation) : ℂ → ℂ :=
  Classical.epsilon fun Q => DifferentiableOn ℂ Q D ∧ (Q 0).im = 0 ∧
    ∀ u ∈ D \ {0}, Complex.exp (Q u) = localCoord M.diskChart u / u

/-- Logarithm of `F' u`, real at 0. -/
def derivLog (M : OuterObservation) : ℂ → ℂ :=
  Classical.epsilon fun Q => DifferentiableOn ℂ Q D ∧ (Q 0).im = 0 ∧
    ∀ u ∈ D, Complex.exp (Q u) = deriv (localCoord M.diskChart) u

/-- The smooth harmonic remainder at the physical point `z`. It is 0 at 0, and 0 everywhere if the chart is linear. -/
def twist (p : PairParameters) (M : OuterObservation) (z : ℂ) : ℝ :=
  let u := localCoord (InverseOn M.diskChart disc) z
  (AnnularCut.γ p - chi p.q) * (ratioLog M u).im + chi p.q * (derivLog M u).im

/-- The mean of the cut `J`, in the physical coordinate. -/
def levelMeanT (p : PairParameters) (c : ℝ) (φ : ℂ → ℝ) (J : AnnularCut) : ℝ :=
  ∫ z, (J.physicalMean p z + c * Real.log ‖z‖ + twist p J.outer z) * φ z

/-- The mean of the cut `J` and the prescription of the ray `e` agree on the bank of the stub between the driver and the force point. -/
def SameLift (p : PairParameters) (c : ℝ) (J : AnnularCut) (e : PlaneRay) : Prop :=
  ∀ y ∈ Ioo J.driver J.force, Tendsto (fun w => J.physicalMean p (value (J.logPoint w)) + c * Real.log ‖value (J.logPoint w)‖ +
    twist p J.outer (value (J.logPoint w)) - e.extMean (p.seed c) J.time (value (J.logPoint w))) (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 0)

/-- The driver of the ray is on the turn of the cuts of the history. -/
def RightLift (p : PairParameters) {M : OuterObservation} (P : Measure (markedHistory M)) (c : ℝ) (a : markedHistory M → PlaneRay) : Prop :=
  ∀ᵐ x ∂P, ∀ᶠ n in atTop, SameLift p c (x.1 n) (a x)

/-- `UnderExit` with the remainder in the extended field and with the right lift of the ray. -/
def UnderExitT (p : PairParameters)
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
          x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖ + twist p M z)) →
        ∀ τ, exitStop V ((L c).map (fun x => (a x, H x))) τ → Q M s (L c) c a m H τ

/-- `MeanLimit`, repaired. -/
def MeanLimitT (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExitT p T fun M s P c a m H τ =>
    ∀ K : LevelIndex s → markedHistory M → AnnularCut, (∀ i, IsLevelCut p s P i (K i)) →
    ∀ N : ExitPair (win (pt ⁻¹' M.region)) → Fld (win (pt ⁻¹' M.region)),
      (∀ᵐ y ∂stopLaw P a H, y.1.grounded (p.seed c) m (τ y.1) (N y)) →
      ∀ φ : Test (win (pt ⁻¹' M.region)), ∀ᵐ x ∂P, ∀ idx : ℕ → LevelIndex s,
        Approaches M (a x) (τ (a x)) (fun n => K (idx n) x) →
        tsupport φ ⊆ (a x).exterior (τ (a x)) →
        Tendsto (fun n => levelMeanT p c φ (K (idx n) x)) atTop (𝓝 (N (a x, H x) φ))

/-- Every admitted ray has a measurable turn to the right lift. -/
def LiftChoice (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop) : Prop :=
  UnderExit p T fun M _ P c a _ _ _ => ∃ k : markedHistory M → ℤ, AEMeasurable k P ∧ RightLift p P c fun x => (a x).addIndex (k x)

end IGBlueprint.Lib.N80_5FinMnl
