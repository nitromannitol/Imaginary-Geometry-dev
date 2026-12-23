import IGBlueprint.Lib.N79_1RulWstPts
import InteractingSLE.Spec.Wire.RetMatchRegular
import InteractingSLE.Spec.Supplement.Q3StopK2
import InteractingSLE.Spec.Restart.FlowStopIdentGRule

/-!
# Step 1b of 79.1, `StopRun`: the parts

* `Alive`: the situation of `StopRun` after two reductions: the stop `c` is finite and positive almost surely, and the first visit of `F`.
* `InClock`: the path in its capacity clock up to the capacity `V` of the stop: a driving function `Q`, a filtration, and the conditional law of
  the field at each fixed capacity in the form which IG I uses.
* `CapStep`, `ThrStep`, `RuleStep`: the three parts. `stopRun_of` (in `N79_1RulWstTop`) proves `StopRun` from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWst

open IGBlueprint N79_1RulWll
open IGBlueprint.Lib.N29_4Fin (Kf)
open InteractingSLE InteractingSLE.LawUnique InteractingSLE.Restart.StoppedExtendWF
open InteractingSLE.Restart.DomainMarkov.K2 (HasSafeLaw HasSafeMembers)
open InteractingSLE.Restart.FCDet (thr)
open InteractingSLE.Sec7.PocketTraversal (geomLW geomRW)

/-- **The reduced situation**: a path which is observed up to the finite positive time `c`, its first visit of `F`. -/
structure Alive {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0)
    (X : Ω → HalfPath) (c : Ω → ℝ≥0) (q : ℝ) (w : Word) (f : Ω → HField) (W : ℕ → Ω → ℝ) (F : Set ℂ) : Prop where
  flow : flowing q
  ready : w.ready
  meas : AEMeasurable f P
  int : ∀ φ : HTest, Integrable (fun ω => f ω φ) P
  val : ∀ ω, (X ω).valid
  inj : ∀ ω, Function.Injective (X ω).η
  past : Past P 𝒢 B τ X (fun ω => (c ω : ℝ≥0∞)) q w f W
  tip : Tipped P B τ X W
  closed : IsClosed F
  hit : ∀ᵐ ω ∂P, (c ω : ℝ≥0∞) = firstAt F (X ω)
  pos : ∀ᵐ ω ∂P, 0 < c ω
  safe : ∀ᵐ ω ∂P, ∀ (s : Side) (r : ℝ), 0 ≤ r → (∃ t ≤ c ω, (X ω).η t = ((s.sign * r : ℝ) : ℂ)) → -2 < w.cum s r

/-- **The capacity clock**: `Q` is the driving function of `X` up to the capacity `V` of the stop, and at each fixed capacity `u` before `V` the
field has, given the past, the law with the mean of the word off the hull, and the projection property. -/
structure InClock {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (𝓗 : Filtration ℝ≥0 mΩ) (Q : ℝ≥0 → Ω → ℝ) (V : Ω → ℝ≥0)
    (X : Ω → HalfPath) (c : Ω → ℝ≥0) (q : ℝ) (w : Word) (f : Ω → HField) : Prop where
  zero : ∀ ω, Q 0 ω = 0
  cont : ∀ ω, Continuous fun u => Q u ω
  adapted : StronglyAdapted 𝓗 Q
  stop : ∀ u : ℝ≥0, MeasurableSet[𝓗 u] {ω | (V ω : ℝ≥0∞) ≤ u}
  ends : ∀ᵐ ω ∂P, V ω = (X ω).cap (c ω)
  hull : ∀ᵐ ω ∂P, ∀ t ≤ c ω, Kf (X ω) t = QuantumZipper.fwdHull (fun r : ℝ => Q r.toNNReal ω) ((X ω).cap t)
  law : HasSafeLaw q w.ρL w.ρR P 𝓗 univ (fun ω => (V ω : ℝ≥0∞)) Q (geomLW Q fun _ => w.xL) (geomRW Q fun _ => w.xR) f
  members : HasSafeMembers P 𝓗 univ (fun ω => (V ω : ℝ≥0∞)) Q f

/-- **Part B: the clock and the conditional law.** -/
def CapStep : Prop := ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (c : Ω → ℝ≥0) (q : ℝ) (w : Word) (f : Ω → HField)
  (W : ℕ → Ω → ℝ) (F : Set ℂ), Alive P 𝒢 B τ X c q w f W F →
    ∃ (𝓗 : Filtration ℝ≥0 mΩ) (Q : ℝ≥0 → Ω → ℝ) (V : Ω → ℝ≥0), InClock P 𝓗 Q V X c q w f

/-- **Part C: the stop is not after the continuation threshold.** For one path, no probability: before the capacity `V` a threshold puts the tip at
a point of the real line where the sum of the weights is at most `-2`, and the path does not visit such points. -/
def ThrStep : Prop := ∀ (X : HalfPath) (w : Word) (c : ℝ≥0) (Q : ℝ≥0 → ℝ), X.valid → Function.Injective X.η → w.ready → Q 0 = 0 → Continuous Q →
  (∀ t ≤ c, Kf X t = QuantumZipper.fwdHull (fun r : ℝ => Q r.toNNReal) (X.cap t)) →
    (∀ (s : Side) (r : ℝ), 0 ≤ r → (∃ t ≤ c, X.η t = ((s.sign * r : ℝ) : ℂ)) → -2 < w.cum s r) →
      (X.cap c : ℝ≥0∞) ≤ thr w.ρL w.ρR (fun u (_ : Unit) => Q u) (fun _ => w.xL) (fun _ => w.xR) ()

/-- **Part D: the first visit of `F` is a function of the own past of the driving function, and it is announced.** -/
def RuleStep : Prop := ∀ (F : Set ℂ) (nL nR : ℕ), IsClosed F → (0 : ℂ) ∉ F →
  ∃ (R : HistorySpace nL nR → ℝ≥0∞) (ρ : ℕ → (ℝ≥0 → ℝ) → ℝ≥0∞), Measurable R ∧ IsHistGalmarino R ∧
    (∀ n, Measurable (ρ n)) ∧ (∀ (n : ℕ) (x y : ℝ≥0 → ℝ), (∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ ρ n x → x u = y u) → ρ n y = ρ n x) ∧
    (∀ x, Monotone fun n => ρ n x) ∧ (∀ n x, ρ n x ≤ n) ∧
    ∀ (X : HalfPath) (c : ℝ≥0) (Q : ℝ≥0 → ℝ), X.valid → Function.Injective X.η → 0 < c → (c : ℝ≥0∞) = firstAt F X → Q 0 = 0 → Continuous Q →
      (∀ t ≤ c, Kf X t = QuantumZipper.fwdHull (fun r : ℝ => Q r.toNNReal) (X.cap t)) →
        (∀ n, ρ n Q < X.cap c) ∧ Tendsto (fun n => ρ n Q) atTop (𝓝 (X.cap c : ℝ≥0∞)) ∧
        ∀ (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ), (X.cap c : ℝ≥0∞) =
          R (killedHistory (fun u (_ : Unit) => Q u) (fun i u _ => vL i u) (fun j u _ => vR j u) (fun _ => (X.cap c : ℝ≥0∞)) ())

end IGBlueprint.Lib.N79_1RulWst
