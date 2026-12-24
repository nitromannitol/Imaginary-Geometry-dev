import IGBlueprint.Lib.N79_1FobTxt
import IGBlueprint.S25Bank
import IGBlueprint.S29BanksData

/-!
# Node 79.1, second line: the parts of `SurveyStep`

The survey shows the stub and the WHOLE second line up to the clock `clk t`. If the stub is not simple, the second line starts in its pockets, and `Gt` (the stub and the path in the
disc) does not see this piece; so the survey has the larger σ-algebra `Gw`. The mean on the domain of the disc does not depend on the piece; this comes out at the end (`surveyStep_of`).
The plane field is taken on the sheet of the first line, `sheet k = k.rep - (lift k) r`: the representative `k.rep` itself is normalized by a test and is not Gaussian given the lines.
`N` is the mean of `sheet`. Its boundary values on the two lines are the means of their lifts (`BankOdd`). `pulled` reads `N` in the disc.
Parts: `BaseStep` (the field of the disc is `k.rep` in the chart), `HullStep` and `ClockStep` (the path sees all of the second line outside the stub), `PlaneStep` (30.2, 30.4),
`DiskStep` (from the plane to the disc, with the centre), `StubStep`, `LineStep` (prime ends of the disc and boundary charts of the plane; no field).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N79_1F

section
variable (p : PairParameters) (v : ℝ)

/-- The clock of the second line along the path. -/
def clk (Y : Smp p → Radial) (k : Smp p) : ℝ≥0 → ℝ := Classical.epsilon (Clock p v k (Y k))

/-- What the stub and the second line leave of the plane at the time `t` of the path. -/
def rest (Y : Smp p → Radial) (t : ℝ≥0) (k : Smp p) : Set ℂ := ((one p k).trace 1 ∪ (two p k).trace (clk p v Y k t))ᶜ

/-- The σ-algebra of the survey: the stub, the second line up to its clock, and the past of the path. -/
@[instance_reducible] def Gw (Y : Smp p → Radial) (t : ℝ≥0) : MeasurableSpace (Smp p) :=
  readSigma (wpField (ps p).r) fun k => ((one p k).record (ps p).ρ 1, (two p k).record (ps p).ρ (clk p v Y k t), cod t (Y k))

/-- The lift of the first line which fits the representative of the field. -/
def lift (k : Smp p) : ℤ := Classical.epsilon fun i : ℤ => ((one p k).addIndex i).aligned (ps p) k.rep

/-- The plane field on the sheet of the first line. -/
def sheet (k : Smp p) : PlaneField := shift k.rep (-(lift p k : ℝ) * (ps p).r)

/-- The mean `N` of the plane field on the sheet of the first line, read in the disc on the sheet of the field of the disc. -/
def pulled (k : Smp p) (N : PlaneField) (z : ℂ) : ℝ :=
  hvalue N (chart p v k z) + p.d - (one p k).chartTerm (ps p) 1 (chart p v k z) + (rot p v k / (2 * π) - N79_1For.whole p k 0) * (ps p).r
end

/-- On every boundary chart of `V` whose real points are on the ray `e` before the time `a`, the function `N` has the boundary values of the mean of `e` at the time `a`, lowered by `c`. -/
def BankOdd (V : Set ℂ) (N : PlaneField) (e : PlaneRay) (s : Seed) (a c : ℝ) : Prop :=
  ∀ f : ℂ → ℂ, ∀ R : ℝ, 0 < R → ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) → DifferentiableOn ℂ f (halfDisk R) →
    MapsTo f (halfDisk R) V → (∀ y ∈ Ioo (-R) R, f y ∈ e.trace a) → ∀ u ∈ Ioo 0 R, oddAcross u fun w => hvalue N (f w) - (e.mean s a (f w) - c)

/-- `N` is the mean of the plane field given the stub and the second line up to its clock. -/
structure PlaneMean (p : PairParameters) (v : ℝ) (Y : Smp p → Radial) (t : ℝ≥0) (N : Smp p → PlaneField) : Prop where
  green : GreenGiven (wpField (ps p).r) (Gw p v Y t) (sheet p) N (rest p v Y t)
  harm : ∀ᵐ k ∂wpField (ps p).r, HarmonicDist (N k) (rest p v Y t k)

/-- `M` is the mean of the field `φ` given `G`, on the sets `A`: the fields of `Cut` for any σ-algebra. -/
structure Wide {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → DiskField) (A : Ω → Set ℂ) (M : Ω → ℂ → ℝ) : Prop where
  harm : ∀ᵐ k ∂P, Harmonic (A k) (M k)
  char : ∀ ψ : DiskTest, ∀ᵐ k ∂P, tsupport ψ ⊆ A k → condExp G P (fun x => cis (φ x ψ)) k = charGaussian (against (M k) ψ) (greenCov (A k) ψ ψ)
  shift : ShiftLaw P G φ A
  rep : ∀ᵐ k ∂P, ∃ N : DiskField, Represents N (A k) (M k)

/-- The field of the disc is the plane field in the chart, on the sheet given by the lift `i` of the first line. -/
def Based (p : PairParameters) (v : ℝ) (φ : Smp p → DiskField) : Prop :=
  ∀ᵐ k ∂wpField (ps p).r, ∀ i : ℤ, ((one p k).addIndex i).aligned (ps p) k.rep →
    restrictField punctured (φ k) = pullAdd punctured (chart p v k)
      (fun u => p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - N79_1For.whole p k i) * (ps p).r) k.rep

/-- The domain of the disc is the outer domain of the two lines. -/
def Hull (p : PairParameters) (v : ℝ) (Y : Smp p → Radial) (k : Smp p) (t : ℝ≥0) : Prop :=
  chart p v k '' ((Y k).dom t \ {0}) = pt ⁻¹' unboundedComp ((one p k).trace 1 ∪ (two p k).trace (clk p v Y k t))

/-- **Part 1: the field of the disc is the plane field in the chart.** -/
def BaseStep : Prop := ∀ p : PairParameters, p.good → ∀ (v : ℝ) (φ : Smp p → DiskField), Starts p v φ → Based p v φ

/-- **Part 2: the second line outside the stub is the path.** -/
def HullStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    ∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → Hull p v Y k t

/-- **Part 3: the survey of the two lines** (30.2, 30.4). -/
def PlaneStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    (∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → Hull p v Y k t) → ∀ t : ℝ≥0, 0 < t →
    ∃ N : Smp p → PlaneField, PlaneMean p v Y t N ∧ ∀ᵐ k ∂wpField (ps p).r, ∀ i j : ℤ, Lifts p k i j →
      BankOdd (rest p v Y t k) (N k) ((one p k).addIndex i) (ps p) 1 (i * (ps p).r) ∧
      ∀ a : ℚ, (a : ℝ) ≤ clk p v Y k t → BankOdd (rest p v Y t k) (N k) ((two p k).addIndex j) (ps p) a (p.d + i * (ps p).r)

/-- **Part 4: from the plane to the disc**, with the centre of the disc. -/
def DiskStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial) (φ : Smp p → DiskField), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) → Starts p v φ →
    Based p v φ → (∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → Hull p v Y k t) → ∀ t : ℝ≥0, 0 < t → ∀ N : Smp p → PlaneField, PlaneMean p v Y t N →
      ∃ M : Smp p → ℂ → ℝ, Wide (Gw p v Y t) (wpField (ps p).r) φ (fun k => (Y k).dom t) M ∧ ∀ᵐ k ∂wpField (ps p).r, ∀ z ∈ (Y k).dom t, z ≠ 0 → M k z = pulled p v k (N k) z

/-- **Part 5: the free arc sees the stub.** No law of the field. -/
def StubStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    (∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → Hull p v Y k t) →
    ∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → ∀ (N : PlaneField) (i : ℤ) (c : ℝ), HarmonicDist N (rest p v Y t k) →
      BankOdd (rest p v Y t k) N ((one p k).addIndex i) (ps p) 1 c → ∀ θ ∈ Ioo ((Y k).V 0 t) ((Y k).V 2 t + 2 * π), θ ≠ (Y k).V 1 t →
        Same (Y k) t θ (fun z => hvalue N (chart p v k z)) fun z => ((one p k).addIndex i).mean (ps p) 1 (chart p v k z) - c

/-- **Part 6: the banks see the second line.** No law of the field. -/
def LineStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    (∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → Hull p v Y k t) →
    ∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → ∀ (N : PlaneField) (j : ℤ) (c : ℝ), HarmonicDist N (rest p v Y t k) →
      (∀ a : ℚ, (a : ℝ) ≤ clk p v Y k t → BankOdd (rest p v Y t k) N ((two p k).addIndex j) (ps p) a c) →
      ∀ θ : ℝ, ∀ u : ℝ≥0, Born (Y k) t θ u → ∀ a : ℚ, clk p v Y k u < a → (a : ℝ) < clk p v Y k t →
        Same (Y k) t θ (fun z => hvalue N (chart p v k z)) fun z => ((two p k).addIndex j).mean (ps p) a (chart p v k z) - c

/-- **Part 7: the clock of the second line is unique.** -/
def ClockStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    ∀ᵐ k ∂wpField (ps p).r, ∀ T T' : ℝ≥0 → ℝ, Clock p v k (Y k) T → Clock p v k (Y k) T' → ∀ t : ℝ≥0, 0 < t → T t = T' t

end IGBlueprint.Lib.N79_1Fsv
