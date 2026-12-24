import IGBlueprint.Lib.N79_1FobSgn
import IGBlueprint.Lib.N79_1ForTxt
import IGBlueprint.S26Reflection

/-!
# Node 79.1, second line: the open parts of `ForeFieldStep`

`P` is the law of the whole-plane field mod `r`, `k` its sample, `φ` the raised field read in the disc.

* `StartStep`: the field of the disc is a measurable function of the sample, on the sheet on which its law given the stub is the free field with the mean of `fore` (21.2, 24.5).
* `SurveyStep`: 30.2 and 30.4 for the cuts "first line at 1, second line at `T t`", read in the disc: a conditional mean `M` with its bank values. On the free arc these are
  the values at the time 0, on the two banks of the path those of the individual mean of the second line (`lineMean`). At `t = 0` nothing but `Starts.law` is needed, with `M` the mean of `fore`.
* `HeightStep`: no field. On the banks of the path the individual mean of the second line and the survivor mean have the same values (29.2, with `N79_1For.ForeCoverStep`).
* `ArcStep`: deterministic, for any driver. On the free arc the survivor mean keeps its values.
* `GrowStep`: general. A conditional mean grows at most like the logarithm of the distance to the boundary of the surviving set.
* `BirthStep`: the prime ends on the two banks were tips, but for finitely many.

`N79_1FobTop` proves `ForeFieldStep` from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fob

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N79_1F
open IGBlueprint.Lib.N29_1 (ExteriorRecord)
open IGBlueprint.Lib.N21_1Pair (RadialCode)

section
variable (p : PairParameters) (v : ℝ)

/-- What is seen: the record of the stub, and the past of the path. -/
def obs (Y : Smp p → Radial) (t : ℝ≥0) (k : Smp p) : ExteriorRecord × RadialCode := ((one p k).record (ps p).ρ 1, cod t (Y k))

/-- The σ-algebra of the stub and of the past of the path. -/
@[instance_reducible] def Gt (Y : Smp p → Radial) (t : ℝ≥0) : MeasurableSpace (Smp p) := readSigma (wpField (ps p).r) (obs p Y t)

/-- `φ` is the field of the disc, on the right sheet. -/
structure Starts (φ : Smp p → DiskField) : Prop where
  meas : Measurable φ
  matches' : ∀ᵐ k ∂wpField (ps p).r, Matches p v k (φ k)
  law : ∃ L : ExteriorRecord → Measure DiskField, Given (wpField (ps p).r) (fun k => (one p k).record (ps p).ρ 1) φ L ∧
    ∀ᵐ k ∂wpField (ps p).r, L ((one p k).record (ps p).ρ 1) = gffLaw dWin ((fore p v (gap p k)).harmonic p.q (cst p))

/-- `M` is the mean of the field given the stub and the past, on the surviving domain. -/
structure Cut (Y : Smp p → Radial) (φ : Smp p → DiskField) (t : ℝ≥0) (M : Smp p → ℂ → ℝ) : Prop where
  harm : ∀ᵐ k ∂wpField (ps p).r, Harmonic ((Y k).dom t) (M k)
  char : ∀ ψ : DiskTest, ∀ᵐ k ∂wpField (ps p).r, tsupport ψ ⊆ (Y k).dom t →
    condExp (Gt p Y t) (wpField (ps p).r) (fun x => cis (φ x ψ)) k = charGaussian (against (M k) ψ) (greenCov ((Y k).dom t) ψ ψ)
  shift : ShiftLaw (wpField (ps p).r) (Gt p Y t) φ (fun k => (Y k).dom t)
  rep : ∀ᵐ k ∂wpField (ps p).r, ∃ N : DiskField, Represents N ((Y k).dom t) (M k)

/-- The individual mean of the lift `j` of the second line at its time `s`, read in the disc; `i` is the lift of the first line. -/
def lineMean (k : Smp p) (i j : ℤ) (s : ℝ) (z : ℂ) : ℝ :=
  ((two p k).addIndex j).mean (ps p) s (chart p v k z) - (one p k).chartTerm (ps p) 1 (chart p v k z) +
    (rot p v k / (2 * π) - N79_1For.whole p k i) * (ps p).r

/-- The lifts of the two lines which fit the representative of the field. -/
def Lifts (k : Smp p) (i j : ℤ) : Prop :=
  ((one p k).addIndex i).aligned (ps p) k.rep ∧ ((two p k).addIndex j).aligned (ps p) (shift k.rep p.d)

/-- `T` is the clock of the second line along the path (`Carries.line`). -/
def Clock (k : Smp p) (r : Radial) (T : ℝ≥0 → ℝ) : Prop :=
  ContinuousOn T (Ioi 0) ∧ StrictMonoOn T (Ioi 0) ∧
    ∀ t : ℝ≥0, 0 < t → radialTip r.W t ∈ D \ {0} → chart p v k (radialTip r.W t) = (two p k).η (T t)
end

/-- `f` and `g` have the same boundary value at the prime end `θ` of the domain of `r` at the time `t`. -/
def Same (r : Radial) (t : ℝ≥0) (θ : ℝ) (f g : ℂ → ℝ) : Prop :=
  Tendsto (fun w => f (r.inv t w) - g (r.inv t w)) (𝓝[D] cis θ) (𝓝 0)

/-- The prime end `θ` at the time `t` lies on the lower or on the upper bank of the path and was the tip at the time `u`. The two outer marks have the indices 0 and 2. -/
def Born (r : Radial) (t : ℝ≥0) (θ : ℝ) (u : ℝ≥0) : Prop :=
  0 < u ∧ u < t ∧ ((θ ∈ Ioo (r.W t) (r.V 0 t) ∧ radialCoverInv r.W t θ = radialCoverTip r.W u) ∨
    (θ ∈ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π) ∧ radialCoverInv r.W t θ = radialCoverTip r.W u + 2 * π))

/-- **Part 1: the field at the time 0.** -/
def StartStep : Prop := ∀ p : PairParameters, p.good → ∀ v : ℝ, ∃ φ : Smp p → DiskField, Starts p v φ

/-- **Part 2: the survey** (30.2, 30.4). -/
def SurveyStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial) (φ : Smp p → DiskField), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    Starts p v φ → ∀ t : ℝ≥0, ∃ M : Smp p → ℂ → ℝ, Cut p Y φ t M ∧ ∀ᵐ k ∂wpField (ps p).r,
      (∀ θ ∈ Ioo ((Y k).V 0 t) ((Y k).V 2 t + 2 * π), θ ≠ (Y k).V 1 t → Same (Y k) t θ (M k) ((fore p v (gap p k)).harmonic p.q (cst p))) ∧
      ∀ i j : ℤ, Lifts p k i j → ∀ T : ℝ≥0 → ℝ, Clock p v k (Y k) T → ∀ θ : ℝ, ∀ u : ℝ≥0, Born (Y k) t θ u → ∀ a : ℚ, T u < a → (a : ℝ) < T t →
        Same (Y k) t θ (M k) (lineMean p v k i j a)

/-- **Part 3: the heights of the second line.** -/
def HeightStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    ∀ᵐ k ∂wpField (ps p).r, ∀ i j : ℤ, Lifts p k i j → ∀ T : ℝ≥0 → ℝ, Clock p v k (Y k) T → ∀ t : ℝ≥0, ∀ θ : ℝ, ∀ u : ℝ≥0, Born (Y k) t θ u →
      ∀ a : ℚ, T u < a → (a : ℝ) < T t → Same (Y k) t θ (lineMean p v k i j a) ((Y k).survivorMean (fore p v (gap p k)) p.q 0 (cst p) t)

/-- **Part 6: the banks were tips.** All prime ends of the two banks but finitely many. It follows from `N23_1Fin.AllGen` by `N79_1ForceSide.side_low`, `side_high`. -/
def BirthStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    ∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0,
      {θ : ℝ | θ ∈ Ioo ((Y k).W t) ((Y k).V 0 t) ∪ Ioo ((Y k).V 2 t + 2 * π) ((Y k).W t + 2 * π) ∧ ∀ u, ¬Born (Y k) t θ u}.Finite

/-- **Part 4: the free arc** (deterministic). -/
def ArcStep : Prop :=
  ∀ (q C w v α β : ℝ) (r : Radial), 0 < q → w - v ∈ Ioo 0 (2 * π) → Marked r (forceWord w v α β) → (∀ t, diskGenerated r.W t) →
    ∀ t : ℝ≥0, ∀ θ ∈ Ioo (r.V 0 t) (r.V 2 t + 2 * π), θ ≠ r.V 1 t →
      Same r t θ (r.survivorMean (forceWord w v α β) q 0 C t) ((forceWord w v α β).harmonic q C)

/-- **Part 5: the growth of a conditional mean** (general). -/
def GrowStep : Prop :=
  ∀ {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → DiskField) (m M : Ω → ℂ → ℝ) (A : Ω → Set ℂ) (B : ℝ),
    G ≤ mΩ → GFF P (fun x => φ x - regular dWin (m x)) 0 → (∀ᵐ x ∂P, ContinuousOn (m x) D ∧ ∀ z ∈ D, |m x z| ≤ B) →
    (∀ᵐ x ∂P, IsOpen (A x) ∧ A x ⊆ D ∧ Harmonic (A x) (M x)) →
    (∀ ψ : DiskTest, ∀ᵐ x ∂P, tsupport ψ ⊆ A x → condExp G P (fun y => cis (φ y ψ)) x = charGaussian (against (M x) ψ) (greenCov (A x) ψ ψ)) →
    ∀ᵐ x ∂P, logBound (M x) D (A x)ᶜ

end IGBlueprint.Lib.N79_1Fob
