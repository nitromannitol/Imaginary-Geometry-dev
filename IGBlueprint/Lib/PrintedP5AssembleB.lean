import IGBlueprint.Lib.PrintedP5B7
import IGBlueprint.Lib.PrintedP5B7Line
import IGBlueprint.Lib.PrintedP5B9Defs
import IGBlueprint.Lib.PrintedP5B10
import IGBlueprint.Lib.PrintedP5B10Choice
import IGBlueprint.Lib.PrintedP5B10Core
import IGBlueprint.Lib.PrintedP5B10Space
import IGBlueprint.Lib.PrintedP5HeightDefs
import IGBlueprint.Lib.PrintedP5Pair
import IGBlueprint.Lib.PrintedP5TruncStop

/-!
# IG IV, Theorem 1.7, part B: the assembly for two lines

Line 1 is stopped at a stopping time given line 2, and line 2 is whole. The file puts the steps of part B together
to the core `OffPairCore` and to the printed sentence on the conditional law.

**Steps taken as hypotheses.** Four steps of part B are hypotheses here. Each one is a `Prop` with the words of its
typed theorem, and there is no other hypothesis on the way to the results:
* `ExistsHeightsStmt` (`exists_heights`),
* `NorStoppedStmt` (`nor_stopped`),
* `ReadStoppedStmt` (`read_stopped`),
* `ReadZeroStmt` (`read_zero`).

`PrintedP5CloseB` supplies them from the values at the banks of a stopped ray.

**Proved here.**
* `offPairRead_of_field`, from `offPairRead_of_field_of` and `offPair_on_field`; it uses none of these steps.
* The joints `nor_stopped_of`, `read_stopped_of` and `read_zero_of`. They give the last three steps above from the
  pieces in which they are proved: `nor_whole` and `nor_stopped_of_whole`; `split_stopped` and
  `read_stopped_of_split`; `nor_line` and `read_zero_of_line`. Again each piece enters with the words of its theorem.
* `offPairCore_of_steps`: the core for two lines, in a proper domain and in the plane with the field known modulo
  `2πχ`.
* `flowLines_pair_proper`: the printed sentence for two lines in a proper domain. This is the typed statement
  `printed_flowLines_pair` with the premise `b.U ≠ ⊤` added.
* `flowLines_pair_planeP`: the whole plane with the field known modulo `2πχ` and fixed angles, for all versions
  `F₁`, `F₂` of the two lines. This is the second clause of the typed statement `printed_flowLines_planeModP`.

**Not here.** The whole plane with the field known modulo `r = 2π(χ + α)` and a random phase, which is the other half
of `printed_flowLines_pair`; and the third clause of `printed_flowLines_planeModP`, one Gaussian once the lines have
met.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- **First half.** The strong form of the core for two lines, from the reading of the field on the whole
space for every stopping time which is a function of the field. -/
theorem offPairRead_of_field {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ}
    (h : ∀ F₁ F₂ : Fld b.U → OffRay, OffGraph b p u₁ v₁ F₁ → OffGraph b p u₂ v₂ F₂ →
      ∀ T : Fld b.U → ℝ, Measurable T →
        RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T →
        (∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f) →
        ∃ K : Fld b.U → ℤ × ℤ, Measurable K ∧ (b.U = ⊤ → ∀ f, (K f).2 = 0) ∧
          ReadOn b p v₁ v₂ F₁ F₂ T univ (fun f => (if 0 < T f then (K f).1 else 0, (K f).2))) :
    OffPairRead b p u₁ u₂ v₁ v₂ := by
  refine offPairRead_of_field_of hb hp hk h0 hu₁ hu₂ ?_ h
  intro F₁ F₂ hF₁ hF₂ Ω _ P _ g hg τ hτ hr
  exact offPair_on_field hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hg hτ hr

namespace PrintedP5AssembleB

/-! ## The typed statements of the steps and of their pieces -/

/-- The statement of `exists_heights`: two lines of one field have a common pair of heights. -/
def ExistsHeightsStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (_hF₁ : OffGraph b p u₁ v₁ F₁) (_hF₂ : OffGraph b p u₂ v₂ F₂),
    ∃ (W₁ W₂ : ArcRule) (N₁ N₂ : ℝ → Fld b.U → ℤ), IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂

/-- The statement of `nor_whole`: the law when line 2 is whole and line 1 is followed to the size `q`. -/
def NorWholeStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (_hF₁ : OffGraph b p u₁ v₁ F₁) (_hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (_hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (_hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (_hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (_hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (_hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (_he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (_he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {q : ℝ} (_hq : 0 < q) (φ : Test b.U) (_hφ : b.U = ⊤ → resonant (period p.q) φ),
    AEStronglyMeasurable[readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ q)]
        (fun f => greenCov (wholeDomain b F₁ F₂ q f) φ φ) b.law ∧
      NorZ b.law (readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ q)) univ (fun f => f φ)
        (fun f => greenCov (wholeDomain b F₁ F₂ q f) φ φ)

/-- The statement of `nor_line`: the law when one line is whole. -/
def NorLineStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u : ℂ} (_hu : Complex.exp u ∈ points b.U)
    {v : ℝ} {F : Fld b.U → OffRay} (_hF : OffGraph b p u v F)
    {W : ArcRule} {N : ℝ → Fld b.U → ℤ} (_hN : IsHeight b p v F W N)
    {T : ℕ → Fld b.U → ℝ} (_hT : ∀ n, LineStop b F (T n))
    (_hm : ∀ᵐ f ∂b.law, Monotone fun n => T n f)
    (_he : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f)
    (φ : Test b.U) (_hφ : b.U = ⊤ → resonant (period p.q) φ),
    AEStronglyMeasurable[readSigma b.law (lineRecord b F N)]
        (fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ) b.law ∧
      NorZ b.law (readSigma b.law (lineRecord b F N)) univ (fun f => f φ)
        (fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ)

/-- The statement of `nor_stopped_of_whole`: `nor_stopped` from the conclusion of `nor_whole` at every size. -/
def NorStoppedOfWholeStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (_hF₁ : OffGraph b p u₁ v₁ F₁) (_hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (_hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    (_hw : ∀ s : ℝ, 0 < s → ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
      AEStronglyMeasurable[readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ s)]
          (fun f => greenCov (wholeDomain b F₁ F₂ s f) φ φ) b.law ∧
        NorZ b.law (readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ s)) univ (fun f => f φ)
          (fun f => greenCov (wholeDomain b F₁ F₂ s f) φ φ))
    {T : Fld b.U → ℝ} (_hTm : Measurable T)
    (_hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (_hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (_hq : 0 < q),
    NorStopped b p F₁ F₂ T N₁ N₂ q

/-- The statement of `nor_stopped`: the law at a stopping time of line 1 given line 2, on `q ≤ T`. -/
def NorStoppedStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (_hF₁ : OffGraph b p u₁ v₁ F₁) (_hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (_hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (_hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (_hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (_hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (_hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (_he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (_he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (_hTm : Measurable T)
    (_hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (_hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (_hq : 0 < q),
    NorStopped b p F₁ F₂ T N₁ N₂ q

/-- The statement of `split_stopped`: the split of the field on `q ≤ T`. -/
def SplitStoppedStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (_hF₁ : OffGraph b p u₁ v₁ F₁) (_hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (_hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (_hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (_hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (_hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (_hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (_he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (_he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (_hTm : Measurable T)
    (_hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (_hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (_hq : 0 < q)
    (_h8 : NorStopped b p F₁ F₂ T N₁ N₂ q) (_hE : b.law {f | q ≤ T f} ≠ 0),
    ∃ M : Fld b.U → Fld b.U, SplitStopped b F₁ F₂ T N₁ N₂ q M

/-- The statement of `read_stopped_of_split`: `read_stopped` from a split of the field. -/
def ReadStoppedOfSplitStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (_hF₁ : OffGraph b p u₁ v₁ F₁) (_hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (_hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (_hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (_hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (_hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (_hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (_he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (_he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (_hTm : Measurable T)
    (_hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (_hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (_hq : 0 < q)
    (_h8 : NorStopped b p F₁ F₂ T N₁ N₂ q)
    (_hs : b.law {f | q ≤ T f} ≠ 0 → ∃ M : Fld b.U → Fld b.U, SplitStopped b F₁ F₂ T N₁ N₂ q M),
    ReadOn b p v₁ v₂ F₁ F₂ T {f | q ≤ T f} (stoppedHeights b F₁ F₂ N₁ N₂ q)

/-- The statement of `read_stopped`: the reading of the field on `q ≤ T`. -/
def ReadStoppedStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (_hF₁ : OffGraph b p u₁ v₁ F₁) (_hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (_hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (_hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (_hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (_hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (_hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (_he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (_he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (_hTm : Measurable T)
    (_hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (_hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (_hq : 0 < q)
    (_h8 : NorStopped b p F₁ F₂ T N₁ N₂ q),
    ReadOn b p v₁ v₂ F₁ F₂ T {f | q ≤ T f} (stoppedHeights b F₁ F₂ N₁ N₂ q)

/-- The statement of `read_zero_of_line`: `read_zero` from the law when line 2 alone is whole. -/
def ReadZeroOfLineStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (_hF₁ : OffGraph b p u₁ v₁ F₁) (_hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (_hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (_hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (_hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (_hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (_hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (_he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (_he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (_hTm : Measurable T)
    (_hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (_hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    (_hline : ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
      AEStronglyMeasurable[readSigma b.law (lineRecord b F₂ N₂)]
          (fun f => greenCov (points b.U \ offWhole (F₂ f).sample) φ φ) b.law ∧
        NorZ b.law (readSigma b.law (lineRecord b F₂ N₂)) univ (fun f => f φ)
          (fun f => greenCov (points b.U \ offWhole (F₂ f).sample) φ φ)),
    ReadOn b p v₁ v₂ F₁ F₂ T {f | T f = 0} (fun f => (0, (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2))

/-- The statement of `read_zero`: the reading of the field on `T = 0`. -/
def ReadZeroStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_hb : offCoreFits b p) (_hp : p.good) (_hk : p.q < 4)
    (_h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (_hu₁ : Complex.exp u₁ ∈ points b.U) (_hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (_hF₁ : OffGraph b p u₁ v₁ F₁) (_hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (_hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (_hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (_hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (_hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (_hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (_he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (_he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (_hTm : Measurable T)
    (_hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (_hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f),
    ReadOn b p v₁ v₂ F₁ F₂ T {f | T f = 0} (fun f => (0, (stoppedHeights b F₁ F₂ N₁ N₂ 1 f).2))

/-! ## The joints -/

/-- **The stopped law** from the law with line 2 whole. -/
theorem nor_stopped_of (h7 : NorWholeStmt) (h8 : NorStoppedOfWholeStmt) : NorStoppedStmt := by
  intro b p hb hp hk h0 u₁ u₂ hu₁ hu₂ v₁ v₂ F₁ F₂ hF₁ hF₂ W₁ W₂ N₁ N₂ hN T₁ T₂ hT₁ hT₂ hm₁ hm₂ he₁ he₂
    T hTm hT hTr q hq
  exact h8 hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN
    (fun s hs φ hφ => h7 hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hs φ hφ) hTm hT hTr hq

/-- **The stopped reading** from the split of the field on `q ≤ T`. -/
theorem read_stopped_of (h9 : SplitStoppedStmt) (h9' : ReadStoppedOfSplitStmt) : ReadStoppedStmt := by
  intro b p hb hp hk h0 u₁ u₂ hu₁ hu₂ v₁ v₂ F₁ F₂ hF₁ hF₂ W₁ W₂ N₁ N₂ hN T₁ T₂ hT₁ hT₂ hm₁ hm₂ he₁ he₂
    T hTm hT hTr q hq h8
  exact h9' hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hTm hT hTr hq h8
    (h9 hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hTm hT hTr hq h8)

/-- **The reading on `T = 0`** from the law when line 2 alone is whole. -/
theorem read_zero_of (h7 : NorLineStmt) (h10 : ReadZeroOfLineStmt) : ReadZeroStmt := by
  intro b p hb hp hk h0 u₁ u₂ hu₁ hu₂ v₁ v₂ F₁ F₂ hF₁ hF₂ W₁ W₂ N₁ N₂ hN T₁ T₂ hT₁ hT₂ hm₁ hm₂ he₁ he₂
    T hTm hT hTr
  exact h10 hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hTm hT hTr
    (fun φ hφ => h7 hb hp hk h0 hu₂ hF₂ hN.snd hT₂ hm₂ he₂ φ hφ)

/-! ## The core and the printed sentence -/

/-- **The core for two lines**, in a proper domain and in the plane with the field known modulo `2πχ`, from the four
steps. -/
theorem offPairCore_of_steps (h3 : ExistsHeightsStmt) (h8 : NorStoppedStmt) (h9 : ReadStoppedStmt)
    (h10 : ReadZeroStmt) {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    (v₁ v₂ : ℝ) : OffPairCore b p u₁ u₂ v₁ v₂ := by
  refine offPairCore_of_read b p u₁ u₂ v₁ v₂ (offPairRead_of_field hb hp hk h0 hu₁ hu₂ ?_)
  intro F₁ F₂ hF₁ hF₂ T hTm hT hTr
  obtain ⟨W₁, W₂, N₁, N₂, hN⟩ := h3 hb hp hk h0 hu₁ hu₂ hF₁ hF₂
  obtain ⟨T₁, hT₁, hm₁, he₁⟩ := exists_lineStops hb hp hk hF₁
  obtain ⟨T₂, hT₂, hm₂, he₂⟩ := exists_lineStops hb hp hk hF₂
  exact exists_read_univ hF₁ hF₂ hN hTm hTr
    (h10 hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hTm hT hTr)
    (fun q hq => h9 hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hTm hT hTr hq
      (h8 hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hTm hT hTr hq))

/-- **IG IV, Theorem 1.7, two lines in a proper domain**: `η₁` from `exp u₁` stopped at a stopping time `τ` of `η₁`
given `η₂`, and all of `η₂` from `exp u₂`. The two starting points and angles may be equal. `ν` is the law of the
pair of constants. -/
theorem flowLines_pair_proper (h3 : ExistsHeightsStmt) (h8 : NorStoppedStmt) (h9 : ReadStoppedStmt)
    (h10 : ReadZeroStmt)
    (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    (μ : Measure ℝ)
    (hμ : (b.U = ⊤ → HaarPhases (period p.q) p.r μ) ∧ (b.U ≠ ⊤ → μ = Measure.dirac 0))
    (hU : b.U ≠ ⊤) :
    let _w₁ := Complex.exp u₁
    let _w₂ := Complex.exp u₂
    ∃ F₁ F₂ : Fld b.U × ℝ → OffRay, Measurable F₁ ∧ Measurable F₂ ∧
      (∀ v' : ℝ, OffGraph b p u₁ v' (fun h => F₁ (h, v'))) ∧
      (∀ v' : ℝ, OffGraph b p u₂ v' (fun h => F₂ (h, v'))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
        IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ μ → IndepFun h ζ P →
        let a₁ := fun x => F₁ (h x, v₁ + ζ x)
        let a₂ := fun x => F₂ (h x, v₂ + ζ x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
          (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
          let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
          let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
          AEMeasurable H P ∧
          ∃ (ν : (ℚ → Option Curve) × Curve → Measure (ℝ × ℝ))
            (M : ((ℚ → Option Curve) × Curve) × ℝ × ℝ → Fld b.U),
            Measurable ν ∧ Measurable M ∧
            (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x)) ∧
              (b.U ≠ ⊤ → ∀ᵐ c ∂ν (H x),
                (∃ n : ℤ, c.1 = n * period p.q) ∧ ∃ n : ℤ, c.2 = n * period p.q) ∧
              (b.U = ⊤ → ∀ᵐ c ∂ν (H x),
                c.1 ∈ offPhases p ∧ ∃ n : ℤ, c.1 - c.2 = n * period p.q)) ∧
            (∀ᵐ x ∂P, ∀ᵐ c ∂ν (H x),
              offOuter b.U b.m (K (H x)) (M (H x, c)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ c.1 (K (H x)) (M (H x, c)) ∧
              offLine p (a₂ x) (Ici 0) v₂ c.2 (K (H x)) (M (H x, c))) ∧
            ∀ φ : Test b.U, (b.U = ⊤ → resonant p.r φ) →
              condExp (readSigma P H) P (fun x => cis (h x φ)) =ᵐ[P]
                fun x => ∫ c, charGaussian (M (H x, c) φ)
                  (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x) := by
  intro w₁ w₂
  obtain rfl := hμ.2 hU
  obtain ⟨F₁, F₂, m₁, m₂, g₁, g₂, h⟩ := offPair_proper b p u₁ u₂ v₁ v₂ hp hk hb hu₁ hu₂ hU
    (offPairCore_of_steps h3 h8 h9 h10 (Or.inl ⟨hb, hU⟩) hp hk h₀ hu₁ hu₂ v₁ v₂)
  exact ⟨F₁, F₂, m₁, m₂, g₁, g₂, fun P h' ζ hP hh hζ _ => h P h' ζ hP hh hζ⟩

/-- Every point lies in the whole plane. -/
theorem mem_plane (r : ℝ) (z : ℂ) : z ∈ points (Background.plane r).U := trivial

/-- **IG IV, Theorem 1.7, two lines in the plane, field known modulo `2πχ`**: the angles are fixed, and `ν` is the
law of the multiple of `2πχ` of `η₁` relative to `η₂`. -/
theorem flowLines_pair_planeP (h3 : ExistsHeightsStmt) (h8 : NorStoppedStmt) (h9 : ReadStoppedStmt)
    (h10 : ReadZeroStmt) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ) (hp : p.good) (hk : p.q < 4) :
    let b := Background.plane (period p.q)
    ∀ F₁ F₂ : Fld b.U → OffRay, OffGraph b p u₁ v₁ F₁ → OffGraph b p u₂ v₂ F₂ →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Fld b.U),
      IsProbabilityMeasure P → HasLawOn P g b.law →
      let a₁ := fun x => F₁ (g x)
      let a₂ := fun x => F₂ (g x)
      ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
        (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
        let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
        let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
        AEMeasurable H P ∧
        ∃ (ν : (ℚ → Option Curve) × Curve → Measure ℤ)
          (M : ((ℚ → Option Curve) × Curve) × ℤ → Fld b.U),
          Measurable ν ∧ Measurable M ∧
          (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x))) ∧
          (∀ᵐ x ∂P, ∀ᵐ k ∂ν (H x),
            offOuter b.U b.m (K (H x)) (M (H x, k)) ∧
            offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ (k * period p.q)
              (K (H x)) (M (H x, k)) ∧
            offLine p (a₂ x) (Ici 0) v₂ 0 (K (H x)) (M (H x, k))) ∧
          ∀ φ : Test b.U, resonant (period p.q) φ →
            condExp (readSigma P H) P (fun x => cis (g x φ)) =ᵐ[P]
              fun x => ∫ k, charGaussian (M (H x, k) φ)
                (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x) :=
  planeP_two_of_core p u₁ u₂ v₁ v₂
    (offPairCore_of_steps h3 h8 h9 h10 (Or.inr rfl) hp hk (mem_plane _ _) (mem_plane _ _) (mem_plane _ _) v₁ v₂)

end PrintedP5AssembleB

end IGBlueprint.PrintedP5
