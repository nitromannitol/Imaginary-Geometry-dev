import IGBlueprint.Lib.N6_1Law
import IGBlueprint.Lib.N19_4Add
import InteractingSLE.Frozen.Spec.IsFlowLineDriver
import InteractingSLE.Spec.Theorem15Inputs
import InteractingSLE.Frozen.Spec.IsCenteredCounterflowDriver

/-!
# The law of a flow line of IG I as a chordal law of this package

A first, general step of the bridge from IG I's flow lines (Theorem 1.1, `IsFlowLineDriver`) and
Theorem 1.4's walks to the laws `chordal` of this package.

* `wordOf`: the `Word` of a force word given as plain data `(xL, xR, ρL, ρR)`; `evolution_wordOf`
  re-indexes an evolution of the plain data as an evolution of `wordOf`.
* `drvPath W ζ`: the path read off a driver `W` with lifetime `ζ` (the path of a killed frozen
  drive; it depends only on `W` and `ζ`, `pathOf_drvPath`).
* **`chordal_eq_map_drvPath`**: for an ordered word, the chordal law is the law of the path of the
  driver of any integrated evolution of the word.
* `flowWord κ b jumps θ`: the force word of the angle-`θ` flow line from `0` of a field with
  boundary data `b`; it is ordered.
* **`chordal_flowWord`**: if `W` drives the angle-`θ` flow line of a field with boundary data `b`
  (`IsFlowLineDriver`), the path of `W` has law `chordal κ (flowWord κ b jumps θ)`.
* `chordal_counterflow`: the path of a centred counterflow driver of Theorem 1.4 has a chordal law
  of variance `16/κ`.
-/

noncomputable section

open MeasureTheory Set Filter Topology

open scoped NNReal ENNReal

namespace IGBlueprint.Lib.FlowLineLaw

open IGBlueprint IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1

/-- The word of a force word given as plain data. -/
def wordOf {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) :
    Word :=
  ⟨List.ofFn fun i => (xL i, ρL i), List.ofFn fun i => (xR i, ρR i)⟩

theorem wordOf_left_length {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) : (wordOf xL xR ρL ρR).left.length = nL := List.length_ofFn

theorem wordOf_right_length {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) : (wordOf xL xR ρL ρR).right.length = nR := List.length_ofFn

theorem wordOf_xL {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (i) :
    (wordOf xL xR ρL ρR).xL i = xL (Fin.cast (wordOf_left_length xL xR ρL ρR) i) := by
  unfold Word.xL wordOf
  exact congrArg Prod.fst (List.get_ofFn _ _)

theorem wordOf_xR {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (i) :
    (wordOf xL xR ρL ρR).xR i = xR (Fin.cast (wordOf_right_length xL xR ρL ρR) i) := by
  unfold Word.xR wordOf
  exact congrArg Prod.fst (List.get_ofFn _ _)

theorem wordOf_ρL {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (i) :
    (wordOf xL xR ρL ρR).ρL i = ρL (Fin.cast (wordOf_left_length xL xR ρL ρR) i) := by
  unfold Word.ρL wordOf
  exact congrArg Prod.snd (List.get_ofFn _ _)

theorem wordOf_ρR {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (i) :
    (wordOf xL xR ρL ρR).ρR i = ρR (Fin.cast (wordOf_right_length xL xR ρL ρR) i) := by
  unfold Word.ρR wordOf
  exact congrArg Prod.snd (List.get_ofFn _ _)

/-- Re-indexing the marks of a word whose positions and weights agree with plain data. -/
theorem reindex {w : Word} {nL nR : ℕ} (hL : w.left.length = nL) (hR : w.right.length = nR)
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hxL : ∀ i, w.xL i = xL (Fin.cast hL i)) (hxR : ∀ i, w.xR i = xR (Fin.cast hR i))
    (hρL : ∀ i, w.ρL i = ρL (Fin.cast hL i)) (hρR : ∀ i, w.ρR i = ρR (Fin.cast hR i))
    {κ : ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    InteractingSLE.IsIntegratedSLEEvolution κ w.xL w.xR w.ρL w.ρR P 𝓕 W
      (fun i => VL (Fin.cast hL i)) (fun j => VR (Fin.cast hR j)) B ζ := by
  subst hL
  subst hR
  have e1 : w.xL = xL := funext fun i => by rw [hxL]; rfl
  have e2 : w.xR = xR := funext fun i => by rw [hxR]; rfl
  have e3 : w.ρL = ρL := funext fun i => by rw [hρL]; rfl
  have e4 : w.ρR = ρR := funext fun i => by rw [hρR]; rfl
  rw [e1, e2, e3, e4]
  exact hE

/-- An evolution of plain data is an evolution of its word. -/
theorem evolution_wordOf {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {κ : ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∃ (VL' : Fin (wordOf xL xR ρL ρR).left.length → ℝ≥0 → Ω → ℝ)
      (VR' : Fin (wordOf xL xR ρL ρR).right.length → ℝ≥0 → Ω → ℝ),
      InteractingSLE.IsIntegratedSLEEvolution κ (wordOf xL xR ρL ρR).xL (wordOf xL xR ρL ρR).xR
        (wordOf xL xR ρL ρR).ρL (wordOf xL xR ρL ρR).ρR P 𝓕 W VL' VR' B ζ :=
  ⟨_, _, (reindex (wordOf_left_length xL xR ρL ρR) (wordOf_right_length xL xR ρL ρR)
    (wordOf_xL xL xR ρL ρR) (wordOf_xR xL xR ρL ρR) (wordOf_ρL xL xR ρL ρR)
    (wordOf_ρR xL xR ρL ρR) hE)⟩

theorem ordered_reindex {w : Word} {nL nR : ℕ} (hL : w.left.length = nL)
    (hR : w.right.length = nR) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    (hxL : ∀ i, w.xL i = xL (Fin.cast hL i)) (hxR : ∀ i, w.xR i = xR (Fin.cast hR i))
    (h : InteractingSLE.IsOrderedForceWord xL xR) : w.ordered := by
  subst hL
  subst hR
  have e1 : w.xL = xL := funext fun i => by rw [hxL]; rfl
  have e2 : w.xR = xR := funext fun i => by rw [hxR]; rfl
  show InteractingSLE.IsOrderedForceWord w.xL w.xR
  rw [e1, e2]
  exact h

theorem ordered_wordOf {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} (h : InteractingSLE.IsOrderedForceWord xL xR) :
    (wordOf xL xR ρL ρR).ordered :=
  ordered_reindex (wordOf_left_length xL xR ρL ρR) (wordOf_right_length xL xR ρL ρR)
    (wordOf_xL xL xR ρL ρR) (wordOf_xR xL xR ρL ρR) h

/-! ### The path of a driver -/

/-- The path read off a driver `W` with lifetime `ζ`. -/
def drvPath (W : ℝ≥0 → ℝ) (ζ : ℝ≥0∞) : Curve :=
  pathOf ((mkDrive ⟨[], []⟩ ζ W (fun _ _ => 0) (fun _ _ => 0)).killed ⟨[], []⟩)

theorem pathOf_drvPath (w : Word) (W : ℝ≥0 → ℝ) (ζ : ℝ≥0∞) (fL : Fin w.left.length → ℝ≥0 → ℝ)
    (fR : Fin w.right.length → ℝ≥0 → ℝ) :
    pathOf ((mkDrive w ζ W fL fR).killed w) = drvPath W ζ :=
  N19_4Add.pathOf_killed_congr w _ rfl rfl

/-- **The chordal law is the law of the path of the driver of any evolution of the word.** -/
theorem chordal_eq_map_drvPath {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) {Ω : Type}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ) :
    chordal q w = P.map fun ω => drvPath (fun t => W t ω) (ζ ω) := by
  obtain ⟨hev, -⟩ := evolves_driveOf (w := w) hq hE
  have hk := N2_1.aemeasurable_killed hq hev
  rw [N6_1.chordal_eq_of_evolves hq hw hev,
    AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable hk]
  rfl

/-! ### Flow lines -/

/-- The force word of the angle-`θ` flow line from `0` of a field with boundary data `b`. -/
def flowWord (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (θ : ℝ) : Word :=
  wordOf (InteractingSLE.flowLineXL b jumps 0) (InteractingSLE.flowLineXR b jumps 0)
    (InteractingSLE.flowLineRhoL κ b jumps 0 θ) (InteractingSLE.flowLineRhoR κ b jumps 0 θ)

theorem ordered_flowWord (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (θ : ℝ) :
    (flowWord κ b jumps θ).ordered :=
  ordered_wordOf (InteractingSLE.Theorem15.isOrderedForceWord_flowLine b jumps 0)

/-- **The law of a flow line**: if `W` drives the angle-`θ` flow line of a field with boundary
data `b`, the path of `W` has law `chordal κ (flowWord κ b jumps θ)`. -/
theorem chordal_flowWord {κ : ℝ} (hκ : 0 < κ) {b : ℝ → ℝ} {jumps : Finset ℝ} {θ : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h} {W : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hW : InteractingSLE.IsFlowLineDriver κ b jumps θ P h W ζ) :
    chordal κ (flowWord κ b jumps θ) = P.map fun ω => drvPath (fun t => W t ω) (ζ ω) := by
  obtain ⟨h₁, 𝓕, VL, VR, B, _, hC⟩ := hW
  obtain ⟨VL', VR', hE⟩ := evolution_wordOf hC.1
  exact chordal_eq_map_drvPath hκ (ordered_flowWord κ b jumps θ) hE

/-- **The law of a centred counterflow**: the path of a driver of the centred counterflow of IG I,
Theorem 1.4 (read in the chart `R(z) = -1/z`, from `0` to `∞`) is a chordal law of variance
`16/κ`, for the force word of some piecewise-constant boundary data. -/
theorem chordal_counterflow {κ : ℝ} (hκ : 0 < κ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h}
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hW : InteractingSLE.IsCenteredCounterflowDriver κ P h W ζ) :
    ∃ (b' : ℝ → ℝ) (jumps' : Finset ℝ), InteractingSLE.IsPiecewiseConstantBoundaryData b' jumps' ∧
      chordal (16 / κ) (flowWord (16 / κ) b' jumps' 0) =
        P.map fun ω => drvPath (fun t => W t ω) (ζ ω) := by
  obtain ⟨b', jumps', h', hb', _, hF⟩ := hW
  exact ⟨b', jumps', hb', chordal_flowWord (by positivity) hF⟩

end IGBlueprint.Lib.FlowLineLaw
