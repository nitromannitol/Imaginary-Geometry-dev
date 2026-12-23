import IGBlueprint.S48ClosingData
import IGBlueprint.Lib.N48_1FinDefs
import IGBlueprint.Lib.N36_2FinBlo

/-!
# Node 48.3: definitions, the statement, and the steps

`markedG`, `labelsG`, `cellG`, `closingG` are `markedLower`, `lowerLabels`, `upperAtCut`, `lowerClosing` with a filling `G` in place of
`plainFill K`, and `pairG K G` in place of `pairedFill K`. `Fill K G` lists what is used of the filling; 36.2 gives it.

Steps, each of which stands alone:
* `EndStep`: the reversed graph is at the pole at its end only.
* `ChordStep`: the projection to the pole is the field graph of the critical pair (from the kernels at the labels, 48.2).
* `UniStep`: each component of the rest is visited without interruption.
* `CellStep`: the last clause at a dense set of labels.
* `GapStep`: a label is not at the boundary of an off-target component. `MoveStep`: hence the last clause at each label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Open34_4)
open IGBlueprint.Lib.N48_1Fin (pairG)

/-! ### The statement for a filling `G` -/

/-- The law of the signed field of the critical pair. -/
abbrev JJ (K : ℝ) : Measure HField := (criticalPair K).field K

/-- `markedLower` for the filling `G`. -/
def markedG (K : ℝ) (G : HGraph) (z : SeedList) (q : ℂ) :=
  let P := markedAt (pairG K G) (JJ K) q
  let A := fun g => (pairG K G g).byLabel q
  let F := fun g => -(A g).hydroField K g
  let B := fun g => (A g,(A g).swept g)
  ∃ (W : HField → ℝ) (n : HField → ℤ),
    let R := fun g => ((A g).endImage .left,(A g).endImage .right,W g,n g)
    let Q := fun t : ℝ × ℝ × ℝ × ℤ =>
      (twoNewBanks K t.1 t.2.1 t.2.2.1 t.2.2.2).law
    Recovers P A R ∧
    (∀ᵐ g ∂P, let a := A g
              a.halfCut.hydro 1 (a.halfCut.cap 1) a.hydroChart ∧
              W g ∈ Icc (a.endImage .left) (a.endImage .right) ∧
              ∀ s, a.colorOn K (W g) g z s) ∧
    Given P (fun g => (A g,R g)) F (Q ∘ Prod.snd) ∧
    Given P (fun g => (B g,R g)) F (Q ∘ Prod.snd) ∧
    ProjectionTest P (readSigma P B) id ((criticalPair K).mean K)
      (fun g => (A g).halfCut.exterior 1)

/-- `lowerLabels` for the filling `G`. -/
def labelsG (K : ℝ) (G : HGraph) (z : SeedList) :=
  inHalf z ∧ (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits z) ∧ ∀ i, markedG K G z (z i)

/-- `upperAtCut` for the filling `G`. -/
def cellG (K : ℝ) (G : HGraph) (q w : ℂ) :=
  let A := fun g => (pairG K G g).byLabel q
  let P := markedAt (pairG K G) (JJ K) q
  let Q := P.restrict {g | (A g).detachedAt w}
  let U := fun g => (A g).offCell w
  let E := fun g => win (H \ closure (pt ⁻¹' U g))
  let B := fun g => (A g,(⟨E g,restrictField (E g) g⟩ : Patch))
  ∃ (f : Curve → SphereMap) (α : Curve → ℂ → ℝ),
    let X := fun g => coordField hWin (localCoord (f (A g))) (α (A g)) (chi K) g
    Recovers Q A (fun g => (f (A g),α (A g))) ∧
    Given Q B X (fun _ => Word.bare.field K) ∧
    ∀ᵐ g ∂Q, let T := f (A g)
              let c := (pairG K G g).inBlock (U g)
              ChordChart T (U g) c.start c.finish ∧
              Lift H (localCoord T) (α (A g)) ∧
              (∃ t ∈ H, ‖t‖ = 1 ∧ T (pt t) = pt w) ∧
              (pairG K G g).singleBlock (U g) ∧
              c = (G (X g)).map T

/-- `lowerClosing` for the filling `G`. -/
def closingG (K : ℝ) (G : HGraph) :=
  let v := criticalPair K
  (∀ᵐ g ∂JJ K,
      let a := pairG K G g
      a.projectsTo half pole (graphPath K v g) ∧
      a.times pole = {1} ∧ a.blocks half ∧ a.fillsBefore half pole) ∧
    FieldGraph K v (graphPath K v) ∧
    ∃ z, labelsG K G z ∧ ∀ i w, w ∈ H → cellG K G (z i) w

/-- **48.3 in the text.** -/
def Dev48_3 : Prop := ∀ K : ℝ, narrow K → closingG K (N36_2Fin.plainFill K)

/-- **48.2 in the text.** -/
def Dev48_2 : Prop := ∀ K : ℝ, narrow K → ∃ z, labelsG K (N36_2Fin.plainFill K) z

/-- What is used of the filling. -/
structure Fill (K : ℝ) (G : HGraph) : Prop where
  meas : Measurable G
  recov : Recovers (Word.bare.field K) G id
  shape : ∀ᵐ f ∂Word.bare.field K, N36_2Fin.Shape (G f)
  pole : ∀ᵐ f ∂Word.bare.field K, (G f).projectsTo half pole (graphPath K .bare f)
  dense : ∀ z, inHalf z → ∀ᵐ f ∂Word.bare.field K, (G f).denseVisits z
  cont : continuedOrder K G
  scale : ∀ s : ℝ, 0 < s → ∀ᵐ f ∂Word.bare.field K, (G (scaleField s f)).map (dilation s) = G f

/-- The projection to the pole is the field graph of the critical pair. -/
def Proj (K : ℝ) (G : HGraph) : Prop :=
  ∀ᵐ g ∂JJ K, (pairG K G g).projectsTo half pole (graphPath K (criticalPair K) g)

/-! ### The steps -/

/-- **The pole is visited at the end only.** -/
def EndStep : Prop := ∀ K G, narrow K → Fill K G → ∀ᵐ g ∂JJ K, (pairG K G g).times pole = {1}

/-- **The projection to the pole is the critical chord.** -/
def ChordStep : Prop := ∀ K G z, narrow K → Fill K G → labelsG K G z → (∀ᵐ g ∂JJ K, (pairG K G g).times pole = {1}) →
  ∀ᵐ g ∂JJ K, ∃ T, (pairG K G g).collapse half pole (graphPath K (criticalPair K) g) T

/-- **Each component of the rest is visited without interruption.** -/
def UniStep : Prop := Open34_4 → ∀ K G, narrow K → Fill K G → Proj K G → ∀ᵐ g ∂JJ K, N36_2Fin.Uni (pairG K G g)

/-- **The off-target components at a dense set of labels.** -/
def CellStep : Prop := Open34_4 → ∀ K G, narrow K → Fill K G → Proj K G → (∀ᵐ g ∂JJ K, N36_2Fin.Uni (pairG K G g)) →
  ∃ S ⊆ H, S.Countable ∧ H ⊆ closure S ∧ ∀ q ∈ S, ∀ w ∈ H, cellG K G q w

/-- **A label is not at the boundary of an off-target component.** -/
def GapStep : Prop := Open34_4 → ∀ K G, narrow K → Fill K G → ∀ q ∈ H, ∀ᵐ g ∂JJ K, ∀ w : ℂ,
  ((pairG K G g).byLabel q).detachedAt w → pt q ∉ closure (((pairG K G g).byLabel q).offCell w)

/-- **From the dense set to each label.** -/
def MoveStep : Prop := ∀ K G, narrow K → Fill K G → (∀ᵐ g ∂JJ K, N36_2Fin.Uni (pairG K G g)) →
  (∀ S ⊆ H, S.Countable → H ⊆ closure S → (∀ q ∈ S, ∀ w ∈ H, cellG K G q w) →
    (∀ q ∈ H, ∀ᵐ g ∂JJ K, ∀ w : ℂ,
      ((pairG K G g).byLabel q).detachedAt w → pt q ∉ closure (((pairG K G g).byLabel q).offCell w)) →
      ∀ q ∈ H, ∀ w ∈ H, cellG K G q w)

/-- The steps. -/
structure All : Prop where
  finish : EndStep
  chord : ChordStep
  uni : UniStep
  cell : CellStep
  gap : GapStep
  move : MoveStep

end IGBlueprint.Lib.N48_3Fin
