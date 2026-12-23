import IGBlueprint.Lib.N78_1FinWrd

/-! Node 78.1, the Markov step of the two crossings: review of the four open texts of the other group
(`open-pieces/78.1/MarkovStep.lean`, commit 9f451b82, l. 1413 to 1615) and the steps of their proofs.

Part 1: their words, text and names unchanged (`movingWord` to `WallValues`).
Part 2: the two texts found true, as propositions (`SeedLineSpec`, `OneField`).
Part 3: the two texts found false (`line_local`, `cut_local`) in the changed form: `Merged`, `afterEnd`, `Continued`,
`CutLocal`, `LinesLocal`. The record of the old text holds `mergedTail X L`, a curve which starts at the merge point.
Part 4: the steps, each a proposition `...Step`. Proved here: `seedLineSpec_of_steps`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-! ### Part 1. The words of the other group (copied) -/

/-- The word of the moving path in a lens of the gap of the held path `j`. -/
def movingWord (j : Bool) : Word := if j then p.swap.word else p.word

/-- The field `h` seen from `z`, turned by the angle `θ`. -/
def seenFrom (q θ : ℝ) (z : ℂ) (h : HField) : Fld (around hWin z) :=
  moveField (around hWin z) z (θ * (Seed.flow q 0 0).σ) h

/-- The mean of `seenFrom` when `h` has the mean of the word `w`. -/
def seenMean (q θ : ℝ) (w : Word) (z : ℂ) (v : ℂ) : ℝ := w.mean q (v + z) + θ * (Seed.flow q 0 0).σ

/-- `G h` is the flow ray of angle `θ` of the field `h` from the interior point `z`. -/
def SeedLine (q : ℝ) (w : Word) (z : ℂ) (θ : ℝ) (G : HField → Ray) : Prop :=
  Measurable G ∧ HasLawOn (w.field q) (fun h => (G h, seenFrom q θ z h))
    (maximal (Seed.flow q 0 0) (around hWin z) (seenMean q θ w z))

def seedLine (q : ℝ) (w : Word) (z : ℂ) (θ : ℝ) : HField → Ray := Classical.epsilon (SeedLine q w z θ)

/-- The curve of `seedLine`. -/
def seedCurve (q : ℝ) (w : Word) (z : ℂ) (θ : ℝ) (h : HField) : Curve := Ray.limitPath hWin z (seedLine q w z θ h)

/-- The part of the boundary line `X` from its first hit of the seed line `L` on. -/
def mergedTail (X L : Curve) : Curve := X.part (X.firstTime L.trace) 1

/-- The angle of the held copy which bounds the side of flag `σ`, seen from the moving path. -/
def turn (j σ : Bool) : ℝ := rayAngle p σ j - rayAngle p σ (!j)

/-- `lensProp` for the side between the passages `lo` and `hi` and the log seed `s`. -/
def sideLensProp (lo hi : Passage) (s : ℂ) (l : Lens) : Prop :=
  l.incident lo hi ∧ (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = s) ∧ s ∈ points l.dom

def sideLens (lo hi : Passage) (s : ℂ) : Lens := Classical.epsilon (sideLensProp lo hi s)

def sideSeed (lo hi : Passage) (s : ℂ) : ℂ := Classical.epsilon fun u => u ∈ H ∧ (sideLens lo hi s).liftMap u = s

/-- `flowRayLaw` with the side flag, the colour and the chart seed as arguments. -/
def sideRayLaw (σ c : Bool) (u : ℂ) : Measure Ray :=
  (maximal (Seed.flow p.q 0 0) (around hWin u)
    (fun w => lensMean (bankL p σ) (bankR p σ) (w + u) + rayAngle p σ c * (Seed.flow p.q 0 0).σ)).map Prod.fst

/-- A lens of the whole gap of the passage `a` which holds the log point `s`. -/
def gapLensProp (a : Passage) (s : ℂ) (l : Lens) : Prop :=
  l.incident a (a.translate 1) ∧ l.scaled ∧ s ∈ points l.dom ∧ ∃ u ∈ H, l.liftMap u = s

def gapLens (a : Passage) (s : ℂ) : Lens := Classical.epsilon (gapLensProp a s)

def gapSeed (a : Passage) (s : ℂ) : ℂ := Classical.epsilon fun u => u ∈ H ∧ (gapLens a s).liftMap u = s

/-- The two sides of the moving lift `b` in the gap of the held lift `a`: near (between `a` and `b`) or far. -/
def sidePair (a b : Passage) (near : Bool) : Passage × Passage := if near then (a, b) else (b, a.translate 1)

/-- The side flag of `rayAngle`, `bankL`, `bankR` for the near or far side when `j` is held. -/
def flag (j near : Bool) : Bool := if near then !j else j

/-- `z` is in a component of the complement of `X` which meets the positive half line at a point off `X`. -/
def onRight (X : Curve) (z : ℂ) : Prop :=
  ∃ y : ℝ, 0 < y ∧ (y : ℂ) ∉ X.finiteTrace ∧ (y : ℂ) ∈ closure (connectedComponentIn (H \ X.finiteTrace) z)

/-- The experiment on the pair `x`, as a mass of `B`. -/
def expLines (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (x : DirectedPair) : ℝ≥0∞ :=
  let a := heldLift (pr x j)
  let b := relativeLift a (pr x (!j))
  let Lm := sidePair a b n
  let Lh := sidePair a b (!n)
  let um := sideSeed Lm.1 Lm.2 sm
  let uh := sideSeed Lh.1 Lh.2 sh
  if (∃ l, sideLensProp Lm.1 Lm.2 sm l) ∧ (∃ l, sideLensProp Lh.1 Lh.2 sh l) then
    ((sideRayLaw p (flag j n) (!j) um).prod (sideRayLaw p (flag j (!n)) j uh))
      {γ | ((gapLens a sm).traversal b.packedLine,
        (Ray.limitPath hWin um γ.1).map (atInfinity (sideLens Lm.1 Lm.2 sm).project),
        (Ray.limitPath hWin uh γ.2).map (atInfinity (sideLens Lh.1 Lh.2 sh).project),
        (gapLens a sh).traversal b.packedLine) ∈ B}
  else 0

/-- The same from one field (two independent ones if the two seeds are in different lenses of the chain). -/
def fieldLines (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (q : Curve) : ℝ≥0∞ :=
  let a := heldLift q
  let w := movingWord p j
  let lm := gapLens a sm
  let lh := gapLens a sh
  let um := gapSeed a sm
  let uh := gapSeed a sh
  let μ : Measure (HField × HField) :=
    if lm.dom = lh.dom then (w.field p.q).map (fun h => (h, h)) else (w.field p.q).prod (w.field p.q)
  μ {h | let Xm := graphPath p.q w h.1
         let Xh := graphPath p.q w h.2
         (onRight Xm um ↔ n = true) ∧ (onRight Xh uh ↔ n = false) ∧
         (Xm, ((seedCurve p.q w um 0 h.1).through Xm.trace).map (atInfinity lm.project),
           ((seedCurve p.q w uh (turn p j (flag j (!n))) h.2).through Xh.trace).map (atInfinity lh.project), Xh) ∈ B}

/-- The set drawn by `L` is a local set of the field `h`, with harmonic part `g` off it. -/
def LocalLines {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K] (Q : Measure Ω) (h : Ω → HField) (L : Ω → K)
    (trace : K → Set ℂ) (g : K → ℂ → ℝ) : Prop :=
  (∀ᵐ ω ∂ Q, Harmonic (H \ trace (L ω)) (g (L ω))) ∧
    ∃ L' : Ω → K, Measurable L' ∧ L' =ᵐ[Q] L ∧
      GreenGiven Q (MeasurableSpace.comap L' inferInstance) h (fun ω => regular hWin (g (L' ω)))
        (fun ω => H \ trace (L' ω))

/-- Away from the set the harmonic part has the boundary values of the word on the two walls. -/
def WallValues (q : ℝ) (w : Word) (T : Set ℂ) (g : ℂ → ℝ) : Prop :=
  ∀ t : ℝ, (t : ℂ) ∉ closure T → Tendsto (fun u => g u - w.mean q u) (𝓝[H] (t : ℂ)) (𝓝 0)

/-! ### Part 2. The two texts found true -/

/-- `seedLine_spec` of the other group. -/
def SeedLineSpec : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (z : ℂ), z ∈ H →
    FieldGraph p.q (movingWord p j) (graphPath p.q (movingWord p j)) ∧
    SeedLine p.q (movingWord p j) z 0 (seedLine p.q (movingWord p j) z 0) ∧
    SeedLine p.q (movingWord p j) z (turn p j σ) (seedLine p.q (movingWord p j) z (turn p j σ))

/-- `one_field` of the other group. -/
def OneField : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
    ∀ (j n : Bool) (sm sh : ℂ) (A : Set Curve), MeasurableSet A →
    ∀ B : Set (Curve × Curve × Curve × Curve), MeasurableSet B →
      let S := {x : DirectedPair | pr x j ∈ A ∧ (∃ l, gapLensProp (heldLift (pr x j)) sm l) ∧
        (∃ l, gapLensProp (heldLift (pr x j)) sh l)}
      ∫⁻ x in S, expLines p j n sm sh B x ∂ P = ∫⁻ x in S, fieldLines p j n sm sh B (pr x j) ∂ P

/-! ### Part 3. The changed texts of (a) and (b) -/

/-- The seed line `L` ends on an arc of the boundary line `X`: they have merged. A touch is not enough: for
`8/3 < κ` the seed line can touch `X` at another height and leave it again. -/
def Merged (X L : Curve) : Prop :=
  ∃ t ∈ Ico (0 : ℝ) 1, L.run t ≠ L.finish ∧ L.run '' Icc t 1 ⊆ X.trace

/-- The part of `X` after the end of the seed line (after its wall hit; trivial if the seed line ends at the pole). -/
def afterEnd (X L : Curve) : Curve := X.part (X.firstTime {L.finish}) 1

/-- The set of the three lines. -/
def lineSet (zm zh : ℂ) (k : Ray × Curve × Ray) : Set ℂ :=
  (Ray.limitPath hWin zm k.1).finiteTrace ∪ k.2.1.finiteTrace ∪ (Ray.limitPath hWin zh k.2.2).finiteTrace

/-- (a), changed. `Cn h` continues the seed line from `zm` after its wall hit. It is drawn from the field; where the seed
line and the boundary line have merged it is the rest of the boundary line. With it the two seed lines are a local set. -/
def Continued (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) : Prop :=
  let w := movingWord p j
  Measurable Cn ∧
  (∀ᵐ h ∂w.field p.q, Merged (graphPath p.q w h) (seedCurve p.q w zm 0 h) →
    Cn h = afterEnd (graphPath p.q w h) (seedCurve p.q w zm 0 h)) ∧
  let K := fun h : HField => (seedLine p.q w zm 0 h, Cn h, seedLine p.q w zh (turn p j σ) h)
  ∃ g : Ray × Curve × Ray → ℂ → ℝ, LocalLines (w.field p.q) id K (lineSet zm zh) g ∧
    ∀ᵐ h ∂w.field p.q, WallValues p.q w (lineSet zm zh (K h)) (g (K h))

/-- (b), changed. The boundary line up to its first hit of the closed set `C` or of one of the three lines, together
with the three lines, is a local set. -/
def CutLocal (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (C : Set Sph) : Prop :=
  let w := movingWord p j
  let K := fun h : HField =>
    let L := seedCurve p.q w zm 0 h
    let Lh := seedCurve p.q w zh (turn p j σ) h
    let X := graphPath p.q w h
    ((seedLine p.q w zm 0 h, Cn h, seedLine p.q w zh (turn p j σ) h),
      X.through (C ∪ L.trace ∪ (Cn h).trace ∪ Lh.trace))
  let T := fun k : (Ray × Curve × Ray) × Curve => lineSet zm zh k.1 ∪ k.2.finiteTrace
  ∃ g : (Ray × Curve × Ray) × Curve → ℂ → ℝ, LocalLines (w.field p.q) id K T g ∧
    ∀ᵐ h ∂w.field p.q, WallValues p.q w (T (K h)) (g (K h))

/-- The text proposed in place of `line_local` and `cut_local`: one continuation serves both. -/
def LinesLocal : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    ∃ Cn : HField → Curve, Continued p j σ zm zh Cn ∧ ∀ C : Set Sph, IsClosed C → CutLocal p j σ zm zh Cn C

/-- The clause missing in `Base` for `8/3 < κ`: each auxiliary lands on its line at gap zero. -/
def GapZero (e : Exp) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  ∀ (j : Bool) (y : ℝ), landsAt e x j (rayOf γ j) y →
    (Passage.ray hWin (chartSeed e x j) (rayOf γ j) 1 0).terminalIndex y (if 0 < y then 0 else 1)

/-! ### Part 4. The steps -/

/-! #### Steps of `SeedLineSpec` -/

/-- Step G. Supplier: `Lib.N47_3FinFst.graph_spec` (or `Lib.N4_1Stage.exists_fieldGraph`) and `ordered` of an adjacent
word. -/
def GraphStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ j : Bool,
    FieldGraph p.q (movingWord p j) (graphPath p.q (movingWord p j))

/-- Step P. The window and the mean seen from an interior point are proper data. Suppliers: `Word.mean` is the bounded
harmonic extension; `Lib.N78_1Transport` for the window around a point of the half plane. -/
def SeenProperStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (θ : ℝ) (z : ℂ), z ∈ H →
    properData (around hWin z) (seenMean p.q θ (movingWord p j) z)

/-- Step S1. The field seen from `z` has the law of the field of the ray. Suppliers: 22.1 (`Maximal`: every exit has
the law `exitJoint`), `ExitPrescription` (its field is the field with mean `m`), uniqueness of the law of the field. -/
def SeenLawStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (θ : ℝ) (z : ℂ), z ∈ H →
    AEMeasurable (seenFrom p.q θ z) ((movingWord p j).field p.q) ∧
    ((movingWord p j).field p.q).map (seenFrom p.q θ z) =
      (maximal (Seed.flow p.q 0 0) (around hWin z) (seenMean p.q θ (movingWord p j) z)).map Prod.snd

/-- Step S2. The integer of a complete ray in a proper window is known from its geometry. Suppliers: 30.5
(`terminalLaw`, `contained`), 37.1 (`Ray.escapes`); new: an escaping ray has infinite limiting cost for every charge
`a ≠ 0`, so that `lattice = {0}` (stated in the library for the plane only). -/
def RayIndexStep : Prop :=
  ∀ k : ℝ, flowing k → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    Recovers (maximal (Seed.flow k 0 0) U m)
      (fun x => Ray.addIndex x.1 (-(x.1 0).index (Ray.endTime U x.1 0)))
      (fun x => (x.1 0).index (Ray.endTime U x.1 0))

/-- Step S3. The whole ray, with its integer, is a function of its field. Suppliers: 28.3 (`ProperGraph`: the code from
the reduced field), `RayIndexStep`, and the ray as a measurable function of its code and its integer. -/
def RayGraphStep : Prop :=
  ∀ k : ℝ, flowing k → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    Recovers (maximal (Seed.flow k 0 0) U m) Prod.snd Prod.fst

/-! #### Steps of `OneField` -/

/-- The law of the pair of traversals of the gap lenses of the two seeds, given the held path. -/
def lensPairLaw (j : Bool) (q : Curve) (sm sh : ℂ) : Measure (Curve × Curve) :=
  let c := chordal p.q (movingWord p j)
  if (gapLens (heldLift q) sm).dom = (gapLens (heldLift q) sh).dom then c.map (fun X => (X, X)) else c.prod c

/-- The two traversals of the experiment. -/
def lensPair (j : Bool) (sm sh : ℂ) (x : DirectedPair) : Curve × Curve :=
  let a := heldLift (pr x j)
  let b := relativeLift a (pr x (!j))
  ((gapLens a sm).traversal b.packedLine, (gapLens a sh).traversal b.packedLine)

/-- Step O1. Given the held path, the traversals of the two gap lenses are one chord (same lens) or two independent
chords. Suppliers: `OrderedResampling` (`pairComponents`: `HasLawOn`, `AcrossLenses`), and: a scaled lens with a given
domain has one chart on `closure half`. -/
def LensPairStep : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
    ∀ (j : Bool) (sm sh : ℂ) (A : Set Curve), MeasurableSet A →
      (∀ q ∈ A, (∃ l, gapLensProp (heldLift q) sm l) ∧ (∃ l, gapLensProp (heldLift q) sh l)) →
      AEMeasurable (lensPair j sm sh) (P.restrict {x | pr x j ∈ A}) →
      ∀ F : Curve × Curve × Curve → ℝ≥0∞, Measurable F →
        ∫⁻ x in {x | pr x j ∈ A}, F (pr x j, lensPair j sm sh x) ∂P =
          ∫⁻ x in {x | pr x j ∈ A}, (∫⁻ y, F (pr x j, y) ∂(lensPairLaw p j (pr x j) sm sh)) ∂P

instance : Nonempty Pocket := ⟨⟨Side.left, 0, 0, ⊤, default, fun _ => 0⟩⟩

/-- A pocket of the chord `c` which holds `z`, with the chart in which `z` has height 1. -/
def pocketAt (c : Curve) (z : ℂ) (𝔭 : Pocket) : Prop :=
  𝔭.ofChord c ∧ ∃ u ∈ H, u.im = 1 ∧ localCoord 𝔭.chart u = z

def pocketOf (c : Curve) (z : ℂ) : Pocket := Classical.epsilon (pocketAt c z)

def pocketSeed (c : Curve) (z : ℂ) : ℂ := Classical.epsilon fun u => u ∈ H ∧ localCoord (pocketOf c z).chart u = z

/-- The mean of the field of a pocket (4.5, `PocketFields`). -/
def pocketMean (k : ℝ) (w : Word) (𝔭 : Pocket) : ℂ → ℝ :=
  Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (𝔭.pocketHeights w k) (𝔭.changes w))

/-- The flow ray of angle `θ` of the field of the pocket of `z`, from `z`, as a curve of the half plane. -/
def pocketRayLaw (k : ℝ) (w : Word) (θ : ℝ) (c : Curve) (z : ℂ) : Measure Curve :=
  let u := pocketSeed c z
  ((maximal (Seed.flow k 0 0) (around hWin u)
    (fun v => pocketMean k w (pocketOf c z) (v + u) + θ * (Seed.flow k 0 0).σ)).map Prod.fst).map
      (fun γ => (Ray.limitPath hWin u γ).map (pocketOf c z).chart)

/-- Step O2, clause (a0) in the half plane. Given the boundary line, the seed lines from two points in two different
pockets, each stopped at the boundary line, are independent, and each is the flow ray of the field of its pocket.
Suppliers: 4.5 (`PocketFields`: the fields of the pockets, independent), 24.3 (the ray in another chart), 22.1 and 28.3
(`ExitGraph`: the ray up to a compact exit is read from the field near it), `RayGraphStep`. -/
def PocketRaysStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (z₁ z₂ : ℂ) (θ₁ θ₂ : ℝ), z₁ ∈ H → z₂ ∈ H →
    let w := movingWord p j
    ∀ E : Set Curve, MeasurableSet E →
      (∀ c ∈ E, (∃ 𝔭, pocketAt c z₁ 𝔭) ∧ (∃ 𝔭, pocketAt c z₂ 𝔭) ∧ (pocketOf c z₁).dom ≠ (pocketOf c z₂).dom) →
      ∀ B : Set (Curve × Curve × Curve), MeasurableSet B →
        (w.field p.q) {h | graphPath p.q w h ∈ E ∧
            (graphPath p.q w h, (seedCurve p.q w z₁ θ₁ h).through (graphPath p.q w h).trace,
              (seedCurve p.q w z₂ θ₂ h).through (graphPath p.q w h).trace) ∈ B} =
          ∫⁻ c in E, ((pocketRayLaw p.q w θ₁ c z₁).prod (pocketRayLaw p.q w θ₂ c z₂))
            {y | (c, y.1, y.2) ∈ B} ∂(chordal p.q w)

/-- Step O2', the same for one seed (used when the two seeds lie in two lenses of the chain). -/
def PocketRayStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (z : ℂ) (θ : ℝ), z ∈ H →
    let w := movingWord p j
    ∀ E : Set Curve, MeasurableSet E → (∀ c ∈ E, ∃ 𝔭, pocketAt c z 𝔭) →
      ∀ B : Set (Curve × Curve), MeasurableSet B →
        (w.field p.q) {h | graphPath p.q w h ∈ E ∧
            (graphPath p.q w h, (seedCurve p.q w z θ h).through (graphPath p.q w h).trace) ∈ B} =
          ∫⁻ c in E, (pocketRayLaw p.q w θ c z) {y | (c, y) ∈ B} ∂(chordal p.q w)

/-- Step O3. The mean of the field of a pocket is the mean of the side chart of the experiment, read as the moving
colour (`side_values` of the other group, and uniqueness of the bounded harmonic extension). `near`: the pocket lies
on the side of the held copy, the positive half line. -/
def PocketMeanStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j near : Bool) (c : Curve) (𝔭 : Pocket), 𝔭.ofChord c →
    𝔭.side = (if near then Side.right else Side.left) →
    ∀ v ∈ H, pocketMean p.q (movingWord p j) 𝔭 v =
      lensMean (bankL p (flag j near)) (bankR p (flag j near)) v + rayAngle p (flag j near) (!j) * chi p.q

/-- Step O4, geometry only. The side lens of the experiment is the pocket of the traversal: same seed in the chart,
same map to the plane. Suppliers: `pairComponents` (ordered lifts, `crosses`), uniqueness of a uniformization with two
boundary points and one interior point fixed, `Lib.N78_1Transport`. -/
def SideChartStep : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
    ∀ (j near : Bool) (s : ℂ), ∀ᵐ x ∂P,
      let a := heldLift (pr x j)
      let b := relativeLift a (pr x (!j))
      let Ls := sidePair a b near
      let X := (gapLens a s).traversal b.packedLine
      let z := gapSeed a s
      (∃ l, gapLensProp a s l) →
        ((∃ l, sideLensProp Ls.1 Ls.2 s l) ↔ ((∃ 𝔭, pocketAt X z 𝔭) ∧ (onRight X z ↔ near = true))) ∧
        ((∃ l, sideLensProp Ls.1 Ls.2 s l) →
          sideSeed Ls.1 Ls.2 s = pocketSeed X z ∧
          (pocketOf X z).side = (if near then Side.right else Side.left) ∧
          ∀ u ∈ closure H, (sideLens Ls.1 Ls.2 s).project u =
            (gapLens a s).project (localCoord (pocketOf X z).chart u))

/-! #### Steps of `LinesLocal` -/

/-- Step L1, the first stage of (a): the two complete seed lines, with their integers, are a local set. Suppliers: 30.5
(`SurveyRun.terminal`, clause `marked`), 37.1 (`Ray.escapes`), 26.2 for the values on the walls, `SeedLineSpec`. -/
def TwoRaysStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    let w := movingWord p j
    let K := fun h : HField => (seedLine p.q w zm 0 h, seedLine p.q w zh (turn p j σ) h)
    let T := fun k : Ray × Ray => (Ray.limitPath hWin zm k.1).finiteTrace ∪ (Ray.limitPath hWin zh k.2).finiteTrace
    ∃ g : Ray × Ray → ℂ → ℝ, LocalLines (w.field p.q) id K T g ∧
      ∀ᵐ h ∂w.field p.q, WallValues p.q w (T (K h)) (g (K h))

/-- Step L2, the second stage of (a): the continuation. Suppliers: 27.6 (`WallCollar.landingRule`: the word at the wall
hit), 37.3 (`RootData.graph`, `kernel`: the chord of the field given the two rays, and that the boundary line reads the
same local function), `TwoRaysStep`. This is more than one page. -/
def ContinueStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    ∃ Cn : HField → Curve, Continued p j σ zm zh Cn

/-- Step L3, clause (b): for every continuation, the boundary line stopped at the three lines or at `C`. Suppliers: 2.2
(`AtChordStop`), 37.3 (the boundary line before the lines is the chord of the field given the lines), the union of local
sets (`InteractingSLE.LocalSets`, Prop. 3.7 to 3.9). -/
def CutStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    ∀ Cn : HField → Curve, Continued p j σ zm zh Cn → ∀ C : Set Sph, IsClosed C → CutLocal p j σ zm zh Cn C

/-! #### The assemblies which are proved -/

theorem linesLocal_of_steps (h2 : ContinueStep) (h3 : CutStep) : LinesLocal := by
  intro p hp j σ zm zh hzm hzh
  obtain ⟨Cn, hCn⟩ := h2 p hp j σ zm zh hzm hzh
  exact ⟨Cn, hCn, h3 p hp j σ zm zh hzm hzh Cn hCn⟩

/-- A ray which is a function of its field gives `SeedLine`. -/
theorem seedLine_of_steps (hP : SeenProperStep) (h1 : SeenLawStep) (h3 : RayGraphStep)
    (p : PairParameters) (hp : p.good) (j : Bool) (θ : ℝ) (z : ℂ) (hz : z ∈ H) :
    SeedLine p.q (movingWord p j) z θ (seedLine p.q (movingWord p j) z θ) := by
  have hk : flowing p.q := hp.1
  obtain ⟨hsm, hlaw⟩ := h1 p hp j θ z hz
  obtain ⟨-, f, hf, hfe⟩ := h3 p.q hk _ _ (hP p hp j θ z hz)
  set μ := maximal (Seed.flow p.q 0 0) (around hWin z) (seenMean p.q θ (movingWord p j) z) with hμ
  set ν := (movingWord p j).field p.q with hν
  set s := seenFrom p.q θ z with hs
  set s' := hsm.mk s with hs'
  have hs'm : Measurable s' := hsm.measurable_mk
  have hse : s =ᵐ[ν] s' := hsm.ae_eq_mk
  have hG : Measurable (f ∘ s') := hf.comp hs'm
  refine Classical.epsilon_spec (p := SeedLine p.q (movingWord p j) z θ) ⟨f ∘ s', hG, ?_, ?_⟩
  · exact hG.aemeasurable.prodMk hsm
  · have hpair : Measurable fun y : Fld (around hWin z) => (f y, y) := hf.prodMk measurable_id
    have e1 : (fun h => ((f ∘ s') h, s h)) =ᵐ[ν] (fun y => (f y, y)) ∘ s' := by
      filter_upwards [hse] with h hh
      show (f (s' h), s h) = (f (s' h), s' h)
      rw [hh]
    have e2 : ν.map s' = μ.map Prod.snd := by
      rw [← hlaw]
      exact Measure.map_congr hse.symm
    have e3 : (fun x : Ray × Fld (around hWin z) => (f x.2, x.2)) =ᵐ[μ] id := by
      filter_upwards [hfe] with x hx
      exact Prod.ext hx rfl
    rw [Measure.map_congr e1, ← Measure.map_map hpair hs'm, e2, Measure.map_map hpair measurable_snd]
    show μ.map (fun x : Ray × Fld (around hWin z) => (f x.2, x.2)) = μ
    rw [Measure.map_congr e3, Measure.map_id]

theorem seedLineSpec_of_steps (hG : GraphStep) (hP : SeenProperStep) (h1 : SeenLawStep) (h3 : RayGraphStep) :
    SeedLineSpec := fun p hp j σ z hz =>
  ⟨hG p hp j, seedLine_of_steps hP h1 h3 p hp j 0 z hz, seedLine_of_steps hP h1 h3 p hp j (turn p j σ) z hz⟩

end IGBlueprint.E3
