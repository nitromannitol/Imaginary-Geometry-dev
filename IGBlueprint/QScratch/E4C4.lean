import IGBlueprint.QScratch.E3Words

/-!
# The Markov step of the two crossings (item 19a; paper text PIECE-C4.md)

`j` is the held colour, `!j` the moving one. `w = movingWord p j` is the word of the moving path in a lens of the gap of
the held path (`pairComponents`), and `h : HField` with law `w.field p.q` is THE field of such a lens. In its chart the
moving path is `X = graphPath p.q w h`, the held copy `q` is the positive half line, `q + 1` the negative one.

* W1 (`SeedLine`, `seedLine`): the flow lines from interior points of the same field `h`.
* W2 (`LocalLines`): a set drawn from the field is local, with its harmonic part.
* (a0) `one_field`: the two crossings and the two auxiliaries are lines of one field.
* (a), (b), (c) `LinesLocal'`: the seed lines, continued, are local, also with the boundary line stopped at a hitting
  time. The old texts `line_local`, `cut_local` were false (the start of `mergedTail` reveals the merge point).

The values of the harmonic part on the two sides of the lines are in E4Cross.lean (`LinesValued`); the chamber words of
`FlowPart` stay with `cross_law`. The stub is a capacity
stop, not a hitting time: `cross_law` conditions on the data first and uses the Markov property of the chamber line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-! ### W1: the flow lines of one field from interior points -/

/-- The word of the moving path in a lens of the gap of the held path `j`. -/
def movingWord (j : Bool) : Word := if j then p.swap.word else p.word

/-- The field `h` seen from `z`, turned by the angle `θ`. -/
def seenFrom (q θ : ℝ) (z : ℂ) (h : HField) : Fld (around hWin z) :=
  moveField (around hWin z) z (θ * (Seed.flow q 0 0).σ) h

/-- The mean of `seenFrom` when `h` has the mean of the word `w`. -/
def seenMean (q θ : ℝ) (w : Word) (z : ℂ) (v : ℂ) : ℝ := w.mean q (v + z) + θ * (Seed.flow q 0 0).σ

/-- `G h` is the flow ray of angle `θ` of the field `h` from the interior point `z`: the pair (ray, field seen from
`z`) has the law of the ray with its field. The ray is maximal in the half plane: it ends at its first hit of the walls.
The ray and not only its curve is kept: it holds the integer lift of the field data (IG.tex 34567), which two rays with
one curve may not share. At angle 0 it merges with the boundary line `X` and follows it; the part of `X` after a later
wall hit is `mergedTail`. Member: the ray recovered from its field, read on `seenFrom q θ z h`. -/
def SeedLine (q : ℝ) (w : Word) (z : ℂ) (θ : ℝ) (G : HField → Ray) : Prop :=
  Measurable G ∧ HasLawOn (w.field q) (fun h => (G h, seenFrom q θ z h))
    (maximal (Seed.flow q 0 0) (around hWin z) (seenMean q θ w z))

def seedLine (q : ℝ) (w : Word) (z : ℂ) (θ : ℝ) : HField → Ray := Classical.epsilon (SeedLine q w z θ)

/-- The curve of `seedLine`. -/
def seedCurve (q : ℝ) (w : Word) (z : ℂ) (θ : ℝ) (h : HField) : Curve := Ray.limitPath hWin z (seedLine q w z θ h)

/-- The part of the boundary line `X` from its first hit of the seed line `L` on: the seed line continued to the pole
is `L` and this tail. -/
def mergedTail (X L : Curve) : Curve := X.part (X.firstTime L.trace) 1

/-- The angle of the held copy which bounds the side of flag `σ`, seen from the moving path. -/
def turn (j σ : Bool) : ℝ := rayAngle p σ j - rayAngle p σ (!j)

/-! ### The experiment, written for either held colour -/

/-- `lensProp` for the side between the passages `lo` and `hi` and the log seed `s`. -/
def sideLensProp (lo hi : Passage) (s : ℂ) (l : Lens) : Prop :=
  l.incident lo hi ∧ (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = s) ∧ s ∈ points l.dom

def sideLens (lo hi : Passage) (s : ℂ) : Lens := Classical.epsilon (sideLensProp lo hi s)

def sideSeed (lo hi : Passage) (s : ℂ) : ℂ := Classical.epsilon fun u => u ∈ H ∧ (sideLens lo hi s).liftMap u = s

/-- `flowRayLaw` with the side flag, the colour and the chart seed as arguments. -/
def sideRayLaw (σ c : Bool) (u : ℂ) : Measure Ray :=
  (maximal (Seed.flow p.q 0 0) (around hWin u)
    (fun w => lensMean (bankL p σ) (bankR p σ) (w + u) + rayAngle p σ c * (Seed.flow p.q 0 0).σ)).map Prod.fst

theorem lensProp_eq (e : Exp) (x : DirectedPair) (j : Bool) :
    lensProp e x j = if e.side j then sideLensProp (liftA x) (liftB x) (e.logSeed j)
      else sideLensProp (liftB x) ((liftA x).translate 1) (e.logSeed j) := by
  funext l
  unfold lensProp sideLensProp
  split <;> rfl

theorem flowRayLaw_eq (e : Exp) (x : DirectedPair) (j : Bool) :
    flowRayLaw p e x j = sideRayLaw p (e.side j) j (chartSeed e x j) := rfl

/-- A lens of the whole gap of the passage `a` which holds the log point `s`. -/
def gapLensProp (a : Passage) (s : ℂ) (l : Lens) : Prop :=
  l.incident a (a.translate 1) ∧ l.scaled ∧ s ∈ points l.dom ∧ ∃ u ∈ H, l.liftMap u = s

def gapLens (a : Passage) (s : ℂ) : Lens := Classical.epsilon (gapLensProp a s)

def gapSeed (a : Passage) (s : ℂ) : ℂ := Classical.epsilon fun u => u ∈ H ∧ (gapLens a s).liftMap u = s

/-- The two sides of the moving lift `b` in the gap of the held lift `a`: near (between `a` and `b`) or far. -/
def sidePair (a b : Passage) (near : Bool) : Passage × Passage := if near then (a, b) else (b, a.translate 1)

/-- The side flag of `rayAngle`, `bankL`, `bankR` for the near or far side when `j` is held. -/
def flag (j near : Bool) : Bool := if near then !j else j

/-- `z` is in a component of the complement of `X` which meets the positive half line, the side of the held copy, at a
point off `X`: `X` may touch the half line, and every component has the touch points in its closure. -/
def onRight (X : Curve) (z : ℂ) : Prop :=
  ∃ y : ℝ, 0 < y ∧ (y : ℂ) ∉ X.finiteTrace ∧ (y : ℂ) ∈ closure (connectedComponentIn (H \ X.finiteTrace) z)

/-- The experiment on the pair `x`: (moving path in the chart of the gap lens of its seed, auxiliary of the moving
colour, auxiliary of the held colour, moving path in the chart of the gap lens of the held seed) as a mass of `B`. `sm`, `sh`: the log seeds of the two auxiliaries; `n`: the seed
of the moving colour is on the near side, the other one on the other side. -/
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

/-- The same from one field (two independent ones if the two seeds are in different lenses of the chain). It reads the
held path `q` only. -/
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

/-- The boundary values of the side charts, read as the moving colour, are those of one field: on the near side `+lam`
on the moving path and the right wall of the word of `movingWord` on the held copy, on the far side `-lam` on the moving
path and the left wall on the next copy. -/
theorem side_values (hp : p.good) (j : Bool) :
    bankL p (flag j true) + rayAngle p (flag j true) (!j) * chi p.q = lam p.q ∧
    bankR p (flag j true) + rayAngle p (flag j true) (!j) * chi p.q
      = (if j then p.r - p.d else p.d) - lam p.q ∧
    bankL p (flag j false) + rayAngle p (flag j false) (!j) * chi p.q
      = lam p.q - (if j then p.d else p.r - p.d) ∧
    bankR p (flag j false) + rayAngle p (flag j false) (!j) * chi p.q = -lam p.q := by
  have hq : 0 < p.q := hp.1.1
  have h4 : p.q < 4 := hp.1.2
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  have hchi : chi p.q ≠ 0 := by
    have h1 : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.le
    have h2 : (0 : ℝ) < 2 / Real.sqrt p.q - Real.sqrt p.q / 2 := by
      rw [sub_pos, div_lt_div_iff₀ (by norm_num) hs]
      nlinarith
    exact h2.ne'
  cases j <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [flag, bankL, bankR, rayAngle, div_mul_cancel₀, hchi] <;> ring

/-! ### (a0): one field -/

/-- W1 is satisfiable for the words and the angles used here. -/
theorem seedLine_spec (hp : p.good) (j σ : Bool) (z : ℂ) (hz : z ∈ H) :
    FieldGraph p.q (movingWord p j) (graphPath p.q (movingWord p j)) ∧
    SeedLine p.q (movingWord p j) z 0 (seedLine p.q (movingWord p j) z 0) ∧
    SeedLine p.q (movingWord p j) z (turn p j σ) (seedLine p.q (movingWord p j) z (turn p j σ)) := by
  sorry

/-- (a0). Given the held path, the moving path in the lens and the two auxiliaries are: the boundary flow line of one
field and two of its flow lines from interior points, at angle 0 and at the angle of the held copy of that side, each
stopped at its first hit of the boundary line (IG.tex 34571, 35557). For `j` true the log seed of the experiment is `sm`
plus `n` turns with `n` read off the moving path (the first or fourth component of `B`: the two lenses may differ), so it
is cut out of this identity; a lens of the chain which holds neither seed is not recorded here: `cross_law` takes it by
`AcrossLenses` (independence of the lenses). -/
theorem one_field (hp : p.good) (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) (A : Set Curve)
    (hA : MeasurableSet A) (B : Set (Curve × Curve × Curve × Curve)) (hB : MeasurableSet B) :
    let S := {x : DirectedPair | pr x j ∈ A ∧ (∃ l, gapLensProp (heldLift (pr x j)) sm l) ∧
      (∃ l, gapLensProp (heldLift (pr x j)) sh l)}
    ∫⁻ x in S, expLines p j n sm sh B x ∂P = ∫⁻ x in S, fieldLines p j n sm sh B (pr x j) ∂P := by
  sorry

/-! ### W2: local sets -/

/-- The set drawn by `L` is a local set of the field `h`, with harmonic part `g` off it: given `L` (a measurable
version `L'` of it), every test function of the half plane reads a Gaussian with the mean of `g` and the Dirichlet
variance of the complement. Member: `L` constant with empty trace, `g` the mean of the word, `h` with the law of the
word's field. -/
def LocalLines {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K] (Q : Measure Ω) (h : Ω → HField) (L : Ω → K)
    (trace : K → Set ℂ) (g : K → ℂ → ℝ) : Prop :=
  (∀ᵐ ω ∂Q, Harmonic (H \ trace (L ω)) (g (L ω))) ∧
    ∃ L' : Ω → K, Measurable L' ∧ L' =ᵐ[Q] L ∧
      GreenGiven Q (MeasurableSpace.comap L' inferInstance) h (fun ω => regular hWin (g (L' ω)))
        (fun ω => H \ trace (L' ω))

/-- Away from the set the harmonic part has the boundary values of the word on the two walls. -/
def WallValues (q : ℝ) (w : Word) (T : Set ℂ) (g : ℂ → ℝ) : Prop :=
  ∀ t : ℝ, (t : ℂ) ∉ closure T → Tendsto (fun u => g u - w.mean q u) (𝓝[H] (t : ℂ)) (𝓝 0)

/-! ### (a), (b): the texts of group L (N78_MkvTxt.lean f67ad46449d8, word for word; read by igx-s1) -/

/-- The seed line `L` ends on an arc of the boundary line `X`: they have merged. A touch is not enough: for
`8/3 < κ` the seed line can touch `X` at another height and leave it again. -/
def Merged (X L : Curve) : Prop :=
  ∃ t ∈ Ico (0 : ℝ) 1, L.run t ≠ L.finish ∧ L.run '' Icc t 1 ⊆ X.trace

/-- The part of `X` after the end of the seed line (after its wall hit; trivial if the seed line ends at the pole). -/
def afterEnd (X L : Curve) : Curve := X.part (X.firstTime {L.finish}) 1

/-- The curves `A` and `C` are equal, or they agree up to a contact of both with `L` in the open half plane. -/
def AgreeToBank (A C L : Curve) : Prop :=
  C = A ∨ ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, A.run '' Icc 0 u = C.run '' Icc 0 v ∧ A.run u = C.run v ∧ A.run u ∈ half ∧ A.run u ∈ L.trace

/-- The set of the three lines. -/
def lineSet (zm zh : ℂ) (k : Ray × Curve × Ray) : Set ℂ :=
  (Ray.limitPath hWin zm k.1).finiteTrace ∪ k.2.1.finiteTrace ∪ (Ray.limitPath hWin zh k.2.2).finiteTrace

/-- (a), group L's text (their N78_MwkTxt, word for word). `Cn h` continues the seed line from `zm` after its wall hit. It
is drawn from the field; where the seed line and the boundary line have merged it is the rest of the boundary line at least
up to a contact with the seed line in the open half plane. `Cn h` is the whole continuation, it does not stop there. -/
def Continued' (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) : Prop :=
  let w := movingWord p j
  Measurable Cn ∧
  (∀ᵐ h ∂w.field p.q, Merged (graphPath p.q w h) (seedCurve p.q w zm 0 h) →
    AgreeToBank (afterEnd (graphPath p.q w h) (seedCurve p.q w zm 0 h)) (Cn h) (seedCurve p.q w zm 0 h)) ∧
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

/-- Group L's `LinesLocal'` (proved by them), in place of `line_local` and `cut_local`: one continuation serves both. -/
def LinesLocal' : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    ∃ Cn : HField → Curve, Continued' p j σ zm zh Cn ∧ ∀ C : Set Sph, IsClosed C → CutLocal p j σ zm zh Cn C

#print axioms side_values
#print axioms lensProp_eq
#print axioms flowRayLaw_eq

end IGBlueprint.E3
