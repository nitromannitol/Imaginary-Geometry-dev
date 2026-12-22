import IGBlueprint.S44OrderData
import IGBlueprint.Lib.N43_4FinDefs
import IGBlueprint.Lib.N33_1FinDefs

/-!
# Node 44.1: the statement, and the steps

The definitions of 44.1 which read `flipField` are repeated here with the mirrored field `F` as a parameter. `Statement flip`
is 44.1, with `N43_3Fin.flip` for `flipField`.

`Legs z a`: the two families of complete arms from the seeds `z`, with the properties of 43.3, 43.4, 43.6 and small pockets.
`Fills z a c`: the curve `c` passes through the seeds in the order of the arms.

Steps (each stands alone).
* Deterministic: `FillStep` (the curve through the seeds; the hard part), `SubStep` (another dense family of seeds of the same
  curve), `CodeStep` (a measurable rule gives the curve from its visiting order), `GrowStep` (area), `AgreeStep` (the area clock and
  its uniqueness), `TurnStep` (the exchanged arms), `BackStep` (the past at a seed gives the arms).
* Almost sure: `PocketStep` (small pockets), `NullStep` (area of an arm), `RayStep` (the rays give the field).
* Measure theory: `OrderStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (arm flip inp)
open IGBlueprint.Lib.N33_1Fin (Grows)

/-! ### The definitions of 44.1 with a free mirrored field -/

section Param

variable (F : HField → HField)

def matchingOrder (K : ℝ) (w : Word) (g : HField) (z : SeedList) : LeafOrder :=
  fun i j => pt (z i) ∈ openingSide (N43_3Fin.matchingPair F K w (z j) g)

def highPast (K : ℝ) (w : Word) (g : HField) (z : ℂ) (c : Curve) :=
  let T := c.firstTime {pt z}
  let W := N43_3Fin.matchingPair F K w z g
  c.times (pt z) = {T} ∧ (c.part 0 T).trace = closure (openingSide W) ∧
    half ∩ frontier (c.part 0 T).trace = half ∩ (W.1.path.trace ∪ W.2.path.trace)

def highOrder (K : ℝ) (w : Word) (G : HGraph) :=
  let P := w.field K
  Measurable G ∧ Recovers P G id ∧
    (∀ᵐ g ∂P, (G g).start = pt 0 ∧ (G g).finish = pole ∧ (G g).trace = closure half) ∧
    (∀ z ∈ H, ∀ᵐ g ∂P, highPast F K w g z (G g)) ∧
    ∀ z, inHalf z → ∀ᵐ g ∂P, let r := matchingOrder F K w g z
      strictDense r ∧ (G g).denseVisits z ∧ (G g).visitOrder z = r

def highFill (K : ℝ) (w : Word) := Classical.epsilon (highOrder F K w)

def realizesHigh (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  let P := w.field K
  let c := fun g => (highFill F K w g).map f
  let a := areaPath U ∘ c
  AEMeasurable a P ∧ Recovers P a id ∧ (∀ᵐ g ∂P, (c g).fillsByArea U) ∧
  (∀ α, Lift (points U) (localCoord (InverseOn f half)) α →
    let F := fieldIn U f α K
    Recovers P F a ∧ Recovers P a F) ∧
  ∀ z, inHalf z → ∀ᵐ g ∂P,
    let o := matchingOrder F K w g z
    agreesWithOrder U f z o (a g) ∧ ∀ v, agreesWithOrder U f z o v → v = a g

def reverseHigh (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  let j := w.complement K
  let P := w.field K
  HasLawOn P (exchangeSigned K) (j.field K) ∧
    ∀ᵐ g ∂P,
      let a := highFill F K w g
      let b := highFill F K j (exchangeSigned K g)
      b.map exchange = a.rev ∧
        ∀ t, areaPath U (b.map (f ∘ exchange)) t =
          areaPath U (a.map f) (areaLength U - t)

def highConclusion (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  highOrder F K w (highFill F K w) ∧
    (∀ G, highOrder F K w G → G =ᵐ[w.field K] highFill F K w) ∧
    realizesHigh F K w U f ∧ reverseHigh F K w U f

/-- The statement of 44.1. -/
def Statement : Prop :=
  ∀ (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (_hK : 8 ≤ K) (_hw : w.twoEnded K) (_hb : Bornology.IsBounded (points U))
    (_hf : StripChart f (onSphere U) a b), highConclusion F K w U f

end Param

/-! ### Cuts and arms -/

/-- The image of a curve in the disc, prolonged from its end to the circle of radius two. -/
def ext (c : Curve) : Set ℂ := cayley '' c.trace ∪ (fun r : ℝ => r * cayley c.finish) '' Icc 1 2

/-- The side of the opening, in the disc of radius two. -/
def early (l r : Curve) : Set ℂ := connectedComponentIn (Metric.ball (0 : ℂ) 2 \ (ext l ∪ ext r)) (-1)

def opening (l r : Curve) : Region := half ∩ cayley ⁻¹' early l r

/-- The complete arms from the seeds `z`: shapes, no intervals on the line, no crossing, mergers, dense ends, small pockets. -/
structure Legs (z : SeedList) (a : Side → ℕ → Curve) : Prop where
  seeds : inHalf z
  simple : ∀ s i, (a s i).Simple
  start : ∀ s i, (a s i).start = pt (z i)
  finish : ∀ s i, (a s i).finish ∈ s.physicalRay
  inside : ∀ s i, (a s i).openTrace ⊆ half ∪ s.opp.physicalRay
  rough : ∀ s i, ∀ q : ℚ, realPt q ∉ (a s i).trace
  cross : ∀ s i j, (a s i).trace ∩ (a s.opp j).trace = if i = j then {pt (z i)} else ∅
  tree : ∀ s i j, (a s i).meetsLikeTree (a s j) s
  feet : ∀ s : Side, s.physicalRay ⊆ closure (range fun i => (a s i).finish)
  pocket : ∀ x ∈ H, ∀ O ∈ 𝓝 x, ∃ (M : Finset ℕ) (S : Finset (Set ℂ)), ⋃₀ (S : Set (Set ℂ)) ∈ 𝓝 x ∧
    ∀ B ∈ S, B ⊆ O ∧ pt '' frontier B ⊆ ⋃ i ∈ M, ⋃ s, (a s i).trace

/-- The order of the seeds. -/
def before (z : SeedList) (a : Side → ℕ → Curve) : LeafOrder := fun i j => pt (z i) ∈ opening (a .left j) (a .right j)

/-- The past of the curve `c` at its only visit of `z` is the side of the opening of the two arms. -/
def PastAt (l r : Curve) (z : ℂ) (c : Curve) : Prop :=
  let T := c.firstTime {pt z}
  c.times (pt z) = {T} ∧ (c.part 0 T).trace = closure (opening l r) ∧
    half ∩ frontier (c.part 0 T).trace = half ∩ (l.trace ∪ r.trace)

/-- The curve `c` goes from `0` to the pole. -/
def Crosses (c : Curve) : Prop := c.start = pt 0 ∧ c.finish = pole ∧ c.trace = closure half

structure Fills (z : SeedList) (a : Side → ℕ → Curve) (c : Curve) : Prop where
  cross : Crosses c
  dense : strictDense (before z a)
  visits : c.denseVisits z
  order : c.visitOrder z = before z a
  past : ∀ i, PastAt (a .left i) (a .right i) (z i) c

/-- The complete arm of colour `s` from `v`, in the signed field. -/
def leg (K : ℝ) (w : Word) (s : Side) (v : ℂ) (g : HField) : Curve := (arm flip (atLabel K w v g) s).path

def legs (K : ℝ) (w : Word) (z : SeedList) (g : HField) (s : Side) (i : ℕ) : Curve := leg K w s (z i) g

section Steps

/-! ### Deterministic steps -/

/-- **The curve through the seeds.** -/
def FillStep : Prop := ∀ z a, Legs z a → ∃ c, Fills z a c

/-- **Another dense family of seeds of the same curve.** -/
def SubStep : Prop := ∀ z a c, Legs z a → Fills z a c → ∀ σ : ℕ → ℕ, inHalf (z ∘ σ) → Fills (z ∘ σ) (fun s => a s ∘ σ) c

/-- **A measurable rule gives the curve from the order of its visits.** -/
def CodeStep : Prop := ∀ z, inHalf z → ∃ Θ : (ℕ → ℕ → Bool) → Curve, Measurable Θ ∧
  ∀ c : Curve, Crosses c → c.denseVisits z → Θ (orderCode (c.visitOrder z)) = c

/-- **Every interval of time covers a positive area.** -/
def GrowStep : Prop := ∀ z a c, Legs z a → Fills z a c →
  (∀ s i, volume (H ∩ pt ⁻¹' (a s i).trace) = 0) → Grows hWin c

/-- **The area clock** visits the seeds in the same order, and it is the only one. -/
def AgreeStep : Prop := ∀ (U : Window) (x y : Sph) (f : SphereMap), Bornology.IsBounded (points U) →
  StripChart f (onSphere U) x y → ∀ z, inHalf z → ∀ c : Curve, Crosses c → c.denseVisits z → Grows U (c.map f) →
    agreesWithOrder U f z (c.visitOrder z) (areaPath U (c.map f)) ∧
      ∀ v, agreesWithOrder U f z (c.visitOrder z) v → v = areaPath U (c.map f)

/-- **The exchanged arms** give the reversed curve. -/
def TurnStep : Prop := ∀ z a c z' a' c', Legs z a → Fills z a c → Legs z' a' → Fills z' a' c' →
  (∀ i, z' i = -(z i)⁻¹) → (∀ s i, a' s i = (a s.opp i).map exchange) → c'.map exchange = c.rev

/-- **The past at a seed gives the arms.** -/
def BackStep : Prop := ∀ z a a' c, Legs z a → Legs z a' → Fills z a c → Fills z a' c → a = a'

/-! ### Almost sure steps -/

/-- **Small pockets**, bounded by the rays from finitely many seeds up to their ends. -/
def PocketStep : Prop := ∀ (k : ℝ) (b : Steps) (z : SeedList), 0 < k → k ≤ 2 → b.valid → inHalf z →
  ∀ᵐ h ∂b.law, ∀ x ∈ H, ∀ O ∈ 𝓝 x, ∃ (M : Finset ℕ) (S : Finset (Set ℂ)), ⋃₀ (S : Set (Set ℂ)) ∈ 𝓝 x ∧
    ∀ B ∈ S, B ⊆ O ∧ pt '' frontier B ⊆ ⋃ i ∈ M, ⋃ s : Side, (halfPath k s.θ b (z i) h).trace

/-- **A random curve which misses almost every point** has area zero. -/
def NullStep : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Curve),
  AEMeasurable c P → ∀ v : ℂ, (∀ u ∈ H, u ≠ v → ∀ᵐ x ∂P, pt u ∉ (c x).trace) →
    ∀ᵐ x ∂P, volume (H ∩ pt ⁻¹' (c x).trace) = 0

/-- **The rays from a dense family of seeds give the field**: outside a null set, two fields with the same rays are equal. -/
def RayStep : Prop := ∀ (k θ : ℝ) (b : Steps) (z : SeedList), 0 < k → k ≤ 2 → b.valid → inHalf z →
  ∃ D : Set HField, (∀ᵐ h ∂b.law, h ∈ D) ∧ ∀ h ∈ D, ∀ h' ∈ D, (∀ i, halfPath k θ b (z i) h = halfPath k θ b (z i) h') → h = h'

/-- **The side of the opening is a measurable event.** -/
def OrderStep : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (l r : Ω → Curve), AEMeasurable l P → AEMeasurable r P →
  (∀ᵐ x ∂P, (l x).trace ⊆ closure half ∧ (r x).trace ⊆ closure half) →
    ∀ v ∈ H, NullMeasurableSet {x | pt v ∈ opening (l x) (r x)} P

end Steps

end IGBlueprint.Lib.N44_1Fin
