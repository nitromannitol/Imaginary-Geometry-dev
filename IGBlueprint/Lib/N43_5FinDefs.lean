import IGBlueprint.S43KernelData
import IGBlueprint.Lib.N43_4FinDefs

/-!
# Node 43.5: the statement in the repaired wording, and the steps

`Statement` is the text of 43.5 of the other group (`S43Kernel.lean`, `S43KernelData.lean`): their `flipField` is `N43_3Fin.flip`,
and their `matchingPair` is `N43_3Fin.matchingPair flip`. With our frozen constant `flipField` the node is false (finding F12).
The other definitions (`poissonPieces`, `inheritsOn`, `outsidePair`) do not read `flipField` and are used from the frozen file.

Steps, each of which stands alone:
* `ArmStep`: the kernel of one full arm (its Poisson pieces and its bank on the real line);
* `JoinStep`: two records which are read from the field and have their own kernels have a joint kernel, given both and the mean;
* `OddStep`: the difference of two means is odd at every bank which the finer record misses, for all charts at once;
* `GrowStep`: logarithmic growth of a conditional mean when the removed set may touch the real line;
* `TopStep` (plane topology): the chart of a component in which the seed can only be seen at the pole;
* `PieceStep`, `UniqStep` (deterministic): a mean with these properties is a Poisson word, and is unique off the arms;
* `FillStep`: a mean which is known off the arms is known.

Of 43.3 only the shape and the measurability of the arms are used, of 43.4 only `u = z`. Neither 27.6 nor 33.2 occurs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (arm flip)

/-! ### The statement -/

/-- The `jointArms` of the other group. -/
def jointArms (K : ℝ) (w : Word) (z : ℂ) :=
  let P := w.field K
  let G := N43_3Fin.matchingPair flip K w z
  let A := outsidePair ∘ G
  ∃ M : HField → HField, GreenGiven P (readSigma P G) id M A ∧
    (∀ᵐ h ∂P, poissonPieces K (A h) (M h) ∧
      inheritsOn H (A h) (regular hWin (w.mean K)) (M h)) ∧
    ∀ e : Side,
      let B := fun h => e.select (G h).1 (G h).2
      let U := fun h => H \ (B h).path.finiteTrace
      ∃ T : HField → HField, GreenGiven P (readSigma P B) id T U ∧
        (∀ᵐ h ∂P, HarmonicDist (T h) (U h) ∧ inheritsOn (U h) (A h) (T h) (M h))

/-- **Node 43.5** in the wording of the other group. -/
def Statement : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ) (_hK : 8 ≤ K) (_hw : w.twoEnded K) (_hz : z ∈ H), jointArms K w z

/-! ### The arms -/

/-- The full marked arm of colour `s`. -/
def armOf (K : ℝ) (w : Word) (z : ℂ) (s : Side) (h : HField) : MatchedArm := arm flip (atLabel K w z h) s

/-- The part of the half-plane left open by a curve. -/
def off (c : Curve) : Set ℂ := H \ c.finiteTrace

/-- The shape of the two arms from `z`. -/
structure Arcs (z : ℂ) (L R : Curve) : Prop where
  seed : z ∈ H
  simL : L.Simple
  simR : R.Simple
  startL : L.start = pt z
  startR : R.start = pt z
  endL : L.finish ∈ Side.left.physicalRay
  endR : R.finish ∈ Side.right.physicalRay
  openL : L.openTrace ⊆ half ∪ Side.right.physicalRay
  openR : R.openTrace ⊆ half ∪ Side.left.physicalRay
  meet : L.trace ∩ R.trace = {pt z}

/-- **The kernel of one full arm.** -/
def ArmStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ) (s : Side), 8 ≤ K → w.twoEnded K → z ∈ H →
    ∃ T : HField → HField, GreenGiven (w.field K) (readSigma (w.field K) (armOf K w z s)) id T (fun h => off (armOf K w z s h).path) ∧
      ∀ᵐ h ∂w.field K, poissonPieces K (off (armOf K w z s h).path) (T h) ∧
        inheritsOn H (off (armOf K w z s h).path) (regular hWin (w.mean K)) (T h)

/-! ### Conditional means of the field -/

/-- A mean of the half-plane field. -/
def Mean (m : ℂ → ℝ) : Prop := Harmonic H m ∧ bddMean H m

/-- A record `F` of the field with a removed set `S` read from it, a mean `T` and the free boundary kernel off `S`. -/
structure Kern (P : Measure HField) {Y : Type} [MeasurableSpace Y] (F : HField → Y) (S : Y → Set ℂ) (T : HField → HField) :
    Prop where
  meas : AEMeasurable F P
  sets : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O}
  isOpen : ∀ᵐ h ∂P, IsOpen (H \ S (F h))
  green : GreenGiven P (readSigma P F) id T (fun h => H \ S (F h))
  harm : ∀ᵐ h ∂P, HarmonicDist (T h) (H \ S (F h))

/-- **Two records of the field**: the joint kernel, given both records and the mean. -/
def JoinStep : Prop :=
  ∀ (P : Measure HField) (m : ℂ → ℝ) {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] (F₁ : HField → Y₁) (F₂ : HField → Y₂)
    (S₁ : Y₁ → Set ℂ) (S₂ : Y₂ → Set ℂ) (T₁ T₂ : HField → HField), Mean m → GFF P id m → Kern P F₁ S₁ T₁ → Kern P F₂ S₂ T₂ →
    ∃ M : HField → HField, Measurable M ∧
      Kern P (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M

/-- **The banks missed by the finer record**, for all charts at once. The first removed set is connected to the outside of the
half-plane, so that every component of its complement is simply connected. -/
def OddStep : Prop :=
  ∀ (P : Measure HField) (m : ℂ → ℝ) {Y₁ Y : Type} [MeasurableSpace Y₁] [MeasurableSpace Y] (F₁ : HField → Y₁) (F : HField → Y)
    (S₁ : Y₁ → Set ℂ) (S : Y → Set ℂ) (T M : HField → HField), Mean m → GFF P id m → Kern P F₁ S₁ T → Kern P F S M →
    readSigma P F₁ ≤ readSigma P F → (∀ᵐ h ∂P, S₁ (F₁ h) ⊆ S (F h) ∧ IsConnected ((pt '' (H \ S₁ (F₁ h)))ᶜ)) →
    ∀ᵐ h ∂P, inheritsOn (H \ S₁ (F₁ h)) (H \ S (F h)) (T h) (M h)

/-- The growth of a mean at the removed set and at the real line, in the disk. -/
def Grows (S : Set ℂ) (M : HField) : Prop :=
  logBound (hvalue M ∘ invCayley) D (invCayley ⁻¹' S ∪ circle)

/-- **Logarithmic growth.** The removed set need not be compact in the half-plane. -/
def GrowStep : Prop :=
  ∀ (P : Measure HField) (m : ℂ → ℝ) {Y : Type} [MeasurableSpace Y] (F : HField → Y) (S : Y → Set ℂ) (M : HField → HField),
    Mean m → GFF P id m → Kern P F S M → ∀ᵐ h ∂P, Grows (S (F h)) (M h)

/-! ### Deterministic steps -/

/-- What is left open by both curves. -/
def off2 (L R : Curve) : Set ℂ := H \ (L.finiteTrace ∪ R.finiteTrace)

/-- **The chart of a component.** At every finite real point it is a bank chart of the complement of one of the two arms alone;
the seed can be seen only at the pole. -/
def TopStep : Prop :=
  ∀ (z : ℂ) (L R : Curve), Arcs z L R → ∀ V, IsComp (off2 L R) V →
    ∃ f : SphereMap, Extended f half (pt '' V) ∧ ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧
      (bankChart (off L) r (fun w => localCoord f (w + x)) ∨ bankChart (off R) r (fun w => localCoord f (w + x)))

/-- The properties of the mean given both arms. -/
structure Fits (K : ℝ) (z : ℂ) (L R : Curve) (T₁ T₂ M : HField) : Prop where
  arcs : Arcs z L R
  pieceL : poissonPieces K (off L) T₁
  pieceR : poissonPieces K (off R) T₂
  harm : HarmonicDist M (off2 L R)
  oddL : inheritsOn (off L) (off2 L R) T₁ M
  oddR : inheritsOn (off R) (off2 L R) T₂ M
  grows : Grows (L.finiteTrace ∪ R.finiteTrace) M

/-- **No singular remainder**: the mean is a Poisson word in every component. -/
def PieceStep : Prop :=
  ∀ (K : ℝ) (z : ℂ) (L R : Curve) (T₁ T₂ M : HField), 8 ≤ K → Fits K z L R T₁ T₂ M → poissonPieces K (off2 L R) M

/-- **The mean is unique** off the arms. Of the arms only the open parts matter. -/
def UniqStep : Prop :=
  ∀ (K : ℝ) (z : ℂ) (L R L' R' : Curve) (T₁ T₂ M M' : HField), Fits K z L R T₁ T₂ M → Fits K z L' R' T₁ T₂ M' →
    off L = off L' → off R = off R' → ∀ φ : HTest, tsupport φ ⊆ off2 L R → M φ = M' φ

/-- **A mean which is known off the arms is known.** Only the point `z` belongs to both removed sets. -/
def FillStep : Prop :=
  ∀ (P : Measure HField) (m : ℂ → ℝ) (z : ℂ) {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] (F₁ : HField → Y₁)
    (F₂ : HField → Y₂) (S₁ : Y₁ → Set ℂ) (S₂ : Y₂ → Set ℂ) (T₁ T₂ M : HField → HField), Mean m → GFF P id m →
    Kern P F₁ S₁ T₁ → Kern P F₂ S₂ T₂ → Kern P (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M →
    (∀ᵐ h ∂P, H ∩ S₁ (F₁ h) ∩ S₂ (F₂ h) ⊆ {z}) →
    (∃ Ω₀ : Set HField, (∀ᵐ h ∂P, h ∈ Ω₀) ∧ ∀ h ∈ Ω₀, ∀ h' ∈ Ω₀, H \ S₁ (F₁ h) = H \ S₁ (F₁ h') →
      H \ S₂ (F₂ h) = H \ S₂ (F₂ h') →
      T₁ h = T₁ h' → T₂ h = T₂ h' → ∀ φ : HTest, tsupport φ ⊆ H \ (S₁ (F₁ h) ∪ S₂ (F₂ h)) → M h φ = M h' φ) →
    ∀ B : Set HField, MeasurableSet B → Known P (readSigma P fun h => (F₁ h, F₂ h)) (M ⁻¹' B)

end IGBlueprint.Lib.N43_5Fin
