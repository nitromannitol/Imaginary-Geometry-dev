import IGBlueprint.S32WallsData
import IGBlueprint.Lib.N32_1FinDen
import IGBlueprint.Lib.N32_2FinDefs
import IGBlueprint.Lib.N2_3Patch

/-!
# Node 32.3: definitions and steps

`e`, `e'` are the rays of the angles `±π/2` from the seeds `S`, `Full e e' S c T` (node 32.2) is the contour through these seeds
and `Lf`, `Rt` (node 32.1) are the open regions on the two sides of the pair of rays from `v`.

The steps, each a `def … : Prop`.
* Deterministic: `SideStep` (the two sides of the contour at a seed), `PastStep` (the past curve determines both rays),
  `CodeStep` (the order of the seeds on one side determines the curve on that side), `ConfineStep` (the rays from the seeds of
  one side stay on that side).
* Measure theory: `MeasStep` (the sides are measurable functions of the contour).
* Conditional Gaussian laws, no rays: `SplitStep` (an event which is read from a larger record, and depends on one side only, is
  known from the smaller record and the field on that side), `HalfStep` (the law of the field on the other side).
* `KernelStep`: the marked kernel of node 30.5 for the two rays from `z` and finitely many other rays, in the normalization
  of the frozen statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open LQGMetric (ZBAdmissible)

section Det

/-- **The two sides of the contour at a seed.** -/
def SideStep : Prop := ∀ k e e' S, World k e e' S → dyadicSeeds ⊤ ⊆ S → ∀ c T, Full e e' S c T → ∀ v ∈ S, ∀ d,
  Alt (e v) (e' v) d → points (c.openSide v .left) = Lf e e' d v ∧ points (c.openSide v .right) = Rt e e' d v ∧
    c.commonBoundary v (cv e v) (cv e' v) ∧ Lf e e' d v ∪ Rt e e' d v = (tr (pth e v) v ∪ tr (pth e' v) v)ᶜ ∧
    Disjoint (Lf e e' d v) (Rt e e' d v)

/-- **The past curve determines both rays.** -/
def PastStep : Prop := ∀ k e e' e₁ e₁' S, World k e e' S → World k e₁ e₁' S → dyadicSeeds ⊤ ⊆ S →
  ∀ c T c₁ T₁, Full e e' S c T → Full e₁ e₁' S c₁ T₁ → ∀ v ∈ S, c.side v .left = c₁.side v .left →
    e v = e₁ v ∧ e' v = e₁' v

/-- The seeds `u`, `w` are on the side `s` of `v`, and `u` is before `w`. -/
def On (e : ℂ → PlaneRay) (v : ℂ) (s : Side) (u w : ℂ) : Prop :=
  s.select (Lt e u w ∧ Lt e w v) (Lt e v u ∧ Lt e u w)

/-- **The order of the seeds on one side determines the curve on that side.** -/
def CodeStep : Prop := ∀ k e e' e₁ e₁' S, World k e e' S → World k e₁ e₁' S → dyadicSeeds ⊤ ⊆ S →
  ∀ c T c₁ T₁, Full e e' S c T → Full e₁ e₁' S c₁ T₁ → ∀ v ∈ S, ∀ s : Side,
    (∀ u ∈ dyadicSeeds ⊤, ∀ w ∈ dyadicSeeds ⊤, On e v s u w ↔ On e₁ v s u w) → c.side v s = c₁.side v s

/-- **The rays from the seeds of one side stay on that side.** -/
def ConfineStep : Prop := ∀ k e e' S, World k e e' S → ∀ v ∈ S, ∀ d, Alt (e v) (e' v) d → ∀ u ∈ S,
  (Lt e u v → tr (pth e u) u ⊆ closure (Lf e e' d v)) ∧ (Lt e v u → tr (pth e u) u ⊆ closure (Rt e e' d v))

end Det

section Meas

/-- **The sides are measurable functions of the contour.** -/
def MeasStep : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Contour) (z : ℂ), AEMeasurable c P →
  (∀ᵐ x ∂P, (c x).atArea ∧ (c x).atMark z) → ∀ s : Side,
    AEMeasurable (fun x => (c x).side z s) P ∧ AEMeasurable (fun x => (c x).openSide z s) P

/-- The record and the field on a window. -/
def Seen {Ω X : Type} (Z : Ω → X) (A : Ω → Window) (H : Ω → PlaneField) (x : Ω) : X × Patch :=
  (Z x, (⟨A x, restrictField (A x) (H x)⟩ : Patch))

/-- Given the record `Z` the field `H` is a Gaussian field on the open set `O` with the mean `M`. -/
structure Ker {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (Z : Ω → X) (H M : Ω → PlaneField)
    (O : Ω → Window) : Prop where
  mean : Recovers P Z M
  dom : Recovers P Z O
  adm : ∀ᵐ x ∂P, ZBAdmissible (O x)
  law : GreenGiven P (readSigma P Z) H M fun x => points (O x)

/-- The open set `O` has the two parts `A`, `B`. -/
def Parts (O A B : Window) : Prop := points O = points A ∪ points B ∧ Disjoint (points A) (points B)

/-- **An event which is read from a larger record `Q` and depends on the side `A` only.** The event is a function of the record
`Z` and the field `H`. On the event `E₀`, which is known from
the record `Z`, the additional observations are in the side `A`. -/
def SplitStep : Prop := ∀ {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (P : Measure Ω)
  [IsProbabilityMeasure P] (Z : Ω → X) (Q : Ω → Y) (H M N : Ω → PlaneField) (O V A B : Ω → Window) (E E₀ : Set Ω),
  AEMeasurable H P → Recovers P Q Z → Recovers P Z A → Recovers P Z B → Ker P Z H M O → Ker P Q H N V →
  (∀ᵐ x ∂P, Parts (O x) (A x) (B x)) → Known P (readSigma P Q) E →
  Known P (readSigma P fun x => (Z x, H x)) E → Known P (readSigma P Z) E₀ → (∀ᵐ x ∂P, x ∈ E → x ∈ E₀) →
  (∀ᵐ x ∂P, x ∈ E₀ → points (B x) ⊆ points (V x) ∧ points (V x) ⊆ points (O x)) →
    Known P (readSigma P (Seen Z A H)) E

/-- **The law of the field on the other side.** -/
def HalfStep : Prop := ∀ {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
  (Z : Ω → X) (H M : Ω → PlaneField) (O A B : Ω → Window), AEMeasurable H P → Recovers P Z A → Recovers P Z B →
  Ker P Z H M O → (∀ᵐ x ∂P, Parts (O x) (A x) (B x)) → ∀ φ : PlaneTest, ∀ᵐ x ∂P, tsupport φ ⊆ points (B x) →
    condExp (readSigma P (Seen Z A H)) P (fun y => cis ((H y - M y) φ)) x = charGaussian 0 (greenCov (points (B x)) φ φ)

end Meas

section Kernel

/-- The complement of the two rays from `z` and of the rays of the first angle from the points `w i`. -/
def off {n : ℕ} (e e' : ℂ → PlaneRay) (z : ℂ) (w : Fin n → ℂ) : Window :=
  win ((tr (pth e z) z ∪ tr (pth e' z) z) ∪ ⋃ i, tr (pth e (w i)) (w i))ᶜ

/-- The two rays, grounded by the first one. -/
def recd (L R : PlaneField → Ray) (h : PlaneField) : Ray × Ray := ((L h).ground, (L h).companion (R h))

def gfld (k : ℝ) (L : PlaneField → Ray) (h : PlaneField) : PlaneField := (L h).groundField (.flow k 0 0) h

/-- The variable `G` is determined, outside a null set, by a standard variable which is read from the record `Q`. The values of
`G` need no measurable structure. -/
def Reads {Ω Y B : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω) (Q : Ω → Y) (G : Ω → B) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (g : Ω → S) (D : Set Ω), Recovers P Q g ∧
    (∀ᵐ x ∂P, x ∈ D) ∧ ∀ x ∈ D, ∀ y ∈ D, g x = g y → G x = G y

/-- **The marked kernel** for the two rays from `z` and finitely many other rays. The record determines the rays. -/
def KernelStep : Prop := ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
  ∀ (z : ℂ) (L R : PlaneField → Ray), ordinarySample (plaw (sd k)) (.plane (period k)) k z (π / 2) id L →
    ordinarySample (plaw (sd k)) (.plane (period k)) k z (-π / 2) id R →
    AEMeasurable (gfld k L) (plaw (sd k)) ∧
    Reads (plaw (sd k)) (recd L R) (fun h => (rays F (π / 2) h z, rays F (-π / 2) h z)) ∧
    ∀ (n : ℕ) (w : Fin n → ℂ), ∃ (Y : Type) (_ : MeasurableSpace Y) (Q : PlaneField → Y) (N : PlaneField → PlaneField),
      Recovers (plaw (sd k)) Q (recd L R) ∧ (n = 0 → Recovers (plaw (sd k)) (recd L R) Q) ∧
      Reads (plaw (sd k)) Q (fun h i => rays F (π / 2) h (w i)) ∧
      Ker (plaw (sd k)) Q (gfld k L) N (fun h => off (rays F (π / 2) h) (rays F (-π / 2) h) z w) ∧
      ∀ᵐ h ∂plaw (sd k), HarmonicDist (N h) (points (off (rays F (π / 2) h) (rays F (-π / 2) h) z w))

end Kernel

end IGBlueprint.Lib.N32_3Fin
