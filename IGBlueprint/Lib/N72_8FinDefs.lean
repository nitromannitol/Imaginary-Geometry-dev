import IGBlueprint.Lib.N72_8FinSta
import IGBlueprint.Lib.N72_7FinOldA
import IGBlueprint.Lib.N59_1FinDefs

/-!
# Node 72.8: the parts

`Seen p T x s X t`: near its time `t` the curve `X` follows a clear walk of the angle of the side `s`. The parts, each a `def … : Prop` which stands alone:
* `GoStep`: two curves which are seen at all inner times, in two samples whose fields agree in `U`, go on together at each common start which ends in `U`.
For `c < avoid K`:
* `StartStep`: each bank begins with an arc of its source ray.
* `SeamStep`: each bank is seen where it joins the old side.
* `InnerStep`: each bank is seen before it joins the old side.
* `MirStep`: walks of the reflected pair are walks of the pair, and clear walks are clear walks.
`SeamStep` and `InnerStep` are asked at the increasing collision only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T reflected reverseDriver)
open IGBlueprint.Lib.N72_5Fin (Reflects)
open IGBlueprint.Lib.N72_6Fin (Clear)
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N59_1Fin (Ahead)

/-- Near its time `t` the curve `X` follows a clear walk of the angle of the side `s`. This is `Visit` with `Clear`. -/
def Seen (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Clear p S x (s.θ+π) X l r

/-- A chord which is seen at all its inner times. -/
structure Held (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (X : Curve) : Prop where
  simple : X.Simple
  half : halfChord X
  seen : ∀ t ∈ Ioo (0 : ℝ) 1, Seen p S x s X t

/-- **The banks are seen at all inner times.** -/
def AllSeen (p : ConeProfile) : Prop := ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p, ∀ s, Held p S x s (banks p x s)

/-- **Two curves which are seen go on together**, in two samples whose fields agree in `U`, for the right tests `S` and off a null set of samples. -/
def GoStep : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ∃ S : WalkTests, Full (dual p.K) S ∧ ∃ A : Set DiskPair, (∀ᵐ x ∂markedLaw p, x ∈ A) ∧
  ∀ x ∈ A, ∀ y ∈ A, ∀ (s : Side) (X Y : Curve), Held p S x s X → Held p S y s Y →
    ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, X.part 0 t = Y.part 0 v → coneProjection (X.run t) ∈ onSphere U → Ahead X Y t v

/-- **Each bank begins with an arc of its source ray**, for `c < avoid K`. -/
def StartStep : Prop := ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, Starts p x (banks p x)

/-- **Each bank is seen where it joins the old side**: at the foot on the right, at the start of the lap on the left. -/
def SeamStep : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x s).run t = seam d s → Seen p S x s (banks p x s) t

/-- **Each bank is seen before it joins the old side.** -/
def InnerStep : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
    ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, Seen p S x s (banks p x s) t

/-- **Walks of the reflected pair are walks of the pair**, clear walks and those of the text (not random). -/
def MirStep : Prop := ∀ p, Fit p → Fit (reflected p) → ∀ S : WalkTests, Full (dual p.K) S → ∃ S' : WalkTests, Full (dual p.K) S' ∧
  ∀ (x : DiskPair) (g : DiskField), Reflects p x g → ∀ (s : Side) (X : Curve), X.Simple → halfChord X → ∀ l ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo l 1,
    (Clear (reflected p) S' (reverseDriver p x.1, g) (s.opp.θ+π) (X.map mirror) l r → Clear p S x (s.θ+π) X l r) ∧
      (Passes (reflected p) S' (reverseDriver p x.1, g) (s.opp.θ+π) (X.map mirror) l r → Passes p S x (s.θ+π) X l r)

/-- **`ClearAt` of 72.6** from the seen banks. -/
theorem clearAt_of {p : ConeProfile} (h : AllSeen p) : N72_6Fin.ClearAt p := fun S hS => by
  filter_upwards [h S hS] with x hx s
  exact ⟨∅, countable_empty, fun t ht _ => (hx s).seen t ht⟩

/-- A clear walk is a walk. -/
theorem passes_of {p : ConeProfile} {S : WalkTests} {x : DiskPair} {θ : ℝ} {X : Curve} {l r : ℝ} (h : Clear p S x θ X l r) : Passes p S x θ X l r := by
  obtain ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, -, q⟩ := h
  exact ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, q⟩

/-- **The first clause of 72.8** from the seen banks and the germs. -/
theorem graph_of {p : ConeProfile} (h : AllSeen p) (hG : ∀ᵐ x ∂markedLaw p, Germs p x (banks p x)) : GraphClause p := fun S hS => by
  filter_upwards [h S hS, hG] with x hx hg
  exact ⟨hg, fun s => ⟨(hx s).half.1, (hx s).half.2.1, (hx s).simple, fun t ht => by
    obtain ⟨l, hl, r, hr, h1⟩ := (hx s).seen t ht
    exact ⟨l, hl, r, hr, passes_of h1⟩⟩⟩

end IGBlueprint.Lib.N72_8Fin
