import IGBlueprint.S37ResponsesData

/-!
# Node 37.4: the steps

`a` is the first ray, `q` the second one, `h` the field. A *face* is a component of the domain off the first ray. `resp U q C` is the
part of `q` in the face `C`, written as a response: it begins at the opening of the face and is closed if `q` leaves the face.
`Enters U q C`: the ray `q` visits `C`. `arrival a C J` is the law of this part and of the field in `C`, given that `q` visits `C`.

The steps, each a `def … : Prop` which stands alone. In the first group they are almost sure statements for one sample.
* `FaceStep`: the faces of the first ray, their openings and closings, and their order.
* `PassStep`: the second ray runs through the faces in this order, from the opening of each one to its closing.
* `ViewStep`: a face which is not inside the domain has a simply connected window along its two banks.
* `HoleStep`: only finitely many faces before a given one have holes.
* `ChordStep`: in a face inside the domain the part of the second ray is the chordal path of the field.
* `JoinStep`: the parts in all faces determine the geometry of the second ray.
In the second group `J = K a` is the conditional law of the second ray and the field, given the first ray `a`.
* `MeasStep`: the part in a fixed face is a measurable function.
* `FieldStep`: the fields in the faces are independent free fields with harmonic means.
* `LensStep`: the law of the field in a face inside the domain, in the coordinates of its lens.
* `LocalStep`: the part in a face is a function of the field in this face.
* `SealStep`: a face with holes is crossed with positive probability, once it is reached.
* `BankStep`: the boundary graph with inherited data, from the opening of a face.
* `TipStep`: the same from a free stopped tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint

/-! ### Faces and parts -/

/-- `C` is a component of the domain off the ray `a`. -/
def Face (U : Window) (a : Ray) (C : Window) : Prop := IsComp (points U \ Ray.rangeAt U 0 a) (points C)

/-- The ray `q` visits `C`. -/
def Enters (U : Window) (q : Ray) (C : Window) : Prop := (Ray.inFace U q C).Nonempty

/-- There is a last visit to the closed face. -/
def Leaves (U : Window) (q : Ray) (C : Window) : Prop := ∃ t, IsGreatest (Ray.visitTimes U q C) t

/-- The time of the opening. -/
def entry (U : Window) (q : Ray) (C : Window) : Option ℝ :=
  if BddBelow (Ray.visitTimes U q C) then some (sInf (Ray.visitTimes U q C)) else none

/-- Times of visits which exhaust the visit. If the ray does not leave the face, these are the exits from the exhausting windows after the
opening, so they depend on the part of the ray in the face only. -/
def upto (U : Window) (q : Ray) (C : Window) (i : ℕ) : ℝ :=
  if Leaves U q C then sSup (Ray.visitTimes U q C) else
    if BddBelow (Ray.visitTimes U q C) then
      sInf {t | sInf (Ray.visitTimes U q C) ≤ t ∧ Ray.live U q t ∧ Ray.atPoint U 0 q t ∉ points (exhauster U i)}
    else Ray.endTime U q i

/-- **The part of the ray `q` in the face `C`**, as a response. -/
def resp (U : Window) (q : Ray) (C : Window) : Response :=
  ⟨fun i => Ray.betweenCuts U q (entry U q C) (upto U q C i), decide (Leaves U q C)⟩

/-- The part in the face and the field in the face. -/
def seenIn {U : Window} (C : Window) (y : MaxPair U) : Reply C := (resp U y.1 C, restrictField C y.2)

/-- **The law of the part and of the field in the face `C`, given that the ray visits `C`.** -/
def arrival {U : Window} (C : Window) (J : Measure (MaxPair U)) : Measure (Reply C) :=
  (ProbabilityTheory.cond J {y | Enters U y.1 C}).map (seenIn C)

/-- **The second ray runs through the faces in their order.** -/
structure Passes (U : Window) (a q : Ray) (D₀ : Window → SlitFace) : Prop where
  escapes : Ray.escapes U 0 q
  dense : {t | Ray.live U q t} ⊆ closure {t | Ray.live U q t ∧ Ray.atPoint U 0 q t ∈ points U \ Ray.rangeAt U 0 a}
  records : ∀ C, Face U a C → Enters U q C → Ray.recordsFace U q C (resp U q C)
  valid : ∀ C, Face U a C → Enters U q C → (resp U q C).valid U
  ends : ∀ C, Face U a C → Enters U q C → Leaves U q C →
    ∃ v, (D₀ C).closes = some v ∧ ∃ b, (resp U q C).endsAt b ∧ b.finish = pt (Ray.atPoint U 0 a v.1)
  before : ∀ C V, Face U a C → Face U a V → (D₀ V).inOrder (D₀ C) → Enters U q C → Enters U q V ∧ Leaves U q V
  stuck : ∀ C, Face U a C → ¬ Enters U q C → ∃ V, Face U a V ∧ (D₀ V).inOrder (D₀ C) ∧ Enters U q V ∧ ¬ Leaves U q V
  order : ∀ C V, Face U a C → Face U a V → (D₀ C).inOrder (D₀ V) → ∀ s ∈ Ray.inFace U q C, ∀ t ∈ Ray.inFace U q V, s < t

/-! ### Almost sure statements for one sample -/

section Sample

/-- An almost sure property of the first ray, the second ray and the field, for every sample of node 37.4. -/
def AeSample (R : (p : Seed) → (U : Window) → (Fin 2 → ℝ) → Ray → Ray → Fld U → Prop) : Prop :=
  ∀ {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω] (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω), d.valid P m →
    ∀ᵐ x ∂P, R p U d.θ (d.first x) (d.second x) (d.h x)

/-- **The faces of the first ray.** A face without a closing is not inside the domain. -/
def FaceStep : Prop := AeSample fun p U _ a _ _ => (∃ D₀, SlitFace.decomposition p U a D₀) ∧
  ∀ d : SlitFace, d.valid p U a → insideCompactly d.C U → d.closes ≠ none

/-- **The second ray runs through the faces.** -/
def PassStep : Prop := AeSample fun p U _ a q _ => ∀ D₀, SlitFace.decomposition p U a D₀ → Passes U a q D₀

/-- **A window along the banks of a face.** -/
def ViewStep : Prop := AeSample fun p U _ a _ _ => ∀ d : SlitFace, d.valid p U a → ¬ insideCompactly d.C U →
  ∃ v : SlitView, v.followsBanks d U a

/-- **Finitely many faces with holes before a given one.** -/
def HoleStep : Prop := AeSample fun p U _ a _ _ => ∀ D₀, SlitFace.decomposition p U a D₀ → ∀ C, Face U a C →
  {V | Face U a V ∧ (D₀ V).inOrder (D₀ C) ∧ ¬ insideCompactly V U}.Finite

/-- **The chordal graph in a face inside the domain.** The ray crosses this face, and its part there is the path of the field. -/
def ChordStep : Prop := AeSample fun p U θ a q h => ∀ d : SlitFace, d.valid p U a → insideCompactly d.C U →
  Enters U q d.C → ∀ (s : ℝ × ℝ) (l : Lens), d.closes = some s → d.sealed p U a s l →
    (resp U q d.C).endsAt ((graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) (restrictField d.C h))).map (l.chartAt 0))

/-- **The parts determine the ray.** One set of good samples for each first ray. -/
def JoinStep : Prop := ∃ E : (p : Seed) → (U : Window) → Ray → Set Ray,
  (AeSample fun p U _ a q _ => q ∈ E p U a) ∧ ∀ p U a, ∀ q ∈ E p U a, ∀ q' ∈ E p U a,
    (∀ C, Face U a C → (Enters U q C ↔ Enters U q' C)) → (∀ C, Face U a C → Enters U q C → resp U q C = resp U q' C) →
      Ray.geometry U 0 q = Ray.geometry U 0 q'

end Sample

/-! ### Statements on the conditional law -/

section Law

/-- A property of the conditional law of the second ray and the field, given the first ray, for almost every first ray. -/
def AeLaw (R : (p : Seed) → (U : Window) → (Fin 2 → ℝ) → Ray → Measure (MaxPair U) → Prop) : Prop :=
  ∀ {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω] (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω), d.valid P m →
    ∀ K : Ray → Measure (MaxPair U), Given P d.first (fun x => (d.second x, d.h x)) K →
      ∀ᵐ a ∂P.map d.first, R p U d.θ a (K a)

/-- `M` is the harmonic mean of the field in `C`. -/
def MeanIn {U : Window} (C : Window) (J : Measure (MaxPair U)) (M : Fld C) : Prop :=
  HarmonicDist M (points C) ∧ J.map (fun y => restrictField C y.2) = gffLaw C (hvalue M)

/-- **The fields in the faces.** -/
def FieldStep : Prop := AeLaw fun _ U _ a J => (∀ C, Face U a C → ∃ M : Fld C, MeanIn C J M) ∧
  ∀ (n : ℕ) (C : Fin n → Window), Function.Injective C → (∀ i, Face U a (C i)) → iIndepFun (fun i (y : MaxPair U) => restrictField (C i) y.2) J

/-- **The part in a fixed face is measurable.** -/
def MeasStep : Prop := AeLaw fun _ U _ a J => ∀ C, Face U a C →
  AEMeasurable (fun y : MaxPair U => resp U y.1 C) J ∧ NullMeasurableSet {y : MaxPair U | Enters U y.1 C} J

/-- **The field in a face inside the domain.** -/
def LensStep : Prop := AeLaw fun p U θ a J => ∀ d : SlitFace, d.valid p U a → insideCompactly d.C U →
  ∀ (s : ℝ × ℝ) (l : Lens), d.closes = some s → d.sealed p U a s l →
    HasLawOn (J.map fun y => restrictField d.C y.2) (l.field p (θ 1)) ((coneWord p ((θ 1 - θ 0) * p.σ)).field p.q)

/-- **The part in a face is a function of the field in this face.** -/
def LocalStep : Prop := AeLaw fun _ U _ a J => ∀ C, Face U a C → ∃ G : Fld C → Response, Measurable G ∧
  ∀ᵐ y ∂J, Enters U y.1 C → resp U y.1 C = G (restrictField C y.2)

/-- **A face with holes is crossed with positive probability.** -/
def SealStep : Prop := AeLaw fun p U _ a J => ∀ d : SlitFace, d.valid p U a → ¬ insideCompactly d.C U → d.closes ≠ none →
  J {y | Enters U y.1 d.C} ≠ 0 → J {y | Enters U y.1 d.C ∧ Leaves U y.1 d.C} ≠ 0

/-- **The boundary graph with inherited data from the opening of a face.** -/
def BankStep : Prop := AeLaw fun p U θ a J => ∀ d : SlitFace, d.valid p U a → ¬ insideCompactly d.C U →
  J {y | Enters U y.1 d.C} ≠ 0 → ∀ M : Fld d.C, MeanIn d.C J M → ∀ v : SlitView, v.followsBanks d U a →
    v.inherited d.C p (θ 1) ((p.r - (θ 1 - θ 0) * p.σ) / lam p.q - 2) ((θ 1 - θ 0) * p.σ / lam p.q - 2)
      (Curve.const (v.f (pt 0))) M (arrival d.C J)

/-- **The boundary graph from a free stopped tip.** -/
def TipStep : Prop := AeLaw fun p U θ a J => ∀ d : SlitFace, d.valid p U a → ¬ insideCompactly d.C U →
  J {y | Enters U y.1 d.C} ≠ 0 → allFreeTips p (θ 1) (arrival d.C J)

end Law

end IGBlueprint.Lib.N37_4Fin
