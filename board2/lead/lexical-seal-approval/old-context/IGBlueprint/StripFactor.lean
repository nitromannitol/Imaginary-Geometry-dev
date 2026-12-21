import IGBlueprint.Labels

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! B_X(dS) B_S(dY) L_{X,a,S,Y}(db,dc). The first kernel has
no argument a. The second has no X, a or b. The third acts on
the missing parts in their physical coordinates. -/

abbrev Output := Walks × Curve
abbrev Remainders := WalkEnds × Ends

def Profile.forward (p : Profile) (k : ℝ) (x : Curve) : Measure Output :=
  joint (p.K k x) (p.redraw k ∘ shields)

structure Factors where
  first : Curve → Measure Walks
  second : Walks → Measure Curve
  outer : Curve → Ends → Output → Measure Remainders
  typical : Curve → Ends → Set Output

namespace Factors

def finite (F : Factors) :=
  Measurable F.first ∧ Measurable F.second ∧
  Measurable (fun t : Curve × Ends × Output => F.outer t.1 t.2.1 t.2.2) ∧
  (∀ X, IsFiniteMeasure (F.first X)) ∧ (∀ S, IsFiniteMeasure (F.second S)) ∧
  (∀ X a z, IsFiniteMeasure (F.outer X a z))

def reference (F : Factors) (X : Curve) := joint (F.first X) F.second

def total (F : Factors) (X : Curve) (a : Ends) := joint (F.reference X) (F.outer X a)

end Factors

namespace Copy

variable {A : Scheme}

def observe (C : Copy A) (p : Profile) (L D : ℝ) (z : Output) :=
  ((z.1.record (C.wCut p L D), C.middle L D true z.2),
   (z.1.ends (C.wCut p L D), C.missing L D true z.2))

def projected (C : Copy A) (p : Profile) (k L D : ℝ) (x : Curve) :=
  ((p.forward k x).restrict
    (C.wTest p L D ×ˢ C.mTest L D true false)).map (C.observe p L D)

def split (C : Copy A) (p : Profile) (k L D M : ℝ) (F : Factors) : Prop :=
  C.measurable p L D ∧ F.finite ∧
  ∀ x ∈ C.mTest L D false false,
    let X := C.middle L D false x
    let a := C.missing L D false x
    C.projected p k L D x = F.total X a ∧
    IsFiniteMeasure (F.reference X) ∧
    (∀ᵐ z ∂F.reference X, z ∈ F.typical X a) ∧
    ∀ z ∈ F.typical X a, (F.outer X a z).real univ ≤ M ∧
      (x ∈ C.mTest L D false true → 1/M ≤ (F.outer X a z).real univ)

def matchEnds (C : Copy A) (p : Profile) (L D R : ℝ) (z t : Output) :=
  ∀ e, let u := C.shieldHeight L D e - R
       let Z := e.near u
       z.1.agree Z t.1 ∧
       z.1.uninterrupted p e u ∧ t.1.uninterrupted p e u ∧
       OrderedMatch (e.near (C.height L D true e - R)) z.2 t.2

def locality (C : Copy A) (p : Profile) (L D R ε : ℝ) (F : Factors) :=
  ∀ x ∈ C.mTest L D false false,
    let X := C.middle L D false x
    let a := C.missing L D false x
    ∀ z ∈ F.typical X a, ∀ t ∈ F.typical X a, C.matchEnds p L D R z t →
      tv (F.outer X a z) (F.outer X a t) < ε

/-- The first estimate concerns conditioning the restricted law.
In the second the shields are fixed, including at singular inputs.
No uniform bound on that last derivative is required. -/
def compare (C : Copy A) (p : Profile) (k L D M : ℝ) :=
  ∀ out, let broad := C.mTest L D out false
         let recd := C.middle L D out
         let μ := (p.Q k).restrict broad
         Conditional μ recd id (fun _ ν => 1/M ≤ ν.real (C.mTest L D out true)) ∧
         ∀ w ∈ C.wTest p L D,
           ((p.redraw k (shields w)).restrict broad).map recd ≪ μ.map recd

end Copy

/-- Uniform over the lengths of the unobserved ends and of the whole
central record. The mark separation and agreement length can both grow. -/
def Factorization (A : Scheme) (p : Profile) (k L : ℝ) :=
  ∃ (M D₀ : ℝ) (F : Copy A → ℝ → Factors), 0 < M ∧ 40*L < D₀ ∧
    (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
      C.split p k L D M (F C D) ∧ C.compare p k L D M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 40*L < R ∧ ∀ C : Copy A, C.compatible →
      ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) → C.locality p L D R ε (F C D)

end IGBlueprint
