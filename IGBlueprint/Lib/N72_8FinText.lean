import IGBlueprint.Lib.N72_0FinText
import IGBlueprint.Lib.N72_5FinDefs

/-!
# Node 72.8: the statement in the wording of the shared main

`Statement` is `n72_8` of `S72Collision` of the shared main. Names of `N72_3FinText` (`banks`, `shape`, `markedLaw`), of `N72_5FinDefs` (`WalkTests`, `Full`, `Passes`) and of
`N72_0FinText` (`Germs`, `sourceLine`, `packedLog`). Written again here, word for word after `S72ConeData`: `Visit`, `Graph`, `exitCode`.

The four clauses have names of their own: `GraphClause`, `KnownClause`, `LocalClause`, `ExitClause`. `LocalClause` and `ExitClause` are the locality of the exits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N72_3Fin (markedWord markedLaw shape banks)
export IGBlueprint.Lib.N72_5Fin (WalkTests Full Passes)
export IGBlueprint.Lib.N72_0Fin (Germs sourceLine packedLog)

/-- Their `ConeProfile.Visit`: the bank of side `s` passes its own point at `t`. -/
def Visit (p : ConeProfile) (T : WalkTests) (x : DiskPair) (s : Side) (B : Curve) (t : ℝ) :=
  ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Passes p T x (s.θ+π) B l r

/-- Their `ConeProfile.Graph`: a simple curve from the source to the opening which follows the walk of its angle at every one
of its points, contacts with the real line included. -/
def Graph (p : ConeProfile) (T : WalkTests) (x : DiskPair) (s : Side) (B : Curve) :=
  B.start = pt 0 ∧ B.finish = pole ∧ B.Simple ∧ ∀ t ∈ Ioo (0 : ℝ) 1, Visit p T x s B t

/-- Their `ConeProfile.exitCode`: the bank in the disk, up to its first exit from `U`. -/
def exitCode (p : ConeProfile) (U : Window) (s : Side) (x : DiskPair) :=
  ((banks p x s).map coneProjection).through (onSphere U)ᶜ

/-- First clause: the banks start as the source rays and follow the walks of their angles. -/
def GraphClause (p : ConeProfile) : Prop :=
  ∀ T : WalkTests, Full (dual p.K) T → ∀ᵐ x ∂markedLaw p,
    Germs p x (banks p x) ∧ ∀ s, Graph p T x s (banks p x s)

/-- Second clause: the field determines the banks. -/
def KnownClause (p : ConeProfile) : Prop := Recovers (markedLaw p) p.signed (banks p)

/-- Third clause: one almost sure set for all windows, on which the exits are local. -/
def LocalClause (p : ConeProfile) : Prop :=
  ∃ G : Set DiskPair, (∀ᵐ x ∂markedLaw p, x ∈ G) ∧
    ∀ (U : Window) (s : Side), ∀ x ∈ G, ∀ y ∈ G,
      restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
        exitCode p U s x = exitCode p U s y

/-- Fourth clause: a measurable map for each window. -/
def ExitClause (p : ConeProfile) : Prop :=
  ∀ (U : Window) (s : Side),
    Recovers (markedLaw p) (fun x => restrictField (U ⊓ dWin) (p.signed x)) (exitCode p U s)

/-- **72.8** in the wording of the shared main. -/
def Statement : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r →
  (∀ T : WalkTests, Full (dual p.K) T → ∀ᵐ x ∂markedLaw p,
    Germs p x (banks p x) ∧ ∀ s, Graph p T x s (banks p x s)) ∧
  Recovers (markedLaw p) p.signed (banks p) ∧
  (∃ G : Set DiskPair, (∀ᵐ x ∂markedLaw p, x ∈ G) ∧
    ∀ (U : Window) (s : Side), ∀ x ∈ G, ∀ y ∈ G,
      restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
        exitCode p U s x = exitCode p U s y) ∧
  ∀ (U : Window) (s : Side),
    Recovers (markedLaw p) (fun x => restrictField (U ⊓ dWin) (p.signed x)) (exitCode p U s)

/-- The statement from its four clauses. -/
theorem statement_of_clauses (h1 : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → GraphClause p)
    (h2 : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → KnownClause p)
    (h3 : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → LocalClause p)
    (h4 : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ExitClause p) : Statement :=
  fun p hp hr => ⟨h1 p hp hr, h2 p hp hr, h3 p hp hr, h4 p hp hr⟩

end IGBlueprint.Lib.N72_8Fin
