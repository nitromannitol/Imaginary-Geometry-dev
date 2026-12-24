import IGBlueprint.Lib.N79_1RulMovPts
import IGBlueprint.Lib.N79_1SndLift
import IGBlueprint.Lib.N79_1SndGraphBack

/-!
# Node 79.1, line 2 of a grown cut: the parts of the route through the disks

`J` is grown from `I` along `A`. `B`, `C` are the lines 1 of `I` and `J`, both landed, and `C` is the rest of `B`, read by the closed map `Φc` (`Rest`). By `MoveStep`,
line 2 of `I` is in each disk between `B` and `B + 2πi` the chord of the field read there, and the same holds in `J`. The disks of `J` are disks of `I`
(`DiskStep`, from `SideStep`), the two chords in such a disk agree (`ChordStep`), and the conditional law given `B` is the one given `J` and `C` (`TowerStep`).
Then `PassStep` says that line 2 of `J` is the rest of line 2 of `I`. The assembly is in `N79_1DlvTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dlv

open IGBlueprint N79_1Rul
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Root79Transport (Good)

/-- The closed reading map on the sphere. -/
def read (Φc : ℂ → ℂ) : SphereMap := fun q => pt (Φc (value q))

/-- `C` is the rest of `B`, seen in `J`. Both are landed lines 1. -/
structure Rest (I J : AnnularCut) (A B C : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ) : Prop where
  grown : Grown I J A T Φ
  closes : Closes I J Φ Φc
  pre : A.Prefix B
  rest : ∃ T₀ ∈ Ico (0 : ℝ) 1, B.part T₀ 1 = C.map (read Φc)
  ordI : ∃ G, I.ordered (B, G)
  ordJ : ∃ G, J.ordered (C, G)
  traceI : B.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge
  traceJ : C.trace ⊆ J.strip ∪ J.base ∪ J.oneEdge

/-- A disk of `J`, seen in `I`. -/
def image (Φc : ℂ → ℂ) (D : Chamber) : Chamber := ⟨read Φc '' D.U, read Φc D.enter, read Φc D.leave⟩

/-- Deterministic: `Φ` keeps the two sides of line 1. -/
def SideStep : Prop := ∀ (I J : AnnularCut) (A B C : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Rest I J A B C T Φ Φc →
  ∀ w ∈ J.openStrip, w ∈ (J.extendedLine C).above ↔ Φ w ∈ (I.extendedLine B).above

/-- Deterministic: a disk of `J` is a disk of `I`, of the same kind, and its chart, read in `I`, is a chart. -/
def DiskStep : Prop := ∀ (I J : AnnularCut) (A B C : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Rest I J A B C T Φ Φc →
  ∀ D ∈ J.disks C true, image Φc D ∈ I.disks B true ∧ pole ∉ closure D.U ∧
    StripChart (read Φc ∘ D.chart) (image Φc D).U (image Φc D).enter (image Φc D).leave ∧
    (D ∈ complete J C true → image Φc D ∈ complete I B true) ∧ (IsLast J C true D → IsLast I B true (image Φc D))

/-- The chords of one field in a disk of `J` and in its image agree. `κ` is any law of the field for which the two readings have the laws of words of the rule. -/
def ChordStep : Prop := ∀ (p : PairParameters), p.good → ∀ (I J : AnnularCut) (A B C : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), I.outer.matched p →
  Rest I J A B C T Φ Φc → B.finish ∈ I.receive false → C.finish ∈ J.receive false →
  ∀ D, D ∈ complete J C true ∨ IsLast J C true D → pole ∉ closure D.U → D.enter ∉ J.oneEdge →
    image Φc D ∈ complete I B true ∨ IsLast I B true (image Φc D) →
    StripChart (read Φc ∘ D.chart) (image Φc D).U (image Φc D).enter (image Φc D).leave →
    ∀ κ : Measure (Fld I.window), IsProbabilityMeasure κ → ∀ (a a' : ℂ → ℝ) (w w' : Word),
      Lift H (localCoord D.chart) a → Lift H (localCoord (image Φc D).chart) a' →
      rightWord p J C true D w → rightWord p I B true (image Φc D) w' →
      HasLawOn κ (fun h => readDisk p J true D a (restrictField J.window h)) (w.field p.q) →
      HasLawOn κ (readDisk p I true (image Φc D) a') (w'.field p.q) →
        ∀ᵐ h ∂κ, N79_1RulMov.chordIn p I true (image Φc D) a' w' h =
          (N79_1RulMov.chordIn p J true D a w (restrictField J.window h)).map (read Φc)

/-- Line 1 of `I` in the law of `onHeld`. -/
def lineLaw (p : PairParameters) (I : AnnularCut) : Measure Curve := (onHeld p I true).map fun h => held true (I.experiment p h)

/-- Measure theory: the law of the field given line 1 of `I` is, for almost every grown cut `J`, the law given `J` and line 1 of `J`. So an event which has probability
one given a typical line 1 of `I` happens almost surely given `J`. `N` carries all that is known almost surely given `J`. -/
def TowerStep : Prop := ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
    ∀ K₁, Version p I true K₁ → ∀ X₁ : Curve → Prop, (∀ᵐ B ∂lineLaw p I, X₁ B) →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        ∀ K₂, Version p J true K₂ → ∀ X₂ : Curve → Prop, (∀ᵐ C ∂lineLaw p J, X₂ C) →
        ∀ N E : Set (Fld I.window), (∀ᵐ h ∂K J, h ∈ N) → NullMeasurableSet E (K J) →
          (∀ B C, X₁ B → X₂ C → IsProbabilityMeasure (K₁ B) → HasLawOn (K₁ B) (restrictField J.window) (K₂ C) →
            (∀ᵐ h ∂K₁ B, h ∈ N ∧ (I.experiment p h).1 = B ∧ (J.experiment p (restrictField J.window h)).1 = C ∧
              B.finish ∈ I.receive false ∧ C.finish ∈ J.receive false) → ∀ᵐ h ∂K₁ B, h ∈ E) →
          ∀ᵐ h ∂K J, (I.experiment p h).1.finish ∈ I.receive false →
            (J.experiment p (restrictField J.window h)).1.finish ∈ J.receive false → h ∈ E

end IGBlueprint.Lib.N79_1Dlv
