import IGBlueprint.S72ConeData
import IGBlueprint.S47RadialData
import IGBlueprint.Lib.N47_2FinDefs

/-!
# Node 72.2: the corrected statement and the steps

`markedWord`, `markedLaw`, `fusionTime`, `valid`, and the text `Stm72_2` of `Lib/N72_2Rep.lean`. `jointGraph`, `originalPieces` and
`drawn` are the ones of the shared main (`N47_2FinDefs`).

The steps (each a `def … : Prop` which stands alone).
* `LifeStep`, `FuseStep`, `SpanStep`: the radial path of the marked word.
* `FollowStep`: the comparison with a chord in a completed field, up to the exit of a window. This is `valid` and `Framed`.
* `ChordStep`: a chord of a legal word has bands, pieces and component graphs at a dense set of cuts.
* `FreshStep`: the same, away from the tip, at each cut whose tip is an interior point and a first visit (deterministic).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin

export IGBlueprint.ConeProfile (markedWord markedLaw fusionTime circleMark sideSum Before)
export IGBlueprint.ConeComparison (valid Framed Described offTip Compared)
export IGBlueprint (ChordTests FullChord)

export IGBlueprint (jointGraph originalPieces exposedArc)
export IGBlueprint.RoundCell (drawn)
export IGBlueprint.Lib.N47_2Fin (Open42_2 Whole)

/-! ### The definitions of the shared main -/

section Rep

/-- **72.2, corrected** (the text of `Lib/N72_2Rep.lean`). -/
def Stm72_2 : Prop :=
  ∀ p : ConeProfile, p.good → -2 < p.c → ∀ T : ChordTests, FullChord p.K T →
    ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ x ∂markedLaw p, Before p T z x

end Rep

/-! ### Step 1: the radial path of the marked word -/

/-- **Life and limit** (35.2). -/
def LifeStep : Prop := ∀ p : ConeProfile, p.good → -2 < p.c →
  ∀ᵐ x ∂markedLaw p, Whole x.1 ∧ (p.c < avoid p.K → fusionTime p x.1 < ⊤)

/-- **No full fusion from `K/2-2` on.** -/
def FuseStep : Prop := ∀ p : ConeProfile, p.good → avoid p.K ≤ p.c →
  ∀ᵐ x ∂markedLaw p, ∀ t, ¬x.1.allFused (markedWord p) t

/-- **The two marks at the opening span an untouched interval before the full fusion.** -/
def SpanStep : Prop := ∀ p : ConeProfile, p.good → -2 < p.c →
  ∀ᵐ x ∂markedLaw p, ∀ t, x.1.beforeFusion (markedWord p) t → x.1.untouched (markedWord p) t

/-! ### Step 2: the comparison with a chord -/

/-- A pole, a window, the chart of the pole, the word in this chart, and the completed field. All this is fixed before the sample. -/
structure Frame where
  e : ℝ
  O : Region
  overlap : Window
  chart : SphereMap
  θ : ℂ → ℝ
  word : Word
  field : DiskField → HField

/-- What is asked of a frame. -/
structure Frame.Good (d : Frame) (p : ConeProfile) : Prop where
  mem : d.e ∈ Ioo (0 : ℝ) fullTurn
  mark : ¬circleMark p d.e
  chart : ChordChart d.chart disc (pt 1) (cpt d.e)
  cont : ContinuousOn d.chart (closure half)
  inj : InjOn d.chart (closure half)
  isOpen : IsOpen d.O
  zero : pt 0 ∉ d.O
  inter : onSphere d.overlap = d.O ∩ disc
  sub : points d.overlap ⊆ points dWin
  window : let F := InverseOn d.chart (closure half)
    let V := closure half ∩ d.chart ⁻¹' (d.O ∩ closure disc)
    BijOn d.chart V (d.O ∩ closure disc) ∧ ContinuousOn F (d.O ∩ closure disc) ∧ MapsTo F (onSphere d.overlap) half
  hol : let F := InverseOn d.chart (closure half)
    DifferentiableOn ℂ (localCoord F) (points d.overlap) ∧ InjOn (localCoord F) (points d.overlap) ∧
      Lift (points d.overlap) (localCoord F) d.θ
  start : Tendsto d.θ (𝓝[points d.overlap] 1) (𝓝 (3*π/2))
  legal : d.word.legal
  marks : ∀ s : Side, ∀ y ∈ s.ray, ∀ a ∈ Ioo (0 : ℝ) fullTurn, d.chart (realPt y) = cpt a →
    (y ∈ d.word.sites s ↔ circleMark p a) ∧ (¬circleMark p a → d.word.cum s |y| = sideSum p s a)
  read : ∃ ω : ℂ → ℝ, ContinuousOn ω (points d.overlap) ∧ (∀ z ∈ points d.overlap, ArgOf (ω z) z) ∧
    Tendsto ω (𝓝[points d.overlap] 1) (𝓝 0) ∧
    ∀ h : DiskField, coordField d.overlap (localCoord (InverseOn d.chart (closure half))) d.θ (chi p.K) (d.field h) =
      restrictField d.overlap h + regular d.overlap (fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖)
  meas : AEMeasurable (fun x : DiskPair => d.field x.2) (markedLaw p)
  law : (markedLaw p).map (fun x : DiskPair => d.field x.2) ≪ d.word.field p.K

/-- The chord of the frame. -/
def Frame.path (d : Frame) (K : ℝ) (h : DiskField) : Curve := jointGraph ((K,d.word),d.field h)

/-- **Every prefix with an untouched original point is, in the chart of a pole of a countable list, a prefix of the chord of a legal
word.** The field of the chord is the given one on a window about the prefix; the window contains the filled prefix. -/
def FollowStep : Prop := ∀ p : ConeProfile, p.good → -2 < p.c → ∃ E : Set Frame, E.Countable ∧ (∀ d ∈ E, d.Good p) ∧
  ∀ᵐ x ∂markedLaw p, ∀ t, x.1.untouched (markedWord p) t → ∃ d ∈ E, (x.1.arc t).trace ⊆ d.O ∧
    planarFill (x.1.arc t).trace ∩ disc ⊆ d.O ∧
    cis d.e ∈ closure (x.1.dom t) \ x.1.trace t ∧
    ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = ((d.path p.K x.2).part 0 τ).map d.chart

/-! ### Step 3: the chord -/

/-- The conclusions of 47.2 for one curve `X` in the half-plane with banks `Z`, read in the disk frame at `i`. -/
def Shown (K : ℝ) (w : Word) (g : HField) (z : ℕ → ℂ) (X : Curve) (Z : BankPair) (S : Set Chamber) :=
  let Y := X.map (roundIn Complex.I)
  let A := Z.projected (roundIn Complex.I)
  Z.ordered X ∧ A.bandLaw K Y ∧ originalPieces K w Complex.I z g Y ∧
    ∀ C ∈ A.disks ∩ S, ∃ d : RoundCell, d.valid K w Complex.I A C ∧ drawn d K Complex.I C Y g

/-- **42.2 at the target `∞` for all legal words**, with any root of `connectorTo` (the text of 42.2 asks for `branching` at a root
`x ≠ 0`). -/
def Open42_2L : Prop := ∀ (K : ℝ) (w : Word) (U : Region) (a y : Sph) (f : SphereMap) (x : ℝ) (u : BoundaryPlan), 4 < K → w.legal →
  StripChart f U a y → u.strict → N47_2Fin.tipComparison K w pole x u f

/-- **Bands, pieces and graphs of a chord at a dense set of cuts** (from 42.2). -/
def ChordStep : Prop := Open42_2L → ∀ (K : ℝ) (w : Word) (z : ℕ → ℂ), 4 < K → w.legal → denseList hWin z →
  ∀ᵐ g ∂w.field K, let X := jointGraph ((K,w),g)
    X.start = pt 0 ∧ X.trace ⊆ closure half ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ τ ∈ Ioo a b, X.firstTime {X.run τ} = τ ∧
      ∃ Z : BankPair, Shown K w g z (X.part 0 τ) Z univ

/-! ### Step 4: fresh cuts -/

/-- **From dense cuts to a cut whose tip is an interior point and a first visit** (deterministic). -/
def FreshStep : Prop := ∀ (K : ℝ) (w : Word) (g : HField) (z : ℕ → ℂ) (X : Curve) (T : ℝ), 4 < K → w.legal →
  X.start = pt 0 → X.trace ⊆ closure half → T ∈ Ioc (0 : ℝ) 1 → X.run T ∈ half → X.firstTime {X.run T} = T →
  (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → ∃ τ ∈ Ioo a b, X.firstTime {X.run τ} = τ ∧ ∃ Z : BankPair, Shown K w g z (X.part 0 τ) Z univ) →
    ∃ Z : BankPair, Shown K w g z (X.part 0 T) Z {C | ((X.part 0 T).map (roundIn Complex.I)).finish ∉ closure C.U}

end IGBlueprint.Lib.N72_2Fin
