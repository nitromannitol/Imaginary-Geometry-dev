import IGBlueprint.Candidates
import IGBlueprint.Lib.N33_1RepDefs
import IGBlueprint.Lib.N42_1FinState

/-!
# Node 47.2: the statement and the steps

`Statement` is 47.2, `Open35_3` and `Open42_2` are 35.3 and 42.2.

The steps (each a `def … : Prop` which stands alone).
* The radial path, almost sure: `FuseStep`, `SpanStep`.
* The radial path, deterministic: `StableStep`, `OffStep`, `PrefixStep`, `SplitStep`.
* Curves and bands, deterministic: `PassStep`, `EdgeStep`, `CoverStep`, `PlaceStep`, `BandStep`.
* A stopped word and its two walks, almost sure: `SlitStep`, `WalkStep`, `FillStep`, `PieceStep`, `LawStep`.
* `TipStep`: the first visits of the tips of countably many words are dense in the time of a boundary chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

export IGBlueprint (jointGraph targetBranch tipComparison componentGraphs comparisons exposedArc originalPieces preFusion beforeSelection)
export IGBlueprint.Outward (tipChord firstAt)
export IGBlueprint.RoundCell (drawn)
export IGBlueprint.Candidate (boundary cut represents comparison disintegrates)

open IGBlueprint
export IGBlueprint (radialTarget interiorTarget interiorGraph)

/-! ### The statements -/

section Rep

/-- **47.2**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (E : Set Candidate),
    4 < K → w.branching K → u ∈ H → denseList hWin z → E.Countable → (∀ d ∈ E, d.valid K w) →
    (∀ᵐ g ∂w.field K, preFusion K w u z g) ∧
    ∃ B, comparisons K w u B ∧ beforeSelection K w u z (E ∪ B)

/-- **35.3**. -/
def Open35_3 : Prop := ∀ (K : ℝ) (w : Word), 4 < K → w.branching K →
    ∀ (U : Region) (x y : Sph) (f : SphereMap), StripChart f U x y →
    FieldGraph K w (graphPath K w) ∧
    (∀ u ∈ H, interiorGraph K w u ∧
      (∀ᵐ h ∂w.field K, let r := radialTarget K w u h
        Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
        (K < 8 → r.fuses (w.circular K u)))) ∧
    (∀ e, e ≠ 0 → boundaryGraph K w e) ∧
    ∀ v ∈ closure half, ∀ u ∈ closure half, u ≠ v →
      ∀ᵐ h ∂w.field K, agreeToSplit U (f v) (f u)
        ((targetBranch K w v h).map f) ((targetBranch K w u h).map f)

/-- **42.2**. -/
def Open42_2 : Prop := ∀ (K : ℝ) (w : Word) (U : Region) (a y e : Sph) (f : SphereMap)
    (x : ℝ) (u : BoundaryPlan), 4 < K → w.legal → StripChart f U a y → e ∈ frontier half → e ≠ pt 0 →
    (e ≠ pole ∨ x ≠ 0 → w.branching K) → u.strict → tipComparison K w e x u f

end Rep

/-! ### The radial path -/

section Radial

/-- **No full fusion for `8 ≤ K`.** -/
def FuseStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), 8 ≤ K → w.branching K → u ∈ H →
  ∀ᵐ r ∂radial K 0 (w.circular K u), ∀ t, ¬ r.allFused (w.circular K u) t

/-- **The two extreme marks span an untouched interval before the full fusion.** -/
def SpanStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), 4 < K → w.branching K → u ∈ H →
  ∀ᵐ r ∂radial K 0 (w.circular K u), ∀ t, r.beforeFusion (w.circular K u) t → r.untouched (w.circular K u) t

/-- The path exists for all times and runs to the target. -/
structure Whole (r : Radial) : Prop where
  life : r.life = ⊤
  valid : r.valid
  lim : Tendsto r.tip atTop (𝓝 0)
  cont : Continuous r.W

/-- **A short addition at a first entry into a ball changes nothing outside a tip ball** (deterministic). -/
def StableStep : Prop := ∀ r : Radial, Whole r → ∀ t, r.freshBall t → r.stableAt t

/-- **While an original point is untouched the target is outside the fill** (deterministic). -/
def OffStep : Prop := ∀ (r : Radial) (a : CircleWord) (t : ℝ≥0), Whole r → r.untouched a t →
  pt 0 ∉ planarFill (r.arc t).trace

/-- **Two clocks of one curve** (deterministic): a cut of the curve `c` between two radial prefixes is a radial prefix. -/
def PrefixStep : Prop := ∀ (r : Radial) (c : Curve) (τ : ℝ) (s t : ℝ≥0), Whole r → τ ∈ Icc (0 : ℝ) 1 →
  r.arc t = c.part 0 τ → s < t →
    ∃ σ ∈ Ico 0 τ, ∀ ρ ∈ Ioo σ τ, ∃ v ∈ Ioo s t, r.arc v = c.part 0 ρ

/-- **The radial prefix is a prefix of a boundary chord** (deterministic): the target is any rational point of the untouched interval. -/
def SplitStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (r : Radial) (t : ℝ≥0), u ∈ H → Whole r →
  r.untouched (w.circular K u) t → ∃ q : ℚ, q ≠ 0 ∧
    ∀ c : Curve, agreeToSplit disc (roundIn u (realPt q)) (roundIn u (pt u)) c r.path →
      ∃ τ ∈ Icc (0 : ℝ) 1, r.arc t = c.part 0 τ

end Radial

/-! ### Curves and bands -/

section Bands

/-- **An exposed arc away from the tip stays exposed on a nearby prefix** (deterministic). -/
def PassStep : Prop := ∀ (X Y : Curve) (B : Region), IsClosed B → Y.Prefix X → X.trace \ B = Y.trace \ B →
  planarFill X.trace \ B = planarFill Y.trace \ B → Y.finish ∈ B →
    ∀ s a, exposedArc X s a → Disjoint a.trace B → exposedArc Y s a

/-- **An exposed arc is a directed piece of the walk of its colour** (deterministic). -/
def EdgeStep : Prop := ∀ (K : ℝ) (Z : BankPair) (X : Curve), Z.bandLaw K X → X.start ∉ disc →
  ∀ s a, exposedArc X s a → ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1,
    ∃ p' ∈ Ioo (0 : ℝ) 1, ∃ q' ∈ Ioo p' 1, (Z s).part p' q' = a.part p q

/-- **The closed band lifts to the logarithmic plane** (deterministic). -/
def CoverStep : Prop := ∀ (K : ℝ) (Z : BankPair) (X : Curve) (u : ℂ), u ∈ H → Z.bandLaw K X →
  X.start = pt (cis (2*u.arg)) → pt 0 ∉ Z.closed → Z.inCover u X

/-- The slit of a stopped word with an interior tip, and its two walks. The walks do not touch the slit again. -/
structure Slit (c : Outward) (Z : BankPair) : Prop where
  geo : N42_1Fin.Geo c.state.chart c.state.past
  hol : DifferentiableOn ℂ (localCoord c.state.chart) H
  tip : c.state.past.finish ∈ half
  off : ∀ s : Side, ∀ x : ℝ, x ≠ 0 → realPt x ∈ (Z s).trace → c.state.chart (realPt x) ∉ c.state.past.trace

/-- The chord `T` of the slit runs between the two walks. -/
structure Banded (K : ℝ) (Z : BankPair) (T : Curve) : Prop where
  start : T.start = pt 0
  finish : T.finish = pole
  order : frontierOrder (Z .left) (Z .right) (T.map exchange)
  full : 8 ≤ K → ∀ C : Chamber, C.gap (Z .left) (Z .right) → closure C.U ⊆ (T.map exchange).trace

/-- The chart of a candidate in the disc (deterministic). -/
def PlaceStep : Prop := ∀ (d : Candidate) (u : ℂ), u ∈ H → d.e ∈ frontier half → d.e ≠ pt 0 →
  ContinuousOn (d.place u) (closure half) ∧ InjOn (d.place u) (closure half) ∧ BijOn (d.place u) half disc ∧
    d.place u pole = pt (cis (2*u.arg))

/-- **From the half-plane of the slit to the disc** (deterministic). -/
def BandStep : Prop := ∀ (K : ℝ) (u : ℂ) (d : Candidate) (c : Outward) (Z : BankPair) (T : Curve), u ∈ H →
  d.e ∈ frontier half → d.e ≠ pt 0 → Slit c Z → Banded K Z T →
    let f := d.place u ∘ c.state.chart
    let A := Z.projected f
    let X := T.map (d.place u ∘ c.state.chart ∘ exchange)
    X.start = pt (cis (2*u.arg)) ∧ A.bandLaw K X ∧
      (∀ s, ((c.state.past.map (d.place u)).join (A s)).Simple) ∧
      (∀ C ∈ Z.disks, InjOn f (closure C.U)) ∧ A.disks = (fun C => C.image f) '' Z.disks

end Bands

/-! ### A stopped word and its two walks -/

section Words

/-- **The slit of an available word** (from 42.1). -/
def SlitStep : Prop := ∀ (K : ℝ) (w : Word) (d : Candidate), 4 < K → w.branching K → d.valid K w →
  ∀ᵐ g ∂w.field K, d.available K w g → Slit (d.slit K w g) (d.walks K w g)

/-- **The chord in the slit runs between the two walks** (from 15.1). -/
def WalkStep : Prop := Open42_2 → ∀ (K : ℝ) (w : Word) (d : Candidate), 4 < K → w.branching K → d.valid K w →
  ∀ᵐ g ∂w.field K, d.available K w g → let Z := d.walks K w g
    let T := tipChord (d.slit K w g) K
    T.start = pt 0 ∧ T.finish = pole ∧ frontierOrder (Z .left) (Z .right) (T.map exchange)

/-- **The chord in the slit fills its disks for `8 ≤ K`** (from 19.2). -/
def FillStep : Prop := Open42_2 → ∀ (K : ℝ) (w : Word) (d : Candidate), 8 ≤ K → w.branching K → d.valid K w →
  ∀ᵐ g ∂w.field K, d.available K w g → let Z := d.walks K w g
    ∀ C : Chamber, C.gap (Z .left) (Z .right) → closure C.U ⊆ ((tipChord (d.slit K w g) K).map exchange).trace

/-- **The interior pieces of the two walks are pieces of the rays of the original field** (from 43.1). -/
def PieceStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (d : Candidate), 4 < K → w.branching K → u ∈ H →
  denseList hWin z → d.valid K w → ∀ᵐ g ∂w.field K, d.available K w g →
    ∀ s : Side, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1, ((d.banks K w u g s).part p q).trace ⊆ disc →
      ∃ i n, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1,
        ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
          (roundOut u)).part r t = (d.banks K w u g s).part p q

/-- **The law of the pieces in the disks, given the slit and the two walks** (the first paper, Theorem 1.4). -/
def LawStep : Prop := Open42_2 → ∀ (K : ℝ) (w : Word) (u : ℂ) (d : Candidate), 4 < K → w.branching K → u ∈ H →
  d.valid K w → disintegrates d K w u

/-- **The tips of countably many words are dense in the time of a boundary chord.** -/
def TipStep : Prop := Open35_3 → Open42_2 → ∀ (K : ℝ) (w : Word) (u : ℂ) (e : Sph), 4 < K → w.branching K → u ∈ H →
  e ∈ frontier half → e ≠ pt 0 → ∃ B : Set Candidate, B.Countable ∧ (∀ d ∈ B, d.e = e ∧ d.valid K w) ∧
    ∀ᵐ g ∂w.field K, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ d ∈ B, d.available K w g ∧
      ((targetBranch K w e g).map (roundIn u)).firstTime {d.tip K w u g} ∈ Ioo a b

end Words

end IGBlueprint.Lib.N47_2Fin
