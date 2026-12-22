import IGBlueprint.S68OrderData
import IGBlueprint.S48ConcatData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def criticalProduct (K : ℝ) (w : Word) (u : ℂ) :=
  Conditional (w.field K) (geometricBanks K w u) id fun Z M =>
    ∃ D, coverGraphs K w u Z D M ∧ ∀ C ∈ Z.disks, criticalDisk K (D C)

def fourIntervals (K : ℝ) (w : Word) :=
  ∀ s : Side, ∃ r ≥ 0, ∀ x ≥ 0,
    w.cum s x = if x < r then 0 else crit K

structure IntersectionHost where
  host : Host
  common : Chamber
  word : Word
  arg : ℂ → ℝ

namespace IntersectionHost

/-- A complete terminal cell, with the actual lower block and its projection. -/
def wholeTarget (B : IntersectionHost) (K : ℝ) (u : ℂ) (g : HField) (T : Chamber) :=
  let d := B.host
  let X := fullLift K .bare u g
  ∃ l : Lens, l.atWalls d.k (d.b.walls d.j) .left ∧ l.scaled ∧
    l.orderedBlock d.u (d.c.outward d.u .left) ∧
    let h := l.lowerField d.k d.u (d.b.actual d.k d.j)
    l.lowerBlock d.u d.c = pairedFill K h ∧
    ∃ f : SphereMap, StripChart f T.U T.enter T.leave ∧
      EqOn (d.inC ∘ coverIn u ∘ f) (l.chartAt d.u ∘ exchange) (closure half) ∧
      BijOn (d.inC ∘ coverIn u) T.U (onSphere (l.window d.u)) ∧
      T.piece X = (jointGraph ((K,criticalPair K),h)).map f

def actual (B : IntersectionHost) (K : ℝ) (u : ℂ) (g : HField) :=
  let X := fullLift K .bare u g
  let P := coverIn u
  let C := B.common
  ∃ F : SphereMap,
  let h := coordField hWin (localCoord (P ∘ F)) B.arg (chi K) g
  let d := B.host
  d.K = K ∧ d.clean ∧ d.resolved ∧ d.q = u ∧ d.g = g ∧
  d.inC (pt u) = pt d.u ∧ d.z - d.u ∈ d.V.physical ∧
  d.u - d.z ∈ d.C.physical ∧
  IsComp (half ∩ (d.inC ∘ P) ⁻¹' d.D) C.U ∧
  BijOn (d.inC ∘ P) C.U d.D ∧
  EqOn (d.inC ∘ P ∘ F) d.inD (closure half) ∧
  C.enter = X.start ∧ C.first X = 0 ∧ 0 < C.last X ∧
  B.word = d.word ∧ h = d.field ∧
  C.U ⊆ half ∧ pt 0 ∉ C.U ∧
  StripChart F C.U C.enter C.leave ∧ Lift H (localCoord (P ∘ F)) B.arg ∧
  B.word.ordered ∧ fourIntervals K B.word ∧
  C.piece X = (jointGraph ((K,B.word),h)).map F ∧
  let Z := geometricBanks K .bare u g
  C.leave ∈ Z.contacts ∧ C.last X < 1 ∧
  ∀ T ∈ Z.disks, (T.U ⊆ C.U ∧ T.last X ≤ C.last X) ∨
    (Disjoint T.U C.U ∧ C.last X ≤ T.first X ∧ B.wholeTarget K u g T)

end IntersectionHost

def sampledHosts (K : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : Ω → PlaneList),
    PlaneList.law (dual K) P B → ∀ᵐ x ∂P, ∀ i j,
      let d := Host.mk K (B x) i j
      d.clean → ∃ A : IntersectionHost, A.host = d ∧ A.actual K d.q d.g

/-- Geometric banks and original stems before comparison with the fused arms. -/
def earlyBanks (K : ℝ) (w : Word) (u : ℂ) :=
  liftedGeometry K w u ∧ properProduct K w u ∧
  ∀ᵐ g ∂w.field K,
    let Z := geometricBanks K w u g
    let X := fullLift K w u g
    Z.ordered X ∧ (∀ C ∈ Z.disks, ∀ s, BackwardsOn X (Z.across C s)) ∧
    ∀ s : Side, ((Z s).map (coverOut u)).through (frontier half) =
      (outwardArrival K w u (s.θ + π) g).stem

def readsArms (K : ℝ) (w : Word) (u : ℂ) (A : HField → BankPair) :=
  ∀ᵐ g ∂w.field K, ∀ s, (geometricBanks K w u g s).map (coverOut u) = A g s

/-- Directed suffixes include all returns and advances. The terminal
opening pins the lift. The merger is in the interior, before landing. -/
def markedMerge (K : ℝ) (w : Word) (u v : ℂ) (g : HField)
    (X : Curve) (s : Side) (O : Region) :=
  let Y := (geometricBanks K w v g s).map (coverOut v)
  let a := outwardArrival K w u (s.θ + π) g
  let b := outwardArrival K w v (s.θ + π) g
  X.start = pt (-u⁻¹) ∧ X.finish = pole ∧ X.through (frontier half) = a.stem ∧
  (a.regularHit ↔ b.regularHit) ∧
  (a.regularHit → a.marked a.index ∧ b.marked b.index ∧ a.index = b.index) ∧
  ∃ p ∈ Ioo (0 : ℝ) 1, ∃ q ∈ Ioo (0 : ℝ) 1,
    (X.part 0 p).trace ⊆ half ∧ (Y.part 0 q).trace ⊆ half ∧
    ((X.part 0 p).map exchange).trace ⊆ O ∧ ((Y.part 0 q).map exchange).trace ⊆ O ∧
    a.stem.after (X.part 0 p) = b.stem.after (Y.part 0 q) ∧
    X.part p 1 = Y.part q 1 ∧
    ∃ r ∈ Ioo p 1, ∃ t ∈ Ioo q 1,
      (X.part p r).Nontrivial ∧ (X.part p r).trace ⊆ half ∧
      X.part p r = Y.part q t

def sameReturnTails (K : ℝ) (w : Word) (z : SeedList) (u : ℂ)
    (A : HField → BankPair) :=
  ∃ j : ℕ → ℕ, ∀ᵐ g ∂w.field K, ∀ᶠ n in atTop,
    z (j n) ≠ u ∧ ∀ s : Side,
      markedMerge K w u (z (j n)) g (A g s) s (pt '' Metric.ball u (1 / ((n : ℝ) + 1)))

end IGBlueprint
