import IGBlueprint.S63Host

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A real flank at a limiting record can be defined without
a positive corner. Keep the lift of the incoming secant relative
to [−π,0], including both horizontal endpoints. -/

namespace Passage

def approach (b : Passage) (u t : ℝ) :=
  b.arg u t - Flattening.halfArg .left (b.pos t-b.pos u)

def arriving (b : Passage) (k u t : ℝ) (e : Side) :=
  let α := b.approach u t
  straightValue k e.opp b.offset (α-e.select π 0)

/-- Direction e is measured from an earlier cut r. The sign of
the point relative to the anchor 0 is a separate condition. -/
def directedRecord (b : Passage) (r t x : ℝ) (e : Side) :=
  r < t ∧ ContinuousOn b.pos (Icc r t) ∧ InjOn b.pos (Icc r t) ∧
  liftedSecants (Icc r t) b.pos b.arg ∧ b.pos t = x ∧
  MapsTo b.pos (Icc r t) (closure H) ∧
  (∃ᶠ u in 𝓝[<] t, b.pos u ∈ H) ∧
  ∀ u ∈ Ico r t, ∀ y : ℝ, b.pos u = y → e.sign*y < e.sign*x

def groundedAt (b : Passage) (k r t : ℝ) (e : Side) (j : ℤ) :=
  b.offset + chi k * b.approach r t = e.select (period k) 0 - j*period k

def nativeGap (b : Passage) (k θ u t : ℝ) (e : Side) :=
  e.sign*(b.arriving k u t e.opp - nativeHeight k θ e)

end Passage

def recordRead (k : ℝ) :=
  (∀ (b : Passage) r t x e (j : ℤ), b.directedRecord r t x e →
    b.groundedAt k r t e j →
    ∀ u ∈ Ico r t, ∀ s,
      b.arriving k u t s = arriveHeight k (e.select 1 0 - j) s) ∧
  (∀ (X : Curve) (j : ℤ) (t : ℝ), t ∈ Ioo 0 1 →
    X.Simple → X.start ∈ range realPt → X.run '' Ico 0 1 ⊆ closure half \ {pole} →
    let b := boundaryPassage k (j*fullTurn) X
    ∀ x e, b.directedRecord 0 t x e → b.groundedAt k 0 t e j) ∧
  ∀ (b : Passage) r t x e, x ∈ Side.ray e → b.directedRecord r t x e →
    b.groundedAt k r t e 0 → ∀ u ∈ Ico r t, ∀ θ,
      let δ := (θ-π/2)*chi k
      b.nativeGap k θ u t e = e.select (δ-period k/2) (-δ)

namespace Host

def passage (d : Host) (l : ℕ) (s : Side) :=
  let r := (d.b.ray d.i .right).companion (d.b.ray l s)
  Passage.ray ⊤ (d.b.label l) r d.k s.opp.θ

/-- The actual integer of a plane representative is matched by
the divided-difference lift of the chart. -/
def represents (d : Host) (s : Side) (b Y : Passage) (t v : ℝ) :=
  let θ := s.opp.θ
  let F := localCoord d.outC
  let h := shift (d.b.actual d.k d.i) (θ*chi d.k)
  Y.localArc v ∧ pt (Y.pos v) = d.outC (pt (b.pos t)) ∧
  ∃ (L : ℂ → ℂ → ℝ) (a : ℂ → ℝ),
    PairLift (closure H) F L ∧ Lift H F a ∧
      (∀ z ∈ H, Tendsto (L z) (𝓝[≠] z) (𝓝 (a z))) ∧
      d.native s = coordField hWin F a (chi d.k) h ∧
      ∀ᶠ u in 𝓝[<] t, ∃ p ∈ Y.I, p < v ∧
        (b.piece u t).map d.outC = Y.piece p v ∧
        b.offset + chi d.k * (b.arg u t + L (b.pos u) (b.pos t)) =
          Y.offset + θ*chi d.k + chi d.k * Y.arg p v

def receives (d : Host) (s e : Side) (l : ℕ) :=
  let a := d.passage d.i e
  let Y := d.passage l s
  ∀ b : Passage, ∀ r t v x, x ∈ e.ray → b.directedRecord r t x e →
    b.groundedAt d.k r t e 0 → d.represents s b Y t v →
    ∃ w, a.pairedAt Y w v ∧ ∀ u ∈ Ico r t,
      let D₀ := b.nativeGap d.k (s.θ+π) u t e
      a.signed Y d.k w v e (e.sign*D₀) ∧ (D₀ = 0 → a.matchedOut Y d.k w v)

end Host

/-- 63.2. The incoming arc can be a witness from the real line,
or a short ordinary representative with an earlier marked cut. -/
theorem n63_2 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (hK : narrow K) (hB : PlaneList.law (dual K) P B) :
    recordRead (dual K) ∧
    ∀ᵐ x ∂P, ∀ i j, let d := Host.mk K (B x) i j;
                      d.clean → ∀ s e l, d.receives s e l := by
  sorry

end IGBlueprint
