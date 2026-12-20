import IGBlueprint.Lib.N61_1After
import IGBlueprint.S60Lap

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Strict record with an open interval skipped, on either
oriented ray. This is stronger than a previously unvisited point. -/
def Curve.skips (A : Curve) (s : Side) (t x : ℝ) :=
  t ∈ Ioc (0 : ℝ) 1 ∧ A.run t = realPt x ∧ x ∈ s.ray ∧
  ∃ y : ℝ, y < s.sign*x ∧
    ∀ z : ℝ, realPt z ∈ A.run '' Ico 0 t → s.sign*z ≤ y

def jumpNull (w : Word) (J : Measure Curve) :=
  ∀ N : Set ℝ, volume N = 0 → ∀ᵐ A ∂J,
    ∀ s t x, A.skips s t x → x ∉ w.marks → x ∉ N

/-- 61.1. The assertion about a conditional chart is pointwise
in its conditional law J. The null set can depend on that chart. -/
theorem n61_1 (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.legal) :
    jumpNull w (chordal q w) ∧ ∀ J, IsChordal q w J → jumpNull w J := by
  have h : jumpNull w (chordal q w) := Lib.N61_1.ae_jump_null hq hw
  refine ⟨h, fun J hJ => ?_⟩
  rwa [Lib.N61_1.isChordal_eq hq hw.1 hJ]

namespace Fusion

def clearCut (d : Fusion) (t : ℝ≥0) :=
  0 < t ∧ t < d.time ∧ ∀ i, d.r.gap d.a i t ∈ Ioo 0 fullTurn

def closingSegment (d : Fusion) (t : ℝ≥0) :=
  (d.r.rest t).arc (d.time-t)

/-- The pole remains with the interior target. In its chart
the last jump strictly overshoots the untouched interval. -/
def lastChart (d : Fusion) (t : ℝ≥0) :=
  let A := d.closingSegment t
  let I := cpt '' d.r.spanAt d.a t
  d.clearCut t ∧ I.Nonempty ∧ A.finish ∈ unitCircle ∧
    ∃ e ∈ unitCircle, ∃ F, StripChart F disc (cpt (d.r.W t)) e ∧
    availableTogether disc (pt 0) e A 1 ∧
    ∃ s x, (A.map (InverseOn F (closure half))).skips s 1 x ∧
    ∀ z ∈ closure I, ∃ y : ℝ, F (realPt y) = z ∧ y ∈ s.ray ∧
      s.sign*y < s.sign*x

end Fusion

def circleNull (A : Region) := volume {t : ℝ | cpt t ∈ A} = 0

/-- 61.2. Work in the prime-end disk at each fixed cut. The
measure class is unchanged by the choice of the surviving pole.
The test is made inside the disintegration over the history. -/
theorem n61_2 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    let P := w.field K
    let D := fun g => fusedAt K w g u
    (∀ᵐ g ∂P, (D g).past.finish ∈ half ∧ ∃ q : ℚ, (D g).lastChart (q : ℝ).toNNReal) ∧
    ∀ q : ℚ, let t := (q : ℝ).toNNReal
             Conditional P (fun g => (D g).r.past t) id (fun _ J =>
               ∀ N, circleNull N → ∀ᵐ g ∂J,
                 (D g).lastChart t → ((D g).closingSegment t).finish ∉ N) := by
  sorry

/-- This version of harmonic nullity makes sense also in a
multiply connected subdomain without a boundary extension. -/
def exitNull (U E : Region) :=
  ∀ z : ℂ, pt z ∈ U →
    ∀ (e : Experiment) (B C : ℝ≥0 → e.space → ℝ), e.prob →
      IsBrownianReal B e.law → IsBrownianReal C e.law →
      IndepFun (fun x t => B t x) (fun x t => C t x) e.law →
      ∀ᵐ x ∂e.law,
        let p := fun t => pt (z + ↑(B t x) + ↑(C t x)*Complex.I)
        ∀ t, (∀ s < t, p s ∈ U) → p t ∉ E

def Curve.nullOff (A : Curve) (E : Region) :=
  (∀ U F, Extended F half U → Disjoint U A.trace →
    volume {x : ℝ | F (realPt x) ∈ E} = 0) ∧
  ∀ U : Region, IsOpen U → Disjoint U A.trace → exitNull U E

def nullPinches (Z : BankPair) :=
  ∀ s, let A := Z s
       A.nullOff ((Z.contacts ∩ half) \ {A.start,A.finish})

/-- 61.4. Either ordinary bank and either access. -/
theorem n61_4 (K : ℝ) (w : Word) (L : Set Candidate) (hK : narrow K)
    (hw : w.branching K) (hc : L.Countable) (hl : ∀ c ∈ L, c.valid K w) :
    ∀ᵐ g ∂w.field K, ∀ c ∈ L, c.available K w g →
      nullPinches (c.originalArm K w g) := by
  sorry

end IGBlueprint
