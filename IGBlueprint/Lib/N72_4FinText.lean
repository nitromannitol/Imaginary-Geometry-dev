import IGBlueprint.Lib.N72_3FinText
import IGBlueprint.Lib.N47_2FinDefs

/-!
# Node 72.4: the statement in the wording of the shared main

`S72Collision.lean` of the shared main, from `ConeProfile.gap` to `n72_4`. Their `ConeProfile.markedLaw` and so on are the constants of `N72_3FinText`; their
`jointGraph` is `N47_2Fin.jointGraph` (same text). `Statement` is their 72.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N72_3Fin (markedWord markedLaw fusionTime occupied shape banks ConeCollision collisionTime reflected reverseDriver oriented)
export IGBlueprint.ConeCollision (raw)
export IGBlueprint.Lib.N47_2Fin (jointGraph)

/-- Their `ConeProfile.gap`. -/
def gap (p : ConeProfile) (s : Side) (j : ℕ) :=
  j*p.r - s.select p.a₀ 0

def harmonicNullIn (f : SphereMap) (E : Region) :=
  volume {a : ℝ | a ∈ Ico (0 : ℝ) fullTurn ∧ f (cpt a) ∈ E} = 0

def excursionRecord (d : ConeCollision) (s : Side) (j : ℕ) (t : ℝ) :=
  t ∈ d.trueVisits s j ∧ ∃ a < t, a ∈ Ico (0 : ℝ) 1 ∧
    ((d.walls s).part a t).openTrace ⊆ half ∧ (a = 0 ∨ (d.walls s).run a ∈ range realPt)

abbrev TestFamily := Set (Word × Curve × HField)

def recordGraph (d : ConeCollision) (p : ConeProfile) (T : TestFamily)
    (s : Side) (W : Word) (B : Curve) (J : SphereMap → Curve → ℝ → Prop) :=
  let k := dual p.K
  let w := d.restart.W 0
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (N : Cap) (C : Curve) (G : HField),
    W.ready ∧ (W,C,G) ∈ T ∧ C = jointGraph ((k,W),G) ∧
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn raw U ∧
    Lift H (localCoord f) a ∧ N.valid ∧ points N.inside ⊆ H ∧
    let c := chi k * (s.θ + π)
    let F := fun z => (w : ℂ) + fullTurn * localCoord f z
    restrictField N.inside G =
      pullAdd N.inside (fun z => Complex.exp (Complex.I * F z))
        (fun z => c - chi k*(π/2+(F z).re+a z) -
          p.circular.strength p.K*(F z).re - p.b*(F z).im) (-d.field) ∧
    ∃ v ∈ Ioo (0 : ℝ) 1, B = (C.part 0 v).map f ∧
      (C.part 0 v).trace ⊆ closure (onSphere N.inside) \ N.edge.trace ∧ J f C v

def ordinaryRecord (d : ConeCollision) (p : ConeProfile) (T : TestFamily)
    (s : Side) (j : ℕ) (t : ℝ) :=
  let h := gap p s j / lam (dual p.K)-2
  let B := d.walls s
  (∃ a ∈ Ioo (0 : ℝ) t, ∃ W : Word, recordGraph d p T s W (B.part a t)
    (fun f C v => ∃ y < (0 : ℝ), y ∉ W.marks ∧ W.cum .left |y| = h ∧
      C.run v = realPt y ∧ f (realPt y) = B.run t)) ∧
  ∃ b ∈ Ioo t 1, recordGraph d p T s (.adjacent h 0) (B.part t b) (fun _ _ _ => True)

def denseProbes (d : ConeCollision) (p : ConeProfile) (T : TestFamily) (z : ℕ → ℝ) :=
  ∀ s j, 1 ≤ j → 0 < gap p s j → ∀ t ∈ d.trueVisits s j,
    t ∈ closure (d.trueVisits s j ∩ Iio t) →
    let h := gap p s j / lam (dual p.K)-2
    ∀ ε > 0, ∃ a b, t-ε < a ∧ a < b ∧ b < t ∧
      a ∈ d.trueVisits s j ∧ b ∈ d.trueVisits s j ∧
      ((d.walls s).part a b).openTrace ⊆ half ∧ d.reading s b < d.reading s a ∧
      (∃ r ∈ Ioo t 1, recordGraph d p T s (.adjacent h 0)
        ((d.walls s).part b r) (fun _ _ _ => True)) ∧
      ∀ i, z i ∈ Ioo (d.reading s b) (d.reading s a) →
        ∃ (B : Curve), ∃ v ∈ Ioo a b, ∃ r ∈ Ioo t 1,
          B.start = realPt (z i) ∧ B.finish = (d.walls s).run v ∧
          B.trace ⊆ closure half ∧
          recordGraph d p T s (.adjacent h (-2-h))
            (B.join ((d.walls s).part v r)) (fun _ _ _ => True)

def toFrame (p : ConeProfile) (x : DiskPair) (E : Region) :=
  if x.1.fullFusion (markedWord p) (collisionTime p x) then E
  else (atInfinity (fun z => star z)) '' E

/-- **72.4** in the wording of the shared main. -/
def Statement : Prop := ∀ (p : ConeProfile) (_hp : p.good) (_hr : p.a₀ ≤ p.r)
    (_hc : p.c < avoid p.K),
    Conditional (markedLaw p) (fun x => x.1.record (markedWord p) (collisionTime p x)) id
      (fun _ J => ∀ (z : ℕ → ℝ), DenseRange z → ∀ (E : Region) (T : TestFamily),
        MeasurableSet T → (∀ W : Word, W.ready → ∀ᵐ u ∂paired (dual p.K) W, (W,u) ∈ T) →
        ∀ᵐ x ∂J, oriented p x fun q y =>
          ∃ d : ConeCollision, d.record q y ∧
            (∀ s j, 1 ≤ j → (q.r = q.a₀ → s = .left → j ≠ 1) →
              (d.trueVisits s j).Nonempty → gap q s j ∈ Ioo 0 (2*lam q.K) ∧
                StrictAntiOn (d.reading s) (d.trueVisits s j)) ∧
            (q.a₀ < q.r →
              (1 : ℝ) ∈ closure {t ∈ Ioo (0 : ℝ) 1 |
                (d.walls .left).run t ∈ realPt '' Ioo 0 (1+d.foot)}) ∧
            (harmonicNullIn d.chart (toFrame p x E) →
              d.projection (realPt d.foot) ∉ toFrame p x E ∧
              ∀ s j t, 1 ≤ j → excursionRecord d s j t →
                d.projection ((d.walls s).run t) ∉ toFrame p x E) ∧
            (∀ s j t, 1 ≤ j → 0 < gap q s j → excursionRecord d s j t →
              ordinaryRecord d q T s j t) ∧
            denseProbes d q T z)

end IGBlueprint.Lib.N72_4Fin
