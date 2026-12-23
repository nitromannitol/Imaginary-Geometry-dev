import IGBlueprint.Lib.N72_4FinText
import IGBlueprint.Lib.N72_3FinDefs
import IGBlueprint.Lib.N72_4FinRec
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N77_2FinNrm

/-!
# Node 72.4: the steps

After the collision the pair (path, field) has the law `one p w` of one force `p.c` at the driver `w`. All clauses of 72.4 are read from the walls of the band of
this pair. So the node splits in the fibre law and four statements about `one p w` alone.

* `FibStep`: given the stopped record, the pair after the collision has the law `one`, in both frames.
* `GeoStep`: the gaps, the decreasing readings and the contacts near the end.
* `LandStep`: the foot and the ends of the excursions are not in a given null set.
* `OrdStep`: the ordinary graphs at the ends of the excursions. `ProbeStep`: the probes near an accumulation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec)

/-- The law of the pair after a collision at the driver `w`. -/
def one (p : ConeProfile) (w : ℝ) : Measure DiskPair := diskK p.K (-p.b) p.C (.one w w p.c)

/-- The stopped record. -/
def rcd (p : ConeProfile) (x : DiskPair) : Rec := x.1.record (markedWord p) (collisionTime p x)

/-- The pair after the collision. -/
def fut (p : ConeProfile) (x : DiskPair) : DiskPair :=
  (x.1.rest (collisionTime p x), x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) (collisionTime p x) x.2)

/-- `A` holds for a pair with the driver, the life and the field of `u`. The marks do not matter. -/
def Sees (A : DiskPair → Prop) (u : DiskPair) : Prop := ∃ v : DiskPair, v.1.W = u.1.W ∧ v.1.life = u.1.life ∧ v.2 = u.2 ∧ A v

/-- The regular field of the reflected pair. -/
def Reflects (p : ConeProfile) (x : DiskPair) (g : DiskField) : Prop :=
  ∀ φ : DiskTest, g φ = -x.2 (asTest dWin (fun z => φ (star z))) + regular dWin (fun _ => 3*period (dual p.K)/2) φ

/-- What a record says about the pair `u` after the collision. -/
structure Fut (p : ConeProfile) (u : DiskPair) (d : ConeCollision) : Prop where
  recs : d.atRecords p
  W : d.restart.W = u.1.W
  field : d.field = u.2
  start : d.future.start = realPt 0
  finish : d.future.finish = pole
  sub : d.future.trace ⊆ closure half
  path : d.future.map (fun z => pt (cis (u.1.W 0) * value (raw z))) = u.1.path
  root : N72_3Fin.Rec4.Rt p d

/-! ### The conclusions -/

/-- The clause of the gaps and the clause of the contacts near the end. -/
def GeoC (q : ConeProfile) (d : ConeCollision) : Prop :=
  (∀ s j, 1 ≤ j → (q.r = q.a₀ → s = .left → j ≠ 1) →
    (d.trueVisits s j).Nonempty → gap q s j ∈ Ioo 0 (2*lam q.K) ∧
      StrictAntiOn (d.reading s) (d.trueVisits s j)) ∧
  (q.a₀ < q.r →
    (1 : ℝ) ∈ closure {t ∈ Ioo (0 : ℝ) 1 |
      (d.walls .left).run t ∈ realPt '' Ioo 0 (1+d.foot)})

/-- The foot and the ends of the excursions are not in `N`. -/
def LandC (N : Set ℝ) (d : ConeCollision) : Prop :=
  d.foot ∉ N ∧ ∀ s j t, 1 ≤ j → excursionRecord d s j t → d.reading s t ∉ N

def OrdC (q : ConeProfile) (T : TestFamily) (d : ConeCollision) : Prop :=
  ∀ s j t, 1 ≤ j → 0 < gap q s j → excursionRecord d s j t → ordinaryRecord d q T s j t

/-- A test which holds almost surely for each ready word. -/
def Full (k : ℝ) (T : TestFamily) : Prop :=
  MeasurableSet T ∧ ∀ W : Word, W.ready → ∀ᵐ u ∂paired k W, (W,u) ∈ T

/-! ### The steps -/

/-- **The law of the pair after the collision**, given the stopped record, in the frame of the collision. The record `ρ` is read through a code of its
path, `ρ'`: the paths of a record have the product σ-algebra, so `ρ` itself need not have a continuous path. -/
def FibStep : Prop := ∀ p, Fit p → ∃ J : Rec → Measure DiskPair, Given (markedLaw p) (rcd p) id J ∧
  ∀ᵐ ρ ∂(markedLaw p).map (rcd p), ∃ ρ' : Rec, (∀ᵐ x ∂J ρ, rcd p x = ρ') ∧
    (∀ A : DiskPair → Prop, (∀ᵐ u ∂one p ρ'.2.2.w, A u) →
      ∀ᵐ x ∂J ρ, x.1.fullFusion (markedWord p) (collisionTime p x) → Sees A (fut p x)) ∧
    ∀ A : DiskPair → Prop, Fit (reflected p) → (∀ᵐ u ∂one (reflected p) (-ρ'.2.2.w), A u) →
      ∀ᵐ x ∂J ρ, (∀ i : (markedWord p).Idx, x.1.gap (markedWord p) i (collisionTime p x) = fullTurn) →
        ∀ g, Reflects p x g → collisionTime (reflected p) (reverseDriver p x.1, g) = collisionTime p x →
          Sees A (fut (reflected p) (reverseDriver p x.1, g))

/-- **The gaps and the order of the contacts.** -/
def GeoStep : Prop := ∀ p, Fit p → ∀ w, ∀ᵐ u ∂one p w, ∀ d, Fut p u d → GeoC p d

/-- **The landings.** -/
def LandStep : Prop := ∀ p, Fit p → ∀ w, ∀ N : Set ℝ, volume N = 0 → ∀ᵐ u ∂one p w, ∀ d, Fut p u d → LandC N d

/-- **The graphs at the ends of the excursions.** -/
def OrdStep : Prop := ∀ p, Fit p → ∀ w T, Full (dual p.K) T → ∀ᵐ u ∂one p w, ∀ d, Fut p u d → OrdC p T d

/-- **The probes near an accumulation.** -/
def ProbeStep : Prop := ∀ p, Fit p → ∀ w T, Full (dual p.K) T → ∀ z : ℕ → ℝ, DenseRange z → ∀ᵐ u ∂one p w, ∀ d, Fut p u d → denseProbes d p T z

end IGBlueprint.Lib.N72_4Fin
