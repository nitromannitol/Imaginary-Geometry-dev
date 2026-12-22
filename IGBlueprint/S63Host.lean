import IGBlueprint.Exceptional

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def nativeHeight (k θ : ℝ) (e : Side) :=
  e.select (-lam k+period k/2) (lam k-period k) + (θ-π/2)*chi k

def Curve.recordAt (A : Curve) (t : ℝ) (s : Side) :=
  ∃ x ∈ s.ray, A.run t = realPt x ∧
    ∀ p ∈ Ico 0 t, ∀ y : ℝ, A.run p = realPt y → s.sign*y < s.sign*x

def Curve.throughVisit (A : Curve) (t : ℝ) (F : SphereMap) (B : Curve) :=
  ∃ p ∈ Ico (0 : ℝ) t, ∃ r ∈ Ioc t 1, ((A.part p r).map F).subarc B

namespace Host

def δ (d : Host) (s : Side) := (s.θ+π-π/2)*chi d.k
def genuine (d : Host) (s e : Side) := nativeHeight d.k (s.θ+π) e
def native (d : Host) (s : Side) := (outwardArrival d.K .bare d.q (s.θ+π) d.g).angleField
def inNativeD (d : Host) (s : Side) := shift (centeredOut d.k d.field) (s.θ*chi d.k)

def x (d : Host) (s : Side) := (value (d.foot s)).re
def launch (d : Host) (s : Side) :=
  let b := d.word.outerSteps d.K
  (b.moved (d.x s)).word d.k 0 s.θ

def active (d : Host) (s : Side) := d.foot s ≠ pole
def finalArc (d : Host) (s : Side) :=
  if d.active s then
    let h := moveField hWin (d.x s) 0 (d.inNativeD s)
    (jointGraph ((d.k,d.launch s),h)).map (translate (d.x s))
  else Curve.const pole

def genuineSide (d : Host) (s e : Side) :=
  let J := realPt ⁻¹' d.fresh e
  boundaryValue (d.native s) e.ray (d.genuine s e) ∧
    boundaryValue (d.inNativeD s) J (d.genuine s e) ∧
    StrictMonoOn (fun y => (value (d.common (realPt y))).re) J ∧
    MapsTo d.common (d.fresh e) e.physicalRay ∧
    ∀ x ∈ J, ∃ r > 0,
      let B := pt '' (Metric.closedBall (x : ℂ) r ∩ closure H)
      ContinuousOn d.common B ∧ InjOn d.common B ∧
        d.common '' B ∈ 𝓝[closure half] (d.common (realPt x))

def restarts (d : Host) (s : Side) :=
  let X := d.finalArc s
  let v := d.launch s
  X.start = d.foot s ∧ X.finish = pole ∧
  (d.active s → v.legal ∧ v.cum s.opp 0 = 0 ∧ v.cum s 0 = d.k-4 ∧
    X.Nontrivial ∧ X.Simple ∧ X.trace ⊆ closure half) ∧
  (∀ e, d.foot e ∉ X.openTrace) ∧
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ e,
    (X.run t ∈ d.old e →
      ∃ i, X.throughVisit t d.outD (d.b.arm i s)) ∧
    (X.run t ∈ d.fresh e → ((X.part 0 t).map d.common).recordAt 1 e)

def follows (d : Host) (s : Side) (A : Curve) :=
  let B := A.join ((d.oldSide s).map d.outD)
  A.start = pt d.u ∧ A.finish = d.w ∧ A.Nontrivial ∧
    B.finish = d.attachment s ∧ B.StrictPrefix (d.b.arm d.j s) ∧
    d.actualArm s = B.join ((d.finalArc s).map d.outD)

def twoShores (d : Host) (s : Side) :=
  (∃ A, d.follows s A) ∧ (∀ e, d.genuineSide s e) ∧ d.restarts s

end Host

/-- 63.1. Work simultaneously on the original prescribed list.
In particular old-side visits are tested in the resolved chart. -/
theorem n63_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (hK : narrow K) (hB : PlaneList.law (dual K) P B) :
    (∃ i j, 0 < P {x | (Host.mk K (B x) i j).clean}) ∧
    ∀ᵐ x ∂P, ∀ i j, let d := Host.mk K (B x) i j;
                      d.clean → d.resolved ∧ ∀ s, d.twoShores s := by
  sorry

end IGBlueprint
