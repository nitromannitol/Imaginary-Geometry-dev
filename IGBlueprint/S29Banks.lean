import IGBlueprint.Lenses

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 29.5. The projection of the open gap is one-to-one, even when
different points of a boundary project to the same physical point. -/
theorem n29_5 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      logPartition (a 0) (b 0) (a 1) := by
  sorry

namespace PlaneRay

def freshTip (e : PlaneRay) (t : ℝ) :=
  e.η t ≠ 0 ∧ e.η t ∉ e.η '' Iio t

def outerArc (e : PlaneRay) (t : ℝ) (s : Side) :=
  Curve.ofFun fun u => e.inv t (cpt (e.v t + u*(e.X t - s.select 0 fullTurn)))

def banksAt (e : PlaneRay) (t : ℝ) :=
  let R := {v | v < t ∧ ∃ u < v, e.η u = e.η v}
  e.X t ∈ Ioo 0 fullTurn ∧
  ((R = ∅ ∧ ∀ s, e.outerArc t s = e.prefixTo t) ∨
    ∃ v u s, IsGreatest R v ∧ IsGreatest {r | r < v ∧ e.η r = e.η v} u ∧
      e.inv t (cpt (e.v t)) = pt (e.η u) ∧
      e.outerArc t s = e.portion u t ∧ e.outerArc t s.opp = e.portion v t)

end PlaneRay

/-- 29.6. The force access is specified by the two incident
circle arcs, in their outward order, starting at the same access. -/
theorem n29_6 (p : Seed) (hp : p.good) (hk : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t) ∧
    ∀ U m, properData U m → ∀ V, exitWindow V U →
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, x.1.freshTip t → x.1.banksAt t := by
  sorry

end IGBlueprint
