import IGBlueprint.S24WindowData
import IGBlueprint.S22

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Arbitrary buffered caps for the ordinary restart tests. In a
conformal coordinate of the active disk take the opening at zero in H.
The nested crosscuts can be close to a long simple arc. The target
must be outside the outer cap. -/

namespace Opening

def usable (o : Opening) (N : Nest) :=
  o.valid ∧ N.valid ∧ o.z ∉ closure (points N.outer.inside)

def sameBranch (N : Nest) (g : ℂ → ℂ) (α : ℝ) :=
  let K := closure (points N.outer.inside)
  Classical.epsilon fun l : ℂ → ℝ => ContinuousOn l K ∧ l 0 = α ∧ ∀ z ∈ K, ArgOf (l z) (g z)

def windowTerm (o : Opening) (N : Nest) (q b : ℝ) (z : ℂ) :=
  o.a.strength q * sameBranch N o.f o.a.w z +
  b * Real.log ‖o.f z‖ - chi q * sameBranch N (deriv o.f) (o.a.w+π/2) z

def exitClock (o : Opening) (N : Nest) (r : Radial) :=
  sInf {t | pt (o.inv (r.tip t)) ∈ N.inner.edge.trace}

def toEdge (o : Opening) (N : Nest) (r : Radial) :=
  Curve.ofFun (fun t => pt (o.inv (r.tip ((o.exitClock N r : ℝ)*t).toNNReal)))

def toWindow (o : Opening) (N : Nest) (q b C : ℝ) (x : DiskPair) :=
  (o.toEdge N x.1, pullAdd N.middle.inside o.f
    (fun z => o.windowTerm N q b z - o.calibration q b C) x.2)

def fromExit {U : Window} (o : Opening) (N : Nest) (p : Seed) (s : ℝ) (x : ExitPair U) :=
  let f := localCoord (x.1.inv s) ∘ o.f
  (o.toEdge N (x.1.inward s), pullAdd N.middle.inside f
    (fun z => o.windowTerm N p.q p.b z - x.1.chartTerm p s (f z)) x.2)

def model (o : Opening) : Launch := ⟨o.word,id,fun _ => 0⟩

def tested (o : Opening) (N : Nest) (k : ℝ)
    (J : Measure (Curve × Fld N.middle.inside)) :=
  Equivalent J (o.model.experiment N k) ∧
  ∃ G, Measurable G ∧ (∀ᵐ x ∂J, G x.2 = x.1) ∧ o.model.agreement N k G ∧
    ∀ B : Launch, B.valid N → o.model.matchesOn N k B → B.agreement N k G

end Opening

/-- Proper-domain comparisons are conditional on the actual absolute
prefix. The entire compact comparison takes place before the exit. -/
def InteriorTests (k : ℝ) :=
  (∀ a : CircleWord, ∀ b C, ∀ J, DiskSurvival k b C a J →
    ∀ (o : Opening) (N : Nest), o.a = a → o.usable N →
      o.tested N k (J.map (o.toWindow N k b C))) ∧
  ∀ (U V : Window) m, properData U m → exitWindow V U →
    ∀ p : Seed, p.good → p.q = k →
    let J := exitJoint p m V U
    ∀ τ, exitStop V J τ →
      Conditional J (fun x => (τ x.1,x.1.absolute (τ x.1))) id
        (fun y L => ∀ (o : Opening) (N : Nest), o.a = y.2.lifted p.ρ y.1 →
          o.usable N → o.unforced →
          MapsTo (localCoord (y.2.inv y.1) ∘ o.f)
            (closure (points N.outer.inside)) (points V) →
          o.tested N k (L.map (o.fromExit N p y.1)))

end IGBlueprint
