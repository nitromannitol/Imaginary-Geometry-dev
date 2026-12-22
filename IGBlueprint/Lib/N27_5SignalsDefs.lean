import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.CommonGate
import IGBlueprint.CompactExits
import IGBlueprint.DiskWindow
import IGBlueprint.InteriorTests

/-!
# Statements used for the signals of node 27.5

The definitions of the released root of this piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

/-- The seeds which record the curve have positive area. -/
def AreaHit (R : Test) {D : Window} (H : Fld D) (J : Curve) : Prop :=
  0 < volume {z ∈ points D | R D H z J}

/-- A disk with rational centre and rational radius. -/
def QBall (A : Window) : Prop :=
  ∃ u v r : ℚ, 0 < r ∧ points A = Metric.ball (⟨u,v⟩ : ℂ) (r : ℝ)

/-- A recorded curve stays recorded after a univalent change of coordinates, together with all its subarcs. -/
def Travel (k : ℝ) (R : Test) : Prop :=
  ∀ A E W : Window, Disk A → Disk E → Disk W → insideCompactly E W →
    ∀ (B : Window) (f : ℂ → ℂ) (α : ℂ → ℝ), insideCompactly A B →
      DifferentiableOn ℂ f (points B) → InjOn f (points B) →
      MapsTo f (points B) (points E) → Lift (points B) f α →
      ∀ᵐ h ∂gffLaw W (fun _ => 0), ∀ J : Curve,
        J.Simple → J.Nontrivial → J.trace ⊆ onSphere A →
        AreaHit R (coordField A f α (chi k) (restrictField E h)) J →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
          AreaHit R (restrictField E h) ((J.part u v).map (atInfinity f))

/-- Fresh visits of the ray from zero are visible inside every small rational disk. -/
def ZeroLight (k : ℝ) (R : Test) : Prop :=
  ∀ U : Window, Disk U → 0 ∈ points U →
    ∀ᵐ x ∂maximal (.flow k 0 0) U (fun _ => 0),
      let a := Passage.ray U 0 x.1 k 0
      ∀ A, QBall A → insideCompactly A U →
        ∀ t, a.fresh t → a.pos t ∈ points A → Visible R (restrictField A x.2) a t

/-- The tests succeed on a rational subarc around every visit of a rational disk. -/
def Shines (R : Test) {V : Window} (y : Curve × Fld V) : Prop :=
  ∀ A, QBall A → insideCompactly A V →
    ∀ t ∈ Ioo (0 : ℝ) 1, y.1.run t ∈ onSphere A →
      ∃ r s : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) < t ∧ t < (s : ℝ) ∧ (s : ℝ) < 1 ∧
        MapsTo y.1.run (Icc (r : ℝ) (s : ℝ)) (onSphere A) ∧
        InjOn y.1.run (Icc (r : ℝ) (s : ℝ)) ∧
        AreaHit R (restrictField A y.2) (y.1.part r s)

/-- The tests succeed on the bare launch in every valid nest. -/
def PlainLight (k : ℝ) (R : Test) : Prop :=
  ∀ N : Nest, N.valid →
    ∀ᵐ y ∂(Launch.mk Word.bare id (fun _ => 0)).experiment N k, Shines R y

/-- The tests succeed on every tested law of an opening matched with the bare launch. -/
def OpenLight (k : ℝ) (R : Test) : Prop :=
  ∀ (N : Nest) (o : Opening), N.valid → o.model.valid N →
    (Launch.mk Word.bare id (fun _ => 0)).matchesOn N k o.model →
    ∀ (J : Measure (Curve × Fld N.middle.inside)), o.tested N k J →
      ∀ᵐ y ∂J, Shines R y

/-- The ray is simple near the time and misses its earlier trace there. -/
def ClearTime (e : PlaneRay) (s T : ℝ) : Prop :=
  ∃ a b : ℝ, a < s ∧ s < b ∧ b < T ∧ InjOn e.η (Icc a b) ∧
    Disjoint (e.η '' Ioc a b) (e.trace a)

/-- The tests succeed at the marked clear visits of an exit record. -/
def ExitLight (k : ℝ) (R : Test) : Prop :=
  ∀ (p : Seed) (U V : Window) (μ : ℂ → ℝ), p.good → p.q = k →
    properData U μ → exitWindow V U →
    ∀ (l : Sheet) (D : Window), Disk D → insideCompactly (around D l.z) V →
      l.«over» D → l.z ∉ closure (points D) →
      ∀ᵐ x ∂exitJoint p μ V U, ∀ (j : ℤ) (s : ℝ),
        ClearTime x.1 s (x.1.exitTime V) → x.1.η s + l.z ∈ points D →
        l.log (x.1.η s + l.z) = deck j (x.1.tipLog s) →
        ∃ a b : ℚ, (a : ℝ) < s ∧ s < (b : ℝ) ∧ (b : ℝ) < x.1.exitTime V ∧
          let v := fun t => x.1.η t + l.z
          MapsTo v (Icc (a : ℝ) (b : ℝ)) (points D) ∧
          InjOn v (Icc (a : ℝ) (b : ℝ)) ∧
          AreaHit R (shift (moveField D (-l.z) 0 x.2 + regular D (l.insertion p))
            ((j : ℝ)*p.r)) (Curve.ofFun fun t => pt (v (a + ((b : ℝ)-a)*t)))

end IGBlueprint.Lib.N27_5
