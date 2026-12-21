import IGBlueprint.Couplings

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Flat comparison windows in a prime-end coordinate. Uniformization at the
base precedes this construction, so physical slit sides need no smoothness. -/

def PieceSmoothCrosscut (c : Curve) : Prop :=
  Crosscut half c ∧ ∃ γ : ℝ → ℂ,
    ContinuousOn γ unitInterval ∧ InjOn γ unitInterval ∧ c = Curve.ofFun (pt ∘ γ) ∧
    (∃ n : ℕ, ∃ t : ℕ → ℝ, StrictMono t ∧ t 0 = 0 ∧ t n = 1 ∧
      ∀ i < n, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Icc (t i) (t (i+1)))) ∧
    (derivWithin γ unitInterval 0).im ≠ 0 ∧ (derivWithin γ unitInterval 1).im ≠ 0

structure Cap where
  l : ℝ
  r : ℝ
  edge : Curve
  inside : Window

namespace Cap

def flat (A : Cap) := Icc A.l A.r

def valid (A : Cap) : Prop :=
  A.l < 0 ∧ 0 < A.r ∧ PieceSmoothCrosscut A.edge ∧
  A.edge.start = realPt A.l ∧ A.edge.finish = realPt A.r ∧
  IsComp (half \ A.edge.trace) (onSphere A.inside) ∧
  frontier (onSphere A.inside) = A.edge.trace ∪ realPt '' A.flat ∧
  pole ∉ closure (onSphere A.inside)

def within (A B : Cap) : Prop :=
  B.l < A.l ∧ A.r < B.r ∧ onSphere A.inside ⊆ onSphere B.inside ∧
  Disjoint (closure (onSphere A.inside)) B.edge.trace

end Cap

structure Nest where
  inner : Cap
  middle : Cap
  outer : Cap

def Nest.valid (N : Nest) : Prop :=
  N.inner.valid ∧ N.middle.valid ∧ N.outer.valid ∧
  N.inner.within N.middle ∧ N.middle.within N.outer

/-- An ambient word, its inclusion from the common chart into its normalized
coordinate and the real branch of the inclusion derivative. -/
structure Launch where
  word : Word
  embed : SphereMap
  arg : ℂ → ℝ

namespace Launch

def wall (A : Launch) (x : ℝ) := (value (A.embed (realPt x))).re

def valid (N : Nest) (A : Launch) : Prop :=
  let U := onSphere N.outer.inside
  A.word.ready ∧ A.embed (pt 0) = pt 0 ∧ ContinuousOn A.embed (closure U) ∧
  InjOn A.embed (closure U) ∧ MapsTo A.embed U half ∧
  pole ∉ A.embed '' closure U ∧
  DifferentiableOn ℂ (localCoord A.embed) (points N.outer.inside) ∧
  Lift (points N.outer.inside) (localCoord A.embed) A.arg ∧
  StrictMonoOn A.wall N.outer.flat ∧
  ∀ x ∈ N.outer.flat, A.embed (realPt x) = realPt (A.wall x)

def matchesOn (N : Nest) (q : ℝ) (A B : Launch) : Prop :=
  ∀ x ∈ Ioo N.outer.l N.outer.r,
    (A.wall x ∈ A.word.marks ↔ B.wall x ∈ B.word.marks) ∧
    (∃ a, Tendsto A.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 a) ∧
      Tendsto B.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 a)) ∧
    (A.wall x ∉ A.word.marks →
      A.word.heights q (A.wall x) = B.word.heights q (B.wall x))

def segment (N : Nest) (A : Launch) (c : Curve) : Curve :=
  (c.through (A.embed '' N.inner.edge.trace)).map
    (InverseOn A.embed (closure (onSphere N.outer.inside)))

def localField (N : Nest) (q : ℝ) (A : Launch) (h : HField) : Fld N.middle.inside :=
  coordField N.middle.inside (localCoord A.embed) A.arg (chi q) h

def experiment (N : Nest) (q : ℝ) (A : Launch) :=
  (paired q A.word).map fun x => (A.segment N x.1, A.localField N q x.2)

def agreement (N : Nest) (q : ℝ) (A : Launch) (G : Fld N.middle.inside → Curve) : Prop :=
  (∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1) ∧
  ∀ u : ℂ → ℝ, smooth u → Disjoint (tsupport u) (Complex.ofReal '' N.outer.flat) →
    ∀ᵐ x ∂paired q A.word, Disjoint (A.segment N x.1).finiteTrace (tsupport u) →
      G (A.localField N q x.2 + regular N.middle.inside u) = A.segment N x.1

end Launch

def Greenian (U : Window) : Prop :=
  (points U).Nonempty ∧ LQGMetric.ZBAdmissible U

/-- Buffered connected domain in H. Its compact observation can meet the
real line on both prescribed collars. Parameter V can be a conditional domain. -/
structure Corridor where
  outer : Window
  obs : Window
  x : ℝ
  y : ℝ
  f : ℂ → ℂ
  a : ℂ → ℝ

namespace Corridor

def contacts (C : Corridor) := {x : ℝ | (x : ℂ) ∈ closure (points C.obs)}

def fits (C : Corridor) (V : Window) : Prop :=
  Greenian V ∧ IsRegion (points C.outer) ∧ points C.outer ⊆ H ∧
  IsRegion (points C.obs) ∧ IsCompact (closure (points C.obs)) ∧
  closure (points C.obs) ∩ H ⊆ points C.outer ∧
  points C.obs ⊆ points C.outer ∧ C.x ≠ C.y ∧
  C.x ∈ interior C.contacts ∧ C.y ∈ interior C.contacts ∧
  DifferentiableOn ℂ C.f (points C.outer) ∧ InjOn C.f (points C.outer) ∧
  MapsTo C.f (points C.outer) (points V) ∧ Lift (points C.outer) C.f C.a ∧
  ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ Metric.ball (x : ℂ) r ∩ H ⊆ points C.outer ∧
    ∀ t ∈ Ioo (x-r) (x+r), ∀ K ⊆ points V, IsCompact K →
      ∀ᶠ z in 𝓝[H] (t : ℂ), C.f z ∉ K

def matched (C : Corridor) (q : ℝ) (w : Word) (m : ℂ → ℝ) : Prop :=
  ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (x-r) (x+r),
    Tendsto (fun z => m (C.f z) - chi q * C.a z - w.mean q z)
      (𝓝[H] (t : ℂ)) (𝓝 0)

def comparison (C : Corridor) (V : Window) (q : ℝ) (w : Word) (m : ℂ → ℝ) : Prop :=
  Equivalent ((gffLaw V m).map (coordField C.obs C.f C.a (chi q)))
    ((w.field q).map (restrictField C.obs))

end Corridor

end IGBlueprint
