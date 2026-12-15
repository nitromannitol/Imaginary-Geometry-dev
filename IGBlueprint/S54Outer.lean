import IGBlueprint.S52Dimension

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! At a meeting of a and b take the side of b AWAY from a.
For b on the right its forward bank is the negative real ray
of this chart. The added chord is sampled in that chart after
fixing both passages. -/

structure PostGate where
  a : Passage
  b : Passage
  s : ℝ × ℝ
  t : ℝ × ℝ
  x : ℝ × ℝ

namespace PostGate

def valid (j : PostGate) :=
  let I := Icc j.s.1 j.t.1
  let J := Icc j.s.2 j.t.2
  I ⊆ j.a.I ∧ J ⊆ j.b.I ∧ InjOn j.a.pos I ∧ InjOn j.b.pos J ∧
    j.x.1 ∈ Ioo j.s.1 j.t.1 ∧ j.x.2 ∈ Ioo j.s.2 j.t.2 ∧
    IsLeast {p ∈ I ×ˢ J | j.a.pos p.1 = j.b.pos p.2} j.x

def further (j : PostGate) :=
  j.a.pos '' Ioo j.x.1 j.t.1 ∩ j.b.pos '' Ioo j.x.2 j.t.2

def outer (j : PostGate) (e : Side) (R : ℝ) (f : ℂ → ℂ) :=
  0 < R ∧ f 0 = j.b.pos j.x.2 ∧ ContinuousOn f (closure (halfDisk R)) ∧
    InjOn f (closure (halfDisk R)) ∧ DifferentiableOn ℂ f (halfDisk R) ∧
    Disjoint (f '' halfDisk R)
      (j.a.pos '' Icc j.s.1 j.t.1 ∪ j.b.pos '' Icc j.s.2 j.t.2) ∧
    (∀ x ∈ Ioo (0 : ℝ) R, f (e.opp.sign*x : ℝ) ∈ j.b.pos '' Ioo j.x.2 j.t.2 ∧
      f (e.sign*x : ℝ) ∈ j.b.pos '' Ioo j.s.2 j.x.2)

def reaches (j : PostGate) (k b : ℝ) (e : Side) :=
  let u := b/lam k
  let μ := adjLaw k (e.select (-u) (u-2)) (e.select (u-2) (-u))
  (∃ R f, j.outer e R f) ∧
    ∀ R f, j.outer e R f → ∀ r ∈ Ioo 0 R,
      ∃ C ⊆ j.further ∩ f '' (Complex.ofReal '' Ioo (-r) r),
        IsCompact C ∧ j.a.pos j.x.1 ∉ C ∧
        0 < μ {X | ∃ t ∈ Ioo (0 : ℝ) 1, (X.part 0 t).trace ⊆ pt '' Metric.ball 0 r ∧
          f (value (X.run t)) ∈ C}

end PostGate

/-- 54.1. The windows are on the two specified lifts.
The pair may consist of copies. Both orders are allowed. -/
theorem n54_1 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (b : ℝ)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hb : 0 < b) :
    ∀ᵐ x ∂P, ∀ (i l : ℤ) (e : Side) (s t v : ℝ × ℝ),
      let a := sheets p (θ 0) (γ x 0) i
      let c := sheets p (θ 1) (γ x 1) l
      let D := e.sign*(c.offset-a.offset)
      let j : PostGate := ⟨a,c,s,t,v⟩
      0 < D → D+b < 2*lp p.q → j.valid → j.reaches p.q b e := by
  sorry

end IGBlueprint
