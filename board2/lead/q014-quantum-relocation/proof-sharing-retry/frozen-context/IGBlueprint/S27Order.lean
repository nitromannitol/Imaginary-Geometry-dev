import IGBlueprint.GateLines

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A local boundary graph is specified by its joint law with the
actual side field on a larger cap. The countable list of caps allows
one to see a contact also from a genuine earlier record. -/

def Sector.withLift (V : Sector) (α : ℂ → ℝ) :=
  Lift (halfDisk V.r) V.f α ∧ ∀ z ∈ halfDisk V.r,
    Tendsto (V.turn z) (𝓝[≠] z) (𝓝 (α z))

def Sector.inv (V : Sector) (w : ℂ) :=
  Classical.epsilon fun z => z ∈ closure (halfDisk V.r) ∧ V.f z = w

structure RecordCap where
  chart : Sector
  arg : ℂ → ℝ
  old : ℝ
  incoming : ℝ
  finish : ℝ

namespace RecordCap

def segment (R : RecordCap) (b : Passage) : Curve :=
  Curve.ofFun fun t => pt (R.chart.inv (b.pos (R.incoming + t*(R.finish-R.incoming))))

def field (R : RecordCap) (k θ : ℝ) (h : HField) :=
  coordField (hCap 2) R.chart.f R.arg (chi k) (shift h (θ*chi k))

def valid (R : RecordCap) (e : Side) (a b : Passage) :=
  let V := R.chart
  V.r = 2 ∧ V.withLift R.arg ∧ a.gateArc R.old ∧ b.gateArc R.finish ∧
  R.incoming ∈ Ioo 0 R.finish ∧
  (∃ x y, V.realizes e a b R.old R.incoming x y ∧
    ∀ᶠ v in 𝓝[<] R.incoming,
      b.arg v R.incoming - V.turn (y v) 0 = e.select 0 π) ∧
  MapsTo V.f (closure (halfDisk 2)) H ∧
  (∃ u, R.old < u ∧ a.gateArc u ∧
    Disjoint (V.f '' halfDisk 2) (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 R.incoming) ∧
    V.f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆ a.pos '' Ioc R.old u) ∧
  V.f '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆ b.pos '' Ico 0 R.incoming ∧
  (∀ t ∈ Ico R.incoming R.finish, b.pos t ∈ V.f '' (closure H ∩ Metric.ball 0 1)) ∧
  b.pos R.finish ∈ V.f '' (closure H ∩ circle)

def covers (R : RecordCap) (a b : Passage) (s t : ℝ) :=
  R.old ≤ s ∧ t ∈ Ico R.incoming R.finish ∧ a.pos s = b.pos t ∧
    a.pos s ∈ R.chart.f '' (Complex.ofReal '' Ioo (-1) 1)

end RecordCap

def localReference (k : ℝ) (w : Word) :=
  (paired k w).map (fun x =>
    (x.1.through (outerCircle 1),restrictField (hCap 2) x.2))

def GatePair.sideGraph (g : GatePair) (k : ℝ) (e : Side) :=
  let P := g.steps.law
  let w := Word.one e.opp 0 (e.sign*g.height k / lam k - 2)
  let L := localReference k w
  Recovers L Prod.snd Prod.fst ∧
  ∃ (B : ℕ → Set HField) (R : ℕ → HField → RecordCap),
    (∀ i, MeasurableSet (B i) ∧
      let μ := P.restrict (B i)
      let obs := fun h => ((R i h).segment (g.second k h),(R i h).field k g.β h)
      AEMeasurable obs μ ∧ μ.map obs ≪ L ∧
      ∀ᵐ h ∂μ, (R i h).valid e (g.first k h) (g.second k h)) ∧
    ∀ᵐ h ∂P, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      ∃ i, h ∈ B i ∧ (R i h).covers (g.first k h) (g.second k h) p.1 p.2

/-- 27.4. All data of the comparison are fixed in an opening fiber.
Any countable set of closed tests can be specified in that fiber. -/
theorem n27_4 (k : ℝ) (e : Side) (g : GatePair) (hk : flowing k) (hg : g.ordered k e) :
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K := by
  sorry

end IGBlueprint
