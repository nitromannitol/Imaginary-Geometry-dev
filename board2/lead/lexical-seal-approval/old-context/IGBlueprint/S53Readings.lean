import IGBlueprint.OuterArcs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 53.2. The four parts of a turn are matched in the
prime-end coordinate, simultaneously at all the requested labels
and in every translate of the occupied band. -/
theorem n53_2 (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K)
    (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    let d := lowVisits K p z
    ∀ᵐ h ∂wpField p.r, ∀ i, h ∈ d.visited i → ∀ n,
      ∃ o : OuterView, o.valid (d.thinAt K h i n) := by
  sorry

namespace OuterView

def data (o : OuterView) :=
  (o.time,o.w,o.v,fun z => if z ∈ closure disc then o.f z else pole)

def mean (o : OuterView) (q : Seed) :=
  (CircleWord.reciprocal o.w o.v q.ρ).harmonic q.q (q.C+q.P)

def heights (o : OuterView) (K : ℝ) (p : Seed) :=
  let q := p.exteriorSeed K
  let h := fun x => o.mean q (cis x) + p.A*x
  let P := period p.q
  (∀ x ∈ Ioo o.v o.w, h x = -p.σ*x-lam p.q+P) ∧
    (∀ x ∈ Ioo o.w (o.v+fullTurn), h x = -p.σ*x+lam p.q+P/2)

/-- The regular part of the signed disk field at one observation.
The two logarithms vanish in imaginary part at the origin. -/
def read (o : OuterView) (p : Seed) (h : PlaneField) :=
  let F := localCoord o.f
  let l := logRatio D F (-o.time)
  let d := logDeriv D F (-o.time)
  pullAdd dWin F (fun u => p.A*(l u).im + p.b*(l u).re + p.σ*(d u).im) (-h)

def locates (o : OuterView) (c : ThinCut) :=
  if 2*lam c.p.q ≤ c.p.r then
    accesses o.f pole = {cpt o.v} ∧ o.w-o.v ∈ Ioo 0 fullTurn
  else ∀ j : ℤ,
    interior {x | o.impression x ∈ packedDeck j '' c.raw.trace} =
      Ioo (o.vertex (j-1)) (o.vertex j)

end OuterView

local instance outerMarkSigma : MeasurableSpace RegularMark := inferInstance
local instance outerPairSigma : MeasurableSpace RegularPair := inferInstance

def lowReadings (K : ℝ) (p : Seed) (z : SeedList) (i : ℕ) :=
  let d := lowVisits K p z
  let Q := d.event (wpField p.r) i
  let Z := d.record i
  let H₀ := d.realField i
  let q := p.exteriorSeed K
  let A := fun h => points (d.target h i)
  ∃ (o : WPField p.r → OuterView) (M : WPField p.r → PlaneField),
    Recovers Q Z (OuterView.data ∘ o) ∧
    GreenGiven Q (readSigma Q Z) H₀ M A ∧
    (∀ᵐ h ∂Q,
      let c := d.thinAt K h i (d.pin h i)
      (o h).valid c ∧ (o h).locates c ∧ (o h).heights K p ∧
        (o h).read p (M h) = regular dWin ((o h).mean q)) ∧
    Given Q (fun h => (Z h,CircleWord.reciprocal (o h).w (o h).v q.ρ))
      (fun h => (o h).read p (H₀ h))
      (fun y => gffLaw dWin (y.2.harmonic K (q.C+q.P)))

/-- 53.3. The signed height on each arc is a real number in
the recorded section. At a coincidence one interval is empty. -/
theorem n53_3 (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K)
    (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    ∀ i, lowReadings K p z i := by
  sorry

end IGBlueprint
