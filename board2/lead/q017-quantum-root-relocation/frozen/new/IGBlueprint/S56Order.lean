import IGBlueprint.S53Dual

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Use one clock, that of the packed lift, both for the wall
tests and for the projected path. The clock of Curve.map may
be different. The open middle access is taken from one side. -/

def middleAccess (Y : ℝ → Sph) (z : Sph) (t : ℝ) (G : Region) :=
  let U := zeroComponent (Y '' Icc 0 t)
  G ⊆ U ∧ z ∈ closure G ∧
  ∃ f, Extended f disc U ∧ f (pt 0) = pt 0 ∧
    ∃ v ∈ unitCircle, f v = z ∧ Tendsto (InverseOn f disc) (𝓝[G] z) (𝓝 v) ∧
      ∃ u : ℝ → Sph, ContinuousOn u (Icc t 1) ∧ MapsTo u (Icc t 1) (closure disc) ∧
        (∀ s ∈ Icc t 1, f (u s) = Y s) ∧
        ∀ s ∈ Ioc t 1, Y s = z → u s = v

def pastWall (X : Curve) (z : ℂ) (a : Passage) (i : ℤ) (up : Bool) (t : ℝ) :=
  let Y := expPacked ∘ X.run
  let x := pt (Complex.exp z)
  let L := deck i '' range a.pos
  let S := deck i '' (if up then a.above else a.below)
  z ∈ L ∧
  ∃ F : ℂ ≃ₜ ℂ, F z = 0 ∧ F '' L = range (fun x : ℝ => (x : ℂ)) ∧ F '' S = H ∧
    ∃ ε > 0,
      let N := F ⁻¹' Metric.ball (0 : ℂ) ε
      let G := (pt ∘ Complex.exp) '' (S ∩ N)
      InjOn Complex.exp N ∧
      L ∩ N ⊆ deck i '' (X.part 0 t).onLog ∧
      middleAccess Y x t G ∧
      ∀ s ∈ Ioc t 1, Y s = x → s ∈ closure {q ∈ Ioc t 1 | Y q ∈ G}

def incidentBands (p : Seed) (d : Walls) (z : ℂ) :=
  {i : ℤ | z ∈ deck i '' sectorClosed p d}

def orderedBands (p : Seed) (d : Walls) (X : Curve) :=
  let b := wallLines p d
  ∀ z,
    let I := incidentBands p d z
    let Z := fun i => packed (deck (-i) z)
    let T := fun i => X.firstTime {Z i}
    let Y := expPacked ∘ X.run
    I.Nontrivial →
      I.Finite ∧ OrdConnected I ∧
      (∀ i ∈ I, X.times (Z i) = {T i}) ∧
      T '' I = {q ∈ unitInterval | Y q = pt (Complex.exp z)} ∧
      (StrictMonoOn T I ∨ StrictAntiOn T I) ∧
      ∀ i ∈ I, ∀ j ∈ I, |j-i| = 1 → ∀ t ∈ Ioo (T i) (T j),
        pastWall X z (if i < j then b.2 else b.1) i (decide (i < j)) t

/-- 56.2. The old index is i, the next one j. A visit from an
unrelated access on the other side is excluded. -/
theorem n56_2 (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K)
    (hr : p.r ∈ Ioo (period p.q/2) (2*lam K)) :
    ∀ᵐ h ∂wpField p.r, orderedBands p (sectorWalls p h.rep) (lowStrip K p h.rep) := by
  sorry

end IGBlueprint
