import IGBlueprint.S56Ordinary
import IGBlueprint.S05

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def twoDistance (θ : ℝ) :=
  sInf (range fun n : ℤ => |θ * chi 2 - n * period 2|)

def twoAngle (θ : ℝ) :=
  let z := twoDistance θ
  if z < lam 2 then contactDimension 2 z else 1

/-- 56.8. Both stopped traces belong to the very same field.
The condition is on a nonempty intersection in the open half-plane. -/
theorem n56_8 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (x y θ φ : ℝ) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (A B : Ω → Curve) (hA : BoundaryLine 2 b x θ P h A) (hB : BoundaryLine 2 b y φ P h B) :
    period 2 = 2*lam 2 ∧ twoDistance (θ-φ) ∈ Icc 0 (lam 2) ∧
    ∀ᵐ ω ∂P,
      let E := H ∩ (A ω).finiteTrace ∩ (B ω).finiteTrace
      (twoDistance (θ-φ) = lam 2 → E = ∅) ∧
      (E.Nonempty → dimH E = ENNReal.ofReal (twoAngle (θ-φ))) := by
  sorry

def Radial.openGap (a : Radial) := ∀ t > 0, a.oneGap t ∈ Ioo 0 fullTurn

/-- 56.11. Positivity alone cannot give simplicity at six. -/
theorem n56_11 (μ w : ℝ) :
    (∀ q ρ : ℝ, ordinary q → avoid q ≤ ρ → ∀ v ∈ Icc 0 fullTurn,
      ∀ᵐ a ∂OneRadial q ρ μ w v,
        a.openGap ∧ a.path.Simple ∧ a.path.openTrace ⊆ disc) ∧
    ∀ v, sidedStart v → ∀ᵐ a ∂OneRadial 6 2 μ w v,
      a.openGap ∧ dimH (a.path.finiteTrace ∩ a.original) = ENNReal.ofReal (2/3) ∧
      (a.path.exactLevel (D \ {0}) 2).Nonempty := by
  sorry

def diskFlow (k a β : ℝ) := Seed.flow k (a-2*chi k) β

/-- 56.12. Using the disk coefficient without conversion
would ask for a hit on a protected interval. -/
theorem n56_12 (k a β w v : ℝ) (hk : flowing k) (hv : sidedStart v) :
    let p := diskFlow k a β
    p.a = a ∧ p.r = fullTurn*(a-chi k) ∧ (p.good ↔ chi k < a) ∧
    (diskFlow k 0 β).ρ = k-6 ∧ k-6 < -2 ∧
    let x := 3*chi 3/2
    let s := diskFlow 3 x β
    s.ρ = -3/2 ∧ s.r/chi 3 = π ∧ (Seed.flow 3 x β).r/chi 3 = 5*π ∧
    2*lp 3/chi 3 = 3*π ∧ 5*π*chi 3/lam 3-2 = 1/2 ∧
    (∀ᵐ a ∂OneRadial 3 s.ρ (-s.μ) w v,
      dimH (a.originalLevel 1) = ENNReal.ofReal (5/6)) ∧
    ∀ᵐ c ∂adjLaw 3 0 (1/2), c.openTrace ⊆ half := by
  sorry

/-- 56.13. On the same impossible angle, the allowed value 1
misses two distinct zero-dimensional answers. -/
theorem n56_13 (μ w v : ℝ) (hv : sidedStart v) :
    twoAngle π = 1 ∧ lam 2 / chi 2 = π ∧
    ((2+2)*lam 8-period 2/2)/chi 2 = π ∧
    (∀ᵐ a ∂wpLaw 2 (-1) μ,
      let E := a.path.exactLevel ({0}ᶜ) 2
      E = ∅ ∧ dimH E = 0) ∧
    (let p := counterSource 8 2 μ
     ∀ᵐ h ∂wpField p.r,
       let X := (conicalPath 8 p h.rep).map expPacked
       let E := X.exactLevel (bankUnion p (sectorWalls p h.rep)) 2
       E.Nonempty ∧ E.Countable ∧ dimH E = 0) ∧
    ∀ᵐ a ∂OneRadial 8 2 (-μ) w v, a.firstCircle true = ∅ ∧
      (a.typeLevel false 2).Nonempty := by
  sorry

end IGBlueprint
