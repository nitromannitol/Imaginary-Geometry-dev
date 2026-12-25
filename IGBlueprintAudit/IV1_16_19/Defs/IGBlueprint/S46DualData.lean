import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.OccupiedStrip
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.LogDriving

/-! Copies from `IGBlueprint/S46DualData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def Seed.exteriorSeed (p : Seed) (K : ℝ) := inwardSeed K p.r p.b

def exteriorCoordinate (p : Seed) (K : ℝ) (x : WPField p.r) :=
  let q := p.exteriorSeed K
  invertedField q (reduceField q.r x.rep)

def PlaneRay.logInward (e : PlaneRay) (j : ℤ) : InwardLift :=
  ⟨fun t => (e.η t)⁻¹,fun t => deck j (-e.tipLog t)⟩

def InwardLift.packedPath (d : InwardLift) :=
  Curve.ofFun fun u => if u ≤ 0 then pt 1 else if u < 1 then
    packed (d.L (Real.log (u/(1-u)))) else pt (-1)

def PlaneRay.marksInward (e : PlaneRay) (c : Curve) :=
  ∃ j : ℤ,
    let d := e.logInward j
    let w := fun s => -e.U s + j*fullTurn
    let v := fun s => -e.V s + j*fullTurn
    d.packedPath = c ∧ d.valid ∧ d.time = id ∧ d.drives w ∧ d.separator w v

def inwardGraph (K : ℝ) (p : Seed) (G : PlaneField → Curve) :=
  let P := wpField p.r
  let q := p.exteriorSeed K
  let X := fun h => planeVersion q (exteriorCoordinate p K h)
  let Y := fun h : WPField p.r => G h.rep
  q.good ∧ q.a = p.A ∧ q.r = p.r ∧ q.μ = -p.b/Real.sqrt K ∧
    PlaneVersion q (planeVersion q) ∧ PlaneGraph q ∧
    Recovers P id Y ∧ HasLawOn P (fun h => (X h,exteriorCoordinate p K h)) (entrance q) ∧
    (∀ᵐ h ∂P, (X h).marksInward (Y h) ∧ (Y h).map expPacked = (X h).path.map invert) ∧
    ∀ U m, properData U m → ProperGraph q U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph q m V O U

end IGBlueprint

end

end
