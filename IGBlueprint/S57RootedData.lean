import IGBlueprint.S50ProperData
import IGBlueprint.S63GraphsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def rootedComponents (K : ℝ) (s : Side) (u : ℂ) :=
  let w := s.rootWord K
  let v := -u⁻¹
  let P := s.rootLaw K
  let h := rootSigned K 0
  lowerProper K w v ∧ HasLawOn P h (w.field K) ∧
  ∀ᵐ g ∂P,
    let X := fullLift K w v (h g)
    let Z := rootBanks K s u g
    (X.map (coverIn v)).map (rootMap 0) = rootBranch K s 0 (pt u) g ∧
    ∀ t : Side, (Z t).map (coverOut v) = rootPhysical K s u g t

def Fusion.piCut (d : Fusion) : OneCut :=
  let i := sInf {i : ℕ | ∃ j : d.a.Idx, j.val = i ∧ d.a.ρ j = d.K-6}
  let t := sInf {t : ℝ≥0 | d.time < t ∧ d.r.V i t-d.r.W t = π}
  ⟨d.u,d.r,i,t⟩

def Fusion.targetGerm (d : Fusion) (C : OneCut) :=
  let X := d.r.path.map (diskToHalf d.u)
  let Y := fullLift d.K .bare C.v (C.field d.K d.g)
  let Z := geometricBanks d.K .bare C.v (C.field d.K d.g)
  let F := C.f ∘ coverIn C.v
  d.time < C.t ∧ C.gap = π ∧ C.f (pt C.v) = pt d.u ∧
    X.after ((d.r.arc C.t).map (diskToHalf d.u)) = Y.map F ∧
    ∃ r > 0, ∃ j : ℤ,
      ∀ s, let B := (d.joined s).map (coverShift j)
           (B.through (half \ pt '' Metric.ball (0 : ℂ) r)).map (coverIn d.u) =
           ((Z s).map F).through (half \ pt '' Metric.ball d.u r)

end IGBlueprint
