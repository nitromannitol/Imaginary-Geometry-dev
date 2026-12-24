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
  earlyBanks K w v ∧ HasLawOn P h (w.field K) ∧
  ∀ᵐ g ∂P,
    let X := fullLift K w v (h g)
    let Z := rootBanks K s u g
    (X.map (coverIn v)).map (rootMap 0) = rootBranch K s 0 (pt u) g ∧
    ∀ t : Side, (Z t).map (coverOut v) = rootPhysical K s u g t

def Fusion.piCut (d : Fusion) : OneCut :=
  let i := sInf {i : ℕ | ∃ j : d.a.Idx, j.val = i ∧ d.a.ρ j = d.K-6}
  let t := sInf {t : ℝ≥0 | d.time < t ∧ d.r.V i t-d.r.W t = π}
  ⟨d.u,d.r,i,t⟩

/-- The points of the cover of `u` whose image lies outside the physical ball. -/
def awayFrom (u : ℂ) (r : ℝ) : Region := {x ∈ half | coverIn u x ∉ pt '' Metric.ball u r}

/-- A lift of the chart of the cut to the covers of the two targets. Two such lifts differ by one `coverShift`. One lift
for both banks is the common deck translation. -/
def OneCut.liftsTo (C : OneCut) (u : ℂ) (Φ : SphereMap) :=
  Φ (pt 0) = pt 0 ∧ ContinuousOn Φ (closure half) ∧
    EqOn (coverIn u ∘ Φ) (C.f ∘ coverIn C.v) (closure half)

def Fusion.targetGerm (d : Fusion) (C : OneCut) :=
  let X := d.r.path.map (diskToHalf d.u)
  let Y := fullLift d.K .bare C.v (C.field d.K d.g)
  let Z := geometricBanks d.K .bare C.v (C.field d.K d.g)
  let F := C.f ∘ coverIn C.v
  d.time < C.t ∧ C.gap = π ∧ C.f (pt C.v) = pt d.u ∧
    X.after ((d.r.arc C.t).map (diskToHalf d.u)) = Y.map F ∧
    ∃ r > 0, ∃ Φ : SphereMap, C.liftsTo d.u Φ ∧
      ∀ W : BankPair, W.encloses (fullLift d.K d.w d.u d.g) →
        ∀ s, (W s).through (awayFrom d.u r) = ((Z s).map Φ).through (awayFrom d.u r)

end IGBlueprint
