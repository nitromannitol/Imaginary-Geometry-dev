import IGBlueprint.S50Proper
import IGBlueprint.S63Graphs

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

/-- 57.2. The passive opening mark is kept when its weight
vanishes. At a full fusion, condition on the actual prefix. -/
theorem n57_2 (K : ℝ) (hK : narrow K) :
    (∀ s : Side, ∀ u ∈ H, rootedComponents K s u ∧
      (s.rootWord K).branching K) ∧
    ∀ w : Word, w.branching K → ∀ u ∈ H,
      onFusion K w u (fun s h =>
        rootedComponents K s Complex.I ∧
        (rootBanks K s Complex.I h).occupiedAt (-Complex.I⁻¹)
          (fullLift K (s.rootWord K) (-Complex.I⁻¹) (rootSigned K 0 h))) := by
  sorry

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

/-- 51.4. The subsequent separated cut retains both complete
banks before selecting the cells in the target neighborhood. -/
theorem n51_4 (K : ℝ) (w : Word) (e : BoundaryList) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (he : e.good) (hu : u ∈ H) :
    let d := fun g => fusedAt K w g u
    let c := Fusion.piCut ∘ d
    let field := fun g => (c g).field K g
    let Z := fun g => geometricBanks K .bare (c g).v (field g)
    Conditional (w.field K)
      (fun g => ((d g).code,oneMark (d g).r (c g).index (c g).t,Z g)) id
      (fun z M => ∃ D, coverGraphs K .bare (cis (π/2)) z.2.2 D
         (M.map field) ∧ ∀ B ∈ z.2.2.disks, criticalDisk K (D B)) ∧
    ∀ᵐ g ∂w.field K, (d g).targetGerm (c g) := by
  sorry

end IGBlueprint
