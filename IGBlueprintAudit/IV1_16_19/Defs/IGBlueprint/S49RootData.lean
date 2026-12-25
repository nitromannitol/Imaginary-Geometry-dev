import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S49SeparatedData

/-! Copies from `IGBlueprint/S49RootData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace Side

def rootHeight (s : Side) (K : ℝ) := s.select (period (dual K) - lam K) (lam K)
def rootLaw (s : Side) (K : ℝ) := gffLaw hWin (fun _ => s.rootHeight K)

def rootWord (s : Side) (K : ℝ) := s.select (Word.adjacent (K-6) 0) (Word.adjacent 0 (K-6))

end Side

def rootMap (x : ℝ) := translate x ∘ exchange
def rootBack (x : ℝ) := exchange ∘ translate (-x)

def rootSigned (K x : ℝ) (h : HField) :=
  let k := dual K
  Neg.neg (pullAdd hWin (fun z => (x : ℂ) - z⁻¹) (fun z => 2*chi k*z.arg - period k) h)

def rootBranch (K : ℝ) (s : Side) (x : ℝ) (v : Sph) (h : HField) :=
  (targetBranch K (s.rootWord K) (rootBack x v) (rootSigned K x h)).map (rootMap x)

def Side.rootCut (s : Side) (K : ℝ) (u : ℂ) (ε : ℝ) (g : HField) : OneCut :=
  let r := radialTarget K (s.rootWord K) u g
  let i := s.select 3 1
  ⟨u, r, i, sInf {t : ℝ≥0 | r.V i t - r.W t = s.select (fullTurn - ε) ε}⟩

/-- Intrinsicity includes changing the temporary close and the
positive affine freedom of the chart at the root. -/
def rooted (K : ℝ) (s : Side) (G : HGraph) :=
  let P := s.rootLaw K
  let w := s.rootWord K
  Measurable G ∧ Recovers P G id ∧ w.branching K ∧ w.balance K = 0 ∧
  (∀ᵐ h ∂P, IsChord half pole pole (G h) ∧ (G h).trace = closure half) ∧
  (∀ z, inHalf z → ∀ᵐ h ∂P, (G h).denseVisits z) ∧
  (∀ x, HasLawOn P (rootSigned K x) (w.field K) ∧
    ∀ v ∈ closure half, ∀ᵐ h ∂P, (G h).projectsTo half v (rootBranch K s x v h)) ∧
  (∀ u ∈ H, ∀ ε ∈ Ioo 0 fullTurn, ∀ᵐ h ∂P,
    let g := rootSigned K 0 h
    (s.rootCut K u ε g).resolves K g ((G h).map exchange)) ∧
  ∀ x : ℝ, ∀ a : ℝ, 0 < a → ∀ᵐ h ∂P,
    let F := translate x ∘ dilation a
    (G (pullAdd hWin (localCoord F) 0 h)).map F = G h

def rootFill (K : ℝ) (s : Side) := Classical.epsilon (rooted K s)

end IGBlueprint

end

end
