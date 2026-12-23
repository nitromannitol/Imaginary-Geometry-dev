import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N2_8

/-! # Node 79.1, second line: contacts with the old boundary and with the first line

Self-contained texts over main. All definitions are read at an annular cut `I` which is marked, separated and matched.
`LineOneArcT`: where line 1 meets the old edge. `TouchOrderB`: line 2 does not cross line 1, nor line 1 moved up by one
turn. `PocketUsual`, `PocketUsualLow`: half plane only; in a pocket of one of two flow lines of a field the other line is
a usual sample of a legal word (the two conclusions of `n5_3`). -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Line2Contacts

open IGBlueprint AnnularCut MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib InteractingSLE
open scoped NNReal ENNReal Real Classical

def Good (p : PairParameters) (I : AnnularCut) : Prop :=
  I.marked ∧ I.separated ∧ I.outer.matched p

/-- `A(t) = i tp` is a limit of earlier contacts of `A` with the edge, from below. -/
def Contacts (A : Curve) (t tp : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ t' ∈ Ioo (t-δ) t, ∃ y ∈ Ioo (tp-δ) tp, A.run t' = pt ((y:ℂ)*Complex.I)

/-- `A(t) = i tp` is a limit of earlier contacts of `A` with the edge, from above. -/
def ContactsAbove (A : Curve) (t tp : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ t' ∈ Ioo (t-δ) t, ∃ y ∈ Ioo tp (tp+δ), A.run t' = pt ((y:ℂ)*Complex.I)

/-- The point `i y` of the old edge is beyond the force mark after `k` turns of line 1, or on the other arc after
`k+1` turns. -/
def TurnArc (I : AnnularCut) (y : ℝ) : Prop :=
  ∃ k : ℕ, y ∈ Ioo (I.force + k*fullTurn) (I.driver + (k+1)*fullTurn) ∨
    y ∈ Ioo (I.driver - (k+1)*fullTurn) (I.force - (k+1)*fullTurn)

/-- Line 1 meets the old edge only in the arcs of `TurnArc`, and only if `r < 2λ`. -/
def LineOneArcT (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, I.lineBefore p h false A →
    ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base →
      p.r < 2*lam p.q ∧ ∃ y : ℝ, TurnArc I y ∧ A.run t = pt ((y:ℂ)*Complex.I)

/-- Line 2 does not cross line 1, nor line 1 moved up one turn. -/
def TouchOrderB (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve,
    I.lineBefore p h false A → I.lineBefore p h true B → ∀ t ∈ Ioo (0:ℝ) 1, ∀ T₀ ∈ Ioo (0:ℝ) 1,
      (∀ tp ∈ Ioo I.force (I.driver+fullTurn),
        A.run t = pt ((tp:ℂ)*Complex.I) → B.run T₀ = pt ((tp:ℂ)*Complex.I) → Contacts A t tp → Contacts B T₀ tp) ∧
      (∀ tp ∈ Ioo I.driver I.force,
        A.run t = pt (((tp - fullTurn : ℝ):ℂ)*Complex.I) → B.run T₀ = pt ((tp:ℂ)*Complex.I) →
          ContactsAbove A t (tp - fullTurn) → ContactsAbove B T₀ tp)

/-- A usual sample with its field. -/
def Usual (U : Set (Word × (Curve × HField))) (a : Stage) (w : Word) (h : HField) : Prop :=
  a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ ∧ N2_8.SimpleStage a ∧ (w,(a.path,h)) ∈ U

/-- At every rational point left of the root there is a pocket of the line of `wR`, and in it the line of `wL` is a
usual sample. -/
def PocketAt (U : Set (Word × (Curve × HField))) (k d : ℝ) (wL wR : Word) (g : HField) : Prop :=
  (graphPath k wL g).Simple ∧ (graphPath k wR (shift g (-d))).Simple ∧
  ∀ q : ℚ, (q:ℝ) < 0 → pt (q:ℂ) ∉ (graphPath k wR (shift g (-d))).trace ∧
    ∃ P : Pocket, P.ofChord (graphPath k wR (shift g (-d))) ∧ P.side = .left ∧ pt (q:ℂ) ∈ P.base ∧
      ∃ v, P.readsWord wL v (d/lam k - 2) ∧ ∃ a, Usual U a v (P.inPocket k g) ∧ P.branch (graphPath k wL g) = a.path

def PocketUsual : Prop :=
  ∀ k d : ℝ, flowing k → 0 < d → ∀ wL wR : Word, wL.legal → wR.legal → DiffBy k d wL wR →
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, (w,z) ∈ U) →
    ∀ᵐ g ∂wL.field k, PocketAt U k d wL wR g

/-- At every rational point right of the root there is a pocket of the line of `wL`, and in it the line of `wR` is a
usual sample. -/
def PocketAtLow (U : Set (Word × (Curve × HField))) (k d : ℝ) (wL wR : Word) (g : HField) : Prop :=
  (graphPath k wL g).Simple ∧ (graphPath k wR (shift g (-d))).Simple ∧
  ∀ q : ℚ, 0 < (q:ℝ) → pt (q:ℂ) ∉ (graphPath k wL g).trace ∧
    ∃ P : Pocket, P.ofChord (graphPath k wL g) ∧ P.side = .right ∧ pt (q:ℂ) ∈ P.base ∧
      ∃ v, P.readsWord wR v (d/lam k - 2) ∧ ∃ a, Usual U a v (P.inPocket k (shift g (-d))) ∧
        P.branch (graphPath k wR (shift g (-d))) = a.path

def PocketUsualLow : Prop :=
  ∀ k d : ℝ, flowing k → 0 < d → ∀ wL wR : Word, wL.legal → wR.legal → DiffBy k d wL wR →
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, (w,z) ∈ U) →
    ∀ᵐ g ∂wL.field k, PocketAtLow U k d wL wR g

theorem lineOneArcT (p : PairParameters) (hp : p.good) : LineOneArcT p := by
  sorry

theorem touchOrderB (p : PairParameters) (hp : p.good) : TouchOrderB p := by
  sorry

theorem pocketUsual : PocketUsual := by
  sorry

theorem pocketUsualLow : PocketUsualLow := by
  sorry

end IGBlueprint.Line2Contacts
