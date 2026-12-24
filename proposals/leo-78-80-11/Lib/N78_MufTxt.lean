import IGBlueprint.Lib.N78_MufJoi
import IGBlueprint.Lib.N78_1FinSlw

/-!
# Node 78.1, `cx_flow`: the free pieces and the open parts

`FreePieces`: on success the moving crossing, given the data and the held crossing, has free pieces up to the last chamber. For `j = true` (the first path
moves) it needs that the region of the observation lies in the unit disk: `Base` finds the lenses on the lift `heldLift x.1`, which is normalised at the
first point of the FIRST path with `|z| ≥ 1`. If this point is in a complete chamber, success depends on the pieces and the statement is false.

The moving path is drawn again before its last chamber. `kept j s m x` is what is kept: the held path, the stub, and the moving path from the entrance of the
lens `m` of the held path on. `Hit`: success at the level `k` with the last chamber in the lens `m`.

* `CoverStep` (geometry): on success there is a hit, or there is no complete chamber.
* `TwinStep` (geometry): a hit, its data, its held crossing and the law of the rays do not change if the path is drawn again.
* `LawStep` (law): the new path has free pieces.
* `KeptMeas`, `HitMeas`: measurability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mok (full)

attribute [-instance] IGBlueprint.curveTopology

/-- **The free pieces of the moving crossing.** -/
def FreePieces : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ J : Measure DirectedPair, J = P → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
      (j = true → ∀ᵐ x ∂onSuccess (S.R δ u D), x.data.outer.region ⊆ pt '' Metric.ball 0 1) → CxHeldOK p j (onSuccess (S.R δ u D)) →
        ∃ K : AnnularCut × Curve → Measure Curve, Given (onSuccess (S.R δ u D)) (cxW j) (cxC j) K ∧
          ∀ᵐ w ∂(onSuccess (S.R δ u D)).map (cxW j), Pieces p w (!j) (K w)

/-- The point of the plane at which a path enters the lens `m` of `A`. -/
def lensGate (A : Curve) (m : ℕ) : Sph := expPacked (lensAt A m).entry

/-- What is kept of the pair: the held path, the stub at the level `s`, and the moving path from the entrance of the lens `m` on. -/
def kept (j : Bool) (s : ℝ) (m : ℕ) (x : DirectedPair) : Curve × Curve × Curve :=
  (pr x j, orderedPrefix x.1 s, (pr x (!j)).after ((pr x (!j)).through {lensGate (pr x j) m}))

/-- The law of the pair given what is kept. -/
def redraw (P : Measure DirectedPair) [IsFiniteMeasure P] (j : Bool) (s : ℝ) (m : ℕ) : Kernel (Curve × Curve × Curve) DirectedPair :=
  condDistrib id (kept j s m) P

/-- The data and the held crossing of the trial (the number for the field plays no role). -/
def wOf (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (x : DirectedPair) (γ : Ray × Ray) : AnnularCut × Curve := cxW j (trialMap e δ u D x γ 0)

/-- Success at the level `k`, with the last chamber in the lens `m` of the held path. -/
def Hit (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (k m : ℕ) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  Succeeds e δ u D x γ ∧ cutLevel u D (obs e δ x γ) = k ∧ (j = true → (obs e δ x γ).region ⊆ pt '' Metric.ball 0 1) ∧ m ∈ lensIdx (pr x j) ∧
    let w := wOf e δ u D j x γ
    ∃ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty ∧ w.1.logPoint (value D₀.enter) = lensGate (pr x j) m

/-- **Open** (geometry). On success there is no complete chamber, or the last chamber is in a lens of the held path. -/
def CoverStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  TrueData p P δ → ∀ (e : Exp) (D : ℝ) (j : Bool), ∀ᵐ x ∂P, ∀ γ : Ray × Ray, Succeeds e δ u D x γ →
    (j = true → (obs e δ x γ).region ⊆ pt '' Metric.ball 0 1) → (∃ D₀ ∈ (wOf e δ u D j x γ).1.disks (wOf e δ u D j x γ).2 (!j),
      (closure D₀.U ∩ (wOf e δ u D j x γ).1.oneEdge).Nonempty) →
      full (wOf e δ u D j x γ).1 (wOf e δ u D j x γ).2 (!j) = ∅ ∨ ∃ k m : ℕ, Hit e δ u D j k m x γ

/-- **Open** (geometry). The trial does not see the pieces before the last chamber. -/
def TwinStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  TrueData p P δ → ∀ (e : Exp) (D : ℝ) (j : Bool) (k m : ℕ), ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧
    ∀ x ∈ G, ∀ y ∈ G, kept j (u - (k : ℝ)) m x = kept j (u - (k : ℝ)) m y → ∀ γ : Ray × Ray, Hit e δ u D j k m x γ →
      Hit e δ u D j k m y γ ∧ wOf e δ u D j y γ = wOf e δ u D j x γ ∧ ∀ i : Bool, auxLaw p e y i = auxLaw p e x i

/-- **Open** (law). The path which is drawn again has free pieces before its last chamber: for every cut of the pair at the level `k` with the last chamber in
the lens `m`, and every map `c` which reads the moving crossing. -/
def LawStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) [IsProbabilityMeasure P], p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
  ∀ (j : Bool) (k m : ℕ), ∀ᵐ x ∂P, ∀ (I : AnnularCut) (B : DirectedPair), I.stub = orderedPrefix x.1 (u - (k : ℝ)) → I.time = u - (k : ℝ) → I.marked →
    I.separated → I.stubMark → crossProp I x B → CutHeld p j (I, pr B j) → (j = true → I.outer.region ⊆ pt '' Metric.ball 0 1) → m ∈ lensIdx (pr x j) → ∀ D₀ ∈ I.disks (pr B j) (!j), (closure D₀.U ∩ I.oneEdge).Nonempty →
      I.logPoint (value D₀.enter) = lensGate (pr x j) m → ∀ c : DirectedPair → Curve, Measurable c →
        (∀ᵐ y ∂redraw P j (u - (k : ℝ)) m (kept j (u - (k : ℝ)) m x), ∃ B' : DirectedPair, crossProp I y B' ∧ pr B' j = pr B j ∧ c y = pr B' (!j)) →
          Pieces p (I, pr B j) (!j) ((redraw P j (u - (k : ℝ)) m (kept j (u - (k : ℝ)) m x)).map c)

/-- **Open** (measurability). -/
def KeptMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
  ∀ (j : Bool) (k m : ℕ), AEMeasurable (kept j (u - (k : ℝ)) m) P

/-- **Open** (measurability). -/
def HitMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (D : ℝ) (κ : Kernel DirectedPair (Ray × Ray)) [IsMarkovKernel κ],
    (∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) → ∀ (j : Bool) (k m : ℕ),
      NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Hit e δ u D j k m q.1 q.2} (P ⊗ₘ κ)

end IGBlueprint.Lib.N78_Muf
