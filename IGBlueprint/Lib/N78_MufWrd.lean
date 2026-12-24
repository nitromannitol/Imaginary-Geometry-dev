import IGBlueprint.Lib.N78_MokTxt
import IGBlueprint.Lib.CurveBorel

/-! Node 78.1: words for the parts of `cross_exists`, from the other group (`proposals/w1-decorlaw-root/DL78/CxWords.lean`, commit 2ba2c0b715ef), text and names
unchanged. `CutHeld` is in `N78_MokTxt`.

On success the moving crossing `C` is cut at the entry of the terminal chamber: `C = pref.join rest`. The draw of
`cross_exists` is `cxDraw`: the prefix with its conditional law under success, joined with a fresh chordal flow line of
the terminal word, stopped at the far edge. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (j : Bool)

/-- Data and held crossing. -/
def cxW (x : OuterTrial) : AnnularCut × Curve := (x.data, pr x.crossing j)

/-- The moving crossing. -/
def cxC (x : OuterTrial) : Curve := pr x.crossing (!j)

/-- The curves which end on the receiver of the moving colour. -/
def cxLands (w : AnnularCut × Curve) : Set Curve := {B | B.finish ∈ w.1.receive (!j)}

/-- A terminal chamber: its entry and the law of the flow line of its terminal word, stopped at the far edge. -/
def TermDraw (w : AnnularCut × Curve) (t : Sph × Measure Curve) : Prop :=
  ∃ D ∈ w.1.disks w.2 (!j), (closure D.U ∩ w.1.oneEdge).Nonempty ∧ t.1 = D.enter ∧
    ∃ v : Word, w.1.terminalWord p (!j) w.2 D v ∧
      t.2 = (inChart D.chart (chordal p.q v)).map (fun B => B.through w.1.oneEdge)

def cxTerm (w : AnnularCut × Curve) : Sph × Measure Curve := Classical.epsilon (TermDraw p j w)

/-- The moving crossing up to the entry of the terminal chamber. -/
def cxPref (x : OuterTrial) : Curve := (cxC j x).through {(cxTerm p j (cxW j x)).1}

def cxRest (x : OuterTrial) : Curve := (cxC j x).after (cxPref p j x)

/-- Conditional law of the prefix given the data and the held crossing. -/
def cxPre (σ : Measure OuterTrial) [IsFiniteMeasure σ] : Kernel (AnnularCut × Curve) Curve :=
  condDistrib (cxPref p j) (cxW j) σ

def cxDraw (σ : Measure OuterTrial) [IsFiniteMeasure σ] (w : AnnularCut × Curve) : Measure Curve :=
  ((cxPre p j σ w).prod (cxTerm p j w).2).map (fun z => z.1.join z.2)

instance {p : PairParameters} {J : Measure DirectedPair} {e : Exp} (S : Source p J e) (δ : Decor) (u D : ℝ) :
    IsFiniteMeasure (onSuccess (S.R δ u D)) := by
  unfold onSuccess Source.R; infer_instance

variable (σ : Measure OuterTrial)

/-- The conclusion of `cx_held`. -/
def CxHeldOK : Prop := ∀ᵐ w ∂σ.map (cxW j), CutHeld p j w ∧ MeasurableSet (cxLands j w)

/-- The conclusion of `cx_term`. -/
def CxTermOK : Prop :=
  AEMeasurable (fun w => (cxTerm p j w).1) (σ.map (cxW j)) ∧
  AEMeasurable (fun w => (cxTerm p j w).2) (σ.map (cxW j)) ∧
  ∀ᵐ w ∂σ.map (cxW j), TermDraw p j w (cxTerm p j w) ∧ IsProbabilityMeasure (cxTerm p j w).2 ∧
    ∀ᵐ b ∂(cxTerm p j w).2, b.start = (cxTerm p j w).1

/-- The conclusion of `cx_split`. -/
def CxSplitOK : Prop :=
  AEMeasurable (cxPref p j) σ ∧ AEMeasurable (cxRest p j) σ ∧
  ∀ᵐ x ∂σ, cxC j x = (cxPref p j x).join (cxRest p j x) ∧
    (cxPref p j x).finish = (cxTerm p j (cxW j x)).1 ∧ (cxRest p j x).start = (cxTerm p j (cxW j x)).1 ∧
    cxC j x ∈ cxLands j (cxW j x)

end IGBlueprint.E3
