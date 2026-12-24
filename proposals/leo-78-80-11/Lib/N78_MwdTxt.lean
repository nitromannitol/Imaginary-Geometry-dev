import IGBlueprint.Lib.N78_MufTri
import IGBlueprint.Lib.N78_1FinOnc

/-!
# Node 78.1, `TwinStep`: the good pairs and the three plane steps

`Nice u x`: what is used of a pair; it holds almost surely (`nice_ae`). `Past`: the moving path passes the gate of the lens `m` before it leaves the region, and
the path which is drawn again is in the region up to there. For two nice pairs with the same `kept`, the first one with a hit:

* `PastStep`: `Past` holds.
* `LensStep`: the lenses of the seeds are the same.
* `CrossStep`: a crossing of the first pair in a cut gives a crossing of the second pair with the same held path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mwd
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf (Hit kept lensGate wOf)
open IGBlueprint.Lib.N78_SexFin (CutOf)
open IGBlueprint.Lib.N78_CrossPath (startPt)

attribute [-instance] IGBlueprint.curveTopology

/-- What is used of a pair of paths. -/
structure Nice (u : ℝ) (x : DirectedPair) : Prop where
  first : x.1 ∈ properCurves
  second : x.2 ∈ properCurves
  geo : stubGeometry x.1
  lifts : orderedLifts (liftA x) (liftB x) x
  tip : ∀ k : ℕ, singleTip x.1 (u - (k : ℝ))
  off : ∀ k : ℕ, (orderedPrefix x.1 (u - (k : ℝ))).finish ∉ x.2.trace
  once : ∀ k : ℕ, ∀ I : AnnularCut, CutOf I x.1 (u - (k : ℝ)) → ∃ t : ℝ, x.2.times (startPt I true) = {t}

theorem nice_ae {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) :
    ∀ᵐ x ∂P, Nice u x := by
  filter_upwards [hP.2.1, geometry_ae p P hp hP u hu, N77_1Fin.lifts_ordered p P hP, ae_all_iff.2 (tip_level hu),
    ae_all_iff.2 fun k : ℕ => tip_off p P hp hP u hu _ (tip_level hu k), ae_all_iff.2 (onceStep p P hp hP u hu)] with x h1 h2 h3 h4 h5 h6
  exact ⟨h1.1, h1.2, h2.2.1, h3, h4, h5, h6⟩

/-- The time at which the moving path comes to the gate of the lens `m` of the held path. -/
def gateTime (j : Bool) (m : ℕ) (x : DirectedPair) : ℝ := (pr x (!j)).firstTime {lensGate (pr x j) m}

/-- The moving path of `x` leaves the region after the gate; the moving path of `y` is in the region of `x` up to the gate. -/
def Past (e : Exp) (δ : Decor) (j : Bool) (m : ℕ) (x y : DirectedPair) (γ : Ray × Ray) : Prop :=
  gateTime j m x < arrive e x γ (!j) ∧ (pr y (!j)).run '' Icc 0 (gateTime j m y) ⊆ (obs e δ x γ).region

/-- **Open** (plane). The lenses before the last chamber lie in the region. -/
def PastStep : Prop := ∀ (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (k m : ℕ) (x y : DirectedPair) (γ : Ray × Ray), Nice u x → Nice u y →
  kept j (u - (k : ℝ)) m x = kept j (u - (k : ℝ)) m y → Hit e δ u D j k m x γ → Past e δ j m x y γ

/-- **Open** (plane). The lenses of the seeds are not before the last chamber. For `j = true` the lift of the first path is the same after the gate, since the
region lies in the unit disk. -/
def LensStep : Prop := ∀ (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (k m : ℕ) (x y : DirectedPair) (γ : Ray × Ray), Nice u x → Nice u y →
  kept j (u - (k : ℝ)) m x = kept j (u - (k : ℝ)) m y → Hit e δ u D j k m x γ → Past e δ j m x y γ →
    ∀ (i : Bool) (l : Lens), lensProp e y i l ↔ lensProp e x i l

/-- **Open** (plane). The crossing of the path which is drawn again. `σ`, `σ'`: times from which the two moving paths are the same. -/
def CrossStep : Prop := ∀ (e : Exp) (δ : Decor) (u : ℝ) (j : Bool) (k : ℕ) (x y : DirectedPair) (γ : Ray × Ray) (σ σ' : ℝ), Nice u x → Nice u y →
  Base e x γ → Base e y γ → obs e δ y γ = obs e δ x γ → pr y j = pr x j → orderedPrefix y.1 (u - (k : ℝ)) = orderedPrefix x.1 (u - (k : ℝ)) →
    σ ∈ Ico 0 (arrive e x γ (!j)) → σ' ∈ Ico 0 (arrive e y γ (!j)) → (pr y (!j)).part σ' 1 = (pr x (!j)).part σ 1 →
      ∀ (I : AnnularCut) (B : DirectedPair), cutProp (obs e δ x γ) x (u - (k : ℝ)) I → crossProp I x B → ∃ B' : DirectedPair, crossProp I y B' ∧ pr B' j = pr B j

end IGBlueprint.Lib.N78_Mwd
