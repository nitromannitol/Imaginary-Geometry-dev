import IGBlueprint.Lib.N78_MxyTie
import IGBlueprint.Lib.N78_MxwStp

/-!
# Node 78.1, `cx_mass`, `WordStepT`: the cut

On a witness let `F` be the chart of the last chamber `D₀` in the lens, `φ` its coordinate, `g` the harmonic part of the record and `v` a terminal word. Both sides of
`v.mean = g ∘ φ - χ a` are harmonic and grow slowly, so it is enough to compare the limits at all real `x` except finitely many.

* `x` off the edge (`D₀.chart x ∉ oneEdge`): the sides of the stub and the wall next to them. `HeadWordStep` reads the limit from `N78_Mxw.VanishStep`.
* `x` on the edge: both sides are compared with one table, `EdgeTab`. Forward and backward mean that `x` runs along the line with growing or falling time. The rows, before the turn
  at the end of the chart is added:
    the line `L` and its continuation `Cn`, forward `-λ`, backward `λ`;   the line `Lh` of angle `θ = turn p j σ`, forward `-λ - θ χ`, backward `λ - θ χ`;
    the wall (the rest of the held path), the height of the word of the line.
  The turn at the end of the chart: `+2πχ` for `x < 0` in the rows forward and on the right wall, `-2πχ` for `0 < x` in the rows backward and on the left wall.
  `EdgeWordStep` (observation): `v` has the heights of the table. `EdgeMeanStep` (ties): `g ∘ φ - χ a` has the limits of the table.

`TiesOnce` has no clause for the side of the stopped line after its last contact `y ≠ 0` with a wall next to the wall beyond `y`. The stub does this. `VanishStep` contains
this tie and the tie at the tip, so `HeadWordStep` starts from it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myz
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-! ### The table on the edge -/

/-- The turn at the end of the chart, in the rows forward and on the right wall. -/
def turnF (q x : ℝ) : ℝ := if x < 0 then 2 * π * chi q else 0

/-- The turn at the end of the chart, in the rows backward and on the left wall. -/
def turnB (q x : ℝ) : ℝ := if 0 < x then -(2 * π * chi q) else 0

/-- Near `x` the map `φ` runs along `c` with growing (falling) time. -/
def Fwd (φ : ℂ → ℂ) (c : Curve) (x : ℝ) : Prop := ∃ s t : ℝ, x ∈ Ioo s t ∧ RunsFwd φ c s t
def Bwd (φ : ℂ → ℂ) (c : Curve) (x : ℝ) : Prop := ∃ s t : ℝ, x ∈ Ioo s t ∧ RunsBwd φ c s t

/-- **The table**: `b` is the height at the point `x` of the edge. -/
def EdgeTab (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (k : Three) (φ : ℂ → ℂ) (x b : ℝ) : Prop :=
  let L := Ray.limitPath hWin zm k.1
  let Lh := Ray.limitPath hWin zh k.2.2
  let θ := turn p j σ
  ((Fwd φ L x ∨ Fwd φ k.2.1 x) ∧ b = -lam p.q + turnF p.q x) ∨
  ((Bwd φ L x ∨ Bwd φ k.2.1 x) ∧ b = lam p.q + turnB p.q x) ∨
  (Fwd φ Lh x ∧ b = -lam p.q - θ * chi p.q + turnF p.q x) ∨
  (Bwd φ Lh x ∧ b = lam p.q - θ * chi p.q + turnB p.q x) ∨
  ((φ x).im = 0 ∧ 0 < (φ x).re ∧ b = (movingWord p j).heights p.q (φ x).re + turnF p.q x) ∨
  ((φ x).im = 0 ∧ (φ x).re < 0 ∧ b = (movingWord p j).heights p.q (φ x).re + turnB p.q x)

/-! ### The frame -/

/-- A condition on the field at a pair. The corrected texts of `cx_mass` ask that the seed line joins the boundary line (`N78_Myu.JoinedAt`, `N78_Myv.WitnessM`); the old ones ask nothing.
Everything here holds for any such condition. -/
abbrev Cond := PairParameters → Exp → Bool → DirectedPair → HField → Prop

/-- `OnWit` for the fields with the condition `K`. -/
def OnWitC (K : Cond) (p : PairParameters) (u : ℝ) (δ : Decor) (e : Exp) (D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair)
    (R : HField → DirectedPair → Ray × Ray → Prop) : Prop :=
  ∀ᵐ h ∂(movingWord p j).field p.q, K p e j x h → ∀ x' γ, Witness p e δ u D j G x h x' γ → R h x' γ

/-- The property `R` of the field, the data, the last chamber, its terminal word and its chart in the lens holds for almost every field on every witness. The conclusions
of `EdgeStep` may be used. -/
def OnCham (K : Cond) (p : PairParameters) (u : ℝ) (δ : Decor) (e : Exp) (D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair)
    (Cn : HField → Curve) (S : Stop) (R : HField → AnnularCut × Curve → Chamber → Word → SphereMap → Prop) : Prop :=
  OnWitC K p u δ e D j G x fun h x' γ =>
    let w := wOf e δ u D j x' γ
    let E := edgeOf (lensM e j x) (obs e δ x' γ)
    let r := recAt p e j x Cn S h
    GoesOn (zM e j x) (threeAt p e j x Cn h) → EdgeOK (zM e j x) (zH e j x) (threeAt p e j x Cn h) E →
    S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
        ∀ F, ChamberFits (lensM e j x) w.1 D₀ (recSet (zM e j x) (zH e j x) r) E r.2.finish F → R h w D₀ v F

/-- `EdgeStep` for the fields with the condition `K`. -/
def EdgeClaimC (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  OnWitC K p u δ e D j G x fun h x' γ => GoesOn (zM e j x) (threeAt p e j x Cn h) ∧
    EdgeOK (zM e j x) (zH e j x) (threeAt p e j x Cn h) (edgeOf (lensM e j x) (obs e δ x' γ))

/-- `WordStep` for the fields with the condition `K`. -/
def WordClaimC (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → ∀ g, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn S g → OnWitC K p u δ e D j G x fun h x' γ =>
    let w := wOf e δ u D j x' γ
    let E := edgeOf (lensM e j x) (obs e δ x' γ)
    let r := recAt p e j x Cn S h
    S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
        ∀ F, ChamberFits (lensM e j x) w.1 D₀ (recSet (zM e j x) (zH e j x) r) E r.2.finish F →
          N78_Mxw.Opens (movingWord p j) r.2.finish v ∧ ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∀ z ∈ H, v.mean p.q z = g r (localCoord F z) - chi p.q * a z

/-- `g ∘ F - χ a` has the limit `b` at the real point `x`. -/
def Reach (q : ℝ) (g : ℂ → ℝ) (F : SphereMap) (a : ℂ → ℝ) (x b : ℝ) : Prop :=
  Tendsto (fun z => g (localCoord F z) - chi q * a z) (𝓝[H] (x : ℂ)) (𝓝 b)

/-- The values off the edge, except at the points of `E₀`: the heights of `v`; on the wall the argument is 0. -/
def OffEdge (q : ℝ) (g : ℂ → ℝ) (I : AnnularCut) (D₀ : Chamber) (v : Word) (F : SphereMap) (a : ℂ → ℝ) (E₀ : Finset ℝ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → x ∉ E₀ → D₀.chart (realPt x) ∉ I.oneEdge →
    Reach q g F a x (v.heights q x) ∧ ((localCoord F x).im = 0 → Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0))

/-! ### The open parts

In each of them the condition `K` is the one which the coordinator chooses: `N78_Myz.joined`, `N78_Myz.merged` (N78_MyzTop); without a condition the parts would need more than is known. -/

def HeadWordClaim (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → ∀ g, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn S g → OnCham K p u δ e D j G x Cn S fun h w D₀ v F =>
    ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∃ E₀ : Finset ℝ, OffEdge p.q (g (recAt p e j x Cn S h)) w.1 D₀ v F a E₀

/-- **Open** (plane, one chart). Off the edge: the two sides of the stub and the wall next to it. All values come from `VanishStep`; it remains to compare the chart `F` with the
chart of the head, and the marks of the terminal word with those of the word after the head. -/
def HeadWordStep (K : Cond) : Prop := N78_Mxw.VanishStep → ForPairs (HeadWordClaim K)

def EdgeWordClaim (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → OnCham K p u δ e D j G x Cn S fun h w D₀ v F =>
    ∃ E₀ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ w.1.oneEdge →
      EdgeTab p j (e.side j) (zM e j x) (zH e j x) (threeAt p e j x Cn h) (localCoord F) t (v.heights p.q t)

/-- **Open** (observation). On the edge the terminal word has the heights of the table. No harmonic function occurs. -/
def EdgeWordStep (K : Cond) : Prop := ForPairs (EdgeWordClaim K)

def EdgeMeanClaim (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → ∀ g, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn S g → OnCham K p u δ e D j G x Cn S fun h w D₀ v F =>
    let tab := EdgeTab p j (e.side j) (zM e j x) (zH e j x) (threeAt p e j x Cn h) (localCoord F)
    ∀ a : ℂ → ℝ, Lift H (localCoord F) a → ∀ E₀ : Finset ℝ, OffEdge p.q (g (recAt p e j x Cn S h)) w.1 D₀ v F a E₀ →
      (∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ w.1.oneEdge → ∃ b, tab t b) →
        ∃ E₁ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₁ → D₀.chart (realPt t) ∈ w.1.oneEdge → ∀ b, tab t b → Reach p.q (g (recAt p e j x Cn S h)) F a t b

/-- **Open** (ties). On the edge the mean has the limits of the table. The hypotheses give the values next to the edge on both sides of the tip, and the kind of the wall at all but
finitely many points; the integers are carried along the edge by the ties of `RecValued`. -/
def EdgeMeanStep (K : Cond) : Prop := ForPairs (EdgeMeanClaim K)

/-- (Law, one field.) The harmonic part of the record grows slowly in every chart of a component. Proved in `N78_MyzGro`. -/
def GrowStep : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g →
    ∀ᵐ h ∂(movingWord p j).field p.q, let r := record p j σ zm zh Cn S h
      ∀ F : SphereMap, (∃ z₀ ∈ H \ recSet zm zh r, Extended F half (pt '' connectedComponentIn (H \ recSet zm zh r) z₀)) → ∀ s : ℝ,
        N26_2.chartBound (fun z => g r (localCoord F z)) s ∧ N26_2.chartBound (fun z => g r (localCoord F (N43_5Fin.ivt z))) s

def OpensClaim (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → OnCham K p u δ e D j G x Cn S fun h _ _ v _ => N78_Mxw.Opens (movingWord p j) (recAt p e j x Cn S h).2.finish v

/-- (Words.) The weights of the terminal word at the tip. Proved in `N78_MyzOpn`. -/
def OpensStep (K : Cond) : Prop := ForPairs (OpensClaim K)

end IGBlueprint.Lib.N78_Myz
