import DL78.CxWords
import DL78.PiecesChambers

/-! # Node 78.1, `cross_exists`, one statement: `IGBlueprint.E3.cx_term`
Your statement, `cx_term`: the chosen terminal data `cxTerm p j w` are a.e.-measurable in `w`, and a.e. they satisfy
`TermDraw`, the law is a probability and its curves start at the entry. GIVEN: `hH`, the held clauses (in particular a
terminal chamber exists), and `hc : TargetChange` (`#print` it): two records of one chamber at the far edge give one law.
`hc` is being proved by another group: use it, do not prove it. Since `cxTerm` is a `Classical.epsilon`, measurability
needs that the choice is forced: one terminal domain and entry (`pocket_last`, proved, in `PiecesChambers`), then one law
by `hc`. You must also construct a terminal word (no ready lemma is known to us) or take it from the resampling, and show
that the forced pair depends measurably on `w`. -/

/-! ## The words (`#print` and `#check` work on every name here)

Setting. `P` is a law of pairs of curves (`DirectedPair`) which has the resampling property `OrderedResampling p P`
(`P` is a probability, both curves are proper, and each curve given the other is the component law `pairComponents`,
whose crossing kernel is `AnnularCut.crossingKernel`, main, `S78AnnulusData.lean`).
An experiment `S : Source p J e` is a finite standard Borel measure space with a pair `S.X` of law `J = P`, two auxiliary
rays `S.Γ` and an independent uniform variable `S.U`. `S.trial δ u D ω : OuterTrial` is
`trialMap e δ u D (S.X ω) (S.Γ ω) (S.U ω)`, and `S.R δ u D := S.μ.map (S.trial δ u D)`. A trial has `test = true` exactly
when `Succeeds e δ u D x γ`, i.e. `Base e x γ` and `DeepCut u D (obs e δ x γ) x (cutLevel u D (obs e δ x γ))`
(theorem `trial_test`). On success the trial is `goodTrial`: `data` is the cut `cut (obs e δ x γ) x (u - level)` and
`crossing` is `Classical.epsilon (crossProp data x)` (theorems `PiecesChambers`: `cross_of_test`, `held_facts`).
`onSuccess R := R.restrict {x | x.test = true}`.
`δ : Decor` is the decoration of the outer datum; `TrueData p P δ` says that on `Base`, a.s., `δ.dec e` of the two lines
is `Datum.trueDec p e` of them.

For a colour `j` (`!j` is the other one; `pr x j` is the curve of colour `j` in a pair):
  `w = cxW j x = (x.data, pr x.crossing j)`   the cut and the HELD crossing;
  `cxC j x = pr x.crossing (!j)`              the MOVING crossing;
  `σ = onSuccess (S.R δ u D)`, `ρs = σ.map (cxW j)`;
  `cxLands j w = {B | B.finish ∈ w.1.receive (!j)}`   the moving curve ends on its receiver.
`w.1.disks w.2 (!j)` are the chambers between the held crossing and its turned copy (main). The TERMINAL chamber is the
one whose closure meets the far edge `w.1.oneEdge` (one set and one entry; `D.leave` is not determined).
  `TermDraw p j w (z, F)`: there are a terminal chamber `D` with `z = D.enter` and a word `v` with
      `w.1.terminalWord p (!j) w.2 D v`, and `F = (inChart D.chart (chordal p.q v)).map (fun B => B.through w.1.oneEdge)`,
      the flow line of that word in the chart of `D`, stopped at the far edge;
  `cxTerm p j w = Classical.epsilon (TermDraw p j w)`;
  `cxPref p j x = (cxC j x).through {(cxTerm p j (cxW j x)).1}`   the moving curve up to the entry of the terminal chamber;
  `cxRest p j x = (cxC j x).after (cxPref p j x)`;
  `cxPre p j σ = condDistrib (cxPref p j) (cxW j) σ`             the conditional law of the prefix given `w`;
  `cxDraw p j σ w = ((cxPre p j σ w).prod (cxTerm p j w).2).map (fun z => z.1.join z.2)`.
`CxHeldOK`, `CxTermOK`, `CxSplitOK` are the conclusions of `cx_held`, `cx_term`, `cx_split` (`#print` them).
`CutHeld p j w` = `w.1.marked ∧ w.1.separated ∧ w.1.outer.matched p ∧ (∃ B, w.1.crossing B ∧ pr B j = w.2) ∧
    ∃ D ∈ w.1.disks w.2 !j, (closure D.U ∩ w.1.oneEdge).Nonempty`.
`FlowPart I p A s ν` (`#print IGBlueprint.E3.FlowPart`) says of a law `ν` of the moving curve, `L = I.disks A s`,
`S = {D ∈ L | Disjoint (closure D.U) I.oneEdge}`: (1) there are fields `G D B` with the laws of the words `I.word p s A D`,
whose graph paths are the pieces `D.piece B`, independent over `D ∈ S`; (2) there are a terminal `D ∈ L` and a word `w`
with `I.terminalWord p s A D w` such that, with `F` as in `TermDraw`,
`Given ν (fun B => B.through {D.enter}) (fun B => B.after (B.through {D.enter})) (fun _ => F)` (main, `Laws.lean`: given
the part up to `D.enter`, the rest has law `F`); (3) a.s. the chambers of `S` are ordered by `prior`; (4) a.s.
`I.ordered` holds for the pair made of `A` and `B`.

`cross_exists` is assembled (file `DL78/CxRoot.lean`, compiled) from `cx_term`, `cx_split`, `cx_held`, `cx_flow`, `cx_rest`.
You prove ONE of them; do not prove the others, you may NOT use them unless your file states them.
If your statement is false as posed, stop and say why, with a counterexample or the missing premise. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_term (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) :
    CxTermOK p j (onSuccess (S.R δ u D)) := by
  sorry

end IGBlueprint.E3
