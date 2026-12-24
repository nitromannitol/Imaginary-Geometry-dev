import IGBlueprint.Lib.N78_MybCod
import IGBlueprint.Lib.N78_MybLnd
import IGBlueprint.Lib.N78_MucEnd

/-!
# Node 78.1, the means: `PairMeasurableSecond`

`corrAnaSecond`: where a chamber of the second path is entered by the first path, the graph of `cellCorr` is a projection of a Borel set.
`pairMeasurableSecond`: the description of the pair from the second path is a.e. measurable (the words of `pair_aemeasurable` with the flag `true`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Myb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mhg
open IGBlueprint.E3 (cellCorr cellDomain heldValue pairValue HeldValueAt)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk lk_ex Rd rd_ex Ze ze_ex read_ana Lgp lgp_std lk_meas)

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {p : PairParameters}

/-- The words of `N78_Muc.CorrAna` with the second path held and the first path moving. -/
def CorrAnaSecond (p : PairParameters) : Prop := Ana fun z : ((AnnularCut × DirectedPair) × ℂ) × ℝ =>
  N78_Muc.GoodPair z.1.1.1 z.1.1.2 ∧ (∃ D ∈ z.1.1.1.disks z.1.1.2.2 false, z.1.2 ∈ cellDomain z.1.1.1 D ∧ (z.1.1.2.1.openTrace ∩ D.U).Nonempty) ∧
    cellCorr p z.1.1.1 z.1.1.2.2 false z.1.1.2.1 z.1.2 = z.2

/-- The parameters and the codes. -/
abbrev Prs := ((AnnularCut × DirectedPair) × ℂ) × ℝ
abbrev Cds := (Lgp × IGBlueprint.Piece.PhiC) × ((Edg × Pth) × ((ℝ × ℝ) × Dat))

/-- **Where a chamber of the second path is entered, the correction has an analytic graph.** -/
theorem corrAnaSecond (hp : p.good) : CorrAnaSecond p := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 := lgp_std
  have i4 : CompleteSpace Sph := complete_of_compact
  have i5 : StandardBorelSpace Maps := inferInstance
  have i6 : StandardBorelSpace Pth := inferInstance
  have i7 : StandardBorelSpace Edg := edg_std
  have i8 : StandardBorelSpace Dat := inferInstance
  have hX : Measurable fun w : Prs × Cds => w.1.1.1.2 := measurable_fst.fst.fst.snd
  have hX1 : Measurable fun w : Prs × Cds => w.1.1.1.2.1 := measurable_fst.comp hX
  have hX2 : Measurable fun w : Prs × Cds => w.1.1.1.2.2 := measurable_snd.comp hX
  have h1 : Ana fun w : Prs × Cds => w.1.1.1.1.marked ∧ Rd w.1.1.1.1 w.2.1.1 ∧ Ze w.1.1.1.1 w.2.1.2 :=
    (read_ana N78_Muc.marked_an).comp (f := fun w : Prs × Cds => (w.1.1.1.1, w.2.1.1, w.2.1.2)) (by fun_prop)
  have h2 : Ana fun w : Prs × Cds => w.1.1.1.1.marked ∧ Rdg w.1.1.1.1 w.2.2.1.1 :=
    (rdg_ana N78_Muc.marked_an).comp (f := fun w : Prs × Cds => (w.1.1.1.1, w.2.2.1.1)) (by fun_prop)
  have h3 : Ana fun w : Prs × Cds => 0 < w.1.1.1.1.modulus ∧ w.1.1.1.1.ordered (w.1.1.1.2.1, w.1.1.1.2.2) :=
    (ord_ana false).comp (f := fun w : Prs × Cds => ((w.1.1.1.1, w.1.1.1.2.2), w.1.1.1.2.1)) ((measurable_fst.fst.fst.fst.prodMk hX2).prodMk hX1)
  have h4 : Ana fun w : Prs × Cds => (pole ∉ w.1.1.1.2.1.trace ∧ pole ∉ w.1.1.1.2.2.trace) ∧ (Lk w.2.2.1.2 w.1.1.1.2.2 ∧ Bas w.1.1.1.1 w.2.2.1.2 w.2.2.2.1.1 w.2.2.2.1.2) :=
    .of_meas (((measurableSet_setOfPred.1 (in_meas hX1 measurable_const)).not.and (measurableSet_setOfPred.1 (in_meas hX2 measurable_const)).not).and
      ((measurableSet_setOfPred.1 (lk_meas (by fun_prop) hX2)).and (measurableSet_setOfPred.1 (bas_meas (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))))
  have h5 : Ana fun w : Prs × Cds => CodB p false w.1.1.1.1 w.1.1.1.2.2 w.1.1.1.2.1 w.1.1.2 w.1.2 w.2.1.1 w.2.2.1.1 w.2.2.1.2 w.2.2.2.1 w.2.2.2.2 :=
    .of_meas (codB_meas hp (by fun_prop) hX2 hX1 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  refine ((h1.and h2).and (h3.and (h4.and h5))).ex.congr fun z => ?_
  constructor
  · rintro ⟨⟨⟨L, ζ⟩, ⟨E, β⟩, b, c⟩, ⟨⟨a1, a2, -⟩, -, a3⟩, ⟨-, a4⟩, ⟨⟨a5, a6⟩, a7, a9⟩, a8⟩
    exact ⟨⟨a1, a4, a5, a6⟩, (codB_iff (s := false) hp a1 a4 a2 a3 a7 (fun _ => a9) _).1 ⟨c, a8⟩⟩
  · rintro ⟨⟨a1, a4, a5, a6⟩, h⟩
    obtain ⟨L, hL⟩ := rd_ex a1
    obtain ⟨ζ, hz⟩ := ze_ex a1
    obtain ⟨E, hE⟩ := rdg_ex a1
    obtain ⟨β, hβ⟩ := lk_ex (a4.1 true).1 a6
    have hb : Bas z.1.1.1 β (z.1.1.1.nearestBase z.1.1.2.2 .right) (z.1.1.1.nearestBase z.1.1.2.2 .left) :=
      (bas_iff a1.2.2.2.2.2.2.1 hβ (a4.1 true).2.1).2 ⟨rfl, rfl⟩
    obtain ⟨c, hc⟩ := (codB_iff (s := false) (b := (_, _)) hp a1 a4 hL hE hβ (fun _ => hb) _).2 h
    exact ⟨((L, ζ), (E, β), (_, _), c), ⟨⟨a1, hL, hz⟩, a1, hE⟩, ⟨a1.2.2.2.1, a4⟩, ⟨⟨a5, a6⟩, hβ, hb⟩, hc⟩

/-- **`pair_aemeasurable` with the second path held.** -/
theorem pairMeasurableSecond : N78_Mxa.PairMeasurableSecond := by
  intro p hp M _ h
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i5 : StandardBorelSpace (AnnularCut × DirectedPair) := inferInstanceAs (StandardBorelSpace (AnnularCut × Curve × Curve))
  refine AEMeasurable.add (f := fun w : (AnnularCut × DirectedPair) × ℂ => heldValue p w.1.1 w.1.2.2 false w.2)
    (g := fun w => cellCorr p w.1.1 w.1.2.2 false w.1.2.1 w.2) ?_ ?_
  · refine N78_Muc.graph_ae M h (c := N78_Muc.nov) ((N78_Muc.value_ana (N78_Muc.chamberAna p) (N78_Muc.pocketAna p) false).comp
      (f := fun z : ((AnnularCut × DirectedPair) × ℂ) × ℝ => (((z.1.1.1, z.1.1.2.2), z.1.2), z.2)) (by fun_prop)) ?_ ?_
    · rintro z u y ⟨a, b, -⟩ ⟨-, e, f⟩
      exact N78_Muc.held_eq (N78_Mua.heldUnique hp _ a _ _ e) f
    · rintro z u ⟨a, b, -⟩ hn
      exact N78_Muc.held_none fun ⟨y, hy⟩ => hn ⟨y, a, ⟨_, b⟩, hy⟩
  · refine N78_Muc.graph_ae M h (c := 0) (corrAnaSecond hp) ?_ ?_
    · rintro z u y - ⟨-, -, e⟩
      exact e
    · rintro z u a hn
      refine dite_eq_right fun h3 => hn ⟨cellCorr p z.1 z.2.2 false z.2.1 u, a, h3, rfl⟩

end IGBlueprint.Lib.N78_Myb
