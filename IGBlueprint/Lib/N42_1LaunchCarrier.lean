import IGBlueprint.Lib.N42_1GeomCarrier
import IGBlueprint.Lib.N42_1SegmentGeometry
import IGBlueprint.Lib.N42_1FreshBorel
import IGBlueprint.Lib.N42_1RecordAgreement
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N42_1EventRead

/-! A single jointly Borel event certifies the entire sampled
ordinary strand at a variable prior record. Finite clipped integer
segments test all vertices and the old trace, including any natural
terminal contact. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1LaunchCarrier
open N42_1OutwardCode N42_1RecordUpdate N42_1EventRead N42_1RecordAgreement
open N42_1ChartRead N42_1GeomCarrier N42_1FreshBorel N42_1SampleGeometry
open N42_1SegmentGeometry N42_1WordReads N42_1RayProfile

def cut (a : Stage) (n : ℕ) : ℝ≥0 := (min (n+1:ℝ≥0∞) a.life).toNNReal

theorem cut_coe (a : Stage) (n : ℕ) : (cut a n:ℝ≥0∞)=min (n+1:ℝ≥0∞) a.life := by
  unfold cut
  exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top (by norm_num) (min_le_left _ _))

theorem cut_le (a : Stage) (n : ℕ) : (cut a n:ℝ≥0∞)≤a.life := (cut_coe a n).trans_le (min_le_right _ _)

theorem cut_pos {a : Stage} (ha : 0<a.life) (n : ℕ) : 0<cut a n := by
  rw [←ENNReal.coe_pos,cut_coe]
  exact lt_min (by positivity) ha

theorem exists_cut_ge {a : Stage} {t : ℝ≥0} (ht : (t:ℝ≥0∞)≤a.life) : ∃ n,t≤cut a n := by
  obtain ⟨n,hn⟩ := exists_nat_ge t
  refine ⟨n,?_⟩
  rw [←ENNReal.coe_le_coe,cut_coe]
  exact le_min ((ENNReal.coe_le_coe.2 hn).trans (by rw [ENNReal.coe_natCast]; exact le_self_add)) ht

def curve (n : ℕ) (a : Stage) : Curve := N42_1StageCurve.segment a (cut a n)

theorem measurable_curve (n : ℕ) : Measurable (curve n) := by
  have hc : Measurable fun a : Stage => cut a n :=
    ENNReal.measurable_toNNReal.comp (measurable_const.min PathMeasurable.measurable_life)
  exact Measurable.comp (g := fun p : Stage × ℝ≥0 => N42_1StageCurve.segment p.1 p.2)
    (f := fun a : Stage => (a, cut a n)) N42_1StageCurve.measurable_segment (measurable_id.prodMk hc)

theorem curve_eq {a : Stage} (ha : a.generated) (n : ℕ) :
    curve n a=a.segment (cut a n) := N42_1StageCurve.segment_eq _ _ (N4_3Start.eta_continuous ha)

/-- The countable vertex exclusion reads all padded positions and
keeps the launch zero (which the injective stage visits only at zero). -/
def vertexTest (w : Word) (a : Stage) : Prop :=
  ∀ n : ℕ,∀ s : Side,∀ j : ℕ,j<(w.atSide s).length →
    let x := ((w.atSide s).getD j (0,0)).1
    x≠0 → realPt x∉(curve n a).trace

theorem measurableSet_vertexTest : MeasurableSet {p : Word×Stage | vertexTest p.1 p.2} := by
  let P := Word×Stage
  letI : Countable Side := Function.Injective.countable
    (f:=fun s : Side=>match s with | .left=>false | .right=>true)
    (by intro s t h;cases s <;> cases t <;> simp_all)
  have hlen (s : Side) : Measurable fun p : P=>(p.1.atSide s).length := by
    cases s
    · exact measurable_lengths.fst.comp measurable_fst
    · exact measurable_lengths.snd.comp measurable_fst
  rw [show {p : Word×Stage | vertexTest p.1 p.2} = ⋂ n : ℕ,⋂ s : Side,⋂ j : ℕ,
      {p : Word×Stage | j<(p.1.atSide s).length → ((p.1.atSide s).getD j (0,0)).1≠0 →
        realPt ((p.1.atSide s).getD j (0,0)).1∉(curve n p.2).trace} by
    ext p; simp only [vertexTest,mem_setOf_eq,mem_iInter]]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro s
  apply MeasurableSet.iInter
  intro j
  let x (p : P) := ((p.1.atSide s).getD j (0,0)).1
  have hx : Measurable x := (measurable_getD s j).fst.comp measurable_fst
  haveI : BorelSpace Sph := ⟨rfl⟩
  have hHit : MeasurableSet {p : P | realPt (x p)∈(curve n p.2).trace} :=
    (measurable_id.prodMk ((measurable_curve n).comp measurable_snd))
      (N15_3.measurableSet_mem_trace (N61_1.continuous_realPt.measurable.comp hx))
  change MeasurableSet {p : P | j<(p.1.atSide s).length→x p≠0 → realPt (x p)∉(curve n p.2).trace}
  have he : {p : P | j<(p.1.atSide s).length→x p≠0 → realPt (x p)∉(curve n p.2).trace} =
      {p | ¬j<(p.1.atSide s).length} ∪ {p | x p=0} ∪ {p | realPt (x p)∈(curve n p.2).trace}ᶜ := by
    ext p
    simp only [mem_setOf_eq,mem_union,mem_compl_iff]
    tauto
  rw [he]
  exact ((measurableSet_lt measurable_const (hlen s)).compl.union (measurableSet_eq_fun hx measurable_const)).union hHit.compl

def freshFull (r : RecordCode) (a : Stage) : Prop :=
  ∀ n : ℕ,freshTest (r.2.2.2.2.2.2,curve n a,r.2.2.2.1)

theorem measurableSet_freshFull : MeasurableSet {p : RecordCode×Stage | freshFull p.1 p.2} := by
  rw [show {p : RecordCode×Stage | freshFull p.1 p.2} =
      ⋂ n : ℕ,{p : RecordCode×Stage | freshTest (p.1.2.2.2.2.2.2,curve n p.2,p.1.2.2.2.1)} by ext p;simp [freshFull]]
  exact MeasurableSet.iInter fun n=>
    (measurable_fst.snd.snd.snd.snd.snd.snd.prodMk
      (((measurable_curve n).comp measurable_snd).prodMk measurable_fst.snd.snd.snd.fst))
      measurableSet_freshTest

def carrier (k : ℝ) (i : BoundaryTurn) (p : RecordCode×Stage) : Prop :=
  Good k (turnWord k i p.1,p.2) ∧ vertexTest (turnWord k i p.1) p.2 ∧ freshFull p.1 p.2

theorem measurableSet_carrier (k : ℝ) (i : BoundaryTurn) :
    MeasurableSet {p : RecordCode×Stage | carrier k i p} := by
  have hm : Measurable fun p : RecordCode×Stage => (turnWord k i p.1,p.2) :=
    Measurable.prodMk (Measurable.comp (measurable_turnWord k i) measurable_fst) measurable_snd
  exact (hm (measurableSet_good k)).inter ((hm measurableSet_vertexTest).inter measurableSet_freshFull)

/-- The exact closed sample gives the whole vertex read, including
at the natural lifetime, from the clipped integer tests. -/
theorem vertex_of_test {w : Word} {a : Stage} (hg : a.generated)
    (hi : InjOn a.η {t : ℝ≥0 | (t:ℝ≥0∞)≤a.life})
    (h : vertexTest w a) :
    ∀ t : ℝ≥0,0<t→(t:ℝ≥0∞)≤a.life→a.η t∉Complex.ofReal '' w.marks := by
  intro t ht htl
  rintro ⟨x,hx,he⟩
  have hx0 : x≠0 := by
    intro h0
    rw [h0,Complex.ofReal_zero,←hg.1.1] at he
    exact ht.ne' (hi htl (show (0:ℝ≥0∞)≤a.life from bot_le) he.symm)
  obtain ⟨n,hn⟩ := exists_cut_ge htl
  have hmem : realPt x∈(curve n a).trace := by
    rw [curve_eq hg,N4_6PrefixGeom.trace_segment_generated hg]
    exact ⟨a.η t,⟨t,⟨bot_le,hn⟩,rfl⟩,congrArg pt he.symm⟩
  unfold Word.marks InteractingSLE.forceJumpSet at hx
  rcases hx with h0|⟨j,rfl⟩|⟨j,rfl⟩
  · exact hx0 h0
  · exact h n .left j j.isLt (by simpa [Word.xL,Word.atSide,Side.select,List.getD_eq_getElem?_getD,j.isLt] using hx0)
      (by simpa [Word.xL,Word.atSide,Side.select,List.getD_eq_getElem?_getD,j.isLt] using hmem)
  · exact h n .right j j.isLt (by simpa [Word.xR,Word.atSide,Side.select,List.getD_eq_getElem?_getD,j.isLt] using hx0)
      (by simpa [Word.xR,Word.atSide,Side.select,List.getD_eq_getElem?_getD,j.isLt] using hmem)

end IGBlueprint.Lib.N42_1LaunchCarrier

