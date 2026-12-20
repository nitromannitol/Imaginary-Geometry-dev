import IGBlueprint.Lib.N5_3RandomThreshold
import IGBlueprint.Lib.N5_3RandomPocketField
import IGBlueprint.Lib.N5_3PocketWordAssemble

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N3_2

private theorem radius_ordered {w : Word} (hw : w.ordered) (s : Side) :
    (w.atSide s).Pairwise (fun m n => |m.1| ≤ |n.1|) := by
  cases s
  · rw [List.pairwise_iff_get]
    intro i j hij
    change |w.xL i| ≤ |w.xL j|
    rw [abs_of_nonpos (hw.2.1 i),abs_of_nonpos (hw.2.1 j)]
    exact neg_le_neg (hw.1 hij.le)
  · rw [List.pairwise_iff_get]
    intro i j hij
    change |w.xR i| ≤ |w.xR j|
    rw [abs_of_nonneg (hw.2.2.2 i),abs_of_nonneg (hw.2.2.2 j)]
    exact hw.2.2.1 hij.le

def bankRadius (s : Side) (f : BankMap) (r : ℝ) : ℝ :=
  |(localCoord (fillChart f) ((s.sign*r : ℝ) : ℂ)).re|

theorem measurable_bankRadius (s : Side) (r : ℝ) : Measurable fun f : BankMap => bankRadius s f r :=
  (Complex.continuous_re.measurable.comp (measurable_bankLocalCoord.comp
    (measurable_id.prodMk measurable_const))).abs

/-- The jointly measurable finite word read by a candidate normalized
physical pocket chart, with a fixed original finite word and separator. -/
def bankWord (s : Side) (w : Word) (b : ℝ) (f : BankMap) : Word :=
  s.select ⟨readMarks (bankRadius s f) (-1) w.left,[(0,b)]⟩
    ⟨[(0,b)],readMarks (bankRadius s f) 1 w.right⟩

theorem measurable_bankWord (s : Side) (w : Word) (b : ℝ) : Measurable (bankWord s w b) := by
  apply measurable_comap_iff.2
  cases s
  · exact (measurable_readMarks (measurable_bankRadius .left) (-1) w.left).prodMk measurable_const
  · exact measurable_const.prodMk (measurable_readMarks (measurable_bankRadius .right) 1 w.right)

theorem bankWord_eq {s : Side} {f : BankMap} {p : Pocket} {c : Curve}
    (hp : p.ofChord c) (hs : p.side = s) (he : EqOn (fillChart f) p.chart (closure half))
    {w : Word} (hw : w.ordered) (b : ℝ) :
    bankWord s w b f = pocketWord p w b := by
  have hR : bankRadius s f = pocketRadius p := by
    funext r
    unfold bankRadius pocketRadius localCoord Pocket.atReal
    rw [hs]
    change |(value (fillChart f (realPt (s.sign*r)))).re| = |(value (p.chart (realPt (s.sign*r)))).re|
    rw [he (N9_8.realPt_mem_closure_half _)]
  have hread := sortedPullMarks_eq_ordered (continuousOn_pocketRadius hp) (strictMonoOn_pocketRadius hp
    (pocket_atReal_strictMono hp)) (radius_ordered hw p.side)
  unfold bankWord pocketWord
  rw [hR,←hs,hread]
  cases hside : p.side
  · simp [hside,Side.select,Word.atSide,readMarks_eq_pullMarks (continuousOn_pocketRadius hp)
      (strictMonoOn_pocketRadius hp (pocket_atReal_strictMono hp)),neg_one_mul]
  · simp [hside,Side.select,Word.atSide,readMarks_eq_pullMarks (continuousOn_pocketRadius hp)
      (strictMonoOn_pocketRadius hp (pocket_atReal_strictMono hp)),one_mul,List.map_id_fun,List.map_id']

end IGBlueprint.Lib.N5_3
