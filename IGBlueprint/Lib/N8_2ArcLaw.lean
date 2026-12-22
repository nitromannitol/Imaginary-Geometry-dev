import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2ArcMeas
import IGBlueprint.Lib.N8_2CodeCont
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N8_2ReadMeas
import IGBlueprint.Lib.N8_2From73

/-!
Card 02 of node 8.2: the downward marginal of the walk as an integral of the downward kernel
against the law of the upward arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode)
open IGBlueprint.Lib.N8_2PassPrem (codedArc)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

attribute [local irreducible] N8_2PassPrem.codedArc

private theorem measurable_codedArc_word (k : ℝ) (s : Side) (u : Wall) :
    Measurable (codedArc k s (passWord k s u) (u.steps.length + 1)) :=
  (N8_2From73.measurable_codedArc_joint k s (u.steps.length + 1)).comp
    ((measurable_const (a := passWord k s u)).prodMk measurable_id)

/-- The coded arc of a turned word, jointly in the wall and the field. -/
private theorem measurable_codedArc_wall (k : ℝ) :
    Measurable fun p : Wall × HField =>
      codedArc k .right (passWord k .right p.1.flip) (p.1.flip.steps.length + 1) p.2 := by
  have hflip : Measurable fun p : Wall × HField => p.1.flip :=
    N7_3Base.measurable_wall_flip.comp measurable_fst
  have hsteps : Measurable fun u : Wall => u.steps :=
    measurable_snd.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
  have hn : Measurable fun p : Wall × HField => p.1.flip.steps.length + 1 :=
    (measurable_of_countable fun n : ℕ => n + 1).comp
      (N7_3Base.measurable_marks_length.comp (hsteps.comp hflip))
  have hG : Measurable fun q : (Wall × HField) × ℕ =>
      codedArc k .right (passWord k .right q.1.1) q.2 q.1.2 := by
    refine measurable_from_prod_countable_left fun N => ?_
    have hw : Measurable fun q : Wall × HField => passWord k .right q.1 :=
      (N7_3Base.measurable_passWord k .right).comp measurable_fst
    exact (N8_2From73.measurable_codedArc_joint k .right N).comp (hw.prodMk measurable_snd)
  have hM : Measurable fun p : Wall × HField => ((p.1.flip, p.2), p.1.flip.steps.length + 1) :=
    (hflip.prodMk measurable_snd).prodMk hn
  exact hG.comp hM

theorem isProbabilityMeasure_passLaw {k : ℝ} (hk : ordinary k) (s : Side) (u : Wall) :
    IsProbabilityMeasure (passLaw k s u) := by
  haveI := N7_3Base.isProbabilityMeasure_word_field hk.1 (passWord k s u)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_codedArc_word k s u).aemeasurable).2
    inferInstance

theorem isProbabilityMeasure_downKer {k : ℝ} (hk : ordinary k) (y : C(K,Sph) × Wall) :
    IsProbabilityMeasure (downKer k y) := by
  haveI := isProbabilityMeasure_passLaw hk .right y.2.flip
  exact (Measure.isProbabilityMeasure_map_iff
    (N8_2Factor.measurable_mapCurve_const y.1).aemeasurable).2 inferInstance

/-- The downward kernel is measurable on all pairs. -/
theorem measurable_downKer_all {k : ℝ} (hk : ordinary k) (B : Set Curve)
    (hB : MeasurableSet B) : Measurable fun y : C(K,Sph) × Wall => downKer k y B := by
  have hκ : Measurable fun y : C(K,Sph) × Wall => (passWord k .right y.2.flip).field k :=
    (N7_3Base.measurable_word_field k hk.1).comp
      ((N7_3Base.measurable_passWord k .right).comp
        (N7_3Base.measurable_wall_flip.comp measurable_snd))
  have hΦ : Measurable fun p : (C(K,Sph) × Wall) × HField => mapCurve p.1.1
      (codedArc k .right (passWord k .right p.1.2.flip) (p.1.2.flip.steps.length + 1) p.2) :=
    N42_1RecordOperations.measurable_mapCurve.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_codedArc_wall k).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have h := N8_2ReadMeas.measurable_map_section hκ
    (fun _ => N7_3Base.isProbabilityMeasure_word_field hk.1 _) hΦ
  have e : (fun y : C(K,Sph) × Wall => downKer k y B) =
      fun y => (((passWord k .right y.2.flip).field k).map fun h => mapCurve y.1
        (codedArc k .right (passWord k .right y.2.flip) (y.2.flip.steps.length + 1) h)) B := by
    funext y
    unfold downKer passLaw
    rw [Measure.map_map (N8_2Factor.measurable_mapCurve_const y.1)
      (measurable_codedArc_word k .right y.2.flip)]
    rfl
  rw [e]
  exact (Measure.measurable_coe hB).comp h

theorem measurable_downKer {k : ℝ} (hk : ordinary k) (B : Set Curve) (hB : MeasurableSet B) :
    ∃ g : C(K,Sph) × Wall → ℝ≥0∞, Measurable g ∧ ∀ y, y.2.valid → g y = downKer k y B :=
  ⟨fun y => downKer k y B, measurable_downKer_all hk B hB, fun _ _ => rfl⟩

/-- On the law of a downward arc, the chart code acts as the folded chart. -/
private theorem passLaw_fold {k : ℝ} (hk : ordinary k) {v : Wall} (hv : v.valid) (F : C(K,Sph)) :
    (passLaw k .right v).map (mapCurve F) =
      (passLaw k .right v).map (fun c : Curve => c.map (N8_2CodeCont.foldChart F)) := by
  have h73 := N7_3.n7_3_strict k .right v hk hv
  haveI : IsProbabilityMeasure ((passWord k .right v).field k) := h73.2.1
  have hm := measurable_codedArc_word k .right v
  unfold passLaw
  rw [Measure.map_map (N8_2Factor.measurable_mapCurve_const F) hm,
    Measure.map_map (N8_2FoldRead.measurable_map_foldChart F) hm]
  have harc := N8_2From73.ae_codedArc_pass hk .right (fun h => upPass k .right v h)
    (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall fun _ => hv) h73.2.2.2.1
  refine Measure.map_congr ?_
  filter_upwards [h73.2.2.1, harc] with h hg ha
  show mapCurve F (codedArc k .right (passWord k .right v) (v.steps.length + 1) h) =
    (codedArc k .right (passWord k .right v) (v.steps.length + 1) h).map
      (N8_2CodeCont.foldChart F)
  have e : codedArc k .right (passWord k .right v) (v.steps.length + 1) h =
      (upPass k .right v h).arc := ha _ (Nat.lt_succ_self _)
  rw [e]
  exact N8_2CodeCont.mapCurve_eq_foldChart F (N8_2Half.arc_inHalf hg.1)

theorem directWalkLaw_snd_eq {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid)
    (B : Set Curve) (hB : MeasurableSet B) :
    ((directWalkLaw k .left u).map Prod.snd) B =
      ∫⁻ c, downKer k (obs u c) B ∂(passLaw k .left u) := by
  have h73 := N7_3.n7_3_strict k .left u hk hu
  haveI : IsProbabilityMeasure ((passWord k .left u).field k) := h73.2.1
  have hΨm := N8_2From73.measurable_arcCode hk
  have hae := N8_2FoldRead.downArc_eq_foldReadOf N8_2From73.n73 hk hu
    (N8_2From73.arcCode_eq hk hu) (N8_2From73.chartCode_eq hk hu)
  have hG := N8_2Down.downGivenK_of_ae N8_2From73.n73 hk hu
    (N8_2FoldRead.measurable_foldReadOf N8_2From73.measurable_chartCode hΨm) hae
  rw [N8_2Down.map_snd_directWalkLaw (N8_2From73.passesMeasurable hk) hu]
  obtain ⟨-, hG2, -, -, h5⟩ := hG
  rw [Measure.map_apply_of_aemeasurable hG2 hB]
  have h6 := h5 univ B MeasurableSet.univ hB
  simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h6
  refine h6.trans ?_
  have hobs : Measurable fun c : Curve => downKer k (obs u c) B :=
    (measurable_downKer_all hk B hB).comp (measurable_obs u)
  conv_rhs => rw [passLaw]
  rw [lintegral_map hobs (measurable_codedArc_word k .left u)]
  refine lintegral_congr_ae ?_
  have harc := N8_2From73.ae_codedArc_pass hk .left (fun h => upPass k .left u h)
    (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall fun _ => hu) h73.2.2.2.1
  filter_upwards [h73.2.2.1, harc] with h hh ha
  have hg := hh.1
  have harcE : codedArc k .left (passWord k .left u) (u.steps.length + 1) h =
      (upPass k .left u h).arc := ha _ (Nat.lt_succ_self _)
  have hrem : (upPass k .left u h).remaining.valid := hg.2.2.2.2.2.2.1.1
  let q : N7_3Geometry.TermArc := ⟨k, .left, u, h, (upPass k .left u h).arc⟩
  have hqg : q.good := ⟨trivial, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1,
    hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2⟩
  have hremE : remOf u (upPass k .left u h).arc = (upPass k .left u h).remaining :=
    N7_3Geometry.remCode_eq_termArc (p := q) rfl rfl hqg rfl
  have hΨr : Measurable fun y : HField =>
      N8_2From73.arcCode k ((Side.left, (upPass k .left u h).remaining), y) :=
    hΨm.comp (measurable_const.prodMk measurable_id)
  have hlaw : ((passWord k .left (upPass k .left u h).remaining).field k).map
      (fun y => N8_2From73.arcCode k ((Side.left, (upPass k .left u h).remaining), y)) =
      passLaw k .right (upPass k .left u h).remaining.flip := by
    have ht := N7_3Base.measurable_turnedField hk.1 Side.left
    have hm := measurable_codedArc_word k .right (upPass k .left u h).remaining.flip
    have e : (fun y => N8_2From73.arcCode k ((Side.left, (upPass k .left u h).remaining), y)) =
        codedArc k .right (passWord k .right (upPass k .left u h).remaining.flip)
          ((upPass k .left u h).remaining.flip.steps.length + 1) ∘
          N7_3Base.turnedField k .left := rfl
    rw [e, ← Measure.map_map hm ht,
      (N7_3Base.hasLawOn_turnedField hk.1 Side.left hrem).2]
    rfl
  show N8_2Down.readKernel k (N8_2FoldRead.foldReadOf (N8_2From73.arcCode k) N8_2From73.chartCode)
      (N8_2Down.upData k u h) B =
    downKer k (obs u (codedArc k .left (passWord k .left u) (u.steps.length + 1) h)) B
  rw [harcE]
  have hfold := passLaw_fold hk (N7_2Algebra.Wall.valid_flip hrem)
    (N8_2From73.chartCode (N8_2Down.upData k u h))
  have hcode : N8_2From73.chartCode (N8_2Down.upData k u h) = (obs u (upPass k .left u h).arc).1 :=
    rfl
  have hdown : downKer k (obs u (upPass k .left u h).arc) =
      (passLaw k .right (upPass k .left u h).remaining.flip).map
        (fun c : Curve => c.map (N8_2CodeCont.foldChart
          (N8_2From73.chartCode (N8_2Down.upData k u h)))) := by
    have e2 : (obs u (upPass k .left u h).arc).2 = (upPass k .left u h).remaining := hremE
    unfold downKer
    rw [e2, ← hcode, hfold]
  rw [hdown, ← hlaw, Measure.map_map (N8_2FoldRead.measurable_map_foldChart _) hΨr]
  rfl

end IGBlueprint.Lib.N8_2Arc
