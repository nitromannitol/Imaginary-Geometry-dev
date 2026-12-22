import IGBlueprint.Lib.N9_4Mirror
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N1_1Stage
import IGBlueprint.Lib.N14_1Between
import InteractingSLE.Spec.Supplement.SB2LmRefl
import InteractingSLE.Spec.Supplement.SB4RSymState
import QuantumZipper.Proofs.Zipper.F1Reflect

/-!
# One pass step commutes with the reflection

If two cursors are mirror images and the sampled stage of one is the reflected
stage of the other, then their next cursors are again mirror images.
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N9_4Mirror

open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.Sec7.FlowReflect
open InteractingSLE.Theorem14.SB

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-! ### Curves seen through reflected charts -/

theorem map_mirror_conj {p : Curve} {f g : SphereMap} (hp : p.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half))
    (hg : EqOn g (mirror ∘ f ∘ mirror) (closure half)) :
    (p.map mirror).map g = (p.map f).map mirror := by
  have htr : (p.map mirror).trace ⊆ closure half := by
    rw [N15_5.trace_mirror]
    exact image_subset_iff.2 fun z hz => mirror_closure_half (hp hz)
  have hgc : ContinuousOn g (closure half) :=
    (continuous_mirror.comp_continuousOn
      (hf.comp continuous_mirror.continuousOn mirror_closure_half)).congr hg
  let F : C(N42_1ChartRead.K, Sph) := ⟨fun z => f z.1, continuousOn_iff_continuous_restrict.1 hf⟩
  have h1 : N42_1RecordOperations.mapCurve F p = p.map f :=
    N42_1RecordOperations.mapCurve_eq hf (fun _ => rfl) hp
  have h2 : N42_1RecordOperations.mapCurve (conjCode F) (p.map mirror) = (p.map mirror).map g :=
    N42_1RecordOperations.mapCurve_eq hgc (fun z => (hg z.2).symm) htr
  rw [← h2, ← h1]
  exact mapCurve_mirror F p

/-! ### The sampled stage -/

/-- The path of a generated stage stays in the closed half plane and starts at `0`. -/
theorem path_facts {a : Stage} (ha : a ∈ N4_6Gen.Gen) :
    a.path.trace ⊆ closure half ∧ a.path.start = pt 0 := by
  have hgen : a.generated := N4_6Gen.generated_of_mem ha
  have hgood : a ∈ PathMeasurable.good := ha.1.2.2
  have hpath_eq : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
    (PathMeasurable.path_eq_raw hgood).symm
  constructor
  · rw [← hpath_eq, N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    rw [PathMeasurable.raw_apply, if_pos hgood]
    have hη_ge : ∀ t : ℝ≥0, 0 ≤ (a.η t).im := N2_3.eta_im_nonneg hgen
    unfold Stage.fromTime
    split_ifs
    · exact N1_1.pt_mem_cl (hη_ge _)
    · unfold Stage.endPoint
      split_ifs
      · exact N17_2Chart.pole_mem
      · exact N1_1.pt_mem_cl (hη_ge _)
  · rw [← hpath_eq, N4_3Rep.start_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
    simp [Stage.fromTime, N4_1.eta_zero hgen]

theorem path_mirror {a : Stage} (ha : a ∈ N4_6Gen.Gen) :
    (N1_1.reflStage a).path = a.path.map mirror := by
  rw [N1_1.path_refl ha.1.2.2, ← N1_1.map_eq_cmap N1_1.iso_mirror]

theorem zip_mirror {a : Stage} (ha : a ∈ N4_6Gen.Gen) (hb : N1_1.reflStage a ∈ N4_6Gen.Gen)
    (t : ℝ≥0) (htl : (t : ℝ≥0∞) ≤ a.life) :
    EqOn ((N1_1.reflStage a).zipChart t) (mirror ∘ a.zipChart t ∘ mirror) (closure half) := by
  have hA := N7_4.zip_props (N4_6Gen.generated_of_mem ha) ha.1.1.1 ha.1.2.1 t htl
  have hB := N7_4.zip_props (N4_6Gen.generated_of_mem hb) hb.1.1.1 hb.1.2.1 t htl
  have hR : EqOn ((N1_1.reflStage a).zipChart t) (mirror ∘ a.zipChart t ∘ mirror) half := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : -(conj z) ∈ H := by
      change 0 < (-(conj z)).im
      rw [Complex.neg_im, Complex.conj_im, neg_neg]
      exact hz
    have hW : Continuous a.toDrive.realDriver := ha.1.1.1.comp continuous_real_toNNReal
    have hu : (N1_1.reflStage a).unzip t z = -(conj (a.unzip t (-(conj z)))) := by
      have h := QuantumZipper.F1.fwdMapInv_reflect a.toDrive.realDriver hW t.2 (-(conj z))
      have e : -(conj (-(conj z))) = z := by simp
      rw [e] at h
      exact h
    rw [hB.2.2.1 z hz, hu]
    change _ = mirror (a.zipChart t (pt (-(conj z))))
    rw [hA.2.2.1 _ hz']
    rfl
  exact hR.of_subset_closure hB.1
    (continuous_mirror.comp_continuousOn
      (hA.1.comp continuous_mirror.continuousOn mirror_closure_half))
    subset_closure subset_rfl

theorem reword_mirror (a : Stage) (w : Word) (t : ℝ≥0) :
    (N1_1.reflStage a).reword w.swap t = (a.reword w t).swap := by
  unfold Stage.reword Word.swap
  simp only [List.map_ofFn]
  congr 1
  all_goals
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [N1_1.reflStage, N1_1.reflDrive, Drive.left, Drive.right, Word.ρL, Word.ρR,
        Side.opp]
      ring

theorem chart_loewner_mirror {a : Stage} (t : ℝ≥0) :
    N37_3.lchart (-a.toDrive.realDriver) t = Lf.reflChart (N37_3.lchart a.toDrive.realDriver t) := by
  have hid : Lf.reflChart Chart.id = Chart.id := by
    refine Prod.ext (funext fun z => ?_) (Prod.ext (funext fun z => ?_) (funext fun z => ?_))
    all_goals simp [Lf.reflChart, Chart.id, Supp9B.refl]
  have h := Lf.reflChart_loewner Chart.id a.toDrive.realDriver (T := (t : ℝ)) t.2
  rw [hid] at h
  exact h

theorem active_mirror {a : Stage} (ha : a ∈ N4_6Gen.Gen) (k : ℝ) (h : HField) (t : ℝ≥0) :
    (N1_1.reflStage a).active k (reflField h) t = reflField (a.active k h t) := by
  have hW : Continuous a.toDrive.realDriver := ha.1.1.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using ha.1.2.1
  have hW' : Continuous (-a.toDrive.realDriver) := hW.neg
  have hW0' : (-a.toDrive.realDriver) 0 = 0 := by simp [hW0]
  have e1 : a.active k h t = Chart.chartTransport (N37_3.isConformal_lchart hW hW0 t.2) 1 0
      (chi k) h :=
    N37_3.pullAdd_eq_chartTransport hW hW0 t.2 k h
  have e2 : (N1_1.reflStage a).active k (reflField h) t =
      Chart.chartTransport (N37_3.isConformal_lchart hW' hW0' t.2) 1 0 (chi k) (reflField h) :=
    N37_3.pullAdd_eq_chartTransport hW' hW0' t.2 k (reflField h)
  have hc := N37_3.isConformal_lchart hW hW0 (t := (t : ℝ)) t.2
  have key : ∀ (c : Chart) (hc' : c.IsConformal), N37_3.lchart (-a.toDrive.realDriver) t = c →
      Chart.chartTransport (N37_3.isConformal_lchart hW' hW0' t.2) 1 0 (chi k) (reflField h) =
        Chart.chartTransport hc' 1 (-0) (chi k) (reflField h) := by
    intro c hc' e
    subst e
    rw [neg_zero]
    rfl
  rw [e1, e2, key _ (Lf.isConformal_reflChart hc) (chart_loewner_mirror t)]
  exact Lm.chartTransport_reflChart hc (Chart.continuousOn_lift_loewner hW hW0 t.2) 0 (chi k) h

/-! ### The connector -/

theorem translate_mirror (x : ℝ) (z : Sph) :
    translate ((-x : ℝ) : ℂ) z = mirror (translate (x : ℂ) (mirror z)) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt (w + ((-x : ℝ) : ℂ)) = pt (-(star (-(star w) + (x : ℂ))))
    congr 1
    apply Complex.ext <;> simp [add_comm]

theorem field_translate_mirror (x : ℝ) (h : HField) :
    pullAdd hWin (fun z => z + ((-x : ℝ) : ℂ)) (fun _ => 0) (reflField h) =
      reflField (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h) := by
  rw [N42_1Translation.pullAdd_translate (-x) 0, N42_1Translation.pullAdd_translate x 0]
  have hc := InteractingSLE.Exist.isConformal_shiftChart x
  have key : ∀ (c : Chart) (hc' : c.IsConformal), InteractingSLE.Exist.shiftChart (-x) = c →
      InteractingSLE.Exist.flowField (-x) 0 (reflField h) =
        Chart.chartTransport hc' 1 (-0) 0 (reflField h) := by
    intro c hc' e
    subst e
    rw [neg_zero]
    rfl
  rw [key _ (Lf.isConformal_reflChart hc) (Lf.reflChart_id_recenter x).symm]
  exact Lm.chartTransport_reflChart hc (continuousOn_const (c := (0 : ℝ))) 0 0 h

theorem sites_swap (w : Word) (s : Side) :
    w.swap.sites s.opp ∩ s.opp.ray = Neg.neg '' (w.sites s ∩ s.ray) := by
  ext y
  have hy : y ∈ Neg.neg '' (w.sites s ∩ s.ray) ↔ -y ∈ w.sites s ∩ s.ray := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [neg_neg]
    · exact fun h => ⟨-y, h, neg_neg y⟩
  have h1 : y ∈ w.swap.sites s.opp ↔ -y ∈ w.sites s := by
    simp only [Word.sites, mem_setOf_eq, atSide_swap, List.mem_map, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨b, p, q, hpq, h1, h2⟩
      exact ⟨q, by rwa [← h1, neg_neg]⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, -y, b, hb, neg_neg y, rfl⟩
  have h2 : y ∈ s.opp.ray ↔ -y ∈ s.ray := by
    change 0 < s.opp.sign * y ↔ 0 < s.sign * -y
    rw [opp_sign, neg_mul, mul_neg]
  rw [hy, mem_inter_iff, mem_inter_iff, h1, h2]

theorem alongRay_mirror (s : Side) : alongRay s.opp = (alongRay s).map mirror := by
  have e : N14_1.rayFun s.opp = mirror ∘ N14_1.rayFun s := by
    funext t
    unfold N14_1.rayFun Function.comp
    dsimp only
    split_ifs
    · rw [N15_5.mirror_real, opp_sign, neg_mul, neg_div]
    · rfl
  rw [N1_1.map_eq_cmap N1_1.iso_mirror]
  change Curve.ofFun (N14_1.rayFun s.opp) = N1_1.cmap N1_1.iso_mirror (Curve.ofFun (N14_1.rayFun s))
  rw [e]
  exact N1_1.ofFun_comp N1_1.iso_mirror (N14_1.continuousOn_rayFun s)

theorem alongRay_trace (s : Side) : (alongRay s).trace ⊆ closure half := by
  rw [N14_1.alongRay_eq, N4_1.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  change N14_1.rayFun s u ∈ closure half
  unfold N14_1.rayFun
  split_ifs
  · exact N9_8.realPt_mem_closure_half _
  · exact N17_2Chart.pole_mem

theorem linePiece_mirror (x : ℝ) : linePiece 0 (-x) = (linePiece 0 x).map mirror := by
  rw [← N42_1RecordOperations.linePiece_eq, ← N42_1RecordOperations.linePiece_eq]
  exact rawLine_mirror x

theorem linePiece_facts (x : ℝ) :
    (linePiece 0 x).trace ⊆ closure half ∧ (linePiece 0 x).start = pt 0 := by
  rw [← N42_1RecordOperations.linePiece_eq x]
  constructor
  · rw [N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    exact N9_8.realPt_mem_closure_half _
  · rw [N4_3Rep.start_ofRaw]
    simp [N42_1RecordOperations.rawLine, realPt]

theorem atNewRoot_mirror {w : Word} (hw : w.ordered) (k x : ℝ) :
    w.swap.atNewRoot k (-x) = (w.atNewRoot k x).swap := by
  have e : ∀ v : Word, v.ordered → ∀ y, v.atNewRoot k y = N42_1RootCode.root k v y := by
    intro v hv y
    rw [N42_1RootCode.root_eq_steps hv k y]
    unfold Word.atNewRoot N7_1H.stepsOf
    rw [N42_1Connector.breaks_eq_marksF]
  rw [e _ (N15_3.ordered_swap hw), e w hw]
  exact root_swap hw k x

theorem ready_swap (w : Word) : w.swap.ready ↔ w.ready := by
  refine ⟨fun h => ?_, N5_4.swap_ready w⟩
  have e : w.swap.swap = w := by
    cases w
    simp [Word.swap, List.map_map, Function.comp_def]
  have h2 := N5_4.swap_ready _ h
  rwa [e] at h2

/-! ### One step -/

/-- The cursor `c'` is the mirror image of `c`. -/
structure Rel (c' c : Cursor) : Prop where
  done : c'.done = c.done
  w : c'.w = c.w.swap
  h : c'.h = reflField c.h
  past : c'.past = c.past.map mirror
  chart : EqOn c'.chart (mirror ∘ c.chart ∘ mirror) (closure half)

/-- The facts about a cursor which one step uses. -/
structure Sound (c : Cursor) : Prop where
  ord : c.w.ordered
  cont : ContinuousOn c.chart (closure half)
  maps : MapsTo c.chart (closure half) (closure half)
  fin : c.done = false → c.past.finish = c.chart (pt 0)

theorem join_mirror {c' c : Cursor} (hR : Rel c' c) (hc : Sound c) (hdone : c.done = false)
    {d : Curve} (hd : d.trace ⊆ closure half) (hd0 : d.start = pt 0) :
    c'.past.join ((d.map mirror).map c'.chart) = (c.past.join (d.map c.chart)).map mirror := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hmatch : c.past.finish = (d.map c.chart).start := by
    rw [N7_4.start_map_of_continuousOn hK hd hc.cont, hd0]
    exact hc.fin hdone
  rw [hR.past, map_mirror_conj hd hc.cont hR.chart]
  exact (N7_4.map_join_eq isCompact_univ (subset_univ _) (subset_univ _)
    continuous_mirror.continuousOn hmatch).symm

theorem rel_complete {c' c : Cursor} (hR : Rel c' c) (hc : Sound c) (hdone : c.done = false)
    {d : Curve} (hd : d.trace ⊆ closure half) (hd0 : d.start = pt 0) :
    Rel (c'.complete (d.map mirror)) (c.complete d) :=
  ⟨rfl, hR.w, hR.h, join_mirror hR hc hdone hd hd0, hR.chart⟩

theorem rel_step {k : ℝ} {s : Side} {c' c : Cursor} (hR : Rel c' c) (hc : Sound c)
    (hstage : c.done = false → c.w.ready →
      sampleStage (k, c.w, c.h) ∈ N4_6Gen.Gen ∧
      sampleStage (k, c.w.swap, reflField c.h) ∈ N4_6Gen.Gen ∧
      sampleStage (k, c.w.swap, reflField c.h) = N1_1.reflStage (sampleStage (k, c.w, c.h))) :
    Rel (c'.step k s.opp) (c.step k s) := by
  unfold Cursor.step
  by_cases hdone : c.done = true
  · rw [if_pos hdone, if_pos (hR.done.trans hdone)]
    exact hR
  have hdf : c.done = false := Bool.eq_false_iff.2 hdone
  rw [if_neg hdone, if_neg (show ¬ c'.done = true by rw [hR.done]; exact hdone)]
  have hrdy : c'.w.ready ↔ c.w.ready := by rw [hR.w]; exact ready_swap _
  by_cases hr : c.w.ready
  · rw [if_pos hr, if_pos (hrdy.2 hr)]
    obtain ⟨ha, hb, hab⟩ := hstage hdf hr
    have hb' : sampleStage (k, c'.w, c'.h) = N1_1.reflStage (sampleStage (k, c.w, c.h)) := by
      rw [hR.w, hR.h]
      exact hab
    rw [hab] at hb
    unfold Cursor.activeStep
    rw [hb']
    generalize sampleStage (k, c.w, c.h) = a at ha hb ⊢
    have hlife : (N1_1.reflStage a).life = a.life := rfl
    have hp := path_facts ha
    dsimp only
    rw [hlife, path_mirror ha]
    by_cases hl : a.life = ⊤
    · rw [if_pos hl, if_pos hl]
      exact rel_complete hR hc hdf hp.1 hp.2
    · rw [if_neg hl, if_neg hl]
      have htl : (a.life.toNNReal : ℝ≥0∞) ≤ a.life := le_of_eq (ENNReal.coe_toNNReal hl)
      have hz := N7_4.zip_props (N4_6Gen.generated_of_mem ha) ha.1.1.1 ha.1.2.1 _ htl
      refine ⟨rfl, ?_, ?_, join_mirror hR hc hdf hp.1 hp.2, fun z hz' => ?_⟩
      · show (N1_1.reflStage a).reword c'.w _ = (a.reword c.w _).swap
        rw [hR.w]
        exact reword_mirror a c.w _
      · show (N1_1.reflStage a).active k c'.h _ = reflField (a.active k c.h _)
        rw [hR.h]
        exact active_mirror ha k c.h _
      · show c'.chart ((N1_1.reflStage a).zipChart a.life.toNNReal z) =
          mirror (c.chart (a.zipChart a.life.toNNReal (mirror z)))
        rw [zip_mirror ha hb _ htl hz']
        have hm : a.zipChart a.life.toNNReal (mirror z) ∈ closure half :=
          hz.2.1 (mirror_closure_half hz')
        rw [Function.comp_apply, Function.comp_apply, hR.chart (mirror_closure_half hm)]
        simp only [Function.comp_apply, N1_1.mirror_mirror]
  · rw [if_neg hr, if_neg (mt hrdy.1 hr)]
    have hE : c'.w.sites s.opp ∩ s.opp.ray = Neg.neg '' (c.w.sites s ∩ s.ray) := by
      rw [hR.w]
      exact sites_swap _ _
    unfold Cursor.connect
    dsimp only
    rw [hE]
    by_cases he : c.w.sites s ∩ s.ray = ∅
    · rw [if_pos he, if_pos (by rw [he, image_empty]), alongRay_mirror]
      exact rel_complete hR hc hdf (alongRay_trace s) (N14_1.alongRay_start s)
    · rw [if_neg he, if_neg (show ¬ Neg.neg '' (c.w.sites s ∩ s.ray) = ∅ by
        rwa [image_eq_empty])]
      have habs : abs '' (Neg.neg '' (c.w.sites s ∩ s.ray)) = abs '' (c.w.sites s ∩ s.ray) := by
        rw [image_image]
        simp only [abs_neg]
      have hx : s.opp.sign * sInf (abs '' (Neg.neg '' (c.w.sites s ∩ s.ray))) =
          -(s.sign * sInf (abs '' (c.w.sites s ∩ s.ray))) := by
        rw [habs, opp_sign, neg_mul]
      rw [hx]
      generalize s.sign * sInf (abs '' (c.w.sites s ∩ s.ray)) = x
      have hp := linePiece_facts x
      refine ⟨rfl, ?_, ?_, ?_, fun z hz => ?_⟩
      · show c'.w.atNewRoot k (-x) = (c.w.atNewRoot k x).swap
        rw [hR.w]
        exact atNewRoot_mirror hc.ord k x
      · show pullAdd hWin (fun z => z + ((-x : ℝ) : ℂ)) (fun _ => 0) c'.h =
          reflField (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) c.h)
        rw [hR.h]
        exact field_translate_mirror x c.h
      · show c'.past.join ((linePiece 0 (-x)).map c'.chart) =
          (c.past.join ((linePiece 0 x).map c.chart)).map mirror
        rw [linePiece_mirror]
        exact join_mirror hR hc hdf hp.1 hp.2
      · show c'.chart (translate ((-x : ℝ) : ℂ) z) =
          mirror (c.chart (translate (x : ℂ) (mirror z)))
        have hm : translate (x : ℂ) (mirror z) ∈ closure half := by
          rw [N7_4.translate_eq_aff]
          exact N17_2Chart.mapsTo_aff one_pos x (mirror_closure_half hz)
        rw [translate_mirror, hR.chart (mirror_closure_half hm)]
        simp only [Function.comp_apply, N1_1.mirror_mirror]

end IGBlueprint.Lib.N9_4Mirror
