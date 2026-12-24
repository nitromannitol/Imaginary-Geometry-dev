import IGBlueprint.Lib.N72_4FinUseCar
import IGBlueprint.Lib.N65_1FinSam
import IGBlueprint.Lib.N62_8FinDetMrk
import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N14_2Null
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N6_3Keep

/-!
# Node 72.4, the restarts: clean samples, and the marks at a tip

`exists_clean`: a Borel set of samples in the mark set and in the given family; for legal words the path ends at the pole and misses all marks but the root.
`tip_left`, `tip_marks`: the marks which meet the driver at a tip, for regular stages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Use

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N62_8Fin (Carrier Sample)
open IGBlueprint.Lib.N42_1Fin (Reg)
open InteractingSLE.MartChar.RealFlow (rightImg)
open InteractingSLE.Restart.FlowStopIdentLL (real_tip_of_rightImg_eq)

/-! ### Legal words form a Borel set -/

theorem legal_iff {w : Word} : w.legal ↔ w.ready ∧ ∀ s, ∀ q : ℚ, (0:ℝ) ≤ q → -2 < w.cum s q := by
  constructor
  · intro h
    exact ⟨N42_1Fin.ready_iff.2 ⟨h.1, fun s => h.2 s 0 le_rfl⟩, fun s q hq => h.2 s q hq⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1, fun s r hr => ?_⟩
    have h3 : ∀ᶠ q : ℝ in 𝓝[>] r, ∀ i : Fin (w.atSide s).length, (|((w.atSide s).get i).1| ≤ q ↔ |((w.atSide s).get i).1| ≤ r) := by
      refine eventually_all.2 fun i => ?_
      by_cases h : |((w.atSide s).get i).1| ≤ r
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact ⟨fun _ => h, fun _ => h.trans (le_of_lt hq)⟩
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 h))] with q hq
        exact ⟨fun a => absurd a (not_le.2 hq), fun a => absurd a h⟩
    obtain ⟨e, he, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < e from he)
    have h5 := h2 s q (hr.trans hq1.le)
    have h6 : w.cum s q = w.cum s r := Finset.sum_congr rfl fun i _ => if_congr (h4 ⟨hq1, hq2⟩ i) rfl rfl
    rwa [h6] at h5

theorem measurable_legal : MeasurableSet {w : Word | w.legal} := by
  have := N62_8Fin.countable_side
  have e : {w : Word | w.legal} = {w | w.ready} ∩ {w | ∀ s, ∀ q : ℚ, (0:ℝ) ≤ q → -2 < w.cum s q} := by
    ext w; exact legal_iff
  rw [e]
  refine (N42_1Fin.measurableSet_ready measurable_id).inter (measurableSet_setOfPred.2 (Measurable.forall fun s => Measurable.forall fun q => Measurable.imp measurable_const ?_))
  exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const ((N42_1WordReads.measurable_cum s).comp (measurable_const.prodMk measurable_id)))

/-! ### Clean samples -/

/-- The path ends at the pole and misses the marks other than the root. -/
def Cln (w : Word) (c : Curve) : Prop := c.finish = pole ∧ ∀ s, ∀ x ∈ w.sites s, x ≠ 0 → realPt x ∉ c.trace

theorem cln_iff {w : Word} {c : Curve} : Cln w c ↔ c.finish = pole ∧ ∀ s, ∀ i : ℕ, i < (w.atSide s).length → ((w.atSide s).getD i (0,0)).1 ≠ 0 →
    realPt ((w.atSide s).getD i (0,0)).1 ∉ c.trace := by
  refine and_congr Iff.rfl (forall_congr' fun s => ⟨fun h i hi h0 => h _ (N62_8Fin.getD_site hi) h0, ?_⟩)
  rintro h x ⟨b, hb⟩ h0
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hb
  have h1 := h i hi
  rw [List.getD_eq_getElem _ _ hi, e] at h1
  exact h1 h0

theorem measurable_cln : MeasurableSet {p : Sample | Cln p.1 p.2.1} := by
  have := N62_8Fin.countable_side
  have e : {p : Sample | Cln p.1 p.2.1} = {p | p.2.1.finish = pole} ∩ {p | ∀ s, ∀ i : ℕ, i < (p.1.atSide s).length → ((p.1.atSide s).getD i (0,0)).1 ≠ 0 →
    realPt ((p.1.atSide s).getD i (0,0)).1 ∉ p.2.1.trace} := by ext p; exact cln_iff
  rw [e]
  have hc : Measurable fun p : Sample => p.2.1 := measurable_snd.fst
  refine (N15_3.measurableSet_finish_pole.preimage hc).inter (measurableSet_setOfPred.2 (Measurable.forall fun s => Measurable.forall fun i => ?_))
  have hx : Measurable fun p : Sample => ((p.1.atSide s).getD i (0, 0)).1 := ((N42_1WordReads.measurable_getD s i).comp measurable_fst).fst
  have hl : Measurable fun p : Sample => (p.1.atSide s).length := by
    have hl : Measurable fun p : Sample => (p.1.left.length, p.1.right.length) := N42_1WordReads.measurable_lengths.comp measurable_fst
    cases s
    · exact hl.fst
    · exact hl.snd
  refine Measurable.imp (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hl)) (Measurable.imp
    (measurableSet_setOfPred.1 (measurableSet_eq_fun hx measurable_const).compl) (Measurable.not ?_))
  have hr : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  exact measurableSet_setOfPred.1 ((N10_9Fin.measurableSet_on).preimage ((hr.comp hx).prodMk hc))

theorem ae_cln {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal k w, Cln w c := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have := N62_8Fin.countable_side
  refine (N6_3.ae_finish_legal hk.1 hw).and (ae_all_iff.2 fun s => ?_)
  have hc : (w.sites s).Countable := by
    have : w.sites s ⊆ Prod.fst '' {m | m ∈ w.atSide s} := by rintro x ⟨b, hb⟩; exact ⟨(x, b), hb, rfl⟩
    exact ((List.finite_toSet _).image _).countable.mono this
  refine (ae_ball_iff hc).2 fun m _ => ?_
  by_cases hm : m = 0
  · exact ae_of_all _ fun x h => absurd hm h
  · exact (N14_2.ordinary_polar ho hw hm).mono fun x hx _ => hx

/-- **Clean samples.** -/
theorem exists_clean {k : ℝ} (hk : flowing k) {T : TestFamily} (hT : Full k T) :
    ∃ U S : Set Sample, N65_1Fin.MarkSet k U ∧ Carrier k S ∧ S ⊆ U ∧ S ⊆ T ∧ ∀ p ∈ S, p.1.legal → Cln p.1 p.2.1 := by
  obtain ⟨U, hU⟩ := N65_1Fin.exists_markSet hk
  have hm : MeasurableSet {p : Sample | p.1.legal → Cln p.1 p.2.1} := by
    have e : {p : Sample | p.1.legal → Cln p.1 p.2.1} = {p | p.1.legal}ᶜ ∪ {p | Cln p.1 p.2.1} := by ext p; exact imp_iff_not_or
    rw [e]; exact (measurable_legal.preimage measurable_fst).compl.union measurable_cln
  refine ⟨U, U ∩ (T ∩ {p | p.1.legal → Cln p.1 p.2.1}), hU, ⟨hU.car.1.inter (hT.1.inter hm), fun p hp => hU.car.2.1 p hp.1, fun w hw => ?_⟩,
    inter_subset_left, fun p hp => hp.2.1, fun p hp => hp.2.2⟩
  have h1 : ∀ᵐ z ∂paired k w, w.legal → Cln w z.1 := by
    by_cases hl : w.legal
    · have := ae_cln hk hl
      rw [← N15_6.paired_fst hk.1 hw.1] at this
      exact (ae_of_ae_map measurable_fst.aemeasurable this).mono fun z hz _ => hz
    · exact ae_of_all _ fun _ a => absurd a hl
  filter_upwards [hU.car.2.2 w hw, hT.2 w hw, h1] with z a b c using ⟨a, b, c⟩

/-! ### The marks at a tip -/

variable {a : Stage} {w : Word} {t : ℝ≥0}

theorem drv_c (h : Reg w a) : Continuous a.toDrive.realDriver := h.fr.1.comp continuous_real_toNNReal

theorem tip_data (h : Reg w a) (ht : (t : ℝ≥0∞) < a.life) :
    ∃ (T : ℝ) (U : ℝ → ℝ), (t : ℝ) < T ∧ Continuous U ∧ U 0 = 0 ∧ U t = a.W t ∧ IsLoewnerTraceLT U T (fun s => a.η s.toNNReal) ∧
      (∀ j, a.toDrive.right w j t = rightImg U (w.xR j) t) ∧ ∀ i, a.toDrive.left w i t = -rightImg (-U) (-w.xL i) t := by
  obtain ⟨T, hT, hTL⟩ := exists_real_btwn_of_lt ht
  let U := frozenDrive a.W T
  have hUc : Continuous U := continuous_frozenDrive_of_lt h.fr.1.continuousOn hTL
  have hag : EqOn U a.toDrive.realDriver (Icc 0 (t:ℝ)) := fun s hs => frozenDrive_eq ⟨hs.1, hs.2.trans hT.le⟩
  obtain ⟨r1, l1⟩ := N62_8Fin.force_real h.fr.1 h.tr ht
  refine ⟨T, U, hT, hUc, ?_, ?_, h.gen.1.isLoewnerTraceLT hTL, fun j => ?_, fun i => ?_⟩
  · rw [show U 0 = a.W 0 from frozenDrive_zero (t.coe_nonneg.trans hT.le), h.zero]
  · rw [show U t = a.W (t : ℝ).toNNReal from frozenDrive_eq ⟨t.coe_nonneg, hT.le⟩, Real.toNNReal_coe]
  · rw [r1 j]; exact (InteractingSLE.Sec7.Lemma71B.rightImg_congr (drv_c h) t.coe_nonneg hag _).symm ▸ rfl
  · rw [l1 i]
    have : rightImg (-U) (-w.xL i) t = rightImg (-a.toDrive.realDriver) (-w.xL i) t :=
      InteractingSLE.Sec7.Lemma71B.rightImg_congr (drv_c h).neg t.coe_nonneg (fun s hs => congrArg Neg.neg (hag hs)) _
    rw [this]

/-- A mark which meets the driver lies between the root and the real tip. -/
theorem tip_marks (h : Reg w a) (ht : (t : ℝ≥0∞) < a.life) :
    (∀ i, a.toDrive.left w i t = a.W t → (a.η t).im = 0 ∧ (a.η t).re ≤ w.xL i) ∧
    ∀ j, a.toDrive.right w j t = a.W t → (a.η t).im = 0 ∧ w.xR j ≤ (a.η t).re := by
  obtain ⟨T,U,hT,hUc,hU0,hUt,hη,hR,hL⟩ := tip_data h ht
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have hB := hη.hasBdryLimits hUc hU0 t.coe_nonneg hT
  have htip : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv U t) 0 = a.η t := by
    simpa only [Real.toNNReal_coe] using hη.extendFrom_zero hUc hU0 t.coe_nonneg hT
  have hB' := hη'.hasBdryLimits hUc.neg (by simp [hU0]) t.coe_nonneg hT
  have htip' : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (-U) t) 0 = LP.reflectC (a.η t) := by
    simpa only [Real.toNNReal_coe] using hη'.extendFrom_zero hUc.neg (by simp [hU0]) t.coe_nonneg hT
  constructor
  · intro i hi
    have h : rightImg (-U) (-w.xL i) t = (-U) t := by
      change rightImg (-U) (-w.xL i) t = -U t
      rw [hUt]
      linarith [hL i]
    have hh := real_tip_of_rightImg_eq hUc.neg (by simp [hU0]) t.coe_nonneg hB' htip' h
    simpa [LP.reflectC,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im] using hh
  · intro j hj
    exact real_tip_of_rightImg_eq hUc hU0 t.coe_nonneg hB htip (by rw [← hR j,hj,hUt])

/-- At a new record on the left the marks up to the tip meet the driver. -/
theorem tip_left (h : Reg w a) (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a .left t) (i : Fin w.left.length) (hi : (a.η t).re ≤ w.xL i) :
    a.toDrive.left w i t = a.W t := by
  obtain ⟨T,U,hT,hUc,hU0,hUt,hη,hR,hL⟩ := tip_data h ht
  have hx : 0 < -(a.η t).re := by simpa [Side.ray,Side.sign] using hrec.2.1
  have ht0 : t ≠ 0 := fun h' => by rw [h',h.gen.1.1] at hx; simp at hx
  have htr : 0 < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have htip : LP.reflectC (a.η t) = ((-(a.η t).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [LP.reflectC,hrec.1]
  have hmin : ∀ r ∈ Ico 0 (t : ℝ), LP.reflectC (a.η r.toNNReal) ≠ ((-(a.η t).re : ℝ) : ℂ) := by
    intro r hr hh
    have hrt : r.toNNReal < t := by rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hr.1]; exact hr.2
    have hin := congrArg Complex.im hh
    have hre := congrArg Complex.re hh
    simp [LP.reflectC] at hin hre
    have he := hrec.2.2 _ hrt hin
    simp [Side.sign,hre] at he
  have h := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hUc.neg (by simp [hU0]) hη' htr hT hx
    (by simpa only [Real.toNNReal_coe] using htip) hmin (-w.xL i)
  rw [hL i,← hUt,neg_eq_iff_eq_neg]
  exact h.2 (by linarith)

end IGBlueprint.Lib.N72_4Fin.Use
