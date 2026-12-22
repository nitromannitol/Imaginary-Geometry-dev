import IGBlueprint.Walk
import IGBlueprint.Updates
import IGBlueprint.Derivatives
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_2Chart
import IGBlueprint.Lib.N2_8
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_1RealForwardClosed
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_5H
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N4_5ZE
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6LiftCode
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N4_6CompactInverse
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N5_3
import IGBlueprint.Lib.N5_3RandomThreshold
import IGBlueprint.Lib.N5_3PocketWordAssemble
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N6_6Rec
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N9_8
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N42_1ClosedBoundary
import IGBlueprint.Lib.N42_1Connector
import IGBlueprint.Lib.N42_1ListCode
import IGBlueprint.Lib.N42_1NewBank
import IGBlueprint.Lib.N42_1Origin
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.CurveMeasCore
import Mathlib.Analysis.Complex.LocallyUniformLimit
import InteractingSLE.Spec.Restart.FlowStopIdentLLCut
import InteractingSLE.Spec.Sec2.T2426Cert

/-!
# Node 7.3, Module 0: `S07`/`S08`-acyclic pocket geometry, Borel chart selector, and field/order utilities

Provides a 100% `IGBlueprint.S07`-free and `IGBlueprint.S08`-free foundation for `N7_3*` and `N8_1*`
(so `IGBlueprint/S08.lean` can import `N8_1` and downstream `N8_2` can import `N7_3` +
`N7_3OnePass.aemeasurable_bothPasses` without any import cycle):

1. Field & measure utilities: `gffLaw_congr`, `gffLaw_eq_map_add`, `measurable_gffLaw_comp`, `root_eq`.
2. Join & real-order utilities: `trace_join`, `connector_mark_physical`, `forward_real_order`,
   `inverse_live`, `inverse_live_outward`.
3. Pocket geometry & end-exchange utilities: `cut`, `stripChart_cut`, `image_cut`, `ispec_of_chart`,
   `exists_base`, `exists_ispec`, `full_ray_pocket`, `full_ray_realInv_props`,
   `exchange_mem_closure_half`, `exchange_physicalRay_eq_opp`, `chart_mem_closure`, `continuous_realPt`,
   `bufferedWalks_eq_of_spec`.
4. Borel pocket chart selector, field code, and word reader: `BankDomain`, `BankMap`, `fillChart`,
   `fill_at`, `wallChartAt`, `measurable_wallChartAt`, `wallChartAt_and_fit`, `wallChartAt_spec`,
   `atRealMeas`, `measurable_atRealMeas`, `atRealMeas_eq_atReal`, `exists_pocket_field_code`,
   `bankWord`, `measurable_bankWord`, `bankWord_eq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Pocket

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Algebra
open LQGMetric InteractingSLE QuantumZipper
open InteractingSLE.Restart.FlowStopIdentLL Certify2426 MartChar.RealFlow

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### 1. Field, measure, and word-root utilities -/

theorem gffLaw_congr {U : Window} {m m' : ℂ → ℝ} (h : ∀ x ∈ points U, m x = m' x) :
    gffLaw U m = gffLaw U m' := by
  have e : ∀ φ : Test U, ∫ x, m x * φ x = ∫ x, m' x * φ x := fun φ => by
    congr 1
    funext x
    by_cases hx : x ∈ points U
    · rw [h x hx]
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (φ.tsupport_subset hm)
      rw [this, mul_zero, mul_zero]
  unfold gffLaw GFF
  simp_rw [e]

theorem gffLaw_eq_map_add {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) :
    gffLaw hWin m = (gffLaw hWin fun _ => 0).map (fun T => T + regular hWin m) := by
  haveI : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) :=
    N25_2.isProbabilityMeasure_gffLaw N4_1.hWin_adm' locallyIntegrableOn_zero
  have hG : GFF (gffLaw hWin fun _ => (0 : ℝ)) (fun T => T + regular hWin m) m := by
    refine (N25_2.gff_iff hm).2 ⟨inferInstance, N25_2.measurable_add_fld _, ?_⟩
    simp only [add_sub_cancel_right]
    exact N25_2.isZeroBoundaryGFF_gffLaw_zero N4_1.hWin_adm'
  exact (N4_1.map_eq_gffLaw' hm hG).symm

theorem measurable_gffLaw_comp {X : Type*} [MeasurableSpace X] {M : X → ℂ → ℝ}
    (hloc : ∀ a, LocallyIntegrableOn (M a) (points hWin))
    (hmeas : ∀ φ : HTest, Measurable fun a => ∫ z, M a z * φ z) :
    Measurable fun a => gffLaw hWin (M a) := by
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  haveI : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw N4_1.hWin_adm' locallyIntegrableOn_zero
  have hr : Measurable fun a => regular hWin (M a) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    have e : (fun a => regular hWin (M a) φ) = fun a => ∫ z, M a z * φ z :=
      funext fun a => N25_2.regular_apply (hloc a) φ
    rw [e]
    exact hmeas φ
  have hjoint : Measurable fun p : X × HField => p.2 + regular hWin (M p.1) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    exact ((measurable_distOn_apply φ).comp measurable_snd).add
      ((measurable_distOn_apply φ).comp (hr.comp measurable_fst))
  have e : (fun a => gffLaw hWin (M a)) = fun a => ν.map (fun T => T + regular hWin (M a)) :=
    funext fun a => gffLaw_eq_map_add (hloc a)
  rw [e]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e2 : (fun a => (ν.map (fun T => T + regular hWin (M a))) s) =
      fun a => ν (Prod.mk a ⁻¹' ((fun p : X × HField => p.2 + regular hWin (M p.1)) ⁻¹' s)) :=
    funext fun a => by
      rw [Measure.map_apply (N25_2.measurable_add_fld _) hs]
      rfl
  rw [e2]
  exact measurable_measure_prodMk_left (hjoint hs)

theorem root_eq {w : Word} (hw : w.ordered) (k x : ℝ) :
    N42_1RootCode.root k w x = w.atNewRoot k x := by
  rw [N42_1RootCode.root_eq_steps hw, Word.atNewRoot, N42_1Connector.breaks_eq_marksF]
  rfl

theorem measurable_jumpExt {α : Type*} [MeasurableSpace α] {b : α → ℝ} (hb : Measurable b) :
    Measurable fun p : α × ℂ => InteractingSLE.Impl.jumpExt (b p.1) p.2 := by
  simp_rw [InteractingSLE.Impl.jumpExt_eq]
  exact measurable_const.sub ((Complex.measurable_arg.comp
    (measurable_snd.sub (Complex.measurable_ofReal.comp (hb.comp measurable_fst)))).div_const _)

theorem heights_of_unmarked_cum {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x ∉ w.marks) :
    w.heights k x = if x < 0 then -lam k * (1 + w.cum .left |x|)
      else lam k * (1 + w.cum .right |x|) := by
  by_cases h : x < 0
  · rw [if_pos h]
    exact N5_3.heights_left hw k h fun i he => hx (Or.inr (Or.inl ⟨i, he⟩))
  · rw [if_neg h, abs_of_nonneg (not_lt.1 h)]
    exact N5_3.heights_right hw k (not_lt.1 h)

/-! ### 2. Curve join trace and real forward/inverse order -/

theorem trace_join {a b : Curve} (h : a.finish = b.start) :
    (a.join b).trace = a.trace ∪ b.trace := by
  rw [N1_1J.join_eq, N5_2.trace_ofFun (N1_1J.continuous_joinF h).continuousOn]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hhalf : t ≤ 1 / 2
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, (if_pos hhalf).symm⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith [lt_of_not_ge hhalf], by linarith [ht.2]⟩, (if_neg hhalf).symm⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      change (if u / 2 ≤ 1 / 2 then a.run (2 * (u / 2)) else b.run (2 * (u / 2) - 1)) = _
      rw [if_pos (by linarith [hu.2])]
      congr 1; ring
    · refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      by_cases hz : u = 0
      · subst u; norm_num [N1_1J.joinF]; exact h
      · change (if (u + 1) / 2 ≤ 1 / 2 then a.run (2 * ((u + 1) / 2)) else b.run (2 * ((u + 1) / 2) - 1)) = _
        rw [if_neg (by linarith [lt_of_le_of_ne hu.1 (Ne.symm hz)])]
        congr 1; ring

theorem word_mark_physical {b : Steps} {k x θ r : ℝ}
    (hr : r ∈ (b.word k x θ).marks) : x + r ∈ insert x (b.changes : Set ℝ) := by
  rw [N42_1WordField.word_marks] at hr
  unfold forceJumpSet at hr
  rcases hr with hr | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simp [hr]
  · simpa only [Set.mem_insert_iff, Finset.mem_insert, Finset.mem_coe] using
      physical_flowLineXL_mem b.value b.changes x i
  · simpa only [Set.mem_insert_iff, Finset.mem_insert, Finset.mem_coe] using
      physical_flowLineXR_mem b.value b.changes x j

theorem connector_mark_physical {w : Word} {k x r : ℝ}
    (hr : r ∈ (w.atNewRoot k x).marks) (hn : r ≠ 0) : x + r ∈ w.marks := by
  let b := N7_1H.stepsOf k w
  have he : w.atNewRoot k x = b.word k x 0 := by
    unfold Word.atNewRoot b N7_1H.stepsOf
    rw [N42_1Connector.breaks_eq_marksF]
  rw [he] at hr
  have h := word_mark_physical hr
  rw [mem_insert_iff] at h
  have hx : x + r ≠ x := by intro he; apply hn; linarith
  have hm := h.resolve_left hx
  change x + r ∈ (N7_1H.marksF w : Set ℝ) at hm
  rwa [N7_1H.coe_marksF] at hm

theorem forward_real_order {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray)
    {u v : ℝ → ℂ} (hu : IsForwardSol W (x : ℂ) T u) (hv : IsForwardSol W (y : ℂ) T v)
    (hxy : |x| < |y|) : s.sign * (u T).re < s.sign * (v T).re := by
  have hfu := fwdMap_eq_of_isForwardSol hW hu ⟨hT, le_rfl⟩
  have hfv := fwdMap_eq_of_isForwardSol hW hv ⟨hT, le_rfl⟩
  rw [← hfu, ← hfv]
  cases s with
  | right =>
    have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
    have hy' : 0 < y := by simpa [Side.ray, Side.sign] using hy
    rw [abs_of_pos hx', abs_of_pos hy'] at hxy
    have hxa := (exists_isForwardSol_iff_alive hW (by rwa [h0] : W 0 < x)).1 ⟨u, hu⟩
    rw [re_fwdMap_eq_cflow hW (by rwa [h0] : W 0 < x) hT ⟨u, hu⟩,
      re_fwdMap_eq_cflow hW (by rwa [h0] : W 0 < y) hT ⟨v, hv⟩]
    simpa [Side.sign] using (cflow_lt_and_sub_le hW hxa hxy hT ⟨hT, le_rfl⟩).1
  | left =>
    have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
    have hy' : y < 0 := by simpa [Side.ray, Side.sign] using hy
    rw [abs_of_neg hx', abs_of_neg hy'] at hxy
    have hxneg : (fun r => -W r) 0 < -x := by change -W 0 < _; rw [h0]; linarith
    have hxa := (exists_isForwardSol_iff_alive (Continuous.neg hW) hxneg).1
      ((Certify2426.exists_isForwardSol_neg_iff (W := W)).1 ⟨u, hu⟩)
    rw [re_fwdMap_eq_neg_cflow hW (by rwa [h0] : x < W 0) hT ⟨u, hu⟩,
      re_fwdMap_eq_neg_cflow hW (by rwa [h0] : y < W 0) hT ⟨v, hv⟩]
    simp only [Side.sign, neg_mul, one_mul, neg_neg]
    change cflow (-W) (-x) T < cflow (-W) (-y) T
    exact (cflow_lt_and_sub_le (Continuous.neg hW) hxa hxy hT ⟨hT, le_rfl⟩).1

theorem inverse_live {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {T : ℝ≥0} (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life)
    {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hoff : extendFrom QuantumZipper.H (a.unzip T) (x : ℂ) ∉ a.track T) :
    ∃ y ∈ s.ray, extendFrom QuantumZipper.H (a.unzip T) (x : ℂ) = (y : ℂ) ∧
      ∃ u : ℝ → ℂ, IsForwardSol a.toDrive.realDriver (y : ℂ) T u ∧ u T = (x : ℂ) := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0 = 0 := by simpa [W, Drive.realDriver] using h0
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  let p := extendFrom QuantumZipper.H (a.unzip T) (x : ℂ)
  have hcases := N42_1ClosedBoundary.inverse_real_cases hWc hz (NNReal.coe_pos.2 hT) hη hηc x
  change p ∈ (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (T : ℝ) ∨ _ at hcases
  rw [N2_8.image_real_Icc a.η T.coe_nonneg, Real.toNNReal_coe] at hcases
  have hcases' := hcases.resolve_left hoff
  obtain ⟨him, hne, u, hu, he⟩ := hcases'
  change p.im = 0 at him
  change p.re ≠ 0 at hne
  change IsForwardSol W (p.re : ℂ) T u at hu
  have hp : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [him])
  obtain ⟨_, _, _, _, hside⟩ := N4_1.real_forward_closed hWc hz (NNReal.coe_pos.2 hT) hne hu
  have hs := hside T ⟨T.coe_nonneg, le_rfl⟩
  rw [add_sub_cancel_right, he, Complex.ofReal_re] at hs
  have hys : p.re ∈ s.ray := by
    cases s with
    | left => exact by simpa [Side.ray, Side.sign] using hs.mp (by simpa [Side.ray, Side.sign] using hx)
    | right =>
      have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx
      have hn : ¬ p.re < 0 := mt hs.mpr hxp.not_gt
      simpa [Side.ray, Side.sign] using lt_of_le_of_ne (le_of_not_gt hn) hne.symm
  exact ⟨p.re, hys, hp, u, hu, he⟩

theorem inverse_live_outward {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {T : ℝ≥0} (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life)
    {s : Side} {x x' : ℝ} (hx : x ∈ s.ray) (hx' : x' ∈ s.ray) (hlt : |x| < |x'|)
    (hoff : extendFrom QuantumZipper.H (a.unzip T) (x : ℂ) ∉ a.track T) :
    ∃ y ∈ s.ray, ∃ y' ∈ s.ray, |y| < |y'| ∧
      extendFrom QuantumZipper.H (a.unzip T) (x : ℂ) = (y : ℂ) ∧
      extendFrom QuantumZipper.H (a.unzip T) (x' : ℂ) = (y' : ℂ) ∧ (y' : ℂ) ∉ a.track T := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0 = 0 := by simpa [W, Drive.realDriver] using h0
  have hWT : W T = a.W T := by simp [W, Drive.realDriver]
  obtain ⟨y, hy, hyEq, u, hu, hux⟩ := inverse_live hg hW h0 hT hTl hx hoff
  have hf := fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg, le_rfl⟩
  have hoff' : extendFrom QuantumZipper.H (a.unzip T) (x' : ℂ) ∉ a.track T := by
    cases s with
    | right =>
      have hxpos : 0 < x := by simpa [Side.ray, Side.sign] using hx
      have hxpos' : 0 < x' := by simpa [Side.ray, Side.sign] using hx'
      have hxy : x < x' := by simpa [abs_of_pos hxpos, abs_of_pos hxpos'] using hlt
      have hypos : 0 < y := by simpa [Side.ray, Side.sign] using hy
      have hya := (exists_isForwardSol_iff_alive hWc (by rwa [hz] : W 0 < y)).1 ⟨u, hu⟩
      have he := re_fwdMap_eq_cflow hWc (by rwa [hz] : W 0 < y) T.coe_nonneg ⟨u, hu⟩
      rw [hf, hux, Complex.ofReal_re] at he
      have hle := rightImg_le_gImg hWc T.coe_nonneg hypos hya
      unfold gImg at hle
      apply N42_1NewBank.right_edge_off hg hW h0 hT hTl
      change rightImg W 0 T - a.W T < x'
      linarith
    | left =>
      have hxneg : x < 0 := by simpa [Side.ray, Side.sign] using hx
      have hxneg' : x' < 0 := by simpa [Side.ray, Side.sign] using hx'
      have hxy : x' < x := by simpa [abs_of_neg hxneg, abs_of_neg hxneg'] using hlt
      have hyneg : y < 0 := by simpa [Side.ray, Side.sign] using hy
      have hyn : (fun r => -W r) 0 < -y := by change -W 0 < -y; rw [hz]; linarith
      have hya := (exists_isForwardSol_iff_alive (Continuous.neg hWc) hyn).1
        ((Certify2426.exists_isForwardSol_neg_iff (W := W)).1 ⟨u, hu⟩)
      have he := re_fwdMap_eq_neg_cflow hWc (by rwa [hz] : y < W 0) T.coe_nonneg ⟨u, hu⟩
      rw [hf, hux, Complex.ofReal_re] at he
      have hle := rightImg_le_gImg (Continuous.neg hWc) T.coe_nonneg (neg_pos.2 hyneg) hya
      unfold gImg at hle
      change rightImg (fun r => -W r) 0 T ≤ -W T + cflow (fun r => -W r) (-y) T at hle
      apply N42_1NewBank.left_edge_off hg hW h0 hT hTl
      change x' < -rightImg (fun r => -W r) 0 T - a.W T
      linarith
  obtain ⟨y', hy', hyEq', v, hv, hvx⟩ := inverse_live hg hW h0 hT hTl hx' hoff'
  have horder : |y| < |y'| := by
    rcases lt_trichotomy |y| |y'| with h | h | h
    · exact h
    · have heq : y = y' := by
        cases s <;> simp [Side.ray, Side.sign] at hy hy' <;> simp [abs_of_neg, abs_of_pos, hy, hy'] at h <;> linarith
      have hfv := fwdMap_eq_of_isForwardSol hWc hv ⟨T.coe_nonneg, le_rfl⟩
      rw [heq, hfv, hux, hvx] at hf
      have hh := Complex.ofReal_injective hf
      exact False.elim (hlt.ne (by rw [hh]))
    · have he := forward_real_order hWc hz T.coe_nonneg hy' hy hv hu h
      rw [hux, hvx, Complex.ofReal_re, Complex.ofReal_re] at he
      cases s <;> simp [Side.ray, Side.sign] at hx hx' he <;>
        simp [abs_of_neg, abs_of_pos, hx, hx'] at hlt <;> linarith
  exact ⟨y, hy, y', hy', horder, hyEq, hyEq', by rwa [← hyEq']⟩

/-! ### 3. Dilation cuts, pocket regions, full-ray pockets, and end exchange -/

theorem continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem sign_ne_zero (s : Side) : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]

theorem sign_mul_self (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

theorem chart_mem_closure {f : SphereMap} {U : Region} {a b : Sph} (hf : StripChart f U a b)
    {z : Sph} (hz : z ∈ closure half) : f z ∈ closure U := by
  have h := hf.1.1.2.image_closure (s := half)
  rw [hf.1.1.1.2.2.1.image_eq] at h
  exact h ⟨z, hz, rfl⟩

theorem dil_half {r : ℝ} (hr : 0 < r) : BijOn (dilation r) half half := by
  refine ⟨?_, (N61_1.dilation_injective hr.ne').injOn, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(r : ℂ) * z, ?_, rfl⟩
    show 0 < ((r : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hr hz
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨pt (w / r), ⟨w / r, ?_, rfl⟩, ?_⟩
    · show 0 < (w / (r : ℂ)).im
      rw [Complex.div_ofReal_im]; exact div_pos hw hr
    · change pt ((r : ℂ) * (w / (r : ℂ))) = pt w
      congr 1
      have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      field_simp

theorem dil_closure {r : ℝ} (hr : 0 < r) : MapsTo (dilation r) (closure half) (closure half) :=
  fun z hz => closure_mono (dil_half hr).mapsTo.image_subset
    (image_closure_subset_closure_image (N17_2Rev.continuous_dilation hr) ⟨z, hz, rfl⟩)

def cut (f : SphereMap) (r : ℝ) : SphereMap :=
  fun z => if z ∈ closure half then f (dilation r z) else pole

theorem cut_eq {f : SphereMap} {r : ℝ} {z : Sph} (hz : z ∈ closure half) :
    cut f r z = f (dilation r z) := if_pos hz

theorem cut_off {f : SphereMap} {r : ℝ} {z : Sph} (hz : z ∉ closure half) :
    cut f r z = pole := if_neg hz

theorem eqOn_cut {f : SphereMap} {r : ℝ} : EqOn (cut f r) (f ∘ dilation r) (closure half) :=
  fun _ hz => cut_eq hz

theorem stripChart_cut {f : SphereMap} {r : ℝ} {U : Region} {x y : Sph}
    (hf : StripChart f U x y) (hr : 0 < r) : StripChart (cut f r) U x y := by
  obtain ⟨⟨⟨⟨hRh, hRU, hbij, hcont, hdiff⟩, hcl⟩, hx, hy⟩, hinj⟩ := hf
  have hE : EqOn (cut f r) (f ∘ dilation r) half := eqOn_cut.mono subset_closure
  have hD := dil_half hr
  have hDc := N17_2Rev.continuous_dilation hr
  refine ⟨⟨⟨⟨hRh, hRU, (hbij.comp hD).congr hE.symm,
    (hcont.comp hDc.continuousOn hD.mapsTo).congr hE, ?_⟩,
    (hcl.comp hDc.continuousOn (dil_closure hr)).congr eqOn_cut⟩, ?_, ?_⟩,
    (hinj.comp (N61_1.dilation_injective hr.ne').injOn (dil_closure hr)).congr eqOn_cut.symm⟩
  · intro z hz hne
    have hz' : pt ((r : ℂ) * z) ∈ half := hD.mapsTo hz
    have hne' : f (pt ((r : ℂ) * z)) ≠ pole := by rwa [cut_eq (subset_closure hz)] at hne
    have hm : DifferentiableAt ℂ (fun w : ℂ => (r : ℂ) * w) z := by fun_prop
    have hd := (hdiff _ hz' hne').comp z hm
    refine hd.congr_of_eventuallyEq ?_
    have hzH : z ∈ QuantumZipper.H := N6_6.mem_of_pt_mem_half hz
    filter_upwards [N1_1.isOpen_H.mem_nhds hzH] with w hw
    show value (cut f r (pt w)) = value (f (pt ((r : ℂ) * w)))
    rw [cut_eq (subset_closure (N6_6.pt_mem_half hw))]; rfl
  · rw [cut_eq N6_6.pt_zero_mem_closure_half]
    change f (pt ((r : ℂ) * 0)) = x
    simpa using hx
  · rw [cut_eq N17_2Chart.pole_mem]
    change f pole = y
    exact hy

theorem image_cut {f : SphereMap} {r : ℝ} (hr : 0 < r) (s : Side) :
    cut f r '' s.physicalRay = f '' s.physicalRay := by
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨realPt (r * t), ⟨r * t, ?_, rfl⟩, ?_⟩
    · have h : 0 < s.sign * t := ht
      show 0 < s.sign * (r * t)
      have : s.sign * (r * t) = r * (s.sign * t) := by ring
      rw [this]; exact mul_pos hr h
    · rw [cut_eq (N9_8.realPt_mem_closure_half t), N61_1.dilation_realPt]
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨realPt (t / r), ⟨t / r, ?_, rfl⟩, ?_⟩
    · have h : 0 < s.sign * t := ht
      show 0 < s.sign * (t / r)
      rw [← mul_div_assoc]; exact div_pos h hr
    · rw [cut_eq (N9_8.realPt_mem_closure_half _), N61_1.dilation_realPt, mul_div_cancel₀ _ hr.ne']

theorem dom_in {C : Curve} {p : Pocket} (hp : p.ofChord C) : onSphere p.dom ⊆ half \ C.trace := by
  rintro _ ⟨z, hz, rfl⟩
  have h := N9_8.dom_subset hp hz
  exact ⟨N4_5.pt_mem_half h.1, h.2⟩

theorem closed_image {C : Curve} {p : Pocket} (hp : p.ofChord C) :
    p.chart '' closure half = closure (onSphere p.dom) := by
  have hc : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  rw [← N9_8.image_half hp]
  exact Subset.antisymm hc.image_closure
    (closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed)

theorem base_closure {C : Curve} {p : Pocket} (hp : p.ofChord C) :
    p.base ⊆ closure (onSphere p.dom) := by
  rw [← closed_image hp]
  rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
  exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half u)

theorem base_off {C : Curve} {p : Pocket} (hp : p.ofChord C) : Disjoint p.base half := by
  rw [disjoint_left]
  intro z hz h
  obtain ⟨t, _, rfl⟩ := hp.2.2.2.2.2.1 hz
  exact (N4_5B.realPt_mem_frontier t).2 h

theorem opp_mem {C : Curve} {p : Pocket} (hp : p.ofChord C) {t : ℝ} (ht : t ∈ p.side.opp.ray) :
    p.chart (realPt t) ∈ C.trace := by
  have h1 : p.chart (realPt t) ∈ bank p.chart p.side.opp := ⟨realPt t, ⟨t, ht, rfl⟩, rfl⟩
  rw [hp.2.2.2.2.2.2.2.1] at h1
  exact N9_8.openTrace_part_subset C _ _ h1

theorem region_eq {C : Curve} {D E : Region} (hd : IsRegion D) (he : IsRegion E)
    (hd' : D ⊆ half \ C.trace) (he' : E ⊆ half \ C.trace)
    (hD : closure D ∩ (half \ C.trace) ⊆ D)
    (hE : closure E ∩ (half \ C.trace) ⊆ E) (hi : (D ∩ E).Nonempty) : D = E := by
  refine Subset.antisymm
    (hd.2.isPreconnected.subset_of_closure_inter_subset he.1 hi ?_)
    (he.2.isPreconnected.subset_of_closure_inter_subset hd.1 (by rwa [inter_comm]) ?_)
  · exact (inter_subset_inter_right _ hd').trans hE
  · exact (inter_subset_inter_right _ he').trans hD

theorem half_near {C : Curve} {D : Region} {x : ℝ} (hd : IsOpen D)
    (hD : closure D ∩ (half \ C.trace) ⊆ D)
    (hx : realPt x ∉ C.trace) (hxD : realPt x ∈ closure D) (hd' : D ⊆ half) :
    ∃ U : Region, IsOpen U ∧ realPt x ∈ U ∧ U ∩ half ⊆ D := by
  have hcl : IsClosed C.finiteTrace := (N9_8.isClosed_trace C).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (x : ℂ) hx
  let U := pt '' Metric.ball (x : ℂ) ε
  have ho : IsOpen U := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hxu : realPt x ∈ U := ⟨_, Metric.mem_ball_self hε, rfl⟩
  refine ⟨U, ho, hxu, ?_⟩
  have heq : U ∩ half = pt '' (Metric.ball (x : ℂ) ε ∩ IGBlueprint.H) := by
    unfold U half
    exact (Set.image_inter (show Function.Injective pt from OnePoint.coe_injective)).symm
  have hcon : IsPreconnected (U ∩ half) := by
    rw [heq]
    exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image pt
      OnePoint.continuous_coe.continuousOn
  obtain ⟨y, hyU, hyD⟩ := mem_closure_iff.1 hxD U ho hxu
  refine hcon.subset_of_closure_inter_subset hd ⟨y, ⟨hyU, hd' hyD⟩, hyD⟩ ?_
  rintro _ ⟨hz, ⟨z, hzB, rfl⟩, hzh⟩
  exact hD ⟨hz, hzh, hball hzB⟩

theorem region_at {C : Curve} {D E : Region} {x : ℝ} (hd : IsRegion D) (he : IsRegion E)
    (hd' : D ⊆ half \ C.trace) (he' : E ⊆ half \ C.trace)
    (hD : closure D ∩ (half \ C.trace) ⊆ D)
    (hE : closure E ∩ (half \ C.trace) ⊆ E)
    (hx : realPt x ∉ C.trace) (hxD : realPt x ∈ closure D) (hxE : realPt x ∈ closure E) :
    D = E := by
  obtain ⟨U, ho, hu, hsub⟩ := half_near hd.1 hD hx hxD (hd'.trans sdiff_subset)
  obtain ⟨y, hyU, hyE⟩ := mem_closure_iff.1 hxE U ho hu
  exact region_eq hd he hd' he' hD hE ⟨y, hsub ⟨hyU, (he' hyE).1⟩, hyE⟩

theorem ispec_of_chart {c : Curve} {p : Pocket} (hp : p.ofChord c) {t x : ℝ}
    (ht : 0 < p.side.sign * t) (hpt : p.chart (realPt t) = realPt x) : ∃ q, N9_8.ispec c x q := by
  set s := p.side with hsdef
  have hU : onSphere p.dom ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    exact N4_5.pt_mem_half (N9_8.dom_subset hp hz).1
  obtain ⟨h0, h01, h1, hcomp, hchart, hbase, hdisj, hbank, hsimp, _⟩ := hp
  have hr : 0 < s.sign * t := ht
  have hch := stripChart_cut (r := s.sign * t) hchart hr
  have hb : cut p.chart (s.sign * t) '' s.physicalRay = p.base := by
    rw [image_cut hr]; rfl
  have hreal : ∀ u ∈ s.ray, ∃ y : ℝ, cut p.chart (s.sign * t) (realPt u) = realPt y := by
    intro u hu
    have hm : cut p.chart (s.sign * t) (realPt u) ∈ p.base := hb ▸ mem_image_of_mem _ ⟨u, hu, rfl⟩
    obtain ⟨y, _, hy⟩ := hbase hm
    exact ⟨y, hy.symm⟩
  obtain ⟨a, ha, hlim⟩ := N4_5.exists_calibrated hch hU hreal
  have hn : cut p.chart (s.sign * t) (realPt s.sign) = realPt x := by
    rw [cut_eq (N9_8.realPt_mem_closure_half _), N61_1.dilation_realPt,
      show s.sign * t * s.sign = t by rw [mul_comm, ← mul_assoc, sign_mul_self, one_mul]]
    exact hpt
  have hsign : s.sign ∈ s.ray := by
    show 0 < s.sign * s.sign
    rw [sign_mul_self]; exact one_pos
  refine ⟨⟨s, p.first, p.last, p.dom, cut p.chart (s.sign * t),
    fun z => if z ∈ IGBlueprint.H then a z else 0⟩,
    ⟨h0, h01, h1, hcomp, hch, ?_, ?_, ?_, hsimp, ?_⟩, ?_, hn, fun z hz => cut_off hz,
    fun z hz => by simp [hz]⟩
  · show cut p.chart (s.sign * t) '' s.physicalRay ⊆ s.physicalRay
    rw [hb]; exact hbase
  · show Disjoint (cut p.chart (s.sign * t) '' s.physicalRay) c.trace
    rw [hb]; exact hdisj
  · show cut p.chart (s.sign * t) '' s.opp.physicalRay = (c.part p.first p.last).openTrace
    rw [image_cut hr]; exact hbank
  · refine ⟨⟨ha.1.congr fun z hz => by simp [hz], fun z hz => ?_⟩, fun y hy => (hlim y hy).congr' ?_⟩
    · show ArgOf (if z ∈ IGBlueprint.H then a z else 0) _
      simp only [hz, ↓reduceIte]; exact ha.2 z hz
    · filter_upwards [self_mem_nhdsWithin] with z hz; simp [hz]
  · exact ⟨realPt s.sign, ⟨s.sign, hsign, rfl⟩, hn⟩

theorem exists_base {c : Curve} {p : Pocket} (hp : p.ofChord c) {x : ℝ}
    (hnt : realPt x ∉ c.trace) (hcl : realPt x ∈ closure (onSphere p.dom)) :
    ∃ t, 0 < p.side.sign * t ∧ p.chart (realPt t) = realPt x := by
  have hchart := hp.2.2.2.2.1
  have hbank := hp.2.2.2.2.2.2.2.1
  have hK : IsCompact (p.chart '' closure half) :=
    isClosed_closure.isCompact.image_of_continuousOn hchart.1.1.2
  have hsub : closure (onSphere p.dom) ⊆ p.chart '' closure half := by
    rw [← N9_8.image_half hp]
    exact closure_minimal (image_mono subset_closure) hK.isClosed
  obtain ⟨w, hw, hwy⟩ := hsub hcl
  induction w using OnePoint.rec with
  | infty =>
    exfalso; apply hnt
    have h2 : p.chart pole = c.run p.last := hchart.1.2.2
    rw [← hwy]; show p.chart pole ∈ c.trace; rw [h2]; exact N9_8.run_mem_trace c _
  | coe z =>
    have hz : 0 ≤ z.im := N1_1.mem_closure_half hw
    rcases hz.lt_or_eq with him | him
    · exfalso
      have h1 : p.chart (pt z) ∈ onSphere p.dom := by
        rw [← N9_8.image_half hp]
        exact mem_image_of_mem _ (N17_2Chart.mem_half.2 him)
      obtain ⟨u, hu, hu'⟩ := h1
      have hu2 := (N9_8.dom_subset hp hu).1
      have hu3 : pt u = pt ((x : ℝ) : ℂ) := hu'.trans hwy
      rw [OnePoint.coe_injective hu3] at hu2
      have : (0 : ℝ) < ((x : ℝ) : ℂ).im := hu2
      simp at this
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← him])
      have hpz : (↑z : OnePoint ℂ) = realPt z.re := by
        show pt z = pt ((z.re : ℝ) : ℂ); rw [← hzr]
      rw [hpz] at hwy
      rcases lt_trichotomy (p.side.sign * z.re) 0 with hr | hr | hr
      · exfalso; apply hnt
        have h1 : p.chart (realPt z.re) ∈ bank p.chart p.side.opp := by
          refine mem_image_of_mem _ (N9_8.mem_physicalRay.2 ?_)
          have : p.side.opp.sign = -p.side.sign := by cases p.side <;> norm_num [Side.sign, Side.opp]
          rw [this]; linarith
        rw [hbank] at h1; rw [← hwy]
        exact N9_8.openTrace_part_subset c _ _ h1
      · exfalso; apply hnt
        have hre : z.re = 0 := (mul_eq_zero.1 hr).resolve_left (sign_ne_zero _)
        have h2 : p.chart (pt 0) = c.run p.first := hchart.1.2.1
        rw [← hwy, hre]; show p.chart (pt ((0 : ℝ) : ℂ)) ∈ c.trace
        rw [Complex.ofReal_zero, h2]; exact N9_8.run_mem_trace c _
      · exact ⟨z.re, hr, hwy⟩

theorem exists_ispec {c : Curve} (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hin : c.trace ⊆ closure half) {x : ℝ} (hx : realPt x ∉ c.trace) :
    ∃ p, N9_8.ispec c x p := by
  have hrec := N6_6Rec.rec_of_simple hs h0 h1 hin
  set A := IGBlueprint.H \ c.finiteTrace
  have hcl : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hx
  set B := Metric.ball (x : ℂ) ε ∩ QuantumZipper.H
  have hBc : IsPreconnected B :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hBA : B ⊆ A := fun z hz => ⟨hz.2, hball hz.1⟩
  have hpt : ∀ r : ℝ, 0 < r → r < ε → (x : ℂ) + (r : ℂ) * Complex.I ∈ B := by
    intro r hr hrε
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact hrε
    · show 0 < ((x : ℂ) + (r : ℂ) * Complex.I).im; simpa using hr
  set z₀ : ℂ := x + ((ε / 2 : ℝ) : ℂ) * Complex.I
  have hz₀ : z₀ ∈ B := hpt _ (half_pos hε) (half_lt_self hε)
  have hcomp : IsComp A (connectedComponentIn A z₀) := ⟨z₀, hBA hz₀, rfl⟩
  obtain ⟨p, hp, hdom⟩ := N4_5H.all_pocket hs h0 h1 hin hrec hcomp
  have hBsub : B ⊆ points p.dom := hdom ▸ hBc.subset_connectedComponentIn hz₀ hBA
  have hxcl : realPt x ∈ closure (onSphere p.dom) := by
    have hlim : Tendsto (fun n : ℕ => pt (x + ((ε / (n + 2) : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 (realPt x)) := by
      have h : Tendsto (fun n : ℕ => (x : ℂ) + ((ε / (n + 2) : ℝ) : ℂ) * Complex.I) atTop
          (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) := by
        refine tendsto_const_nhds.add (Tendsto.mul ?_ tendsto_const_nhds)
        refine (Complex.continuous_ofReal.tendsto 0).comp ?_
        exact ((tendsto_const_div_atTop_nhds_zero_nat ε).comp (tendsto_add_atTop_nat 2)).congr fun n => by simp
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
      exact ((OnePoint.continuous_coe.tendsto _).comp h).congr fun n => by simp [pt]
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨_, hBsub (hpt _ (div_pos hε hn) ?_), rfl⟩
    rw [div_lt_iff₀ hn]; nlinarith
  obtain ⟨t, ht, hpt⟩ := exists_base hp hx hxcl
  exact ispec_of_chart hp ht hpt

theorem full_ray_pocket {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) :
    let q := incident c s.sign
    N9_8.ispec c s.sign q ∧ q.side = s ∧ q.base = s.physicalRay := by
  intro q
  have hnt : ∀ x ∈ s.ray, realPt x ∉ c.trace := fun x hx hmem =>
    Set.disjoint_left.1 hdisj hmem ⟨x, hx, rfl⟩
  have hsign_ray : s.sign ∈ s.ray := by show 0 < s.sign * s.sign; rw [Side.sign_sq]; exact one_pos
  obtain ⟨q₀, hq₀⟩ := exists_ispec hs hc.1 hc.2.1 hc.2.2 (hnt s.sign hsign_ray)
  have hq : N9_8.ispec c s.sign q := Classical.epsilon_spec ⟨q₀, hq₀⟩
  have hqside : q.side = s :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hq) (by rw [Side.sign_sq]; exact one_pos)
  set A : Set ℝ := {x ∈ s.ray | realPt x ∈ q.base}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hray_open : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    filter_upwards [hray_open.mem_nhds hx.1, N6_6.base_nhds hq.1 hx.2] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hAclosed_in : closure A ∩ s.ray ⊆ A := by
    rintro x ⟨hxcl, hxray⟩
    refine ⟨hxray, ?_⟩
    have hcl_dom : realPt x ∈ closure (onSphere q.dom) := by
      have h1 : realPt x ∈ closure (realPt '' A) :=
        image_closure_subset_closure_image N6_6.isEmbedding_realPt.continuous ⟨x, hxcl, rfl⟩
      have h2 : realPt '' A ⊆ closure (onSphere q.dom) := by
        rintro _ ⟨y, hyA, rfl⟩
        exact base_closure hq.1 hyA.2
      exact (closure_minimal h2 isClosed_closure) h1
    obtain ⟨t, ht, hqt⟩ := exists_base hq.1 (hnt x hxray) hcl_dom
    exact ⟨realPt t, ⟨t, ht, rfl⟩, hqt⟩
  have hray_conn : IsPreconnected s.ray := by
    cases s
    · have : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
      rw [this]; exact isPreconnected_Iio
    · have : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
      rw [this]; exact isPreconnected_Ioi
  have hAsign : s.sign ∈ A := ⟨hsign_ray, hq.2.1⟩
  have hAeq : A = s.ray := by
    refine Subset.antisymm (fun _ hx => hx.1) fun x hx => ?_
    by_contra hxA
    have hBopen : IsOpen (s.ray \ closure A) :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)).sdiff isClosed_closure
    have hcov : s.ray ⊆ A ∪ (s.ray \ closure A) := fun y hy => by
      by_cases hcl : y ∈ closure A
      · exact Or.inl (hAclosed_in ⟨hcl, hy⟩)
      · exact Or.inr ⟨hy, hcl⟩
    have hne1 : (s.ray ∩ A).Nonempty := ⟨s.sign, hsign_ray, hAsign⟩
    have hne2 : (s.ray ∩ (s.ray \ closure A)).Nonempty :=
      ⟨x, hx, hx, fun hcl => hxA (hAclosed_in ⟨hcl, hx⟩)⟩
    obtain ⟨y, _, hyA, _, hyNotCl⟩ := hray_conn A (s.ray \ closure A) hAopen hBopen hcov hne1 hne2
    exact hyNotCl (subset_closure hyA)
  have hbase : q.base = s.physicalRay := by
    refine Subset.antisymm (hqside ▸ hq.1.2.2.2.2.2.1) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hAeq ▸ hx).2
  exact ⟨hq, hqside, hbase⟩

theorem full_ray_realInv_props {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) :
    let q := incident c s.sign
    let H : ℝ → ℝ := fun t => s.sign * q.realInv (s.sign * t)
    (∀ t > 0, 0 < H t) ∧ StrictMonoOn H (Ioi 0) ∧
    (∀ t > 0, ∃ d > 0, HasDerivAt q.realInv d (s.sign * t)) := by
  intro q H
  obtain ⟨hq, hqside, hqbase⟩ := full_ray_pocket hs hc hdisj
  have hray : ∀ t : ℝ, 0 < t → s.sign * t ∈ s.ray := fun t ht => by
    show 0 < s.sign * (s.sign * t); rw [← mul_assoc, Side.sign_sq, one_mul]; exact ht
  have hHpos : ∀ t > 0, 0 < H t := fun t ht => by
    have hxb : realPt (s.sign * t) ∈ q.base := hqbase ▸ ⟨s.sign * t, hray t ht, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hqu⟩ := hxb
    have hr := N6_6.realInv_of_chart hq.1 hqu
    show 0 < s.sign * q.realInv (s.sign * t)
    rw [hr]
    have hu' : 0 < q.side.sign * u := hu
    rwa [hqside] at hu'
  have hderiv : ∀ t > 0, ∃ d > 0, HasDerivAt q.realInv d (s.sign * t) := fun t ht => by
    have hxb : realPt (s.sign * t) ∈ q.base := hqbase ▸ ⟨s.sign * t, hray t ht, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hqu⟩ := hxb
    obtain ⟨d, hd, _, hi⟩ := N6_6.realDerivatives hq.1 hu hqu
    exact ⟨d⁻¹, inv_pos.2 hd, hi⟩
  have hHderiv : ∀ t ∈ Ioi (0 : ℝ), ∃ d > 0, HasDerivAt H d t := fun t ht => by
    obtain ⟨d, hd, hqd⟩ := hderiv t ht
    have h1 : HasDerivAt (fun r : ℝ => s.sign * r) s.sign t := by
      simpa using (hasDerivAt_id t).const_mul s.sign
    have h2 : HasDerivAt (fun r : ℝ => q.realInv (s.sign * r)) (d * s.sign) t := hqd.comp t h1
    have h3 : HasDerivAt H (s.sign * (d * s.sign)) t := h2.const_mul s.sign
    refine ⟨d, hd, ?_⟩
    have heq : s.sign * (d * s.sign) = d := by
      rw [mul_comm d s.sign, ← mul_assoc, Side.sign_sq, one_mul]
    rwa [heq] at h3
  have hmono : StrictMonoOn H (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht => let ⟨_, _, hd⟩ := hHderiv t ht; hd.continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Ioi] at ht; obtain ⟨d, hd, hHd⟩ := hHderiv t ht; rwa [hHd.deriv])
  exact ⟨hHpos, hmono, hderiv⟩

theorem exchange_invol (z : Sph) : exchange (exchange z) = z := by
  induction z using OnePoint.rec with
  | infty =>
    show exchange (exchange pole) = pole
    rw [N17_2Ends.exchange_pole, N17_2Ends.exchange_pt_zero]
  | coe w =>
    by_cases hw : w = 0
    · subst hw; show exchange (exchange (pt 0)) = pt 0
      rw [N17_2Ends.exchange_pt_zero, N17_2Ends.exchange_pole]
    · show exchange (exchange (pt w)) = pt w
      rw [N6_3.exchange_pt hw, N6_3.exchange_pt (neg_ne_zero.2 (inv_ne_zero hw))]
      simp

theorem exchange_mem_closure_half {z : Sph} (hz : z ∈ closure half) :
    exchange z ∈ closure half := by
  have h1 : MapsTo exchange half half := fun _ hu => N17_2Raw.mapsTo_exchange_half hu
  exact h1.closure N17_2Rev.continuous_exchange hz

theorem exchange_physicalRay_eq_opp (s : Side) :
    exchange '' s.physicalRay = s.opp.physicalRay := by
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
    refine ⟨-x⁻¹, ?_, ?_⟩
    · show 0 < s.opp.sign * (-x⁻¹)
      have hx' : 0 < s.sign * x := hx
      rw [Side.opp_sign]
      have h1 : 0 < (s.sign * x)⁻¹ := inv_pos.2 hx'
      have h2 : (-s.sign) * (-x⁻¹) = (s.sign * x)⁻¹ := by
        cases s <;> simp [Side.sign] <;> field_simp [hx0]
      linarith
    · unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast hx0)]; push_cast; rfl
  · rintro ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hy
    refine ⟨realPt (-y⁻¹), ⟨-y⁻¹, ?_, rfl⟩, ?_⟩
    · show 0 < s.sign * (-y⁻¹)
      have hy' : 0 < s.opp.sign * y := hy
      rw [Side.opp_sign] at hy'
      have h1 : 0 < (-s.sign * y)⁻¹ := inv_pos.2 hy'
      have h2 : s.sign * (-y⁻¹) = (-s.sign * y)⁻¹ := by
        cases s <;> simp [Side.sign] <;> field_simp [hy0]
      linarith
    · unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast neg_ne_zero.2 (inv_ne_zero hy0))]; simp

/-! ### 4. `bufferedWalks_eq_of_spec` (S08-free ChartChoice subset) -/

def IncSpec (c : Curve) (x : ℝ) (p : Pocket) : Prop :=
  p.ofChord c ∧ realPt x ∈ p.base ∧ p.chart (realPt p.side.sign) = realPt x ∧
    (∀ z ∉ closure half, p.chart z = pole) ∧ ∀ z ∉ IGBlueprint.H, p.arg z = 0

theorem incident_spec {c : Curve} {x : ℝ} (h : ∃ p, IncSpec c x p) : IncSpec c x (incident c x) :=
  Classical.epsilon_spec h

private theorem realPt_injective : Function.Injective realPt := fun _ _ h =>
  Complex.ofReal_injective (OnePoint.coe_injective h)

private theorem inc_sign_mul_pos {c : Curve} {x : ℝ} {p : Pocket} (hp : IncSpec c x p) :
    0 < p.side.sign * x := by
  obtain ⟨t, ht, he⟩ := hp.1.2.2.2.2.2.1 hp.2.1
  rw [← realPt_injective he]; exact ht

private theorem inc_side_eq {c : Curve} {x : ℝ} {p q : Pocket} (hp : IncSpec c x p) (hq : IncSpec c x q) :
    p.side = q.side := by
  have h1 := inc_sign_mul_pos hp
  have h2 := inc_sign_mul_pos hq
  cases hs : p.side <;> cases ht : q.side <;> rw [hs] at h1 <;> rw [ht] at h2 <;>
    simp only [Side.sign] at h1 h2 <;> first | rfl | linarith

private theorem comp_eq {A U V : Set ℂ} (hU : IsComp A U) (hV : IsComp A V) {w : ℂ}
    (hwU : w ∈ U) (hwV : w ∈ V) : U = V := by
  obtain ⟨a, _, rfl⟩ := hU; obtain ⟨b, _, rfl⟩ := hV
  rw [connectedComponentIn_eq hwU, connectedComponentIn_eq hwV]

private theorem halfDisk_subset {c : Curve} {x : ℝ} {p : Pocket} (hp : IncSpec c x p) :
    ∃ ε > 0, ball (x : ℂ) ε ∩ QuantumZipper.H ⊆ points p.dom := by
  obtain ⟨hoc, hxb, hxc, _, _⟩ := hp
  have hcomp := hoc.2.2.2.1
  have hsc := hoc.2.2.2.2.1
  have hx : (x : ℂ) ∉ c.finiteTrace := fun h => hoc.2.2.2.2.2.2.1.le_bot ⟨hxb, h⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((N9_8.isClosed_trace c).preimage OnePoint.continuous_coe).isOpen_compl _ hx
  refine ⟨ε, hε, ?_⟩
  have hcl : realPt x ∈ closure (onSphere p.dom) := by
    rw [← hxc]; exact chart_mem_closure hsc (N9_8.realPt_mem_closure_half _)
  have hopen : IsOpen (pt '' ball (x : ℂ) ε) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨_, ⟨w, hw, rfl⟩, ⟨w', hw', hww'⟩⟩ :=
    mem_closure_iff.1 hcl _ hopen ⟨x, mem_ball_self hε, rfl⟩
  have hw'w : w' = w := OnePoint.coe_injective hww'
  subst hw'w
  obtain ⟨z0, hz0, hz0e⟩ := hcomp
  have hsub : points p.dom ⊆ QuantumZipper.H \ c.finiteTrace := by
    rw [hz0e]; exact connectedComponentIn_subset _ _
  have hwH : w' ∈ QuantumZipper.H := (hsub hw').1
  have hconv : Convex ℝ (ball (x : ℂ) ε ∩ QuantumZipper.H) :=
    (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hV : ball (x : ℂ) ε ∩ QuantumZipper.H ⊆ QuantumZipper.H \ c.finiteTrace :=
    fun z hz => ⟨hz.2, hball hz.1⟩
  have h1 := hconv.isPreconnected.subset_connectedComponentIn ⟨hw, hwH⟩ hV
  have hw0 : w' ∈ connectedComponentIn (QuantumZipper.H \ c.finiteTrace) z0 := hz0e ▸ hw'
  rw [hz0e]
  change ball (x : ℂ) ε ∩ QuantumZipper.H ⊆ connectedComponentIn (QuantumZipper.H \ c.finiteTrace) z0
  rw [connectedComponentIn_eq hw0]
  exact h1

private theorem inc_dom_eq {c : Curve} {x : ℝ} {p q : Pocket} (hp : IncSpec c x p) (hq : IncSpec c x q) :
    points p.dom = points q.dom := by
  obtain ⟨ε, hε, hsub⟩ := halfDisk_subset hp
  obtain ⟨δ, hδ, hsubq⟩ := halfDisk_subset hq
  have hm : 0 < min ε δ := lt_min hε hδ
  set w2 : ℂ := (x : ℂ) + ((min ε δ / 2 : ℝ) : ℂ) * Complex.I with hw2
  have hw2H : w2 ∈ QuantumZipper.H := by
    show 0 < w2.im; simp [hw2, half_pos hm]
  have hd2 : dist w2 (x : ℂ) = min ε δ / 2 := by
    rw [hw2, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h2p : w2 ∈ points p.dom := hsub ⟨by rw [mem_ball, hd2]; linarith [min_le_left ε δ], hw2H⟩
  have h2q : w2 ∈ points q.dom := hsubq ⟨by rw [mem_ball, hd2]; linarith [min_le_right ε δ], hw2H⟩
  exact comp_eq hp.1.2.2.2.1 hq.1.2.2.2.1 h2p h2q

private theorem zero_mem_closure_ray (s : Side) : pt 0 ∈ closure s.physicalRay := by
  have ht : Tendsto (fun n : ℕ => s.sign / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat s.sign).comp (tendsto_add_atTop_nat 1)
      |>.congr fun n => by simp
  have h2 : Tendsto (fun n : ℕ => realPt (s.sign / ((n : ℝ) + 1))) atTop (𝓝 (pt 0)) := by
    have := (continuous_realPt.tendsto 0).comp ht
    rwa [show realPt 0 = pt 0 by simp [realPt]] at this
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < s.sign * (s.sign / ((n : ℝ) + 1)); rw [mul_div_assoc', sign_mul_self]; positivity

private theorem pole_mem_closure_ray (s : Side) : pole ∈ closure s.physicalRay := by
  have hn : Tendsto (fun n : ℕ => ((s.sign * ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖((s.sign * ((n : ℝ) + 1) : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      cases s <;> simp [Side.sign] <;> positivity
    rw [this]; exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h1 := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
  refine mem_closure_of_tendsto (h1.comp hn) (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < s.sign * (s.sign * ((n : ℝ) + 1)); rw [← mul_assoc, sign_mul_self]; positivity

private theorem ends_of_ofChord {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (ho : c.openTrace ⊆ half) : p.first = 0 ∧ p.last = 1 := by
  have hsc := hp.2.2.2.2.1
  have hray : closure p.side.physicalRay ⊆ closure half := closure_minimal
    (by rintro _ ⟨t, _, rfl⟩; exact N9_8.realPt_mem_closure_half t) isClosed_closure
  have himg : p.chart '' closure p.side.physicalRay ⊆ closure p.side.physicalRay :=
    (hsc.1.1.2.mono hray).image_closure.trans (closure_mono hp.2.2.2.2.2.1)
  have hd : Disjoint half (closure p.side.physicalRay) :=
    Disjoint.closure_right (Set.disjoint_left.2 fun _ hz ⟨t, _, ht⟩ => by
      subst ht; have := N17_2Chart.mem_half.1 hz; simp at this) (OnePoint.isOpenMap_coe _ N1_1.isOpen_H)
  have he0 : p.chart (pt 0) ∉ half := fun h => hd.le_bot ⟨h, himg ⟨_, zero_mem_closure_ray _, rfl⟩⟩
  have he1 : p.chart pole ∉ half := fun h => hd.le_bot ⟨h, himg ⟨_, pole_mem_closure_ray _, rfl⟩⟩
  obtain ⟨h0, h01, h1, _, _, _⟩ := hp
  rw [hsc.1.2.1] at he0; rw [hsc.1.2.2] at he1
  exact ⟨by by_contra hne; exact he0 (ho ⟨p.first, ⟨lt_of_le_of_ne h0 (Ne.symm hne), lt_of_lt_of_le h01 h1⟩, rfl⟩),
    by by_contra hne; exact he1 (ho ⟨p.last, ⟨lt_of_le_of_lt h0 h01, lt_of_le_of_ne h1 hne⟩, rfl⟩)⟩

theorem chart_eq_of_spec {c : Curve} {x : ℝ} {p q : Pocket} (ho : c.openTrace ⊆ half)
    (hp : IncSpec c x p) (hq : IncSpec c x q) : p.chart = q.chart := by
  obtain ⟨hp0, hp1⟩ := ends_of_ofChord hp.1 ho
  obtain ⟨hq0, hq1⟩ := ends_of_ofChord hq.1 ho
  have hU : onSphere p.dom = onSphere q.dom := by unfold onSphere; rw [inc_dom_eq hp hq]
  have hsp : StripChart p.chart (onSphere q.dom) (c.run 0) (c.run 1) := by
    have h := hp.1.2.2.2.2.1; rwa [hp0, hp1, hU] at h
  have hsq : StripChart q.chart (onSphere q.dom) (c.run 0) (c.run 1) := by
    have h := hq.1.2.2.2.2.1; rwa [hq0, hq1] at h
  have hpole : pole ∉ onSphere q.dom := by rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
  obtain ⟨a, ha, hfg⟩ := N17_2Chart.stripChart_unique hpole hsp hsq
  have hside := inc_side_eq hp hq
  set σ := q.side.sign with hσ
  have hσm : realPt σ ∈ closure half := N9_8.realPt_mem_closure_half σ
  have h1 : q.chart (dilation a (realPt σ)) = q.chart (realPt σ) := by
    have e1 := hfg hσm
    have e2 := hp.2.2.1; rw [hside] at e2
    have e3 := hq.2.2.1; rw [← hσ] at e2 e3; rw [e1] at e2
    exact e2.trans e3.symm
  have hdm : dilation a (realPt σ) ∈ closure half := dil_closure ha hσm
  have h2 := hsq.2 hdm hσm h1
  have ha1 : a = 1 := by
    rw [N61_1.dilation_realPt] at h2
    have h5 : a * σ = σ := realPt_injective h2
    have : (a - 1) * σ = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sign_ne_zero _))
  subst ha1
  funext z
  by_cases hz : z ∈ closure half
  · rw [hfg hz]
    have hd1 : dilation 1 z = z := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe w => show pt ((1 : ℂ) * w) = pt w; simp
    exact congrArg q.chart hd1
  · rw [hp.2.2.2.1 z hz, hq.2.2.2.1 z hz]

theorem bufferedWalks_eq_of_spec (k : ℝ) (s : Side) (u : Wall) {M : Curve}
    (ho : M.openTrace ⊆ half) {q : Pocket} (hq : IncSpec M s.sign q) :
    bufferedWalks k s u M =
      (directWalkLaw k s (u.inSide q)).map fun ab => (ab.1.map q.chart, ab.2.map q.chart) := by
  have hinc := incident_spec ⟨q, hq⟩
  have hch : (incident M s.sign).chart = q.chart := chart_eq_of_spec ho hinc hq
  have hin : u.inSide (incident M s.sign) = u.inSide q := by
    unfold Wall.inSide Pocket.realInv
    rw [inc_side_eq hinc hq, hch]
  show (directWalkLaw k s (u.inSide (incident M s.sign))).map
      (fun ab => (ab.1.map (incident M s.sign).chart, ab.2.map (incident M s.sign).chart)) = _
  rw [hin, hch]

/-! ### 5. Borel pocket chart selector (`wallChartAt`), pocket field code, and pocket word -/

local instance : CompactSpace ↥(closure half) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace ↥IGBlueprint.H := N1_1.isOpen_H.locallyCompactSpace

abbrev BankDomain := ↥(closure half)
abbrev BankMap := C(BankDomain, Sph)
abbrev UpperMap := C(↥IGBlueprint.H, ℂ)
abbrev ChartData := RawCurve × BankMap × UpperMap

def upperVal (f : UpperMap) (z : ℂ) : ℂ := if h : z ∈ IGBlueprint.H then f ⟨z, h⟩ else 0
theorem upper_on (f : UpperMap) (z : ↥IGBlueprint.H) : upperVal f z = f z := dif_pos z.2

def upperPt (z : ↥IGBlueprint.H) : BankDomain := ⟨pt z, subset_closure (N6_6.pt_mem_half z.2)⟩
def wallPt (x : ℝ) : BankDomain := ⟨realPt x, N9_8.realPt_mem_closure_half x⟩

@[fun_prop] theorem continuous_upperPt : Continuous upperPt :=
  (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
@[fun_prop] theorem continuous_wallPt : Continuous wallPt :=
  N4_5ZE.continuous_realPt.subtype_mk _

def fillChart (f : BankMap) (z : Sph) : Sph :=
  if h : z ∈ closure half then f ⟨z, h⟩ else pole

theorem fill_at (f : BankMap) {z : Sph} (h : z ∈ closure half) :
    fillChart f z = f ⟨z, h⟩ := dif_pos h

theorem fill_cont (f : BankMap) : ContinuousOn (fillChart f) (closure half) := by
  rw [continuousOn_iff_continuous_restrict]
  exact f.continuous.congr fun z => (fill_at f z.2).symm

theorem fill_inj {f : BankMap} (hf : Function.Injective f) :
    InjOn (fillChart f) (closure half) := by
  intro x hx y hy e
  rw [fill_at f hx, fill_at f hy] at e
  exact congrArg Subtype.val (hf e)

private theorem all_open {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] {p : X → Y → Prop}
    (ho : IsOpen {z : X × Y | p z.1 z.2}) : MeasurableSet {x | ∀ y, p x y} := by
  have he : {x | ∀ y, p x y} = ⋂ n : ℕ, {x | ∀ y : compactCovering Y n, p x y} := by
    ext x; simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h _ y => h y, fun h y => let ⟨n, hy⟩ := exists_mem_compactCovering y; h n ⟨y, hy⟩⟩
  rw [he]
  refine MeasurableSet.iInter fun n => ?_
  let K := compactCovering Y n
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_compactCovering _ _)
  have hK : IsOpen {z : X × K | p z.1 z.2} :=
    ho.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hm := (isClosedMap_fst_of_compactSpace _ hK.isClosed_compl).isOpen_compl.measurableSet
  convert hm using 1; ext x; simp [Set.mem_image, K]

private theorem all_closed {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {p : X → Y → Prop}
    (hc : ∀ y, IsClosed {x | p x y}) : MeasurableSet {x | ∀ y, p x y} := by
  rw [show {x | ∀ y, p x y} = ⋂ y, {x | p x y} by ext; simp]
  exact (isClosed_iInter hc).measurableSet

private theorem closed_hits {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [T2Space Z] {f : X → Y → Z} {g : X → Z}
    (hf : Continuous (fun a : X × Y => f a.1 a.2)) (hg : Continuous g) :
    IsClosed {x | g x ∈ range (f x)} := by
  have h := isClosedMap_fst_of_compactSpace _ (isClosed_eq hf (hg.comp continuous_fst))
  convert h using 1; ext x; simp [mem_range, mem_image]

private theorem analytic_closed : IsClosed {f : UpperMap | DifferentiableOn ℂ (upperVal f) IGBlueprint.H} := by
  apply isClosed_of_closure_subset
  intro f h
  let S := {g : UpperMap | DifferentiableOn ℂ (upperVal g) IGBlueprint.H}
  haveI : (𝓝[S] f).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h
  have ht : TendstoLocallyUniformlyOn upperVal (upperVal f) (𝓝[S] f) IGBlueprint.H := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    simp only [Function.comp_def, upper_on]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      (show Tendsto id (𝓝[S] f) (𝓝 f) from tendsto_id.mono_left nhdsWithin_le_nhds)
  exact ht.differentiableOn eventually_mem_nhdsWithin N1_1.isOpen_H

private theorem bankMap_injective : MeasurableSet {f : BankMap | Function.Injective f} := by
  let W := {p : BankDomain × BankDomain | p.1 ≠ p.2}
  have ho : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  letI : LocallyCompactSpace W := ho.locallyCompactSpace
  have he : {f : BankMap | Function.Injective f} = {f : BankMap | ∀ p : W, f p.val.1 ≠ f p.val.2} := by
    ext f
    exact ⟨fun h p => h.ne p.2, fun h x y e => Classical.byContradiction fun hne => h ⟨(x, y), hne⟩ e⟩
  rw [he]
  exact all_open (isOpen_ne_fun (by fun_prop) (by fun_prop))

private theorem ray_open (s : Side) : IsOpen s.ray :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

def chartDataAt (s : Side) (x : ℝ) : Set ChartData :=
  {w | Function.Injective w.2.1 ∧
    DifferentiableOn ℂ (upperVal w.2.2) IGBlueprint.H ∧
    (∀ z : ↥IGBlueprint.H, w.2.1 (upperPt z) = pt (w.2.2 z)) ∧
    (∀ z : ↥IGBlueprint.H, w.2.1 (upperPt z) ∈ half) ∧
    (∀ z : ↥IGBlueprint.H, w.2.1 (upperPt z) ∉ range w.1) ∧
    (∀ t : s.ray, w.2.1 (wallPt t) ∉ half) ∧
    (∀ t : s.ray, w.2.1 (wallPt t) ∉ range w.1) ∧
    (∀ t : s.opp.ray, w.2.1 (wallPt t) ∈ range w.1) ∧
    w.2.1 (wallPt 0) ∈ range w.1 ∧
    w.2.1 ⟨pole, N17_2Chart.pole_mem⟩ ∈ range w.1 ∧
    w.2.1 (wallPt s.sign) = realPt x}

theorem chartDataAt_borel (s : Side) (x : ℝ) : MeasurableSet (chartDataAt s x) := by
  letI : LocallyCompactSpace s.ray := (ray_open s).locallyCompactSpace
  letI : LocallyCompactSpace s.opp.ray := (ray_open s.opp).locallyCompactSpace
  unfold chartDataAt
  simp only [setOf_and]
  refine (bankMap_injective.preimage measurable_snd.fst).inter
    ((analytic_closed.measurableSet.preimage measurable_snd.snd).inter
      ((all_closed ?_).inter ((all_open ?_).inter ((all_open ?_).inter
        ((all_closed ?_).inter ((all_open ?_).inter ((all_closed ?_).inter
          ((closed_hits ?_ ?_).measurableSet.inter ((closed_hits ?_ ?_).measurableSet.inter
            (isClosed_eq (by fun_prop) continuous_const).measurableSet)))))))))
  · intro z; exact isClosed_eq (by fun_prop) (OnePoint.continuous_coe.comp (by fun_prop))
  · exact N1_1.isOpen_half.preimage (by fun_prop)
  · exact (closed_hits (f := fun w : ChartData × ↥IGBlueprint.H => w.1.1)
      (g := fun w => w.1.2.1 (upperPt w.2)) (by fun_prop) (by fun_prop)).isOpen_compl
  · intro t
    exact (N1_1.isOpen_half.preimage (by fun_prop : Continuous
      fun w : ChartData => w.2.1 (wallPt t))).isClosed_compl
  · exact (closed_hits (f := fun w : ChartData × s.ray => w.1.1)
      (g := fun w => w.1.2.1 (wallPt w.2)) (by fun_prop) (by fun_prop)).isOpen_compl
  · intro t
    exact closed_hits (f := fun w : ChartData => w.1) (g := fun w => w.2.1 (wallPt t))
      (by fun_prop) (by fun_prop)
  all_goals fun_prop

structure FitAt (c : Curve) (s : Side) (x : ℝ) (f : SphereMap) : Prop where
  ext : Extended f half (f '' half)
  inj : InjOn f (closure half)
  inside : f '' half ⊆ half \ c.trace
  shore : ∀ t ∈ s.ray, f (realPt t) ∉ half ∧ f (realPt t) ∉ c.trace
  opposite : ∀ t ∈ s.opp.ray, f (realPt t) ∈ c.trace
  entry : f (realPt 0) ∈ c.trace
  exit : f pole ∈ c.trace
  mark : f (realPt s.sign) = realPt x

theorem FitAt.rel_closed {c : Curve} {s : Side} {x : ℝ} {f : SphereMap} (h : FitAt c s x f) :
    closure (f '' half) ∩ (half \ c.trace) ⊆ f '' half := by
  have hc : closure (f '' half) ⊆ f '' closure half :=
    closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn h.ext.2).isClosed
  rintro y ⟨hy, hw, hn⟩
  obtain ⟨z, hz, rfl⟩ := hc hy
  by_cases hm : z ∈ half
  · exact ⟨z, hm, rfl⟩
  by_cases hp : z = pole
  · exact (hn (hp.symm ▸ h.exit)).elim
  obtain ⟨t, rfl⟩ := N4_5B.frontier_real ⟨hz, hm⟩ hp
  by_cases ht : t = 0
  · subst t; exact (hn h.entry).elim
  rcases N4_5H.ray_cases s ht with h' | h'
  · exact ((h.shore t h').1 hw).elim
  · exact (hn (h.opposite t h')).elim

theorem FitAt.unique {c : Curve} {s : Side} {x : ℝ} {f g : SphereMap}
    (h : FitAt c s x f) (k : FitAt c s x g) : EqOn f g (closure half) := by
  have hs : s.sign ∈ s.ray := by change 0 < s.sign * s.sign; rw [N6_6.sign_mul_self]; norm_num
  have hn := (h.shore _ hs).2
  rw [h.mark] at hn
  have hb {F : SphereMap} (a : FitAt c s x F) : realPt x ∈ closure (F '' half) := by
    have h' := a.ext.2.image_closure (mem_image_of_mem F (N9_8.realPt_mem_closure_half s.sign))
    rwa [a.mark] at h'
  have e := region_at h.ext.1.2.1 k.ext.1.2.1 h.inside k.inside h.rel_closed k.rel_closed
    hn (hb h) (hb k)
  have hg := k.ext
  rw [← e] at hg
  have ho (t : ℝ) (ht : s.sign * t < 0) : t ∈ s.opp.ray := by
    change 0 < s.opp.sign * t; rw [N6_6.opp_sign, neg_mul]; exact neg_pos.2 ht
  refine N6_6.eqOn_of_signs (T := c.trace) (N6_6.sign_mul_self s) h.ext hg k.inj
    (fun _ hu hp => N17_2Comp.pole_not_mem_half (hp ▸ (h.inside hu).1))
    (fun t ht => (h.shore t ht).2) (fun t ht => h.opposite t (ho t ht))
    (fun t ht => (k.shore t ht).2) (fun t ht => k.opposite t (ho t ht)) ?_
    (h.mark.trans k.mark.symm)
  simpa [realPt] using k.entry

private theorem open_upper_image {u : ℂ → ℂ} (hd : DifferentiableOn ℂ u IGBlueprint.H)
    (hi : InjOn u IGBlueprint.H) : IsOpen (u '' IGBlueprint.H) := by
  have hH : IsPreconnected IGBlueprint.H := (convex_halfSpace_im_gt 0).isPreconnected
  rcases (hd.analyticOnNhd N1_1.isOpen_H).is_constant_or_isOpen hH with ⟨w, hw⟩ | ho
  · have h₁ : Complex.I ∈ IGBlueprint.H := by change 0 < Complex.I.im; simp
    have h₂ : 2 * Complex.I ∈ IGBlueprint.H := by change 0 < (2 * Complex.I).im; simp
    have he := congrArg Complex.im (hi h₁ h₂ ((hw _ h₁).trans (hw _ h₂).symm))
    norm_num at he
  · exact ho _ Subset.rfl N1_1.isOpen_H

private theorem ext_of_upper {f : SphereMap} {u : ℂ → ℂ} (hd : DifferentiableOn ℂ u IGBlueprint.H)
    (he : ∀ z ∈ IGBlueprint.H, f (pt z) = pt (u z))
    (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) :
    Extended f half (f '' half) := by
  have hI : InjOn u IGBlueprint.H := fun z hz w hw e =>
    OnePoint.coe_injective (hi (subset_closure (N6_6.pt_mem_half hz))
      (subset_closure (N6_6.pt_mem_half hw)) (show f (pt z) = f (pt w) by rw [he _ hz, he _ hw, e]))
  have hO : IsOpen (f '' half) := by
    have h : f '' half = pt '' (u '' IGBlueprint.H) := by
      unfold half; rw [image_image, image_image]; exact image_congr he
    rw [h]; exact OnePoint.isOpenMap_coe _ (open_upper_image hd hI)
  have hR := N1_2.isRegion_half
  have hfc := hc.mono (show half ⊆ closure half from subset_closure)
  refine ⟨⟨hR, ⟨hO, hR.2.image f hfc⟩, ⟨mapsTo_image _ _, hi.mono subset_closure,
    surjOn_image _ _⟩, hfc, ?_⟩, hc⟩
  intro z hz _
  have hz' : z ∈ IGBlueprint.H := N6_6.mem_of_pt_mem_half hz
  refine (hd.differentiableAt (N1_1.isOpen_H.mem_nhds hz')).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hz'] with w hw
  change value (f (pt w)) = u w; rw [he _ hw]; rfl

theorem datum_fit_at {s : Side} {x : ℝ} {w : ChartData} (h : w ∈ chartDataAt s x) :
    FitAt (Curve.ofRaw w.1) s x (fillChart w.2.1) := by
  obtain ⟨hi, hd, he, hm, hc, hs, hn, ho, h₀, h₁, hσ⟩ := h
  have h' := fill_inj hi
  have e : ∀ z ∈ IGBlueprint.H, fillChart w.2.1 (pt z) = pt (upperVal w.2.2 z) := by
    intro z hz
    rw [fill_at _ (subset_closure (N6_6.pt_mem_half hz)), upperVal, dif_pos hz]
    exact he ⟨z, hz⟩
  refine ⟨ext_of_upper hd e (fill_cont _) h', h', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [N19_2.trace_ofRaw, fill_at _ (subset_closure (N6_6.pt_mem_half hz))]
    exact ⟨hm ⟨z, hz⟩, hc ⟨z, hz⟩⟩
  · intro t ht
    rw [N19_2.trace_ofRaw, fill_at _ (N9_8.realPt_mem_closure_half t)]
    exact ⟨hs ⟨t, ht⟩, hn ⟨t, ht⟩⟩
  · intro t ht
    rw [N19_2.trace_ofRaw, fill_at _ (N9_8.realPt_mem_closure_half t)]
    exact ho ⟨t, ht⟩
  · rw [N19_2.trace_ofRaw, fill_at _ (N9_8.realPt_mem_closure_half 0)]; exact h₀
  · rw [N19_2.trace_ofRaw, fill_at _ N17_2Chart.pole_mem]; exact h₁
  · rw [fill_at _ (N9_8.realPt_mem_closure_half s.sign)]; exact hσ

theorem select_data_at (s : Side) (x : ℝ) :
    ∃ g : Curve → BankMap, Measurable g ∧ ∀ w ∈ chartDataAt s x, w.2.1 = g (Curve.ofRaw w.1) := by
  let ψ := fun c : Curve => Classical.epsilon (fun F : BankMap => FitAt c s x (fillChart F))
  apply AeFactor.exists_factor (ψ := ψ)
    (CurveBorel.continuous_ofRaw.measurable.comp measurable_fst) measurable_snd.fst
    (chartDataAt_borel s x)
  intro w hw
  have hf := datum_fit_at hw
  have hk : FitAt (Curve.ofRaw w.1) s x (fillChart (ψ (Curve.ofRaw w.1))) :=
    Classical.epsilon_spec (p := fun F : BankMap => FitAt (Curve.ofRaw w.1) s x (fillChart F)) ⟨w.2.1, hf⟩
  exact ContinuousMap.ext fun z => (fill_at _ z.2).symm.trans ((hf.unique hk z.2).trans (fill_at _ z.2))

def wallChartAt (s : Side) (x : ℝ) : Curve → BankMap := (select_data_at s x).choose

theorem measurable_wallChartAt (s : Side) (x : ℝ) : Measurable (wallChartAt s x) :=
  (select_data_at s x).choose_spec.1

theorem wallChartAt_and_fit {c : Curve} {p : Pocket} {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hp : N9_8.ispec c x p) :
    EqOn (fillChart (wallChartAt s x c)) p.chart (closure half) ∧ FitAt c s x p.chart := by
  have hs : p.side = s := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) hx
  have hc := hp.1.2.2.2.2.1.1.1.2
  let f : BankMap := ⟨_, continuousOn_iff_continuous_restrict.1 hc⟩
  have he (z : ↥IGBlueprint.H) : f (upperPt z) = pt (localCoord p.chart z) :=
    N17_2Chart.chart_pt (fun a => N17_2Comp.pole_not_mem_half (dom_in hp.1 a).1) hp.1.2.2.2.2.1 z.2
  have hd : DifferentiableOn ℂ (localCoord p.chart) IGBlueprint.H :=
    (N17_2Chart.conformal (fun a => N17_2Comp.pole_not_mem_half (dom_in hp.1 a).1) hp.1.2.2.2.2.1).1
  let u : UpperMap := ⟨_, continuousOn_iff_continuous_restrict.1 hd.continuousOn⟩
  have hraw : range c.rep = c.trace := (N7_1C.trace_eq_range c).symm
  have hi (z : ↥IGBlueprint.H) : f (upperPt z) ∈ half \ c.trace := dom_in hp.1
    (hp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo (N6_6.pt_mem_half z.2))
  have hb (t : s.ray) : f (wallPt t) ∈ p.base :=
    ⟨_, ⟨(t : ℝ), show t.val ∈ p.side.ray by rw [hs]; exact t.2, rfl⟩, rfl⟩
  have h : (c.rep, f, u) ∈ chartDataAt s x := by
    change Function.Injective f ∧ DifferentiableOn ℂ (upperVal u) IGBlueprint.H ∧ _
    refine ⟨fun x y h => Subtype.ext (hp.1.2.2.2.2.1.2 x.2 y.2 h),
      hd.congr (fun z hz => dif_pos hz), he, fun z => (hi z).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z; change f (upperPt z) ∉ range c.rep; rw [hraw]; exact (hi z).2
    · intro t; exact fun hx => Set.disjoint_left.1 (base_off hp.1) (hb t) hx
    · intro t; change f (wallPt t) ∉ range c.rep; rw [hraw]; exact Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 (hb t)
    · intro t; change p.chart (realPt t) ∈ range c.rep; rw [hraw]
      apply opp_mem hp.1
      have hxt : 0 < s.opp.sign * t.val := t.2
      rw [hs]; exact hxt
    · change p.chart (realPt 0) ∈ range c.rep
      rw [hraw, show realPt 0 = pt 0 by simp [realPt], hp.1.2.2.2.2.1.1.2.1]
      exact N9_8.run_mem_trace _ _
    · change p.chart pole ∈ range c.rep
      rw [hraw, hp.1.2.2.2.2.1.1.2.2]; exact N9_8.run_mem_trace _ _
    · have e := hp.2.2.1; rw [hs] at e; exact e
  have hsel : f = wallChartAt s x (Curve.ofRaw c.rep) := (select_data_at s x).choose_spec.2 _ h
  rw [N17_2Chart.ofRaw_rep] at hsel
  rw [← hsel]
  refine ⟨fun _ hz => fill_at f hz, ?_⟩
  have a := datum_fit_at h
  have b : fillChart f = p.chart := by
    funext z
    by_cases hz : z ∈ closure half
    · exact fill_at f hz
    · rw [fillChart, dif_neg hz, hp.2.2.2.1 _ hz]
  rw [N17_2Chart.ofRaw_rep, b] at a
  exact a

theorem wallChartAt_spec {c : Curve} {p : Pocket} {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hp : N9_8.ispec c x p) :
    EqOn (fillChart (wallChartAt s x c)) p.chart (closure half) :=
  (wallChartAt_and_fit hx hp).1

def atRealMeas (s : Side) (x u : ℝ) (c : Curve) : ℝ :=
  (value (wallChartAt s x c (wallPt u))).re

theorem measurable_atRealMeas (s : Side) (x u : ℝ) : Measurable (atRealMeas s x u) :=
  Complex.continuous_re.measurable.comp (N1_1.measurable_value.comp
    ((ContinuousMap.measurable_eval (wallPt u)).comp (measurable_wallChartAt s x)))

theorem atRealMeas_eq_atReal {c : Curve} {s : Side} {x u : ℝ} {p : Pocket}
    (hx : x ∈ s.ray) (hp : N9_8.ispec c x p) :
    atRealMeas s x u c = p.atReal u := by
  unfold atRealMeas Pocket.atReal
  have h := wallChartAt_spec hx hp (wallPt u).2
  rw [fill_at _ (wallPt u).2] at h
  rw [h]; rfl

theorem measurable_fillChart_joint : Measurable fun p : BankMap × Sph => fillChart p.1 p.2 := by
  let g (z : Sph) : BankDomain := if hz : z ∈ closure half then ⟨z, hz⟩ else ⟨pole, N17_2Chart.pole_mem⟩
  have hg : Measurable g := by
    have he : (fun z => (g z : Sph)) = fun z => if z ∈ closure half then z else pole := by
      funext z; by_cases hz : z ∈ closure half <;> simp [g, hz]
    exact (by rw [he]; exact Measurable.ite isClosed_closure.measurableSet measurable_id measurable_const :
      Measurable (fun z => (g z : Sph))).subtype_mk
  have he : (fun p : BankMap × Sph => fillChart p.1 p.2) =
      fun p => if p.2 ∈ closure half then p.1 (g p.2) else pole := by
    funext p; by_cases hz : p.2 ∈ closure half <;> simp [fillChart, g, hz]
  rw [he]
  exact Measurable.ite (measurable_snd isClosed_closure.measurableSet)
    (continuous_eval.measurable.comp (measurable_fst.prodMk (hg.comp measurable_snd))) measurable_const

theorem measurable_bankLocalCoord : Measurable fun p : BankMap × ℂ => localCoord (fillChart p.1) p.2 :=
  N1_1.measurable_value.comp (measurable_fillChart_joint.comp
    (measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd)))

private theorem lift_difference_constant {f : ℂ → ℂ} {a b : ℂ → ℝ}
    (ha : Lift IGBlueprint.H f a) (hb : Lift IGBlueprint.H f b) :
    ∀ z ∈ IGBlueprint.H, ∀ u ∈ IGBlueprint.H, a z - b z = a u - b u := by
  have hc : ContinuousOn (fun z => a z - b z) IGBlueprint.H := ha.1.sub hb.1
  have hmaps : MapsTo (fun z => a z - b z) IGBlueprint.H N4_5.TT := by
    intro z hz
    obtain ⟨hne, hA⟩ := ha.2 z hz
    obtain ⟨_, hB⟩ := hb.2 z hz
    have he : cis (a z) = cis (b z) :=
      mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hne) (hA.symm.trans hB)
    unfold cis at he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hn
    simp [Complex.mul_im] at him
    have hdiff : a z - b z = (n : ℝ) * (2 * Real.pi) := by linarith
    change a z - b z ∈ N4_5.TT; rw [hdiff]; exact N4_5.mem_TT n
  exact fun z hz u hu => InteractingSLE.convex_H.isPreconnected.constant_of_mapsTo N4_5.isDiscrete_TT hc hmaps hz hu

private def verticalAt (x : ℝ) (n : ℕ) : ℂ := (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

private theorem verticalAt_mem (x : ℝ) (n : ℕ) : verticalAt x n ∈ IGBlueprint.H := by
  change 0 < (verticalAt x n).im
  unfold verticalAt
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero, one_div]
  exact inv_pos.2 (Nat.cast_add_one_pos n)

private theorem verticalAt_tendsto (x : ℝ) :
    Tendsto (verticalAt x) atTop (𝓝[IGBlueprint.H] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (verticalAt_mem x)⟩
  have ht : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const Complex.I
  convert hc.const_add (x : ℂ) using 1
  · funext n; rfl
  · simp

theorem exists_calibrated_arg (side : Side) :
    ∃ A : BankMap × ℂ → ℝ, Measurable A ∧
      ∀ (p : Pocket) (c : Curve) (f : BankMap), p.ofChord c → p.side = side →
        EqOn (fillChart f) p.chart (closure half) → EqOn (fun z => A (f, z)) p.arg IGBlueprint.H := by
  obtain ⟨θ, hθ, hθL⟩ := N4_6LiftCode.exists_physical_lift_code
    (F := fun f z => localCoord (fillChart f) z) measurable_bankLocalCoord
  let B (f : BankMap) := limUnder atTop fun n => θ (f, verticalAt side.sign n)
  have hBm : Measurable B := (StronglyMeasurable.limUnder fun n =>
    (hθ.comp (measurable_id.prodMk measurable_const) : Measurable fun f => θ (f, verticalAt side.sign n)).stronglyMeasurable).measurable
  let A (p : BankMap × ℂ) := θ p - B p.1
  refine ⟨A, hθ.sub (hBm.comp measurable_fst), ?_⟩
  intro p c f hp hs he
  have hF : EqOn (localCoord (fillChart f)) (localCoord p.chart) IGBlueprint.H := fun z hz =>
    congrArg value (he (N1_1.pt_mem_cl hz.le))
  obtain ⟨hd, hm, hi, _, ha⟩ := N4_5J.pocket_facts hp
  have hL := hθL f (hd.congr hF) (hi.congr hF.symm)
  have hL' : Lift IGBlueprint.H (localCoord p.chart) (fun z => θ (f, z)) := by
    refine ⟨hL.1, fun z hz => ?_⟩
    have he' := hF.deriv N1_1.isOpen_H hz
    rw [← he']; exact hL.2 z hz
  have hC := lift_difference_constant hL' hp.2.2.2.2.2.2.2.2.2.1
  have hI : Complex.I ∈ IGBlueprint.H := by change 0 < Complex.I.im; simp
  let a := θ (f, Complex.I) - p.arg Complex.I
  have hcal : p.side.sign ∈ p.side.ray := by
    change 0 < p.side.sign * p.side.sign; rw [N6_6.sign_mul_self]; norm_num
  have hpL := (hp.2.2.2.2.2.2.2.2.2.2 p.side.sign hcal).comp (verticalAt_tendsto p.side.sign)
  have ht : Tendsto (fun n => θ (f, verticalAt side.sign n)) atTop (𝓝 a) := by
    have h' : Tendsto (fun n => p.arg (verticalAt side.sign n) + a) atTop (𝓝 a) := by
      rw [hs] at hpL; simpa using hpL.add_const a
    refine h'.congr fun n => ?_
    have he' := hC _ (verticalAt_mem side.sign n) _ hI
    change θ (f, verticalAt side.sign n) - p.arg (verticalAt side.sign n) = a at he'
    linarith
  have hB : B f = a := Tendsto.limUnder_eq ht
  intro z hz
  change θ (f, z) - B f = p.arg z; rw [hB]
  have he' := hC z hz _ hI
  change θ (f, z) - p.arg z = a at he'; linarith

theorem exists_pocket_field_code (k : ℝ) (side : Side) :
    ∃ E : BankMap × HField → HField, Measurable E ∧
      ∀ (p : Pocket) (c : Curve) (f : BankMap), p.ofChord c → p.side = side →
        EqOn (fillChart f) p.chart (closure half) → ∀ H, E (f, H) = p.inPocket k H := by
  let F (f : BankMap) := localCoord (fillChart f)
  obtain ⟨A, hAm, hAe⟩ := exists_calibrated_arg side
  letI : Nonempty BankDomain := ⟨⟨pole, N17_2Chart.pole_mem⟩⟩
  obtain ⟨J, hJm, hJe⟩ := N4_6CompactInverse.exists_measurable_compact_inverse (X := BankDomain) (Y := Sph)
  let Q (f : BankMap) (z : ℂ) := value (J (f, pt z))
  have hQm : Measurable fun p : BankMap × ℂ => Q p.1 p.2 :=
    N1_1.measurable_value.comp (measurable_subtype_coe.comp
      (hJm.comp (measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd))))
  let D (f : BankMap) : Set ℂ := {z | Q f z ∈ IGBlueprint.H ∧ F f (Q f z) = z}
  have hD (z : ℂ) : MeasurableSet {f | z ∈ D f} := by
    have hQ := hQm.comp (measurable_id.prodMk measurable_const : Measurable fun f : BankMap => (f, z))
    exact (hQ N1_1.isOpen_H.measurableSet).inter
      (measurableSet_eq_fun (measurable_bankLocalCoord.comp (measurable_id.prodMk hQ)) measurable_const)
  obtain ⟨E, hEm, hEe⟩ := N4_6FieldCode.exists_pullAdd_version (U := hWin) (V := hWin)
    (F := F) (G := Q) (D := D) (b := fun f z => -chi k * A (f, z))
    hD (fun z => hQm.comp (measurable_id.prodMk measurable_const)) (hAm.const_mul _)
  refine ⟨E, hEm, ?_⟩
  intro p c f hp hs he g
  have hF : EqOn (F f) (localCoord p.chart) IGBlueprint.H := fun z hz => congrArg value (he (N1_1.pt_mem_cl hz.le))
  have hf (z : BankDomain) : f z = p.chart z := (fill_at f z.2).symm.trans (he z.2)
  have hfi : Function.Injective f := fun x y h => Subtype.ext
    (hp.2.2.2.2.1.2 x.2 y.2 (by rw [← hf x, ← hf y]; exact h))
  obtain ⟨hd, hm, hi, _, ha⟩ := N4_5J.pocket_facts hp
  have hQ (z : ℂ) (hz : z ∈ IGBlueprint.H) : Q f (F f z) = z := by
    have hzK : pt z ∈ closure half := N1_1.pt_mem_cl hz.le
    have hpt := N17_2Chart.chart_pt (fun h => N17_2Comp.pole_not_mem_half (dom_in hp h).1)
      hp.2.2.2.2.1 hz
    have hval : f ⟨pt z, hzK⟩ = pt (F f z) := by rw [hf, hF hz]; exact hpt
    unfold Q; rw [← hval, hJe f hfi]; rfl
  have hD' : D f = F f '' IGBlueprint.H := by
    ext z
    exact ⟨fun hz => ⟨Q f z, hz.1, hz.2⟩, by rintro ⟨w, hw, rfl⟩; change Q f (F f w) ∈ _ ∧ _; rw [hQ w hw]; exact ⟨hw, rfl⟩⟩
  have hA := hAe p c f hp hs he
  rw [hEe f (hd.congr hF) (hi.congr hF.symm) (hm.congr hF.symm) ((ha.congr hA).const_mul _) hQ hD' g,
    N4_5J.inPocket_eq]
  exact N4_6FieldRead.pullAdd_congr_on g hF (fun z hz => congrArg (fun t : ℝ => -chi k * t) (hA hz))

private theorem radius_ordered {w : Word} (hw : w.ordered) (s : Side) :
    (w.atSide s).Pairwise (fun m n => |m.1| ≤ |n.1|) := by
  cases s
  · rw [List.pairwise_iff_get]
    intro i j hij
    change |w.xL i| ≤ |w.xL j|
    rw [abs_of_nonpos (hw.2.1 i), abs_of_nonpos (hw.2.1 j)]
    exact neg_le_neg (hw.1 hij.le)
  · rw [List.pairwise_iff_get]
    intro i j hij
    change |w.xR i| ≤ |w.xR j|
    rw [abs_of_nonneg (hw.2.2.2 i), abs_of_nonneg (hw.2.2.2 j)]
    exact hw.2.2.1 hij.le

def bankRadius (s : Side) (f : BankMap) (r : ℝ) : ℝ :=
  |(localCoord (fillChart f) ((s.sign * r : ℝ) : ℂ)).re|

theorem measurable_bankRadius (s : Side) (r : ℝ) : Measurable fun f : BankMap => bankRadius s f r :=
  (Complex.continuous_re.measurable.comp (measurable_bankLocalCoord.comp
    (measurable_id.prodMk measurable_const))).abs

def bankWord (s : Side) (w : Word) (b : ℝ) (f : BankMap) : Word :=
  s.select ⟨N5_3.readMarks (bankRadius s f) (-1) w.left, [(0, b)]⟩
    ⟨[(0, b)], N5_3.readMarks (bankRadius s f) 1 w.right⟩

theorem measurable_bankWord (s : Side) (w : Word) (b : ℝ) : Measurable (bankWord s w b) := by
  apply measurable_comap_iff.2
  cases s
  · exact (N5_3.measurable_readMarks (measurable_bankRadius .left) (-1) w.left).prodMk measurable_const
  · exact measurable_const.prodMk (N5_3.measurable_readMarks (measurable_bankRadius .right) 1 w.right)

theorem bankWord_eq {s : Side} {f : BankMap} {p : Pocket} {c : Curve}
    (hp : p.ofChord c) (hs : p.side = s) (he : EqOn (fillChart f) p.chart (closure half))
    {w : Word} (hw : w.ordered) (b : ℝ) :
    bankWord s w b f = N5_3.pocketWord p w b := by
  have hR : bankRadius s f = N5_3.pocketRadius p := by
    funext r
    unfold bankRadius N5_3.pocketRadius localCoord Pocket.atReal
    rw [hs]
    change |(value (fillChart f (realPt (s.sign * r)))).re| = |(value (p.chart (realPt (s.sign * r)))).re|
    rw [he (N9_8.realPt_mem_closure_half _)]
  have hread := N5_3.sortedPullMarks_eq_ordered (N5_3.continuousOn_pocketRadius hp)
    (N5_3.strictMonoOn_pocketRadius hp (N5_3.pocket_atReal_strictMono hp)) (radius_ordered hw p.side)
  unfold bankWord N5_3.pocketWord
  rw [hR, ← hs, hread]
  cases hside : p.side
  · simp [hside, Side.select, Word.atSide, N5_3.readMarks_eq_pullMarks (N5_3.continuousOn_pocketRadius hp)
      (N5_3.strictMonoOn_pocketRadius hp (N5_3.pocket_atReal_strictMono hp)), neg_one_mul]
  · simp [hside, Side.select, Word.atSide, N5_3.readMarks_eq_pullMarks (N5_3.continuousOn_pocketRadius hp)
      (N5_3.strictMonoOn_pocketRadius hp (N5_3.pocket_atReal_strictMono hp)), one_mul, List.map_id_fun, List.map_id']

end IGBlueprint.Lib.N7_3Pocket
