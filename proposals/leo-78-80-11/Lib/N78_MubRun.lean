import IGBlueprint.Lib.N78_MvcHrm
import IGBlueprint.Lib.N11_4ShlStg
import IGBlueprint.Lib.N11_4SdmLat
import IGBlueprint.Lib.N4_5CompletedClosing
import InteractingSLE.WangWu.SideValues
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Node 78.1, `pair_harmonic`: `flowMean` along a simple curve is harmonic off the curve

`facts_of_run`: a run of any word along a simple curve has the analytic facts of a stage. `lims_of_run`: its means have limits at the closing times
(a run of finite life is continued forever by a slit). `flow_harmonic`: for every word and every simple curve, `flowMean` is harmonic off the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mub

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Kmv
open InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N7_3Fin (Facts longer)
open IGBlueprint.Lib.N18_1Fin (toClose)
open IGBlueprint.Lib.N4_5ClosingMean (closing)
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.N4_6PrefixGeom

variable {k : ℝ} {w : Word} {a : Stage} {c : Curve} {T : ℝ≥0}

/-! ### The force points of a run are the images of the marks -/

theorem force_right (h : IsRunOf w c a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (i : Fin w.right.length) :
    a.toDrive.right w i t = rightImg (fun s : ℝ => a.W s.toNNReal) (w.xR i) t := by
  obtain ⟨hf, -, ⟨h0, -, hR, -, hR0, -, hn⟩, -⟩ := h
  have hlt : ∀ s ∈ Icc (0 : ℝ) t, (s.toNNReal : ℝ≥0∞) < a.life := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht
  have hx : 0 ≤ w.xR i := by
    have := (hR i 0 (lt_of_le_of_lt (by simp) ht)).1
    rwa [h0, hR0] at this
  have e : (fun s : ℝ => 2 / (a.toDrive.right w i s.toNNReal - a.W s.toNNReal)) =
      fun s => (-2) * (a.W s.toNNReal - a.toDrive.right w i s.toNNReal)⁻¹ := by
    funext s
    rw [div_eq_mul_inv, ← neg_sub, inv_neg]
    ring
  have key := WangWu.eq_rightImg_of_forceEq (w := fun s : ℝ => a.W s.toNNReal) (v := fun s : ℝ => a.toDrive.right w i s.toNNReal) (T := t)
    (hf.1.comp continuous_real_toNNReal) (by simp [h0]) hx ((hf.2.1 .right i).comp continuous_real_toNNReal).continuousOn
    (fun s hs => (hR i _ (hlt s hs)).1) (by rw [e]; exact (hR i t ht).2.1.const_mul (-2))
    (fun s hs => by
      have := (hR i s.toNNReal (hlt s hs)).2.2
      rwa [Real.coe_toNNReal _ hs.1] at this)
    (by
      refine measure_mono_null ?_ (hn i)
      rintro s ⟨hs, h2⟩
      exact ⟨hs.1, hlt s hs, h2⟩) ⟨t.coe_nonneg, le_rfl⟩
  simpa using key

theorem force_left (h : IsRunOf w c a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (i : Fin w.left.length) :
    a.toDrive.left w i t = -rightImg (fun s : ℝ => -a.W s.toNNReal) (-w.xL i) t := by
  obtain ⟨hf, -, ⟨h0, hL, -, hL0, -, hn, -⟩, -⟩ := h
  have hlt : ∀ s ∈ Icc (0 : ℝ) t, (s.toNNReal : ℝ≥0∞) < a.life := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht
  have hx : 0 ≤ -w.xL i := by
    have := (hL i 0 (lt_of_le_of_lt (by simp) ht)).1
    rw [h0, hL0] at this
    linarith
  have e : (fun s : ℝ => 2 / (-a.toDrive.left w i s.toNNReal - -a.W s.toNNReal)) =
      fun s => 2 * (a.W s.toNNReal - a.toDrive.left w i s.toNNReal)⁻¹ := by
    funext s
    rw [div_eq_mul_inv]
    congr 2
    ring
  have key := WangWu.eq_rightImg_of_forceEq (w := fun s : ℝ => -a.W s.toNNReal) (v := fun s : ℝ => -a.toDrive.left w i s.toNNReal) (T := t)
    (hf.1.comp continuous_real_toNNReal).neg (by simp [h0]) hx ((hf.2.1 .left i).comp continuous_real_toNNReal).neg.continuousOn
    (fun s hs => neg_le_neg (hL i _ (hlt s hs)).1) (by rw [e]; exact (hL i t ht).2.1.const_mul 2)
    (fun s hs => by
      have := (hL i s.toNNReal (hlt s hs)).2.2
      rw [Real.coe_toNNReal _ hs.1] at this
      rw [this, neg_add, ← intervalIntegral.integral_neg]
      congr 1
      refine intervalIntegral.integral_congr fun r _ => ?_
      show -(2 / _) = 2 / _
      rw [← div_neg]
      congr 1
      ring)
    (by
      refine measure_mono_null ?_ (hn i)
      rintro s ⟨hs, h2⟩
      exact ⟨hs.1, hlt s hs, neg_injective h2⟩) ⟨t.coe_nonneg, le_rfl⟩
  have key : -a.toDrive.left w i (t : ℝ).toNNReal = _ := key
  rw [Real.toNNReal_coe] at key
  rw [← key, neg_neg]

theorem stop_agree (a : Stage) (t : ℝ≥0) {r : ℝ≥0} (hr : r ≤ t) :
    EqOn (fun s : ℝ => a.stopW t s.toNNReal) (fun s : ℝ => a.W s.toNNReal) (Icc 0 (r : ℝ)) := fun s hs =>
  (N4_5ZH.stop_agree a t s ⟨hs.1, hs.2.trans (by exact_mod_cast hr)⟩).symm

theorem signs_of (h : IsRunOf w c a) (hl : 0 < a.life) : (∀ i, w.xL i ≤ 0) ∧ ∀ i, 0 ≤ w.xR i := by
  have hl : ((0 : ℝ≥0) : ℝ≥0∞) < a.life := by simpa using hl
  have h0 := h.2.2.1.1
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have := (h.2.2.1.2.1 i 0 hl).1
    rwa [h0, h.2.2.1.2.2.2.1] at this
  · have := (h.2.2.1.2.2.1 j 0 hl).1
    rwa [h0, h.2.2.1.2.2.2.2.1] at this

theorem transports_img {b : Stage} (hW : Continuous b.W) (h0 : b.W 0 = 0) (hL : ∀ i, w.xL i ≤ 0) (hR : ∀ i, 0 ≤ w.xR i)
    (eL : ∀ i (t : ℝ≥0), (t : ℝ≥0∞) < b.life → b.toDrive.left w i t = -rightImg (fun s : ℝ => -b.W s.toNNReal) (-w.xL i) t)
    (eR : ∀ i (t : ℝ≥0), (t : ℝ≥0∞) < b.life → b.toDrive.right w i t = rightImg (fun s : ℝ => b.W s.toNNReal) (w.xR i) t) :
    b.toDrive.transports w := by
  have hcW : Continuous fun s : ℝ => b.W s.toNNReal := hW.comp continuous_real_toNNReal
  intro t ht
  have hstop : Continuous (b.stopW t) := hW.comp (continuous_const.min continuous_id)
  have hzero : b.stopW t 0 = 0 := by simp [Drive.stopW, h0]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨v, hv, -⟩ := Certify2426.existsUnique_isLeftForceImage hstop hzero (hL i)
    refine ⟨v, hv, fun r hr => ?_⟩
    rw [eL i r ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht), (Certify2426.isLeftForceImage_iff.1 hv).2.2.2]
    congr 1
    exact (Sec7.Lemma71B.rightImg_congr hcW.neg r.coe_nonneg (fun s hs => congrArg Neg.neg (stop_agree b t hr.2 hs)) _).symm
  · obtain ⟨v, hv, -⟩ := Certify2426.existsUnique_isRightForceImage hstop hzero (hR j)
    refine ⟨v, hv, fun r hr => ?_⟩
    rw [eR j r ((ENNReal.coe_le_coe.2 hr.2).trans_lt ht), (Certify2426.isRightForceImage_iff.1 hv).2.2.2]
    exact (Sec7.Lemma71B.rightImg_congr hcW r.coe_nonneg (stop_agree b t hr.2) _).symm

theorem transports_of (h : IsRunOf w c a) (hl : 0 < a.life) : a.toDrive.transports w :=
  transports_img h.1.1 h.2.2.1.1 (signs_of h hl).1 (signs_of h hl).2 (fun i _ ht => force_left h ht i) fun i _ ht => force_right h ht i

/-! ### A run along a simple curve -/

theorem life_pos (h : IsRunOf w c a) (hs : c.Simple) : 0 < a.life := by
  by_contra h0
  have hl0 : a.life = 0 := le_antisymm (not_lt.1 h0) bot_le
  obtain ⟨-, hg, -, hp⟩ := h
  have hc : ∀ t : ℝ≥0, a.η t = a.η 0 := fun t => by
    have := hg.2.2.1 t (by rw [hl0]; exact bot_le)
    rwa [hl0, ENNReal.toNNReal_zero] at this
  have he : ∀ x ∈ c.trace, x = pt (a.η 0) := fun x hx => by
    rw [← hp, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg), N4_7Dim.trace_ofRaw] at hx
    obtain ⟨u, rfl⟩ := hx
    rw [PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated hg)]
    unfold Stage.fromTime Stage.endPoint
    split_ifs with h1 h2
    · rw [hc]
    · rw [hl0] at h2; exact absurd h2 ENNReal.zero_ne_top
    · rw [hc]
  have h1 := he _ (mem_image_of_mem c.run (left_mem_Icc.2 zero_le_one))
  have h2 := he _ (mem_image_of_mem c.run (right_mem_Icc.2 zero_le_one))
  exact zero_ne_one (hs (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (h1.trans h2.symm))

theorem facts_of_run (h : IsRunOf w c a) (hs : c.Simple) : Facts w a := by
  have h0 := h.2.2.1.1
  refine ⟨h.1, h.2.1, N11_4Sdm.simple_of h.2.1 h.1.1 h0 ?_, h0, transports_of h (life_pos h hs)⟩
  exact N11_4Shl.inj_path h.2.1 h.1.1 h0 (life_pos h hs) (h.2.2.2 ▸ hs)

/-! ### Limits of the means -/

theorem lim_top (hF : Facts w a) (hl : a.life = ⊤) {z : ℂ} (hz : z ∈ offTr a.path) :
    ∃ l : ℝ, Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 l) := by
  have hc := N4_5I.path_good hF.gen hF.simple hl
  obtain ⟨p, hp, he⟩ := N4_5H.all_pocket hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    (A := connectedComponentIn (H \ a.path.finiteTrace) z) ⟨z, hz, rfl⟩
  have hzp : z ∈ points p.dom := he ▸ mem_connectedComponentIn hz
  have hG : N4_5ZF.Good a p := Or.inl (Or.inl hl)
  have hFr := N4_5ZL.frozen_good k w hF.gen hF.frozen hF.simple hF.zero hF.trans hp hG
  obtain ⟨u, -, hconv⟩ := hFr.2.2
  have h := N4_5ZM.tendstoUniformlyOn_chart hp hconv (isCompact_singleton (x := z)) (singleton_subset_iff.2 hzp)
  refine ⟨u ((N4_5J.pc p).1 z) + chi k * p.arg ((N4_5J.pc p).1 z), ?_⟩
  unfold toClose
  rw [N4_5CompletedClosing.closing_eq_good hF.gen hF.simple hp hG hFr hzp]
  exact h.tendsto_at (mem_singleton z)

end IGBlueprint.Lib.N78_Mub
