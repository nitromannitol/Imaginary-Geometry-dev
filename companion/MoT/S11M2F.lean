import LQGMetric.Papers.DFGPS.L2_1Cont
import MoT.S11M2D
import MoT.S11M2C

/-!
# 11.M2, part F: the forward slit as a reverse map, and equal lengths from the events at rational times (no probability)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (revMap revMapBdry revHull zeroMinus zeroPlus IsSimpleCurveHull)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

open Anc Sk11

variable {a : Stage} {y : ℝ} {V : ℝ → ℝ}

/-- What is used of the driver `V`: it is the driver of `a` read backwards from the last visit. -/
def Back (a : Stage) (V : ℝ → ℝ) : Prop := EqOn V (QuantumZipper.B2.vrev a.realDriver (lastVisit a)) (Icc 0 (lastVisit a))

theorem slit_rev (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hV : Back a V) : EqOn (slitMap a) (revMap V (lastVisit a)) H := fun z hz => by
  have hc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  rw [slitMap, QuantumZipper.B2.fwdMapInv_eq_revMap_vrev hc (by simpa [Drive.realDriver] using hW0) (NNReal.coe_nonneg _) hz, QuantumZipper.ReverseFlow.revMap_congr_drive z hV]

theorem slit_bdry (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hV : Back a V) (h : SlitGeom a y) (x : ℝ) :
    revMapBdry V (lastVisit a) x = bdry (slitMap a) x := by
  have h1 := (h.lim x).comp (vert x)
  refine Tendsto.limUnder_eq (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact slit_rev hW hW0 hV (pt2_mem hv)

theorem slit_hull (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hV : Back a V) (h : SlitGeom a y) :
    IsSimpleCurveHull (revHull V (lastVisit a)) := by
  have hT : (0 : ℝ) < (lastVisit a : ℝ) := by exact_mod_cast h.pos
  set T : ℝ := (lastVisit a : ℝ) with hTd
  have e1 : revHull V T = etaLine a '' Ioc 0 T := by
    have e2 : revMap V T '' H = H \ etaLine a '' Icc 0 T := by rw [← (slit_rev hW hW0 hV).image_eq]; exact h.bij.image_eq
    show H \ revMap V T '' H = _
    rw [e2, sdiff_sdiff_right_self]
    ext z
    constructor
    · rintro ⟨hz, s, hs, rfl⟩
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, hs.2⟩, rfl⟩
      rw [← h0, h.chord.1] at hz
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
    · rintro ⟨s, hs, rfl⟩
      exact ⟨h.chord.2.2.2.1 s hs.1, s, ⟨hs.1.le, hs.2⟩, rfl⟩
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ T * s := fun s hs => mul_nonneg hT.le hs.1
  refine ⟨fun s => etaLine a (T * s), h.chord.2.1.comp (by fun_prop) hm, fun s hs s' hs' e => ?_, ?_, fun s hs => ?_, ?_⟩
  · exact mul_left_cancel₀ hT.ne' (h.chord.2.2.1 (hm s hs) (hm s' hs') e)
  · simp only [mul_zero, h.chord.1, Complex.zero_im]
  · exact h.chord.2.2.2.1 _ (mul_pos hT hs.1)
  · rw [e1]
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s / T, ⟨div_pos hs.1 hT, (div_le_one hT).2 hs.2⟩, by simp only; rw [mul_div_cancel₀ _ hT.ne']⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨T * s, ⟨mul_pos hT hs.1, mul_le_of_le_one_right hT.le hs.2⟩, rfl⟩

/-- **Equal lengths for all pairs from the events at the rational times.** -/
theorem all_pairs (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hVc : Continuous V) (hV0 : V 0 = 0) (hV : Back a V) (h : SlitGeom a y)
    {ν : Measure ℝ} (h0 : ∀ x, ν {x} = 0) (hf : ∀ b c, ν (Icc b c) < ⊤)
    (hE : ∀ t : ℚ, 0 < t → (t : ℝ) < lastVisit a → Ev V t ν) {x x' : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) (hx' : 0 ≤ x')
    (e : bdry (slitMap a) x = bdry (slitMap a) x') : ν (Icc x 0) = ν (Icc 0 x') := by
  have hT : (0 : ℝ) < (lastVisit a : ℝ) := by exact_mod_cast h.pos
  have hK := slit_hull hW hW0 hV h
  have hb := slit_bdry hW hW0 hV h
  set T : ℝ := (lastVisit a : ℝ) with hTd
  obtain ⟨c1, c2⟩ := cont_len h0 hf
  have hsp := fun {t : ℝ} (ht : t ∈ Ioc 0 T) => S10.slit_points hVc hV0 hT hK ht
  have hzc := QuantumZipper.B5.continuousOn_zeroMinus_Icc hVc hV0 hT hK
  have hz0 := QuantumZipper.B5.zeroMinus_zero_time hVc hV0
  have hanti := (QuantumZipper.B5.strictAntiOn_zeroMinus hVc hV0 hT hK).antitoneOn
  have hzT : zeroMinus V T = -1 := by
    obtain ⟨p1, -, p3, -⟩ := hsp ⟨hT, le_rfl⟩
    exact left_root h p1.le (by rw [← hb]; exact (p3 _).2 (Or.inl rfl))
  obtain ⟨t, ht, rfl⟩ : x ∈ zeroMinus V '' Icc 0 T := by
    have := intermediate_value_Icc' hT.le hzc
    rw [hzT, hz0] at this
    exact this hx
  -- rational times which tend to `t`
  have hcl : t ∈ closure (Ioo 0 T ∩ range ((↑) : ℚ → ℝ)) := by
    have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    refine closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure ?_
    rw [closure_Ioo hT.ne]; exact ht
  obtain ⟨q, hq, hql⟩ := mem_closure_iff_seq_limit.1 hcl
  have hqI : ∀ n, q n ∈ Ioc 0 T := fun n => ⟨(hq n).1.1, (hq n).1.2.le⟩
  refine pair_limit h h0 hf (u := fun n => zeroMinus V (q n)) (u' := fun n => zeroPlus V (q n)) hx hx' e (fun n => ⟨?_, (hsp (hqI n)).1.le⟩)
    (fun n => (hsp (hqI n)).2.1.le) (fun n => ?_) (fun n => ?_) ?_
  · rw [← hzT]; exact hanti ⟨(hqI n).1.le, (hqI n).2⟩ ⟨hT.le, le_rfl⟩ (hqI n).2
  · rw [← hb, ← hb]; exact (hsp (hqI n)).2.2.2.1
  · obtain ⟨⟨q1, q2⟩, r, hr⟩ := hq n
    obtain ⟨F, hF⟩ := QuantumZipper.CaraR.revMapCaratheodory V hVc hV0 (q n) q1
      (QuantumZipper.B5.isSimpleCurveHull_of_le hVc hV0 hT hK q1 q2.le)
    have h3 := hE r (by rw [← hr] at q1; exact_mod_cast q1) (by rw [hr]; exact q2)
    rw [hr] at h3
    exact eq_of_ev hVc q1.le hF (hsp (hqI n)).1 (hsp (hqI n)).2.1 c1 c2 h3
  · exact (hzc t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hql, Eventually.of_forall fun n => ⟨(hqI n).1.le, (hqI n).2⟩⟩)

end MoT.S11M2
