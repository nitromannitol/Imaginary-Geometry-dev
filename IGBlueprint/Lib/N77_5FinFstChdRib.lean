import IGBlueprint.Lib.N77_5FinFstChdPsh
import IGBlueprint.Lib.N77_3FinUni
import IGBlueprint.Lib.N77_3FinTips

/-!
# Node 77.5, `ChordStep`: the middle piece of a chord is the limit of models of full ribbons

`Mid Z a b`: the simple chord `Z` is cut at the times `a < b`, at interior points. `mid_support`: a law which charges the
neighbourhoods of the models of all full ribbons between the two end pieces charges the neighbourhoods of the middle piece of `Z`,
which may touch the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (mem_half)
open IGBlueprint.Lib.SphereRiemann (LocConn)
open IGBlueprint.Lib.N77_3Fin (locConn_trace exists_chordChart)
open IGBlueprint.Lib.N77_3Fin.Sup (im_nonneg tip_local trace_shut)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- A simple chord with two cuts at interior points. -/
structure Mid (Z : Curve) (a b : ℝ) : Prop where
  simple : Z.Simple
  start : Z.start = pt 0
  finish : Z.finish = pole
  sub : Z.trace ⊆ closure half
  pos : 0 < a
  lt : a < b
  one : b < 1
  ha : Z.run a ∈ half
  hb : Z.run b ∈ half

/-- The two end pieces. -/
def kp (Z : Curve) (a b : ℝ) : Set Sph := (Z.part 0 a).trace ∪ (Z.part b 1).rev.trace

variable {Z : Curve} {a b s t : ℝ}

namespace Mid

theorem trace_left (h : Mid Z a b) : (Z.part 0 a).trace = Z.run '' Icc 0 a :=
  N15_1.trace_part Z le_rfl h.pos.le (h.lt.trans h.one).le

theorem trace_right (h : Mid Z a b) : (Z.part b 1).rev.trace = Z.run '' Icc b 1 := by
  rw [N14_1.trace_rev_eq, N15_1.trace_part Z (h.pos.trans h.lt).le h.one.le le_rfl]

theorem kp_eq (h : Mid Z a b) : kp Z a b = Z.run '' Icc 0 a ∪ Z.run '' Icc b 1 := by
  rw [kp, h.trace_left, h.trace_right]

theorem kp_closed (Z : Curve) (a b : ℝ) : IsClosed (kp Z a b) := (trace_shut _).union (trace_shut _)

theorem mem_a (h : Mid Z a b) : Z.run a ∈ kp Z a b := h.kp_eq ▸ .inl ⟨a, ⟨h.pos.le, le_rfl⟩, rfl⟩
theorem mem_b (h : Mid Z a b) : Z.run b ∈ kp Z a b := h.kp_eq ▸ .inr ⟨b, ⟨le_rfl, h.one.le⟩, rfl⟩
theorem mem_0 (h : Mid Z a b) : pt 0 ∈ kp Z a b := h.kp_eq ▸ .inl ⟨0, ⟨le_rfl, h.pos.le⟩, h.start⟩
theorem mem_1 (h : Mid Z a b) : pole ∈ kp Z a b := h.kp_eq ▸ .inr ⟨1, ⟨h.one.le, le_rfl⟩, h.finish⟩

theorem mid_off (h : Mid Z a b) (ht : t ∈ Ioo a b) : Z.run t ∉ kp Z a b := by
  have h1 : t ∈ unitInterval := ⟨h.pos.le.trans ht.1.le, ht.2.le.trans h.one.le⟩
  rw [h.kp_eq]
  rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
  · have := h.simple ⟨hu.1, hu.2.trans (h.lt.trans h.one).le⟩ h1 e
    linarith [hu.2, ht.1]
  · have := h.simple ⟨(h.pos.trans h.lt).le.trans hu.1, hu.2⟩ h1 e
    linarith [hu.1, ht.2]

/-- **Near each tip there is one component.** -/
theorem tip (h : Mid Z a b) {v : Sph} (hv : v = Z.run a ∨ v = Z.run b) : ∃ O, IsOpen O ∧ v ∈ O ∧
    ∀ p ∈ O \ kp Z a b, ∀ q ∈ O \ kp Z a b, ∃ D, IsPreconnected D ∧ D ⊆ half \ kp Z a b ∧ p ∈ D ∧ q ∈ D := by
  have I1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have ha1 : a < 1 := h.lt.trans h.one
  have hb0 : 0 < b := h.pos.trans h.lt
  have shut : ∀ u v : ℝ, IsClosed (Z.run '' Icc u v) := fun u v =>
    (isCompact_Icc.image (N17_2Window.continuous_run Z)).isClosed
  rcases hv with rfl | rfl
  · have e1 : (Z.part 0 a).finish = Z.run a := N1_1J.part_finish Z 0 a
    have h1 := tip_local (b := Z.part 0 a) (R := Z.run '' Icc b 1) (N4_5B.simple_part h.simple le_rfl h.pos ha1.le)
      (by rw [e1]; exact h.ha) (by
        rw [h.trace_left]
        rintro ⟨u, hu, e⟩
        have := h.simple ⟨hu.1, hu.2.trans ha1.le⟩ I1 (e.trans h.finish.symm)
        linarith [hu.2]) (shut _ _) (by
        rw [e1]
        rintro ⟨u, hu, e⟩
        have := h.simple ⟨hb0.le.trans hu.1, hu.2⟩ ⟨h.pos.le, ha1.le⟩ e
        linarith [hu.1, h.lt])
    rw [e1, h.trace_left, ← h.kp_eq] at h1
    exact h1
  · obtain ⟨c, hc1, hc2⟩ := exists_between h.one
    have e1 : (Z.part b c).rev.finish = Z.run b := by rw [N13_1Fin.part_flip]; exact N1_1J.part_finish Z c b
    have e2 : (Z.part b c).rev.trace = Z.run '' Icc b c := by
      rw [N14_1.trace_rev_eq, N15_1.trace_part Z hb0.le hc1.le hc2.le]
    have e3 : Z.run '' Icc b c ∪ (Z.run '' Icc 0 a ∪ Z.run '' Icc c 1) = kp Z a b := by
      rw [h.kp_eq, ← Icc_union_Icc_eq_Icc hc1.le hc2.le, image_union, union_left_comm]
    have h1 := tip_local (b := (Z.part b c).rev) (R := Z.run '' Icc 0 a ∪ Z.run '' Icc c 1)
      (N14_1.simple_rev (N4_5B.simple_part h.simple hb0.le hc1 hc2.le)) (by rw [e1]; exact h.hb) (by
        rw [e2]
        rintro ⟨u, hu, e⟩
        have := h.simple ⟨hb0.le.trans hu.1, hu.2.trans hc2.le⟩ I1 (e.trans h.finish.symm)
        linarith [hu.2]) ((shut _ _).union (shut _ _)) (by
        rw [e1]
        rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
        · have := h.simple ⟨hu.1, hu.2.trans ha1.le⟩ ⟨hb0.le, h.one.le⟩ e
          linarith [hu.2, h.lt]
        · have := h.simple ⟨(hb0.trans hc1).le.trans hu.1, hu.2⟩ ⟨hb0.le, h.one.le⟩ e
          linarith [hu.1])
    rw [e1, e2, e3] at h1
    exact h1

/-- The points which are high over their distance to the end pieces. -/
def Hi (Z : Curve) (a b s : ℝ) : Set Sph := pt '' {w : ℂ | s / 2 * infDist w (pt ⁻¹' kp Z a b) < w.im}

theorem hi_open : IsOpen (Hi Z a b s) :=
  OnePoint.isOpenMap_coe _ (isOpen_lt (continuous_const.mul (continuous_infDist_pt _)) Complex.continuous_im)

theorem hi_tip {v : Sph} (hv : v ∈ half) (hk : v ∈ kp Z a b) : v ∈ Hi Z a b s := by
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨w, ?_, rfl⟩
  show s / 2 * infDist w (pt ⁻¹' kp Z a b) < w.im
  rw [infDist_zero_of_mem (show w ∈ pt ⁻¹' kp Z a b from hk), mul_zero]
  exact hw

theorem hi_half (hs : 0 < s) : Hi Z a b s ⊆ half := by
  rintro _ ⟨w, hw, rfl⟩
  exact mem_half.2 (lt_of_le_of_lt (mul_nonneg (half_pos hs).le infDist_nonneg) hw)

theorem kpt_closed : IsClosed (pt ⁻¹' kp Z a b) := (kp_closed Z a b).preimage OnePoint.continuous_coe

/-- A point of the closure of the high points is off the real line, or on the end pieces. -/
theorem hi_closure (h : Mid Z a b) (hs : 0 < s) {A : Set Sph} (hA : A ⊆ Hi Z a b s) {p : Sph} (hp : p ∈ closure A)
    (hk : p ∉ kp Z a b) : p ∈ half := by
  have hpp : p ≠ pole := fun e => hk (e ▸ h.mem_1)
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hpp
  have h1 : w ∈ closure (pt ⁻¹' A) := by
    have := (OnePoint.isOpenMap_coe (X := ℂ)).preimage_closure_eq_closure_preimage OnePoint.continuous_coe A
    exact this ▸ hp
  have h2 : closure (pt ⁻¹' A) ⊆ {w : ℂ | s / 2 * infDist w (pt ⁻¹' kp Z a b) ≤ w.im} := by
    refine closure_minimal (fun u hu => ?_) (isClosed_le (continuous_const.mul (continuous_infDist_pt _)) Complex.continuous_im)
    obtain ⟨u', h3, e⟩ := hA hu
    rw [← OnePoint.coe_injective e]
    have h4 : s / 2 * infDist u' (pt ⁻¹' kp Z a b) < u'.im := h3
    exact h4.le
  have h3 : 0 < infDist w (pt ⁻¹' kp Z a b) := (kpt_closed.notMem_iff_infDist_pos ⟨0, h.mem_0⟩).1 hk
  exact mem_half.2 (lt_of_lt_of_le (mul_pos (half_pos hs) h3) (h2 h1))

/-- **The pushed middle piece.** -/
theorem pushed (h : Mid Z a b) (hs : 0 < s) (hs1 : s < 1) :
    let m := (Z.part a b).map (Pus (pt ⁻¹' kp Z a b) s)
    m.Simple ∧ m.start = Z.run a ∧ m.finish = Z.run b ∧ m.openTrace ⊆ Hi Z a b s \ kp Z a b ∧
      (Z.part a b).fd m ≤ Real.pi * s := by
  intro m
  have hb0 : 0 < b := h.pos.trans h.lt
  have ht : (Z.part a b).trace = Z.run '' Icc a b := N15_1.trace_part Z h.pos.le h.lt.le h.one.le
  have hts : (Z.part a b).trace ⊆ closure half := by
    rw [ht]
    exact (image_mono (Icc_subset_Icc h.pos.le h.one.le)).trans h.sub
  have hc := Pus_cont (K := pt ⁻¹' kp Z a b) hs.le
  have hi := Pus_inj (K := pt ⁻¹' kp Z a b) hs.le hs1
  obtain ⟨m0, m1, mt⟩ := N7_3Fin.map_facts hts hc
  have ms : m.Simple := N7_3Fin.simple_map (N4_5B.simple_part h.simple h.pos.le h.lt h.one.le) hts hc hi.injOn
  have fix : ∀ p ∈ half, p ∈ kp Z a b → Pus (pt ⁻¹' kp Z a b) s p = p := by
    rintro _ ⟨w, -, rfl⟩ hk
    exact congrArg pt (pus_fix hk)
  have e0 : m.start = Z.run a := by rw [m0, N31_6.start_part, fix _ h.ha h.mem_a]
  have e1 : m.finish = Z.run b := by rw [m1, N1_1J.part_finish, fix _ h.hb h.mem_b]
  refine ⟨ms, e0, e1, ?_, fd_push h.mem_0 hs.le hs1.le hts⟩
  intro p hp
  rw [N9_3Fin.openTrace_simple ms, e0, e1, mt, ht] at hp
  obtain ⟨⟨_, ⟨t, ht', rfl⟩, rfl⟩, hn⟩ := hp
  have hta : t ≠ a := fun e => hn (.inl (by rw [e, fix _ h.ha h.mem_a]))
  have htb : t ≠ b := fun e => hn (.inr (by rw [e, fix _ h.hb h.mem_b]; rfl))
  have hk := h.mid_off ⟨lt_of_le_of_ne ht'.1 hta.symm, lt_of_le_of_ne ht'.2 htb⟩
  have hcl : Z.run t ∈ closure half := h.sub ⟨t, ⟨h.pos.le.trans ht'.1, ht'.2.trans h.one.le⟩, rfl⟩
  have hpp : Z.run t ≠ pole := fun e => hk (e ▸ h.mem_1)
  obtain ⟨w, e⟩ := OnePoint.ne_infty_iff_exists.1 hpp
  rw [← e] at hk hcl ⊢
  have h3 : 0 < infDist w (pt ⁻¹' kp Z a b) := (kpt_closed.notMem_iff_infDist_pos ⟨0, h.mem_0⟩).1 hk
  refine ⟨⟨_, pus_high hs hs1 (im_nonneg hcl) h3, rfl⟩, fun h4 => hk ?_⟩
  have h5 : pus (pt ⁻¹' kp Z a b) s w ∈ pt ⁻¹' kp Z a b := h4
  have h6 := pus_inj hs.le hs1 (pus_fix (s := s) h5)
  show w ∈ pt ⁻¹' kp Z a b
  rw [← h6]; exact h5

end Mid

end IGBlueprint.Lib.N77_5FinFst
