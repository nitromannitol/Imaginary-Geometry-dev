import IGBlueprint.Lib.N72_4FinChwDefs
import IGBlueprint.Lib.N62_6FinQKLaw
import IGBlueprint.Lib.N62_6FinQETrc
import IGBlueprint.Lib.N7_4FinD
import IGBlueprint.Lib.N77_3FinSpb
import IGBlueprint.Lib.N72_4FinHrdAsm

/-!
# Node 72.4, part 3 (the chord world): the line from one point

`Lok k m h U ξ c F`: the sample of the line from `ξ` is in `U`, it is a simple path from the root, after a contact with `c` it stays on `c`, and when it meets `c` it ends at
infinity. `ae_lok`: this holds almost surely for each `ξ < -m`. `Cln m c`: the chord has no contact with the real line right of `-m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (shiftField)
open IGBlueprint.Lib.N65_1Fin
open IGBlueprint.Lib.N62_6Fin (Tails Agrees Late late_of_agrees mvf)

variable {k m h ξ : ℝ}

/-- The field of the line from `ξ`. -/
theorem fld_ae (hk : flowing k) (hm : 0 ≤ m) (ξ : ℝ) {Q : HField → Prop} (H : ∀ᵐ g ∂(lin k m h ξ).field k, Q g) :
    ∀ᵐ p ∂paired k (cw m h), Q (shiftField ξ p.2) := by
  have hv := N7_1H.stepsOf_valid k (cw m h)
  obtain ⟨h1, h2⟩ := N62_6Fin.Qk.law_mvf hk hv ξ 0
  rw [show (N7_1H.stepsOf k (cw m h)).word k ξ 0 = lin k m h ξ from rfl] at h2
  rw [← h2, N43_2Fin.law_stepsOf, ← N37_3.paired_snd hk.1 (cw_ordered hm)] at H
  rw [N43_2Fin.law_stepsOf, ← N37_3.paired_snd hk.1 (cw_ordered hm)] at h1
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map h1 H)] with p hp
  have e : mvf k ξ 0 p.2 = shiftField ξ p.2 := by
    unfold mvf shiftField coordField
    simp only [mul_zero, zero_mul]
  rwa [e] at hp

/-- The pair of the joint graph and the field. -/
theorem joint_pair (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (w.field k).map (fun g => (N47_2Fin.jointGraph ((k, w), g), g)) = paired k w := by
  obtain ⟨hGm, hG⟩ := N47_2Fin.Wal.jointGraph_spec.2 k w hk hw
  have hm : Measurable fun g : HField => (N47_2Fin.jointGraph ((k, w), g), g) := hGm.prodMk measurable_id
  rw [← N37_3.paired_snd hk hw, Measure.map_map hm measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := paired k w)]
  exact Measure.map_congr (hG.mono fun p hp => Prod.ext hp rfl)

/-- A property of the sample of the line. -/
theorem smp_ae (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (hξ : ξ < -m) {Q : Curve × HField → Prop} (H : ∀ᵐ x ∂paired k (lin k m h ξ), Q x) :
    ∀ᵐ p ∂paired k (cw m h), Q (gr k m h ξ p.2, shiftField ξ p.2) := by
  have hw := (lin_ready hk.1 hm h1 h2 hξ).1
  refine fld_ae hk hm ξ (Q := fun g => Q (N47_2Fin.jointGraph ((k, lin k m h ξ), g), g)) ?_
  rw [← joint_pair hk.1 hw] at H
  exact ae_of_ae_map ((N47_2Fin.Wal.jointGraph_spec.2 k _ hk.1 hw).1.prodMk measurable_id).aemeasurable H

/-- A property of the path of the line. -/
theorem gr_ae (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (hξ : ξ < -m) {Q : Curve → Prop} (H : ∀ᵐ c ∂chordal k (lin k m h ξ), Q c) :
    ∀ᵐ p ∂paired k (cw m h), Q (gr k m h ξ p.2) := by
  rw [← N15_6.paired_fst hk.1 (lin_ready hk.1 hm h1 h2 hξ).1] at H
  exact smp_ae hk hm h1 h2 hξ (Q := fun x => Q x.1) (ae_of_ae_map measurable_fst.aemeasurable H)

/-! ### The chord -/

/-- The chord has no contact with the real line right of `-m`. -/
def Cln (m : ℝ) (c : Curve) : Prop := ∀ y : ℝ, -m ≤ y → y ≠ 0 → realPt y ∉ c.trace

/-- **The chord.** -/
theorem ae_chord (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) : ∀ᵐ p ∂paired k (cw m h), N4_5I.Good p.1 ∧ Cln m p.1 := by
  have hw := cw_legal (m := m) hm h1
  have h3 : ∀ᵐ p ∂paired k (cw m h), m ≠ 0 → realPt (-m) ∉ p.1.trace := by
    by_cases h0 : m = 0
    · exact Eventually.of_forall fun _ h => absurd h0 h
    have h2 : ∀ᵐ c ∂chordal k (cw m h), realPt (-m) ∉ c.trace :=
      (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 hw.1) (N15_3.measurableSet_mem_trace' _).compl).2 (N63_6Fin.ae_avoid hk hw (neg_ne_zero.2 h0))
    rw [← N15_6.paired_fst hk.1 hw.1] at h2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with p hp _ using hp
  have h4 : ∀ᵐ p ∂paired k (cw m h), N4_5I.Good p.1 := by
    have h2 := N4_5I.C3a k _ ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hw) hw
    rw [← N15_6.paired_fst hk.1 hw.1] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  filter_upwards [h3, h4, N62_6Fin.ae_clear hk hw] with p a1 a2 a3
  refine ⟨a2, fun y hy h0 hyt => ?_⟩
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have hyr : y ∈ p.1.realTrace := hyt
  rcases h0.lt_or_gt with h5 | h5
  · rcases hy.eq_or_lt with h6 | h6
    · exact a1 (fun h => by rw [h, neg_zero] at h6; exact h0 h6.symm) (h6 ▸ hyt)
    · refine a3 .left y (by show 0 < -1 * y; linarith) (fun h => by rcases cw_marks.1 h with h | h <;> linarith) ?_ hyr
      rw [cw_left, ite_eq_right (by rw [abs_neg, abs_of_nonneg hm, abs_of_neg h5]; linarith)]; exact hav
  · refine a3 .right y (by show 0 < 1 * y; linarith) (fun h => by rcases cw_marks.1 h with h | h <;> linarith) ?_ hyr
    rw [cw_right]; exact hav

/-! ### The line -/

/-- **The facts on the line from `ξ`.** -/
structure Lok (k m h : ℝ) (U : TestFamily) (ξ : ℝ) (c : Curve) (F : HField) : Prop where
  mem : (lin k m h ξ, gr k m h ξ F, shiftField ξ F) ∈ U
  simple : (gr k m h ξ F).Simple
  start : (gr k m h ξ F).run 0 = pt 0
  upper : (gr k m h ξ F).trace ⊆ closure half
  late : Late c ((gr k m h ξ F).map (translate (ξ:ℂ)))
  pole : (∃ r ∈ Icc (0:ℝ) 1, ((gr k m h ξ F).map (translate (ξ:ℂ))).run r ∈ c.trace) → (gr k m h ξ F).run 1 = pole

theorem Full.smp (hk : 0 < k) {T : TestFamily} (hT : Full k T) : Full k (T ∩ {x | x.2.1 = N47_2Fin.jointGraph ((k, x.1), x.2.2)}) := by
  refine ⟨hT.1.inter (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
    (N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk measurable_fst).prodMk (measurable_snd.comp measurable_snd)))), fun W hW => ?_⟩
  filter_upwards [hT.2 W hW, (N47_2Fin.Wal.jointGraph_spec.2 k W hk hW.1).2] with u h1 h2 using ⟨h1, h2.symm⟩

/-- Before its end the moved line is not at infinity. -/
theorem tr_alive {d : Curve} (hd : d.Simple) (hl : N7_4Fin.Line d) (ξ : ℝ) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) : (d.map (translate (ξ:ℂ))).run r ≠ pole := by
  intro h
  obtain ⟨φ, -, -, h3, h4, -⟩ := N62_6Fin.trn_clock hd ξ
  obtain ⟨u, hu, rfl⟩ := h3 r ⟨hr.1, hr.2.le⟩
  rw [h4 u hu] at h
  have h5 : d.run u = pole := by
    by_contra h6
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h6
    rw [← hz] at h; exact OnePoint.coe_ne_infty _ h
  have h6 : u = 1 := by
    by_contra h7; exact hl.alive u ⟨hu.1, lt_of_le_of_ne hu.2 h7⟩ h5
  have h8 : (d.map (translate (ξ:ℂ))).run 1 = translate (ξ:ℂ) (d.run 1) := N6_3Fin.map_finish_of (N5_2.continuous_translate _) _
  have h9 := N62_6Fin.simple_trn hd ξ ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ ((h4 u hu).trans (by rw [h8, h6]))
  exact hr.2.ne h9

/-- The line which ends on the chord ends at infinity. -/
theorem end_pole (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (hξ : ξ < -m) {c d : Curve} (hC : Cln m c)
    (hf : d.finish ∈ N77_3Fin.Sup.Fsh (lin k m h ξ)) (ht : translate (ξ:ℂ) (d.run 1) ∈ c.trace) : d.run 1 = pole := by
  rcases hf with h3 | ⟨s, x, hx, h4, h5⟩
  · exact h3
  exfalso
  have h6 : d.run 1 = realPt x := h4
  have h7 : translate (ξ:ℂ) (realPt x) = realPt (x + ξ) := by
    show pt _ = pt _
    congr 1; push_cast; ring
  rw [h6, h7] at ht
  have hk0 := hk.1
  cases s
  · exact absurd h5 (not_le.2 (lin_left hk0 hm h1 h2 hξ (abs_nonneg x)))
  · have hx0 : 0 < x := by have : 0 < (1:ℝ) * x := hx; linarith
    rw [abs_of_pos hx0] at h5
    have h8 : -m ≤ x + ξ := by
      by_contra hn
      have := ArmS.lw_cum hk0 (cw_flat (k := k) (h := h) hm hξ) (fh_lt hk0 h1 h2) .right hx0.le (by linarith [not_le.1 hn])
      exact absurd h5 (not_le.2 this)
    rcases lt_or_ge (x + ξ) 0 with h9 | h9
    · exact hC _ h8 h9.ne ht
    · rw [lin_right hk0 hx0.le h9] at h5; norm_num at h5

/-- **The line from one point**, almost surely. -/
theorem ae_lok (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) {U : TestFamily} (hU : Full k U) (hξ : ξ < -m) :
    ∀ᵐ p ∂paired k (cw m h), Lok k m h U ξ p.1 p.2 := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hw := cw_legal (m := m) hm h1
  have hr := lin_ready hk.1 hm h1 h2 hξ
  obtain ⟨M, hM⟩ := exists_markSet hk
  have hMF : Full k M := ⟨hM.car.1, hM.car.2.2⟩
  have hM' : MarkSet k (M ∩ {x | x.2.1 = N47_2Fin.jointGraph ((k, x.1), x.2.2)}) :=
    ⟨⟨(Full.smp hk.1 hMF).1, fun p hp => hM.car.2.1 p hp.1, (Full.smp hk.1 hMF).2⟩, fun p hp => hM.good p hp.1, fun p hp q hq => hM.same p hp.1 q hq.1⟩
  have hl : ∀ᵐ p ∂paired k (cw m h), N7_4Fin.Line (gr k m h ξ p.2) := by
    refine fld_ae hk hm ξ (Q := fun g => N7_4Fin.Line (N47_2Fin.jointGraph ((k, lin k m h ξ), g))) ?_
    filter_upwards [N7_4Fin.ae_line ho hr, N5_2Fin.ae_graph hk.1 hr.1 (Q := fun x => N47_2Fin.jointGraph ((k, lin k m h ξ), x.2) = x.1)
      (N47_2Fin.Wal.jointGraph_spec.2 k _ hk.1 hr.1).2] with g h3 h4
    rw [h4]; exact h3
  filter_upwards [ae_chord hk hm h1, ArmS.ae_tie hk hM' hw (cw_flat hm hξ) (fh_lt hk.1 h1 h2), smp_ae hk hm h1 h2 hξ (hU.2 _ hr),
    gr_ae hk hm h1 h2 hξ (N77_3Fin.Sup.ae_finish ho hr), hl] with p ⟨a1, a1'⟩ ⟨β, ⟨a2, a3⟩, T⟩ a4 a5 a6
  have e : moveField hWin (ξ:ℂ) 0 p.2 = shiftField ξ p.2 := by
    unfold moveField shiftField coordField
    simp only [mul_zero]
  have a3' : β = gr k m h ξ p.2 := by
    have : β = N47_2Fin.jointGraph ((k, lin k m h ξ), moveField hWin (ξ:ℂ) 0 p.2) := a3
    rw [this, e]; rfl
  subst a3'
  obtain ⟨⟨g1, g2, g3, g4⟩, -⟩ := hM.good _ a2
  set d := gr k m h ξ p.2 with hd
  set D := d.map (translate (ξ:ℂ)) with hD
  have hD1 : D.run 1 = translate (ξ:ℂ) (d.run 1) := N6_3Fin.map_finish_of (N5_2.continuous_translate _) _
  have hpole : (∃ r ∈ Icc (0:ℝ) 1, D.run r ∈ p.1.trace) → d.run 1 = pole := by
    rintro ⟨r, hr, hrc⟩
    refine end_pole hk hm h1 h2 hξ a1' a5 ?_
    rw [← hD1]
    rcases hr.2.eq_or_lt with h3 | h3
    · exact h3 ▸ hrc
    obtain ⟨s, hs, hse⟩ := hrc
    have hp1 : p.1.run 1 = pole := a1.2.2.1
    by_cases hs1 : s = 1
    · exact absurd (hse.symm.trans (by rw [hs1, hp1])) (tr_alive g3 a6 ξ ⟨hr.1, h3⟩)
    rcases T.agrees s ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩ r ⟨hr.1, h3⟩ hse with ⟨t', ht', hl⟩ | ⟨s', hs', hl⟩
    · have h5 : D.run t' = pole := hl.top.symm.trans hp1
      have h6 : t' = 1 := by
        by_contra h7; exact tr_alive g3 a6 ξ ⟨hr.1.trans ht'.1, lt_of_le_of_ne ht'.2 h7⟩ h5
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hl.top, h6]⟩
    · exact ⟨s', ⟨hs.1.trans hs'.1, hs'.2⟩, hl.top⟩
  refine ⟨a4, g3, g1, g2, ?_, hpole⟩
  by_cases hmt : ∃ r ∈ Icc (0:ℝ) 1, D.run r ∈ p.1.trace
  · refine late_of_agrees T.agrees T.good T.simple ?_
    rw [hD1, hpole hmt]; rfl
  · rintro q q' hq hqq hq' ⟨r, hr, hrc⟩
    exact absurd ⟨r, ⟨hr.1, hr.2.trans (hqq.le.trans hq')⟩, hrc⟩ hmt

end IGBlueprint.Lib.N72_4Fin.Mg
