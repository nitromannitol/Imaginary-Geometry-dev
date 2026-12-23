import IGBlueprint.Lib.N36_2FinPhyMap
import IGBlueprint.Lib.N36_2FinDefs
import IGBlueprint.Lib.N36_2FinCrv
import IGBlueprint.Lib.N44_1FinExi
import IGBlueprint.Lib.N12_1FinRef
import IGBlueprint.Lib.N33_1FinAsm
import IGBlueprint.Lib.N33_1FinDetMove
import IGBlueprint.Lib.N33_1FinDetRead

/-!
# Node 36.2, step `PhysStep`: the filling of a bounded domain

`ae_once`: each point is visited once almost surely, so almost every point is (Fubini). `grows_of`: a curve which fills the half-plane
and visits almost every point once, with dense times of such visits, covers a positive area in each time interval. The rest is the
deterministic part of 33.1 (`TransportStep`, `ClockStep`, `ReadStep`, `ChartStep`) and `projects_map`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Phy

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (Grows transportStep clockStep readStep chartStep nonempty_of_chart ae_map_of_leftInv)
open IGBlueprint.Lib.N33_1FinDet (mem_multiple)

local notation "I" => unitInterval

/-! ### Measurability -/

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- The points visited in a time interval, jointly in the curve and the point. -/
theorem meas_seen (p q : ℝ) : MeasurableSet {x : Curve × Sph | ∃ t : I, (t : ℝ) ∈ Icc p q ∧ x.1.rep t = x.2} := by
  let C := {y : (RawCurve × Sph) × I | (y.2 : ℝ) ∈ Icc p q ∧ y.1.1 y.2 = y.1.2}
  have hC : IsClosed C := by
    refine (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)).inter ?_
    exact isClosed_eq (ContinuousEval.continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst)
  have hK : IsClosed {z : RawCurve × Sph | ∃ t : I, (t : ℝ) ∈ Icc p q ∧ z.1 t = z.2} := by
    have h := isClosedMap_fst_of_compactSpace C hC
    convert h using 1
    ext z
    simp only [C, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  have hrep : Measurable (fun z : Curve × Sph => (z.1.rep, z.2)) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd
  exact hrep hK.measurableSet

/-- The multiple points are measurable, jointly in the curve and the point. -/
theorem meas_multiple : MeasurableSet {x : Curve × Sph | x.2 ∈ x.1.multiple} := by
  have e : {x : Curve × Sph | x.2 ∈ x.1.multiple} = ⋃ r : ℚ × ℚ, ⋃ (_ : (r.1 : ℝ) < r.2),
      ({x : Curve × Sph | ∃ t : I, (t : ℝ) ∈ Icc 0 (r.1 : ℝ) ∧ x.1.rep t = x.2} ∩
        {x : Curve × Sph | ∃ t : I, (t : ℝ) ∈ Icc (r.2 : ℝ) 1 ∧ x.1.rep t = x.2}) := by
    ext ⟨c, x⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop, Prod.exists]
    rw [mem_multiple]
    constructor
    · rintro ⟨s, hs, t, ht, hst, e1, e2⟩
      wlog h : s < t generalizing s t
      · exact this t ht s hs (Ne.symm hst) e2 e1 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hst))
      obtain ⟨p, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨q, h3, h4⟩ := exists_rat_btwn h2
      refine ⟨p, q, h3, ⟨⟨s, hs⟩, ⟨hs.1, h1.le⟩, ?_⟩, ⟨⟨t, ht⟩, ⟨h4.le, ht.2⟩, ?_⟩⟩
      · rw [← e1]; exact (N17_2Chart.run_coe c ⟨s, hs⟩).symm
      · rw [← e2]; exact (N17_2Chart.run_coe c ⟨t, ht⟩).symm
    · rintro ⟨p, q, h, ⟨s, hs, e1⟩, ⟨t, ht, e2⟩⟩
      refine ⟨s, s.2, t, t.2, (hs.2.trans_lt (h.trans_le ht.1)).ne, ?_, ?_⟩
      · rw [← e1]; exact N17_2Chart.run_coe c s
      · rw [← e2]; exact N17_2Chart.run_coe c t
  rw [e]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => (meas_seen _ _).inter (meas_seen _ _)

end Meas

/-! ### The growth of the area -/

theorem not_multiple {c : Curve} {v : ℂ} (h : Once c v) : pt v ∉ c.multiple := fun hm => by
  obtain ⟨s, hs, t, ht, hst, e1, e2⟩ := mem_multiple.1 hm
  exact hst (h.unique ⟨hs, e1⟩ ⟨ht, e2⟩)

/-- **Almost every point is visited once.** -/
theorem ae_once {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {G : Ω → Curve} (hG : Measurable G)
    (h : ∀ v ∈ H, ∀ᵐ g ∂P, Once (G g) v) : ∀ᵐ g ∂P, volume (points hWin ∩ pt ⁻¹' (G g).multiple) = 0 := by
  have hH : MeasurableSet (points hWin) := N1_1.isOpen_H.measurableSet
  have hm : Measurable fun p : ℂ × Ω => (G p.2, pt p.1) :=
    (hG.comp measurable_snd).prodMk (N33_1FinDet.emb_pt.measurable.comp measurable_fst)
  have hS : MeasurableSet {p : ℂ × Ω | pt p.1 ∉ (G p.2).multiple} := (hm meas_multiple).compl
  have h1 : ∀ᵐ v ∂volume.restrict (points hWin), ∀ᵐ g ∂P, pt v ∉ (G g).multiple :=
    (ae_restrict_mem hH).mono fun v hv => (h v hv).mono fun g hg => not_multiple hg
  have h2 := (Measure.ae_ae_comm hS).1 h1
  filter_upwards [h2] with g hg
  rw [ae_iff, Measure.restrict_apply' hH] at hg
  rw [inter_comm]
  convert hg using 3
  ext v; simp

/-- **The area grows** along a curve which fills the half-plane. -/
theorem grows_of {c : Curve} (ht : c.trace = closure half) (h0 : volume (points hWin ∩ pt ⁻¹' c.multiple) = 0) {z : SeedList}
    (hz : inHalf z) (hd : c.denseVisits z) : Grows hWin c := by
  refine ⟨h0, fun a b ha hab hb => ?_⟩
  obtain ⟨t, ⟨i, rfl⟩, h1⟩ : ∃ t ∈ range fun i => c.firstTime {pt (z i)}, t ∈ Ioo a b := by
    have hm : (a + b) / 2 ∈ I := ⟨by linarith, by linarith⟩
    obtain ⟨t, h1, h2⟩ := mem_closure_iff.1 (hd.2 hm) (Ioo a b) isOpen_Ioo ⟨by linarith, by linarith⟩
    exact ⟨t, h2, h1⟩
  have hv : z i ∈ H := hz.1.1 ⟨i, rfl⟩
  have ho : Once c (z i) := hd.1 i
  obtain ⟨O, hO, hvO, hOH, hn⟩ := near (ε := min (c.firstTime {pt (z i)} - a) (b - c.firstTime {pt (z i)})) hv (times_of_once ho)
    (lt_min (sub_pos.2 h1.1) (sub_pos.2 h1.2))
  refine (hO.measure_pos volume ⟨_, hvO⟩).trans_le (measure_mono fun w hw => ⟨hOH hw, ?_⟩)
  have hw1 : pt w ∈ c.trace := ht ▸ subset_closure ⟨w, hOH hw, rfl⟩
  obtain ⟨s, hs, e⟩ := hw1
  obtain ⟨h2, h3⟩ := abs_lt.1 (hn w hw s ⟨hs, e⟩)
  exact ⟨s, ⟨by linarith [min_le_left (c.firstTime {pt (z i)} - a) (b - c.firstTime {pt (z i)})],
    by linarith [min_le_right (c.firstTime {pt (z i)} - a) (b - c.firstTime {pt (z i)})]⟩, e⟩

/-- An almost sure property of the values of a map with a measurable left inverse (as in 33.1). -/
theorem ae_map_inv {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Curve} {g : Curve → Ω} (hF : AEMeasurable F μ)
    (hg : Measurable g) (hgF : ∀ᵐ c ∂μ, g (F c) = c) {p : Curve → Prop} (h : ∀ᵐ c ∂μ, p (F c)) : ∀ᵐ c ∂μ.map F, p c := by
  obtain ⟨F', hF', hFe⟩ := hF
  have h1 := hgF.and (h.and hFe)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hS : MeasurableSet {c | g c ∉ N ∧ F' (g c) = c} :=
    (hg hNm.compl).inter (measurableSet_eq_fun (hF'.comp hg) measurable_id)
  have h2 : ∀ᵐ c ∂μ.map F, c ∈ {c | g c ∉ N ∧ F' (g c) = c} := by
    refine (ae_map_iff ⟨F', hF', hFe⟩ hS).2 ?_
    have h3 : ∀ᵐ c ∂μ, c ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [h1, h3] with c h4 h5
    show g (F c) ∉ N ∧ F' (g (F c)) = F c
    rw [h4.1]
    exact ⟨h5, h4.2.2.symm⟩
  filter_upwards [h2] with c hc
  have h6 : g c ∈ {c | g (F c) = c ∧ p (F c) ∧ F c = F' c} := by
    by_contra h7; exact hc.1 (hN h7)
  have h7 : F (g c) = c := h6.2.2.trans hc.2
  rw [← h7]; exact h6.2.1

end IGBlueprint.Lib.N36_2Fin.Phy

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (Grows transportStep clockStep readStep chartStep nonempty_of_chart ae_map_of_leftInv)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans)

/-- **Step `PhysStep`: the filling of a bounded domain.** -/
theorem physStep : PhysStep := by
  intro K hK G ⟨hG, hR, hS, hT, hD⟩ U x y f hb hf
  have : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K _
  have hc : ContinuousOn f (closure half) := hf.1.1.2
  have hU : f '' half = onSphere U := hf.1.1.1.2.2.1.image_eq
  have hne := nonempty_of_chart hf
  have htr : ∀ᵐ h ∂Word.bare.field K, (G h).trace = closure half := hS.mono fun h hh => hh.2.2.2.1
  have hon : ∀ v ∈ H, ∀ᵐ h ∂Word.bare.field K, Once (G h) v := fun v hv => by
    obtain ⟨z, hz, m, rfl⟩ := N44_1Fin.list_through hv
    exact (hD z hz).mono fun h hh => hh.1 m
  obtain ⟨z, hz, -⟩ := N44_1Fin.list_through (v := Complex.I) (by show 0 < Complex.I.im; simp)
  have hgr : ∀ᵐ h ∂Word.bare.field K, Grows U ((G h).map f) := by
    filter_upwards [htr, Phy.ae_once hG hon, hD z hz] with h h1 h2 h3
    exact transportStep U x y f hf _ h1.subset (Phy.grows_of h1 h2 hz h3)
  have hcl : ∀ᵐ h ∂Word.bare.field K, ((G h).map f).trace = closure (onSphere U) := htr.mono fun h h1 => by
    rw [N19_2.trace_map_eq h1.subset hc, h1, ← hU, Phy.closure_map hc Subset.rfl]
  obtain ⟨⟨g, hgm, hg⟩, h7⟩ := chartStep K U x y f hf
  have hYm : AEMeasurable (fun h => (G h).map f) (Word.bare.field K) := by
    have h8 := N17_2Chart.aemeasurable_map (P := (Word.bare.field K).map G) (g := f) (K := closure half) isClosed_closure.isCompact
      hc ?_
    · exact h8.comp_measurable hG
    · have hm : MeasurableSet {c : Curve | c.trace ⊆ closure half} := N12_1Fin.measurableSet_sub
      exact (ae_map_iff hG.aemeasurable hm).2 (htr.mono fun h h1 => h1.subset)
  have hYG : Recovers (Word.bare.field K) (fun h => (G h).map f) G := ⟨hYm, g, hgm, htr.mono fun h h1 => hg _ h1.subset⟩
  have hYi : Recovers (Word.bare.field K) (fun h => (G h).map f) id := Recovers.trans hYG hR
  have hiY : Recovers (Word.bare.field K) id fun h => (G h).map f := by
    obtain ⟨F, hF, hFe⟩ := hYm
    exact ⟨aemeasurable_id, F, hF, hFe.mono fun h hh => hh.symm⟩
  refine ⟨?_, ?_, hYi, fun a ha => ?_, fun v hv => ?_⟩
  · refine AEMeasurable.comp_aemeasurable (readStep U hb hne _ ?_) hYm
    obtain ⟨-, g', hg', hge⟩ := hYi
    exact Phy.ae_map_inv hYm hg' hge (p := fun c => onSphere U ⊆ c.trace ∧ Grows U c) (by
      filter_upwards [hcl, hgr] with h h1 h2 using ⟨h1.symm ▸ subset_closure, h2⟩)
  · filter_upwards [hcl, hgr] with h h1 h2
    exact ⟨h1, clockStep U hb hne _ (h1.symm ▸ subset_closure) h2, h2.1⟩
  · obtain ⟨hAm, B, hBm, hB⟩ := h7 a ha
    have h9 : Recovers (Word.bare.field K) id (fieldIn U f a K) := ⟨aemeasurable_id, _, hAm, ae_of_all _ fun _ => rfl⟩
    have h10 : Recovers (Word.bare.field K) (fieldIn U f a K) id := ⟨hAm.aemeasurable, B, hBm, ae_of_all _ fun x => hB x⟩
    exact ⟨Recovers.trans hYi h9, Recovers.trans h10 hiY⟩
  · filter_upwards [hT v hv, htr] with h h1 h2
    rw [← hU]
    exact Phy.projects_map hc hf.2 h2.subset h1

end IGBlueprint.Lib.N36_2Fin
#print axioms IGBlueprint.Lib.N36_2Fin.physStep
