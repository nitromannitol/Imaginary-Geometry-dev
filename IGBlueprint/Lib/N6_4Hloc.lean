import IGBlueprint.Lib.N6_4Trans
import IGBlueprint.Lib.N6_4Common
import IGBlueprint.Lib.N6_4Holder
import IGBlueprint.Lib.N5_3PhysicalHolder
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N14_1

/-! Node 6.4, the local common part of the changed pockets. The auxiliary
chordal law carried by the first pocket's normalized chart through the lens is
absolutely continuous with respect to both side disk laws: for the first pocket
through the lens chart, for the second through the lens chart read in the second
pocket. The normalized words of the two pockets read the same marks along the
common base. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3

/-! ### The normalized pocket words -/

/-- The right marks of the normalized pocket word. -/
def pmarks (p : Pocket) (w : Word) : Marks := sortedPullMarks (pocketRadius p) (w.atSide p.side)

theorem swap_swap' (w : Word) : w.swap.swap = w := by
  cases w
  simp [Word.swap, Function.comp_def]

theorem legal_of_swap {w : Word} (h : w.swap.legal) : w.legal := by
  refine ⟨?_, fun e r hr => ?_⟩
  · have := N15_3.ordered_swap h.1
    rwa [swap_swap'] at this
  · have := h.2 e.opp r hr
    rw [N5_4.cum_swap] at this
    cases e <;> exact this

theorem pocketWord_right {p : Pocket} (h : p.side = .right) (w : Word) (b : ℝ) :
    pocketWord p w b = tgtWord b (pmarks p w) := by
  unfold pocketWord pmarks tgtWord
  rw [h]
  rfl

theorem pocketWord_left {p : Pocket} (h : p.side = .left) (w : Word) (b : ℝ) :
    pocketWord p w b = (tgtWord b (pmarks p w)).swap := by
  unfold pocketWord pmarks tgtWord Word.swap
  rw [h]
  simp [Side.select]

theorem nchart_right {p : Pocket} (h : p.side = .right) : nchart p = p.chart := by
  unfold nchart
  rw [h]
  rfl

theorem nchart_left {p : Pocket} (h : p.side = .left) : nchart p = p.chart ∘ mirror := by
  unfold nchart
  rw [h]
  rfl

theorem tgt_legal_of {p : Pocket} {w : Word} {b : ℝ} (h : (pocketWord p w b).legal) :
    (tgtWord b (pmarks p w)).legal := by
  rcases hs : p.side with _ | _
  · rw [pocketWord_left hs] at h
    exact legal_of_swap h
  · rwa [pocketWord_right hs] at h

/-- The side disk law in the right normalized chart. -/
theorem sideLaw_eq {k : ℝ} (hk : 0 < k) {c : Curve} {p : Pocket} (hp : p.ofChord c) {w : Word}
    {b : ℝ} (hu : (tgtWord b (pmarks p w)).ordered) :
    inChart p.chart (chordal k (pocketWord p w b)) =
      inChart (nchart p) (chordal k (tgtWord b (pmarks p w))) := by
  rcases hs : p.side with _ | _
  · rw [pocketWord_left hs, nchart_left hs, N15_3.chordal_swap hk hu,
      ← N1_1.map_eq_cmap' N1_1.iso_mirror]
    show inChart p.chart (inChart mirror (chordal k _)) = _
    exact N17_2Comp.inChart_inChart (N3_2.ae_trace hk hu) (chart_cont hp)
      N1_1.iso_mirror.continuous.continuousOn (mapsTo_toRight .left)
  · rw [pocketWord_right hs, nchart_right hs]

theorem ac_map_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α}
    (h : μ ≪ ν) {f : α → β} (hf : AEMeasurable f ν) : μ.map f ≪ ν.map f := by
  rw [Measure.map_congr (h.ae_le hf.ae_eq_mk), Measure.map_congr hf.ae_eq_mk]
  exact h.map hf.measurable_mk

/-! ### Reading marks along the common base -/

theorem pocketRadius_eq_nchart (p : Pocket) (r : ℝ) :
    pocketRadius p r = |(value (nchart p (realPt r))).re| := by
  unfold pocketRadius Pocket.atReal nchart
  rw [Function.comp_apply, toRight_realPt]

theorem radius_eq {p q : Pocket} {y r : ℝ} (h : nchart q (realPt r) = nchart p (realPt y)) :
    pocketRadius q r = pocketRadius p y := by
  rw [pocketRadius_eq_nchart, pocketRadius_eq_nchart, h]

theorem tgt_cum_pos {c : Curve} {p : Pocket} (hp : p.ofChord c) (w : Word) (b : ℝ) {r : ℝ}
    (hr : 0 < r) : (tgtWord b (pmarks p w)).cum .right r = w.cum p.side (pocketRadius p r) := by
  rw [← pocketWord_cum_pos hp (pocket_atReal_strictMono hp) w b hr]
  rcases hs : p.side with _ | _
  · rw [pocketWord_left hs]
    exact (N5_4.cum_swap _ .left r).symm
  · rw [pocketWord_right hs]

theorem mem_sortedPullMarks {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    {l : Marks} {v : ℝ × ℝ} (hv : v ∈ l) {y : ℝ} (hy : 0 < y) (he : F y = |v.1|) :
    (y, v.2) ∈ sortedPullMarks F l := by
  unfold sortedPullMarks pullMarks
  refine List.mem_mergeSort.2 (List.mem_filterMap.2 ⟨v, hv, ?_⟩)
  rcases pullThreshold_spec hc hm |v.1| with ⟨r, hr, hFr, hq⟩ | ⟨hq, hlt⟩ | ⟨hq, hlt⟩
  · have e : r = y := hm.injOn hr hy (hFr.trans he.symm)
    rw [hq, e]
    rfl
  · exfalso
    have := hlt y hy
    rw [he] at this
    exact lt_irrefl _ this
  · exfalso
    have := hlt y hy
    rw [he] at this
    exact lt_irrefl _ this

theorem marks_transfer {c d : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord d)
    (hs : p.side = q.side) (w : Word) (b : ℝ) {y r : ℝ} (hy : 0 < y) (hr : 0 < r)
    (h : nchart q (realPt r) = nchart p (realPt y)) (hm : r ∈ (tgtWord b (pmarks q w)).marks) :
    y ∈ (tgtWord b (pmarks p w)).marks := by
  rcases (N7_1H.mem_marks _ _).1 hm with h0 | ⟨m, hm', he⟩ | ⟨m, hm', he⟩
  · linarith
  · have e : m = (0, b) := List.mem_singleton.1 hm'
    rw [e] at he
    have he' : (0 : ℝ) = r := he
    linarith
  · have hpos : 0 < m.1 := by rw [he]; exact hr
    obtain ⟨v, hv, hFv⟩ := sortedPullMarks_source (continuousOn_pocketRadius hq)
      (strictMonoOn_pocketRadius hq (pocket_atReal_strictMono hq)) hm' hpos
    rw [he, radius_eq h] at hFv
    have hv' : v ∈ w.atSide p.side := by rw [hs]; exact hv
    have hmem := mem_sortedPullMarks (continuousOn_pocketRadius hp)
      (strictMonoOn_pocketRadius hp (pocket_atReal_strictMono hp)) hv' hy hFv
    exact (N7_1H.mem_marks _ _).2 (Or.inr (Or.inr ⟨(y, v.2), hmem, rfl⟩))

theorem cum_transfer {c d : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord d)
    (hs : p.side = q.side) (w : Word) (b : ℝ) {y r : ℝ} (hy : 0 < y) (hr : 0 < r)
    (h : nchart q (realPt r) = nchart p (realPt y)) :
    (tgtWord b (pmarks p w)).cum .right y = (tgtWord b (pmarks q w)).cum .right r := by
  rw [tgt_cum_pos hp w b hy, tgt_cum_pos hq w b hr, radius_eq h, hs]

theorem sum_filterMap {α β : Type*} (φ : α → Option β) (h : β → ℝ) (l : List α) :
    ((l.filterMap φ).map h).sum = (l.map fun a => ((φ a).map h).getD 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases hφ : φ a with _ | x
    · simp [List.filterMap_cons, hφ, ih]
    · simp [List.filterMap_cons, hφ, ih]

open Classical in
theorem pull_contrib {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    (v : ℝ × ℝ) :
    (((pullThreshold F |v.1|).map fun q => (q, v.2)).map
        fun m : ℝ × ℝ => if |m.1| ≤ 0 then m.2 else 0).getD 0 =
      if ∀ r ∈ Ioi (0 : ℝ), |v.1| < F r then v.2 else 0 := by
  rcases pullThreshold_spec hc hm |v.1| with ⟨r, hr, hFr, hq⟩ | ⟨hq, hlt⟩ | ⟨hq, hlt⟩
  · rw [hq]
    have h1 : ¬ |r| ≤ 0 := by
      rw [abs_of_pos (show (0 : ℝ) < r from hr)]
      exact not_le.2 hr
    have h2 : ¬ ∀ r' ∈ Ioi (0 : ℝ), |v.1| < F r' := fun h => by
      have := h r hr
      rw [hFr] at this
      exact lt_irrefl _ this
    simp only [Option.map_some, Option.getD_some, if_neg h1, if_neg h2]
  · rw [hq]
    simp only [Option.map_some, Option.getD_some, abs_zero, le_refl, if_true, if_pos hlt]
  · rw [hq]
    have h2 : ¬ ∀ r' ∈ Ioi (0 : ℝ), |v.1| < F r' := fun h =>
      lt_asymm (h 1 (show (0 : ℝ) < 1 from one_pos)) (hlt 1 (show (0 : ℝ) < 1 from one_pos))
    simp only [Option.map_none, Option.getD_none, if_neg h2]

open Classical in
theorem cum_zero_pull {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    (b : ℝ) (l : Marks) :
    (tgtWord b (sortedPullMarks F l)).cum .right 0 =
      (l.map fun v => if ∀ r ∈ Ioi (0 : ℝ), |v.1| < F r then v.2 else 0).sum := by
  rw [tgt_cum_right_eq]
  unfold sortedPullMarks
  rw [((List.mergeSort_perm _ _).map _).sum_eq]
  unfold pullMarks
  rw [sum_filterMap]
  congr 1
  exact List.map_congr_left fun v _ => pull_contrib hc hm v

theorem base_preimage {q : Pocket} {Y : Sph} (hY : Y ∈ q.base) :
    ∃ r : ℝ, 0 < r ∧ nchart q (realPt r) = Y := by
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hY
  refine ⟨q.side.sign * x, hx, ?_⟩
  show q.chart (q.side.toRight (realPt (q.side.sign * x))) = q.chart (realPt x)
  rw [toRight_realPt, ← mul_assoc, sign_mul_self, one_mul]

open Classical in
theorem cum_zero_transfer {c d : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord d)
    (hs : p.side = q.side) (hbase : p.base = q.base) (w : Word) (b : ℝ) :
    (tgtWord b (pmarks p w)).cum .right 0 = (tgtWord b (pmarks q w)).cum .right 0 := by
  have hFG : ∀ r : ℝ, 0 < r → ∃ r', 0 < r' ∧ pocketRadius q r' = pocketRadius p r := fun r hr => by
    have hb := nchart_base (p := p) hr
    rw [hbase] at hb
    obtain ⟨r', hr', e⟩ := base_preimage hb
    exact ⟨r', hr', radius_eq e⟩
  have hGF : ∀ r : ℝ, 0 < r → ∃ r', 0 < r' ∧ pocketRadius p r' = pocketRadius q r := fun r hr => by
    have hb := nchart_base (p := q) hr
    rw [← hbase] at hb
    obtain ⟨r', hr', e⟩ := base_preimage hb
    exact ⟨r', hr', radius_eq e⟩
  unfold pmarks
  rw [cum_zero_pull (continuousOn_pocketRadius hp)
      (strictMonoOn_pocketRadius hp (pocket_atReal_strictMono hp)),
    cum_zero_pull (continuousOn_pocketRadius hq)
      (strictMonoOn_pocketRadius hq (pocket_atReal_strictMono hq)), hs]
  congr 1
  refine List.map_congr_left fun v _ => if_congr ?_ rfl rfl
  constructor
  · intro h r hr
    obtain ⟨r', hr', e⟩ := hGF r hr
    rw [← e]
    exact h r' hr'
  · intro h r hr
    obtain ⟨r', hr', e⟩ := hFG r hr
    rw [← e]
    exact h r' hr'

/-! ### The local common part -/

/-- **The local hypothesis of the common part.** -/
theorem hloc_of {k b : ℝ} (hk : flowing k) {s : Side} {w : Word} (hw : w.ordered)
    (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) (hb : -2 < b) {c d : Curve}
    (hc : Holder c s w) (hd : Holder d s w) (E : EndsData s c d) (C : SideDisks s c)
    (D : SideDisks s d) (hpa : (sideRepresentative C).first < E.a)
    (hpb : E.b < (sideRepresentative C).last) (hqu : (sideRepresentative D).first < E.u)
    (hqv : E.v < (sideRepresentative D).last) :
    ∃ ν : Measure Curve, IsProbabilityMeasure ν ∧
      ν ≪ sideDiskLaw k (sideWord w s) b C ∧ ν ≪ sideDiskLaw k (sideWord w s) b D := by
  obtain ⟨hp, hps, -⟩ := side_rep_info C
  obtain ⟨hq, hqs, -⟩ := side_rep_info D
  have hw' : (sideWord w s).legal := sideWord_legal hw hl
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have h41 : N4_6.Launch41 k := fun N A B hN hA hB hAB => by
    have hE := N4_1.experiment_equiv_actual_record hk.1 hN hA hB hAB
    exact ⟨hE, N4_1.agreement_common hk.1 hN hA hB hE⟩
  have hcc : c.Simple ∧ halfChord c := ⟨hc.1, hc.2.1⟩
  have hdd : d.Simple ∧ halfChord d := ⟨hd.1, hd.2.1⟩
  obtain ⟨hK, hKH, hK0⟩ := badSet_props E hp hps
  obtain ⟨ρ, γ, hL, -, hav⟩ := exists_lens_avoid hK hKH hK0 one_pos
  have S : LensSetup E (sideRepresentative C) (sideRepresentative D) ρ γ :=
    ⟨hcc, hdd, hp, hps, hpa, hpb, hq, hqs, hqu, hqv, hL, hav⟩
  have huC := tgt_legal_of (representative_word hw' hb C).1
  have huD := tgt_legal_of (representative_word hw' hb D).1
  have hbase := base_eq E hcc hdd hp hps hpa hpb hq hqs hqu hqv
  have hside := S.sides
  have hA : (auxWord ρ γ b (pmarks (sideRepresentative C) (sideWord w s))).ordered :=
    (auxWord_legal hL hb huC).1
  have htrA := N3_2.ae_trace hk.1 hA
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hA
  have hgc : ContinuousOn (nchart (sideRepresentative C) ∘ lensSph ρ γ) (closure half) :=
    (nchart_cont hp).comp (continuousOn_lensSph hL) (mapsTo_lensSph hL)
  refine ⟨(chordal k (auxWord ρ γ b (pmarks (sideRepresentative C) (sideWord w s)))).map
    (fun c => c.map (nchart (sideRepresentative C) ∘ lensSph ρ γ)), ?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff (N14_1.aemeasurable_map_chordal hk.1 hA hgc)).2
      inferInstance
  · have e1 := N17_2Comp.inChart_inChart htrA (nchart_cont hp) (continuousOn_lensSph hL)
      (mapsTo_lensSph hL)
    unfold inChart at e1
    rw [← e1]
    unfold sideDiskLaw
    rw [sideLaw_eq hk.1 hp huC.1]
    exact ac_map_ae (lens_ac hko h41 hL hb huC)
      (N14_1.aemeasurable_map_chordal hk.1 huC.1 (nchart_cont hp))
  · have e2 := N17_2Comp.inChart_inChart htrA (nchart_cont hq) (ΦD_cont S)
      (fun Y hY => (ΦD_spec S hY).1)
    have e3 : (chordal k (auxWord ρ γ b (pmarks (sideRepresentative C) (sideWord w s)))).map
        (fun c => c.map (nchart (sideRepresentative C) ∘ lensSph ρ γ)) =
        inChart (nchart (sideRepresentative D))
          (inChart (ΦD (sideRepresentative C) (sideRepresentative D) ρ γ)
            (chordal k (auxWord ρ γ b (pmarks (sideRepresentative C) (sideWord w s))))) := by
      rw [e2]
      unfold inChart
      refine Measure.map_congr ?_
      filter_upwards [htrA] with c hc
      exact N17_2Chart.map_congr hc fun Y hY => (ΦD_spec S hY).2.symm
    rw [e3]
    unfold sideDiskLaw
    rw [sideLaw_eq hk.1 hq huD.1]
    exact ac_map_ae (lensD_ac S hko h41 hb huC huD
      (cum_zero_transfer hp hq hside hbase _ b)
      (fun y r hy hr h hm => marks_transfer hp hq hside _ b hy hr h hm)
      (fun y r hy hr h => cum_transfer hp hq hside _ b hy hr h))
      (N14_1.aemeasurable_map_chordal hk.1 huD.1 (nchart_cont hq))

end IGBlueprint.Lib.N6_4
