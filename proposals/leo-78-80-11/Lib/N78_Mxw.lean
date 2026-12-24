import IGBlueprint.Lib.N78_MxwCod
import IGBlueprint.Lib.N78_MxwPic
import IGBlueprint.Lib.N78_Mxr
import IGBlueprint.Lib.N27_1FinDsA
import IGBlueprint.Lib.N11_3FinStpB

/-!
# Node 78.1: `ChordStepB` from `HeadStep`, `VanishStep`, `RepStep`, `SameStep`

Take the conditional law `κ` of the field given the record. For almost every record, `κ`-almost surely the lines (as curves), the edge and the head are those of the record (`fibre_eq`), so the
event "alive" is sure (`alive_fibre`), and the law of the rest given the record is its law under `κ` (`restrict_law`). Under `κ` the field in ANY tip chart has the law of the word `v`
(`N78_Mxr.chamber_law`), and `SameStep` identifies the rest with the flow line of this field. The exceptional set does not depend on the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxw
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- The three lines as curves. -/
def lines (zm zh : ℂ) (k : Three) : Curve × Curve × Curve := (N62_2Fin.curveOf zm k.1, k.2.1, N62_2Fin.curveOf zh k.2.2)

theorem lines_meas (zm zh : ℂ) : Measurable (lines zm zh) :=
  ((N62_2Fin.measurable_curveOf zm).comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_snd).prodMk ((N62_2Fin.measurable_curveOf zh).comp (measurable_snd.comp measurable_snd)))

theorem set_open (zm zh : ℂ) (r : Three × Curve) : IsOpen (H \ recSet zm zh r) :=
  QuantumZipper.isOpen_H.sdiff ((((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _)).union
    (ChartChoice.isClosed_finiteTrace _)).union (ChartChoice.isClosed_finiteTrace _))

/-- A tip chart is a chamber chart for the harmonic part. -/
theorem chamber_of {q : ℝ} {T : Set ℂ} {g : ℂ → ℝ} {F : SphereMap} {a : ℂ → ℝ} {v : Word} (hT : IsOpen (H \ T)) (hv : v.ready)
    (hc : ∃ z₀ ∈ H \ T, Extended F half (pt '' connectedComponentIn (H \ T) z₀)) (hl : Lift H (localCoord F) a)
    (hr : ∀ φ : HTest, regular hWin g φ = ∫ u, g u * φ u) (hm : ∀ u ∈ H, v.mean q u = g (localCoord F u) - chi q * a u) :
    ChamberChart q (H \ T) g (localCoord F) a v := by
  obtain ⟨z₀, hz, ⟨-, -, hb, -, hd⟩, -⟩ := hc
  have hval : ∀ u ∈ H, ∃ y ∈ connectedComponentIn (H \ T) z₀, F (pt u) = pt y ∧ localCoord F u = y := fun u hu => by
    obtain ⟨y, hy, e⟩ := hb.mapsTo ⟨u, hu, rfl⟩
    exact ⟨y, hy, e.symm, by show value (F (pt u)) = y; rw [← e]; rfl⟩
  refine ⟨hT, sdiff_subset, ⟨z₀, hz, ?_⟩, fun u hu => ?_, fun u hu u' hu' e => ?_, hl, hv.1, hr, fun u hu => (hm u hu).symm⟩
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨y, hy, -, e⟩ := hval u hu
      rw [e]; exact hy
    · intro hy
      obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hb.surjOn ⟨y, hy, rfl⟩
      exact ⟨u, hu, by show value (F (pt u)) = y; rw [e]; rfl⟩
  · obtain ⟨y, -, e, -⟩ := hval u hu
    exact (hd u ⟨u, hu, rfl⟩ (e ▸ OnePoint.coe_ne_infty y)).differentiableWithinAt
  · obtain ⟨y, -, e1, e2⟩ := hval u hu
    obtain ⟨y', -, e1', e2'⟩ := hval u' hu'
    have h1 : F (pt u) = F (pt u') := by rw [e1, e1', ← e2, ← e2', e]
    exact OnePoint.coe_injective (hb.injOn ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩ h1)

/-- The law of the image of the flow line up to the edge. -/
theorem flow_law {q : ℝ} (hq : ordinary q) {v : Word} (hv : v.ready) {F : SphereMap} (hF : ContinuousOn F (closure half)) {E : Set Sph} (hE : IsClosed E)
    {κ : Measure HField} {T : HField → HField} (hT : AEMeasurable T κ) (hκ : κ.map T = v.field q) :
    κ.map (fun h => ((graphPath q v (T h)).map F).through E) = flowTo q E F v := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have mX : Measurable (graphPath q v) := (N15_6.fieldGraph_graphPath hq.1 hv.1).1
  have mM := N14_4.measurable_mapOnTrace hK hF
  have mT : Measurable fun c : Curve => c.through E := N2_9.measurable_through hE
  have h1 : ∀ᵐ c ∂chordal q v, c.trace ⊆ closure half := N11_3Fin.ae_trace_half hq hv
  have e1 : inChart F (chordal q v) = (chordal q v).map (N14_4.mapOnTrace (closure half) F) :=
    Measure.map_congr (h1.mono fun c hc => (N14_4.mapOnTrace_apply hc).symm)
  have h2 : ∀ᵐ h ∂κ, (graphPath q v (T h)).trace ⊆ closure half := by
    rw [← N78_Mae.graph_law hq.1 hv.1, ← hκ] at h1
    exact ae_of_ae_map hT (ae_of_ae_map mX.aemeasurable h1)
  unfold flowTo
  rw [e1, Measure.map_map mT mM, ← N78_Mae.graph_law hq.1 hv.1, Measure.map_map (mT.comp mM) mX, ← hκ,
    AEMeasurable.map_map_of_aemeasurable ((mT.comp mM).comp mX).aemeasurable hT]
  refine Measure.map_congr (h2.mono fun h hh => ?_)
  show _ = (N14_4.mapOnTrace (closure half) F (graphPath q v (T h))).through E
  rw [N14_4.mapOnTrace_apply hh]

/-- **`ChordStepB` from the four steps.** -/
theorem chordStepB_of (hHead : HeadStep) (hVan : VanishStep) (hRep : RepStep) (hSame : SameStep) : ChordStepB := by
  intro p hp j σ zm zh hzm hzh Cn hCn S hS g hg E hE ν X K R A
  obtain ⟨𝒩, hNc, hNv, hsame⟩ := hSame
  have hq : flowing p.q := hp.1
  have hqo : ordinary p.q := ⟨hq.1, hq.2.le⟩
  have hw : (movingWord p j).ready := N78_Mst.moving_ready p hp j
  have : IsProbabilityMeasure ν := N7_1F.isProb_word _ _
  have hXm : Measurable X := (N15_6.fieldGraph_graphPath hqo.1 hw.1).1
  obtain ⟨-, R', hR', hRe, hgreen⟩ := hg.1
  have hK : AEMeasurable K ν := measurable_fst.comp_aemeasurable (⟨R', hR', hRe.symm⟩ : AEMeasurable R ν)
  have hA : NullMeasurableSet A ν := alive_null hK hXm hE hS
  have hG : AEMeasurable (fun h => (S.rest (X h)).through (E (K h))) (ν.restrict A) := rest_meas hqo hw hK hE hS
  refine ⟨hA, condDistrib (fun h => (S.rest (X h)).through (E (K h))) R' (ν.restrict A), inferInstance, ?_, ?_⟩
  · exact N7_3OnePass.given_congr_ae (N21_2.given_condDistrib hR'.aemeasurable hG) (ae_restrict_of_ae hRe) (Filter.EventuallyEq.refl _ _)
  -- what is read from the record
  obtain ⟨code, hcode, hcodeE⟩ := exists_code hE.2.1
  have hφ : Measurable fun r : Three × Curve => (code r.1, lines zm zh r.1, r.2) :=
    (hcode.comp measurable_fst).prodMk (((lines_meas zm zh).comp measurable_fst).prodMk measurable_snd)
  -- almost sure facts
  obtain ⟨c, hc, hN⟩ := hHead p.q hq (movingWord p j) hw S hS
  choose! Γ hΓ using hN
  have hΓ' : ∀ᵐ h ∂ν, ∀ N ∈ 𝒩, goes S (X h) → atOpening N p.q (headWord S (movingWord p j) (S.head (X h))) (Γ N (S.head (X h))) ∧
      Γ N (S.head (X h)) (restrictField N.middle.inside (inFrame p.q (headChart S (S.head (X h))) (headArg S (S.head (X h))) h)) = (c h).through N.inner.edge.trace :=
    (ae_ball_iff hNc).2 fun N hNN => hΓ N (hNv N hNN)
  have hfin : ∀ᵐ h ∂ν, (X h).finish ∉ half := by
    have h1 := N77_3Fin.Sup.ae_finish hqo hw
    rw [← N78_Mae.graph_law hqo.1 hw.1] at h1
    filter_upwards [ae_of_ae_map hXm.aemeasurable h1] with h h2 h3
    obtain ⟨z, hz, e⟩ := h3
    rcases h2 with h2 | ⟨s, x, -, h2, -⟩
    · exact OnePoint.coe_ne_infty z (e.trans h2)
    · have h4 : z = (x : ℂ) := OnePoint.coe_injective (e.trans h2)
      rw [h4] at hz
      exact lt_irrefl (0 : ℝ) (by have h5 : 0 < (x : ℂ).im := hz; rwa [Complex.ofReal_im] at h5)
  have eL := N78_Mco.seedCurve_eq (w := movingWord p j) (θ := 0) hq hzm
  have eH := N78_Mco.seedCurve_eq (w := movingWord p j) (θ := turn p j σ) hq hzh
  have hfacts := hRe.and (hfin.and (eL.and (eH.and (hc.and hΓ'))))
  filter_upwards [fibre_eq hR' hφ hfacts, restrict_law hR' hA hG,
    N78_Mxr.char_at N7_1F.hWin_adm hR' aemeasurable_id (ae_of_all _ fun h => ⟨set_open zm zh (R' h), sdiff_subset⟩) hgreen,
    hVan p hp j σ zm zh hzm hzh Cn hCn S hS g hg, hRep p hp j σ zm zh hzm hzh Cn hCn S hS g hg, ae_line (θ := 0) hq hzm, ae_line (θ := turn p j σ) hq hzh, hfacts]
    with h₀ hfib hres hchar hvan hrep lL lH f₀
  intro hA₀ hgo hok F v ⟨hv, hF0, hFE, hcomp, a, ha, hm⟩ hop
  obtain ⟨e₀, -, eL₀, eH₀, hc₀, -⟩ := f₀
  have hTT : IsClosed (threeTrace zm zh (K h₀)) := trace_sub_three _ _ _
  have hy₀ : (R h₀).2 = S.head (X h₀) := N7_2Girsanov.through_eq_self_of_disjoint ((head_miss hA₀).mono_right hok.1)
  set κ := condDistrib id R' ν (R' h₀) with hκ
  -- on the fibre the picture is the same
  have hsamepic : ∀ᵐ h ∂κ, E (K h) = E (K h₀) ∧ S.alive (E (K h)) (X h) ∧ S.head (X h) = (R h₀).2 := by
    filter_upwards [hfib] with h ⟨h1, e, hf, eL', eH', _⟩
    rw [e, e₀] at h1
    have h2 : code (K h) = code (K h₀) := congrArg Prod.fst h1
    have h3 : lines zm zh (K h) = lines zm zh (K h₀) := congrArg (fun z => z.2.1) h1
    have h4 : (R h).2 = (R h₀).2 := congrArg (fun z => z.2.2) h1
    have hEE : E (K h) = E (K h₀) := Set.ext fun x => hcodeE _ _ h2 x
    have hT : threeTrace zm zh (K h) = threeTrace zm zh (K h₀) := by
      have g1 : Ray.limitPath hWin zm (K h).1 = Ray.limitPath hWin zm (K h₀).1 := eL'.symm.trans ((congrArg Prod.fst h3).trans eL₀)
      have g2 : (K h).2.1 = (K h₀).2.1 := congrArg (fun z => z.2.1) h3
      have g3 : Ray.limitPath hWin zh (K h).2.2 = Ray.limitPath hWin zh (K h₀).2.2 := eH'.symm.trans ((congrArg (fun z => z.2.2) h3).trans eH₀)
      unfold threeTrace
      rw [g1, g2, g3]
    have h5 : (S.head (X h)).through (threeTrace zm zh (K h₀)) = (S.head (X h₀)).through (threeTrace zm zh (K h₀)) := by
      have h6 : (S.head (X h)).through (threeTrace zm zh (K h)) = (S.head (X h₀)).through (threeTrace zm zh (K h₀)) := h4
      rw [hT] at h6; exact h6
    obtain ⟨b1, b2, -⟩ := alive_fibre hTT hok.1 hA₀ hf h5
    exact ⟨hEE, hEE ▸ b1, b2.trans hy₀.symm⟩
  have hsure : ∀ᵐ h ∂κ, h ∈ A := hsamepic.mono fun h hh => hh.2.1
  -- the field in the tip chart
  have hprob : IsProbabilityMeasure κ := inferInstance
  have hch := chamber_of (set_open zm zh (R h₀)) hv hcomp ha hrep hm
  have hlaw : κ.map (inFrame p.q F a) = v.field p.q := by
    refine N78_Mxr.chamber_law hch ?_
    have h1 := hchar
    rw [e₀] at h1
    exact h1
  have hTm : AEMeasurable (inFrame p.q F a) κ := by
    obtain ⟨-, hAH, ⟨u, -, hC⟩, hd, hi, hl, -⟩ := hch
    exact (N27_1Fin.coord_meas (U := hWin) (A := hWin) (chi p.q) hd hi
      (fun z hz => hAH (connectedComponentIn_subset _ _ (hC ▸ mem_image_of_mem _ hz))) hl.1).aemeasurable
  -- the head
  have hgoes₀ : goes S (X h₀) := goes_of_alive hA₀
  have hhead : HeadOK (movingWord p j) (R h₀).2 (headChart S (R h₀).2) (headArg S (R h₀).2) (headWord S (movingWord p j) (R h₀).2) := by
    rw [hy₀]; exact (hc₀ hgoes₀).1
  have hident := hsame p.q hq (movingWord p j) (headWord S (movingWord p j) (R h₀).2) v (R h₀).2 zm zh (K h₀) (E (K h₀)) (headChart S (R h₀).2) F
    (headArg S (R h₀).2) a (g (R h₀)) hzm hzh lL lH (hE.1 _) hgo hok (hy₀ ▸ head_miss hA₀) hhead hv hop hF0 hFE hcomp ha hm
    (hvan (alive_mono hok.1 hA₀)) κ hprob hlaw c ?_ ?_
  · show condDistrib (fun h => (S.rest (X h)).through (E (K h))) R' (ν.restrict A) (R h₀) = _
    rw [show R h₀ = R' h₀ from e₀.symm, hres hsure, ← flow_law hqo hv hcomp.choose_spec.2.2 (hE.1 _) hTm hlaw]
    refine Measure.map_congr ?_
    filter_upwards [hident, hsamepic, hfib] with h i1 ⟨i2, i3, i4⟩ ⟨_, _, _, _, _, i5, _⟩
    show (S.rest (X h)).through (E (K h)) = _
    rw [i2, ← i1, ← (i5 (goes_of_alive i3)).2.2.2]
    show ((c h).map (headChart S (S.head (X h)))).through _ = _
    rw [i4]
  · filter_upwards [hsamepic, hfib] with h ⟨_, i3, _⟩ ⟨_, _, _, _, _, i5, _⟩
    exact ⟨(i5 (goes_of_alive i3)).2.1, (i5 (goes_of_alive i3)).2.2.1⟩
  · intro N hNN
    have h1 : ∀ᵐ h ∂κ, atOpening N p.q (headWord S (movingWord p j) (R h₀).2) (Γ N (R h₀).2) ∧
        Γ N (R h₀).2 (restrictField N.middle.inside (inFrame p.q (headChart S (R h₀).2) (headArg S (R h₀).2) h)) = (c h).through N.inner.edge.trace := by
      filter_upwards [hsamepic, hfib] with h ⟨_, i3, i4⟩ ⟨_, _, _, _, _, _, i6⟩
      have h2 := i6 N hNN (goes_of_alive i3)
      rw [i4] at h2
      exact h2
    exact ⟨Γ N (R h₀).2, h1.exists.choose_spec.1, h1.mono fun h hh => hh.2⟩

end IGBlueprint.Lib.N78_Mxw
