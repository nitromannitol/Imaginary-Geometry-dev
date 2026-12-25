import MoT.S09B2AE
import MoT.S09B2AF
import MoT.S09B2AG
import MoT.S08K
import MoT.S07I
import MoT.AncBTest2
import MoT.Sk09Def

/-!
# Piece 9b2a: the cut at the inward time zero (`12-inward.tex` lines 31 to 43)

The field in the current disk (7.9, that is 7.2 at `t = 0`) is read in the strip chart with its cut at time
zero (8g, part G); the pin of part C is a function of the observations; 6.1 and 6.2 (part F) give modes, law and independence. The same field is the chart
of the plane field in the slit plane: from there come the area (part D), the sections (part E) and the finite left part (8k2).
Piece 9g1 is `lists_determine_chain` in part B.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2A

open Anc Anc6 Anc7 Sk09 S03S2

theorem meas_first {α : Type} [MeasurableSpace α] {G : α × ℂ → ℂ} (hG : Measurable G) (z : ℂ) : Measurable fun a => G (a, z) :=
  hG.comp (measurable_id.prodMk measurable_const)

theorem meas_tip : Measurable[drivenBy 0] fun a : PlaneRay => rayTip a 0 := by
  have h : Measurable[drivenBy 0] fun a : PlaneRay => fun s : Ici (-(0 : ℝ)) => (cis (a.w s), a.X s) := comap_measurable _
  exact ((measurable_pi_apply (⟨-(0 : ℝ), self_mem_Ici⟩ : Ici (-(0 : ℝ)))).fst).comp h

theorem rest_shift (h : PlaneField) (c : ℝ) : restrictField deletedPlane (shift h c) = shift (restrictField deletedPlane h) c := by
  show restrictField deletedPlane (h + regular ⊤ fun _ => c) = _
  rw [rest_add le_top, rest_reg le_top (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
  rfl

/-- **Area, sections and left part**, for one sample point. -/
theorem area_part {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (hg : Sk03.AreaGood γ (restrictField deletedPlane h))
    (hs : diffuseSupport (points deletedPlane) (qArea γ (restrictField deletedPlane h))) {ψ : ℂ → ℂ} (hψ : Conf ψ quantumStrip deletedPlane) (c : ℝ)
    (h0 : ∀ x : ℝ, qArea γ (chg γ quantumStrip ψ h) {z | z.re = x} = 0)
    (hb : Bornology.IsBounded (ψ '' {z ∈ points quantumStrip | z.re ≤ 1})) (hf : ∀ r : ℝ, planeArea γ (shift h c) (Metric.ball 0 r) < ⊤) :
    AreaReadings γ (chg γ quantumStrip ψ (shift h c)) ∧ (∀ x : ℝ, qArea γ (chg γ quantumStrip ψ (shift h c)) {z | z.re = x} = 0) ∧
      qArea γ (chg γ quantumStrip ψ (shift h c)) {z | z.re ≤ 1} < ⊤ := by
  obtain ⟨g1, g2, -, -⟩ := good_shift hγ hg hs c
  have e : chg γ quantumStrip ψ (shift h c) = chg γ quantumStrip ψ (shift (restrictField deletedPlane h) c) := by
    rw [← rest_shift, chg_rest γ hψ le_top]
  refine ⟨e ▸ readings hγ g1 g2 hψ, fun x => ?_, ?_⟩
  · have k1 := (S03A4.area_chart hγ hg hψ).1
    have k2 := (good_shift hγ k1 (readings hγ hg hs hψ).diffuse c).2.2.1
    rw [e, Anc8.chg_shift hψ]
    refine k2 ?_
    rw [chg_rest γ hψ le_top]; exact h0 x
  · obtain ⟨r, hr⟩ := hb.subset_ball 0
    have hm : MeasurableSet {z ∈ points quantumStrip | z.re ≤ 1} :=
      quantumStrip.isOpen.measurableSet.inter (measurableSet_le Complex.measurable_re measurable_const)
    refine (measure_mono (t := {z ∈ points quantumStrip | z.re ≤ 1} ∪ (points quantumStrip)ᶜ) fun z hz => ?_).trans_lt
      ((measure_union_le _ _).trans_lt ?_)
    · by_cases hu : z ∈ points quantumStrip
      · exact Or.inl ⟨hu, hz⟩
      · exact Or.inr hu
    rw [compl_null, add_zero, e, (S03A4.area_chart hγ g1 hψ).2 _ (fun _ hz => hz.1) hm, ← rest_shift]
    exact (measure_mono hr).trans_lt (hf r)

/-- **9b2a, the cut at time zero.** -/
theorem cut_at_zero : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PlaneRay} {h : Ω → PlaneField} (E : InwardPair γ w P a h),
    ∃ (c : Ω → ℝ) (H : Ω → Fld quantumStrip), AEMeasurable c P ∧
      (∀ᵐ ω ∂P, ∃ ψ, S08G.SlitChart (a ω) ψ ∧ H ω = chg γ quantumStrip ψ (shift (h ω) (c ω))) ∧
      ∃ 𝒪 : MeasurableSpace Ω, @CutFuture γ (wedgeDrift γ w) Ω 𝒪 mΩ P H := by
  intro γ w hγ hw Ω mΩ P a h E
  have hγ0 := hγ.1
  have hk0 : 0 < γ ^ 2 := pow_pos hγ0 2
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hw0 : 0 < w := (half_pos hk0).trans_le hw
  have hP : IsProbabilityMeasure P := E.field.prob
  obtain ⟨G, hG, hGa⟩ := chart_data hk0 hk hw
  rw [← E.law] at hGa
  have hGo := ae_of_ae_map E.meas.aemeasurable hGa
  have hca : Measurable[(drivenBy 0).comap a, drivenBy 0] a := comap_measurable a
  have hF : ∀ z ∈ points quantumStrip, Measurable[(drivenBy 0).comap a] fun ω => G (a ω, z) := fun z _ =>
    (@meas_first PlaneRay (drivenBy 0) G hG z).comp hca
  have hV : Measurable[drivenBy 0] fun a : PlaneRay => rayForce a 0 := by
    have := S08G.meas_force 0; rwa [neg_zero] at this
  obtain ⟨c, hc, hHm, hmod, hlaw, hO⟩ := cut_field hγ (S07I.field_in_disk hγ hw0 E 0) hF (meas_tip.comp hca) (hV.comp hca)
    (hGo.mono fun ω ⟨_, _, _, _, h⟩ => h)
  have hR := S07I.ae_conf hγ0 hw0 E 0
  let ψ : Ω → ℂ → ℂ := fun ω z => rayChart (a ω) 0 (G (a ω, z))
  have hψ : ∀ᵐ ω ∂P, S08G.SlitChart (a ω) (ψ ω) ∧ Conf (ψ ω) quantumStrip deletedPlane ∧
      Bornology.IsBounded (ψ ω '' {z ∈ points quantumStrip | z.re ≤ 1}) := by
    filter_upwards [hGo] with ω ⟨χ, h1, h2, h3, _⟩
    have e : EqOn (ψ ω) χ (points quantumStrip) := h3
    have h4 : S08G.SlitChart (a ω) (ψ ω) :=
      ⟨h1.diff.congr e, h1.bij.congr e.symm, h1.neg.congr' (eventually_of_mem S08G.mem_endNeg fun z hz => (e hz).symm),
        h1.pos.congr' (eventually_of_mem S08G.mem_endPos fun z hz => (e hz).symm)⟩
    refine ⟨h4, ⟨h4.diff, h4.bij.injOn, fun z hz => ?_⟩, ?_⟩
    · rw [points_deleted]; exact (h4.bij.mapsTo hz).1
    · rw [(e.mono fun _ hz => hz.1 : EqOn (ψ ω) χ {z ∈ points quantumStrip | z.re ≤ 1}).image_eq]; exact h2 1
  have hH : ∀ᵐ ω ∂P, chg γ quantumStrip (fun z => G (a ω, z)) (shift (fieldInDisk γ (a ω) (h ω) 0) (c ω)) =
      chg γ quantumStrip (ψ ω) (shift (h ω) (c ω)) := by
    filter_upwards [hGo, hR] with ω ⟨_, _, _, _, h1⟩ h2
    rw [fieldInDisk, ← Anc8.chg_shift h2, chg_comp γ h2 h1.conf]; rfl
  have hkψ : ∀ z ∈ points quantumStrip, S05M6.KnownBy (MeasurableSpace.comap a inferInstance) P fun ω => ψ ω z := fun z hz =>
    known_at (D := points dWin) (fun z hz => S07I.known_chart hγ0 hw0 E 0 hz)
      (S05M6.KnownBy.of_measurable ((hF z hz).mono (MeasurableSpace.comap_mono (S07G.drivenBy_le 0)) le_rfl))
      (by filter_upwards [hGo, hR] with ω ⟨_, _, _, _, h1⟩ h2 using ⟨h1.conf.maps hz, h2.diff.continuousOn⟩)
  have hm : AEMeasurable h P := by have := E.field.meas; rwa [Measure.restrict_univ] at this
  have hgood := ae_of_ae_map hm (good_plane hγ (isFree_of_pair E))
  have hsect := sect_random hγ E (hψ.mono fun _ h => h.2.1) hkψ
  have hfin := (S08K.n8k2 hγ hw0).2.1 Ω P a h E
  have hall : ∀ᵐ ω ∂P, AreaReadings γ (chg γ quantumStrip (ψ ω) (shift (h ω) (c ω))) ∧
      (∀ x : ℝ, qArea γ (chg γ quantumStrip (ψ ω) (shift (h ω) (c ω))) {z | z.re = x} = 0) ∧
      qArea γ (chg γ quantumStrip (ψ ω) (shift (h ω) (c ω))) {z | z.re ≤ 1} < ⊤ := by
    filter_upwards [hgood, hψ, hsect, hfin] with ω h1 h2 h3 h4 using area_part hγ h1.1 h1.2 h2.2.1 (c ω) h3 h2.2.2 fun r => (h4 (c ω)).2.1 r
  have r0 : ∀ᵐ ω ∂P, ∃ χ, S08G.SlitChart (a ω) χ ∧ chg γ quantumStrip (fun z => G (a ω, z)) (shift (fieldInDisk γ (a ω) (h ω) 0) (c ω)) =
      chg γ quantumStrip χ (shift (h ω) (c ω)) := by
    filter_upwards [hψ, hH] with ω h1 h2 using ⟨ψ ω, h1.1, h2⟩
  have r1 : ∀ᵐ ω ∂P, AreaReadings γ (chg γ quantumStrip (fun z => G (a ω, z)) (shift (fieldInDisk γ (a ω) (h ω) 0) (c ω))) := by
    filter_upwards [hall, hH] with ω h1 h2; rw [h2]; exact h1.1
  have r2 : ∀ᵐ ω ∂P, ∀ x : ℝ,
      qArea γ (chg γ quantumStrip (fun z => G (a ω, z)) (shift (fieldInDisk γ (a ω) (h ω) 0) (c ω))) {z | z.re = x} = 0 := by
    filter_upwards [hall, hH] with ω h1 h2; rw [h2]; exact h1.2.1
  have r3 : ∀ᵐ ω ∂P, qArea γ (chg γ quantumStrip (fun z => G (a ω, z)) (shift (fieldInDisk γ (a ω) (h ω) 0) (c ω))) {z | z.re ≤ 1} < ⊤ := by
    filter_upwards [hall, hH] with ω h1 h2; rw [h2]; exact h1.2.2
  refine ⟨c, _, hc, r0, ?_⟩
  obtain ⟨𝒪, hle, hkn, hind⟩ := hO
  exact ⟨𝒪, @CutFuture.mk _ _ _ 𝒪 mΩ P _ hP hle hHm hmod hkn hlaw hind r1 r2 r3⟩

end MoT.S09B2A
