import IGBlueprint.Lib.N18_1FinCouCore
import IGBlueprint.Lib.N18_1FinKap
import IGBlueprint.Lib.N34_5FinDskLaw

/-!
# Node 18.1: the coupling of the critical counterflow

`critCoupling : CritCoupling`. Let `S` be the strip field with mean `(λ' - 2λ) Re z` at the parameter `K`,
`c` the path of its upward reading, and `T = S - E c` with `E` from `crit_fields`. Then `T` has the
opposite mean, and the path of its downward reading is `c` reversed. The coupling is `(c, -S, -T)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N9_5Fin

theorem dual_dual {K : ℝ} (hK : 0 < K) : dual (dual K) = K := by
  unfold dual; field_simp

theorem weight_crit {K : ℝ} (hK : 0 < K) : stripWeight K (lp K - 2 * lam K) = crit K := by
  have h1 := lam_quarter hK
  have h2 := (lam_pos hK).ne'
  have h3 : (lp K - 2 * lam K) / lam K = K / 4 - 2 := by rw [← h1]; field_simp
  unfold stripWeight crit
  rw [h3]; ring

theorem meas_neg {U : Window} : Measurable fun T : Fld U => -T :=
  N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg

theorem crit_coupling {K : ℝ} (hK : narrow K) (hML : MeanLimit K) (hMF : MeanFlip K) :
    HasStripCoupling K (crit K) (-(lp K - 2 * lam K)) (2 * lp K) true := by
  have hK0 : 0 < K := by linarith [hK.1]
  set A := lp K - 2 * lam K with hA
  have hw : (cw K).ordered := ordered_cw K
  have hww : Word.adjacent (stripWeight K A) (stripWeight K A) = cw K := by rw [weight_crit hK0]
  obtain ⟨E, hEm, hEb, hEf, hΨ, hC⟩ := crit_fields hK hML hMF
  have hEc : ∀ c, Measurable (E c) := fun c => hEm.comp (measurable_id.prodMk measurable_const)
  set ρ₁ := gffLaw Vstrip (verticalMean A A) with hρ₁
  set ρ₂ := gffLaw Vstrip (fun z => -verticalMean A A z) with hρ₂
  have : IsProbabilityMeasure ρ₁ := N9_5.prob_up _ _
  obtain ⟨hG, hg⟩ := N15_6.fieldGraph_graphPath hK0 hw
  set G := graphPath K (cw K)
  have hce := N17_2Rev.measurable_changeEnds
  set P₁ : Fld Vstrip → Curve := fun S => G (upF K S) with hP₁
  have hP₁m : Measurable P₁ := hG.comp (meas_up K)
  have hcen : Measurable fun x : Curve × Fld Vstrip => cen (E x.1) x.2 := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    simp only [cen_apply (hEc _) (hEb _)]
    refine ((N25_2.measurable_eval _).comp measurable_snd).sub (Measurable.comp (g := fun c : Curve =>
      ∫ z, E c (stripToH z) * φ z) ?_ measurable_fst)
    have h4 : Measurable fun x : Curve × ℂ => E x.1 (stripToH x.2) * φ x.2 :=
      (hEm.comp ((meas_toH.comp measurable_snd).prodMk measurable_fst)).mul
        (φ.continuous.measurable.comp measurable_snd)
    exact h4.stronglyMeasurable.integral_prod_right'.measurable
  set S₂ : Fld Vstrip → Fld Vstrip := fun S => cen (E (P₁ S)) S with hS₂
  have hS₂m : Measurable S₂ := hcen.comp (hP₁m.prodMk measurable_id)
  have hup : ρ₁.map (upF K) = (paired K (cw K)).map Prod.snd := by
    rw [N37_3.paired_snd hK0 hw, ← hww]; exact up_law hK0 _ _
  have hPm : Measurable fun S => (P₁ S, upF K S) := hP₁m.prodMk (meas_up K)
  have hpair : ρ₁.map (fun S => (P₁ S, upF K S)) = paired K (cw K) := by
    have hm : Measurable fun h : HField => (G h, h) := hG.prodMk measurable_id
    have e1 : ρ₁.map (fun S => (P₁ S, upF K S)) = (ρ₁.map (upF K)).map fun h => (G h, h) :=
      (Measure.map_map hm (meas_up K)).symm
    rw [e1, hup]
    refine (Measure.map_map hm measurable_snd).trans ?_
    refine Eq.trans (Measure.map_congr ?_) Measure.map_id
    filter_upwards [hg] with p hp
    exact Prod.ext hp rfl
  have hP₁law : ρ₁.map P₁ = chordal K (cw K) := by
    rw [← N4_5ZT.paired_fst hK0 hw, ← hpair]
    exact (Measure.map_map measurable_fst hPm).symm
  have hQm : Measurable fun S => (changeEnds (P₁ S), dnF K (S₂ S)) :=
    (hce.comp hP₁m).prodMk ((meas_dn K).comp hS₂m)
  have hpair₂ : ρ₁.map (fun S => (changeEnds (P₁ S), dnF K (S₂ S))) = paired K (cw K) := by
    refine Eq.trans ?_ hC
    rw [← hpair]
    refine Eq.trans ?_ (Measure.map_map hΨ hPm).symm
    congr 1; funext S
    exact Prod.ext rfl (dn_cen (hEc _) (hEb _) S)
  have hS₂law : ρ₁.map S₂ = ρ₂ := by
    obtain ⟨D, hD, hDe⟩ := dn_inj K
    have e0 : ∀ ρ : Measure (Fld Vstrip), (ρ.map (dnF K)).map D = ρ := fun ρ => by
      refine (Measure.map_map hD (meas_dn K)).trans (Eq.trans (Measure.map_congr
        (Eventually.of_forall hDe)) Measure.map_id)
    have e1 : (ρ₁.map S₂).map (dnF K) = ρ₂.map (dnF K) := by
      rw [dn_law hK0, hww, ← N37_3.paired_snd hK0 hw, ← hpair₂]
      exact (Measure.map_map (meas_dn K) hS₂m).trans (Measure.map_map measurable_snd hQm).symm
    rw [← e0 (ρ₁.map S₂), e1, e0]
  -- the coupling
  have hv := cont_vert A A
  have hadm := N9_5.zbAdmissible_strip
  have n1 : ρ₁.map (fun T => -T) = gffLaw Vstrip fun z => -A * z.re := by
    refine (N34_5FinDsk.neg_law hadm hv.continuousOn).trans (congrArg _ (funext fun z => ?_))
    rw [vert_eq]; ring
  have n2 : ρ₂.map (fun T => -T) = gffLaw Vstrip fun z => - -A * z.re := by
    refine (N34_5FinDsk.neg_law hadm hv.neg.continuousOn).trans (congrArg _ (funext fun z => ?_))
    show - -verticalMean A A z = _
    rw [vert_eq]; ring
  have hloc : ∀ b : ℝ, LocallyIntegrableOn (fun z : ℂ => b * z.re) (points Vstrip) := fun b =>
    (continuous_const.mul Complex.continuous_re).locallyIntegrable.locallyIntegrableOn _
  set Θ : Fld Vstrip → StripCoupling := fun S => (P₁ S, -S, -S₂ S) with hΘ
  have hΘm : Measurable Θ := hP₁m.prodMk (meas_neg.prodMk (meas_neg.comp hS₂m))
  have hP : IsProbabilityMeasure (ρ₁.map Θ) := inferInstance
  have l1 : Measurable fun z : StripCoupling => z.2.1 := measurable_fst.comp measurable_snd
  have l2 : Measurable fun z : StripCoupling => z.2.2 := measurable_snd.comp measurable_snd
  refine ⟨ρ₁.map Θ, hP, ?_, ?_, ?_, ?_, ?_⟩
  · refine N22_1Fin.gff_map (hloc _) (N25_2.gff_gffLaw hadm (hloc _)) hP l1 ?_
    exact (Measure.map_map l1 hΘm).trans (n1.trans Measure.map_id.symm)
  · refine N22_1Fin.gff_map (hloc _) (N25_2.gff_gffLaw hadm (hloc _)) hP l2 ?_
    refine (Measure.map_map l2 hΘm).trans (Eq.trans ?_ (n2.trans Measure.map_id.symm))
    rw [← hS₂law]
    exact (Measure.map_map meas_neg hS₂m).symm
  · have hm : Measurable fun z : StripCoupling => (z.1, upF K (-z.2.1)) :=
      measurable_fst.prodMk ((meas_up K).comp (meas_neg.comp l1))
    refine ⟨hm.aemeasurable, (Measure.map_map hm hΘm).trans (Eq.trans ?_ hpair)⟩
    congr 1; funext S
    show (P₁ S, upF K (- -S)) = _
    rw [neg_neg]
  · have hm : Measurable fun z : StripCoupling => (changeEnds z.1, dnF K (-z.2.2)) :=
      (hce.comp measurable_fst).prodMk ((meas_dn K).comp (meas_neg.comp l2))
    refine ⟨hm.aemeasurable, (Measure.map_map hm hΘm).trans (Eq.trans ?_ hpair₂)⟩
    congr 1; funext S
    show (changeEnds (P₁ S), dnF K (- -S₂ S)) = _
    rw [neg_neg]
  · have hae : ∀ᵐ c ∂ρ₁.map P₁, regular Vstrip (fun z => -E c (stripToH z)) =
        regular Vstrip (fun x => if onLeft c x then 2 * lp K else -(2 * lp K)) := by
      rw [hP₁law]
      filter_upwards [hEf, ae_thin8 hK0 hK.2 hw] with c h1 h2
      refine regular_ae ((loc_E (hEc c) (hEb c)).neg.locallyIntegrableOn _) ?_
      refine (ae_restrict_iff' Vstrip.isOpen.measurableSet).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (strip_null h2.2)] with z hz hzV
      have hn : stripToH z ∉ c.finiteTrace := fun h => hz ⟨hzV, h⟩
      rw [h1 z hzV hn]
      split_ifs <;> ring
    have h1 : ∀ᵐ z ∂ρ₁.map Θ, regular Vstrip (fun x => -E z.1 (stripToH x)) =
        regular Vstrip (fun x => if onLeft z.1 x then 2 * lp K else -(2 * lp K)) := by
      have e : (ρ₁.map Θ).map Prod.fst = ρ₁.map P₁ := Measure.map_map measurable_fst hΘm
      exact ae_of_ae_map measurable_fst.aemeasurable (e ▸ hae)
    have : StandardBorelSpace (Fld Vstrip) := LQGMetric.standardBorelSpace_distOn _
    have h2 : ∀ᵐ z ∂ρ₁.map Θ, z.2.2 = -cen (E z.1) (-z.2.1) := by
      refine (ae_map_iff hΘm.aemeasurable (measurableSet_eq_fun l2
        (meas_neg.comp (hcen.comp (measurable_fst.prodMk (meas_neg.comp l1)))))).2 ?_
      refine Eventually.of_forall fun S => ?_
      show -S₂ S = -cen (E (P₁ S)) (- -S)
      rw [neg_neg]
    filter_upwards [h1, h2] with z h3 h4
    rw [← h3, h4]
    unfold cen
    abel

/-- **Node 18.1, the step `CritCoupling`.** -/
theorem critCoupling : CritCoupling := fun K hK hML hMF => by
  have hK0 : 0 < K := by linarith [hK.1]
  have e1 : lp (dual K) = lam K := by unfold lp; rw [dual_dual hK0]
  have e2 : 2 * lp (dual K) - lam (dual K) = -(lp K - 2 * lam K) := by
    rw [e1]; show 2 * lam K - lp K = _; ring
  rw [e2]
  exact crit_coupling hK hML hMF

end IGBlueprint.Lib.N18_1Fin
