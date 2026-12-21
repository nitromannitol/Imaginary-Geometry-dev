import IGBlueprint.Lib.N24_3StrictRecordCore
import IGBlueprint.Lib.N21_2LaterRecordEval
import IGBlueprint.Lib.N24_3StrictRadialStop
import IGBlueprint.Lib.N21_2StopFiber
import IGBlueprint.Lib.N21_2CutRestart

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_2

/-- Upon conditioning at a deterministic plane cut, the clipped stopping
clock has countably many completed radial stopping-event reads. -/
theorem exists_plane_strict_stop_fiber (p : Seed) (hp : p.good) (s : ℝ)
    {Q : Measure (PlaneRay×DiskField)} [IsProbabilityMeasure Q]
    (hQ : Q.map Prod.fst=p.rayLaw)
    {τ : PlaneRay→ℝ} (hτ : StrictPlaneRecordStop p.rayLaw PlaneRay.past τ)
    {κ : Kernel CutRec DiskPair} [IsMarkovKernel κ]
    (hG : AEMeasurable (fun x : PlaneRay×DiskField=>x.1.record p.ρ s) Q)
    (hI : AEMeasurable (fun x : PlaneRay×DiskField=>(x.1.inward s,x.2)) Q)
    (hLaw : Q.map (fun x=>(x.1.record p.ρ s,(x.1.inward s,x.2)))=
      (Q.map (fun x=>x.1.record p.ρ s)) ⊗ₘ κ) :
    ∃ T : CutRec×Radial→ℝ≥0,Measurable T ∧
      (∀ᵐ x∂Q,T (x.1.record p.ρ s,x.1.inward s)=(τ x.1-s).toNNReal) ∧
      (∀ᵐ z∂Q.map (fun x=>x.1.record p.ρ s),
        StrictRadialRecordStop ((κ z).map Prod.fst) (fun r=>T (z,r))) := by
  obtain ⟨d,hdm,hd⟩ := exists_plane_cut_decoder p hp s
  let σ := hτ.1.mk τ
  have hσ : Measurable σ := hτ.1.measurable_mk
  have heσ : τ=ᵐ[p.rayLaw] σ := hτ.1.ae_eq_mk
  let D (x : CutRec×Radial) := d (encodePlanePast x.1.2.1,encodeRadial x.2)
  have hDm : Measurable D := hdm.comp ((measurable_encodePlanePast.comp measurable_fst.snd.fst).prodMk (measurable_encodeRadial.comp measurable_snd))
  let T (x : CutRec×Radial) := (σ (D x)-s).toNNReal
  have hTm : Measurable T := ((hσ.comp hDm).sub_const s).real_toNNReal
  have hD : ∀ᵐ x∂Q,D (x.1.record p.ρ s,x.1.inward s)=x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hd)
  have hT : ∀ᵐ x∂Q,T (x.1.record p.ρ s,x.1.inward s)=(τ x.1-s).toNNReal := by
    have hσQ : ∀ᵐ x∂Q,τ x.1=σ x.1 := ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ heσ)
    filter_upwards [hD,hσQ] with x hx hy
    change (σ (D (x.1.record p.ρ s,x.1.inward s))-s).toNNReal=_
    rw [hx,← hy]
  refine ⟨T,hTm,hT,?_⟩
  let μ := Q.map (fun x=>x.1.record p.ρ s)
  let U (x : PlaneRay×DiskField) := (x.1.record p.ρ s,(x.1.inward s,x.2))
  have hU : AEMeasurable U Q := hG.prodMk hI
  have hread (q : ℚ≥0) : ∀ᵐ z∂μ,Known ((κ z).map Prod.fst) (observed (fun r=>r.past (q:ℝ≥0))) {r | T (z,r) < (q:ℝ≥0)} := by
    by_cases hq : q=0
    · subst q
      exact ae_of_all _ fun z=>⟨∅,MeasurableSet.empty,
        ae_of_all _ fun r=>by simp⟩
    let t : ℝ≥0 := q
    have ht : 0<t := by
      exact_mod_cast (lt_of_le_of_ne q.coe_nonneg (Ne.symm (by exact_mod_cast hq)))
    obtain ⟨B,hB,hBa⟩ := hτ.2 (s+t)
    obtain ⟨S,hS,rfl⟩ := hB
    obtain ⟨R,hRm,hR⟩ := exists_later_record_read p hp s t
    let V (z : CutRec×Radial) := (R (encodePlanePast z.1.2.1,encodePast z.2 t)).2.1
    have hVm : Measurable V := measurable_snd.fst.comp (hRm.comp ((measurable_encodePlanePast.comp measurable_fst.snd.fst).prodMk ((measurable_encodePast t).comp measurable_snd)))
    let A (z : CutRec×DiskPair) := T (z.1,z.2.1) < t ↔ V (z.1,z.2.1)∈S
    have hA : MeasurableSet {z | A z} := by
      let f (z : CutRec×DiskPair) := (z.1,z.2.1)
      have hf : Measurable f := measurable_fst.prodMk measurable_snd.fst
      have h1 := measurableSet_lt (hTm.comp hf) (measurable_const (a:=t))
      have h2 := hVm.comp hf hS
      convert (h1.inter h2).union (h1.compl.inter h2.compl) using 1
      ext x
      simp only [mem_setOf_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_preimage,Function.comp_apply,A,f]
      tauto
    have hAQ : ∀ᵐ x∂Q,A (U x) := by
      filter_upwards [hT,ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hBa),
        ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hR)] with x hx hb hr
      change T (x.1.record p.ρ s,x.1.inward s) < t ↔
        (R (encodePlanePast (x.1.past s),encodePast (x.1.inward s) t)).2.1∈S
      rw [hx,hr]
      change (τ x.1-s).toNNReal < t ↔ x.1.past (s+t)∈S
      have htime : (τ x.1-s).toNNReal<t ↔ τ x.1<s+t := by
        by_cases hn : 0≤τ x.1-s
        · rw [Real.toNNReal_lt_iff_lt_coe hn]
          constructor <;> intro h <;> linarith
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge hn)]
          exact iff_of_true ht (by linarith [(NNReal.coe_pos.2 ht)])
      exact htime.trans hb
    have hAμ : ∀ᵐ z∂μ ⊗ₘ κ,A z := by
      rw [← hLaw]
      exact (ae_map_iff hU hA).2 hAQ
    filter_upwards [(Measure.ae_compProd_iff hA).1 hAμ] with z hz
    let S' : Set (Angle×(ℕ→Angle)×ℝ≥0∞) :=
      {h | (R (encodePlanePast z.2.1,(InteractingSLE.Sec2.Assembly.enc h.1,
        (fun i=>InteractingSLE.Sec2.Assembly.enc (h.2.1 i),h.2.2)))).2.1∈S}
    have hS' : MeasurableSet S' := by
      apply (measurable_snd.fst.comp (hRm.comp (measurable_const.prodMk
        ((OneStrong.measurable_enc.comp measurable_fst).prodMk
        ((Measurable.of_eval fun i=>OneStrong.measurable_enc.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd))))) hS
    refine ⟨(fun r : Radial=>r.past t) ⁻¹' S',⟨S',hS',rfl⟩,?_⟩
    have hA' : MeasurableSet {r : Radial | T (z,r) < t ↔ V (z,r)∈S} := by
      have h1 := measurableSet_lt (hTm.comp (measurable_prodMk_left (x:=z))) (measurable_const (a:=t))
      have h2 := hVm.comp (measurable_prodMk_left (x:=z)) hS
      convert (h1.inter h2).union (h1.compl.inter h2.compl) using 1
      ext r
      simp only [mem_setOf_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_preimage,Function.comp_apply]
      tauto
    exact (ae_map_iff measurable_fst.aemeasurable hA').2 hz
  filter_upwards [ae_all_iff.2 hread] with z hz
  exact ⟨hTm.comp (measurable_prodMk_left (x:=z)),hz⟩

end IGBlueprint.Lib.N24_3
