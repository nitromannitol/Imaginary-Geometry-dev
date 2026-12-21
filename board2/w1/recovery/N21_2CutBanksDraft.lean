import IGBlueprint.Lib.N21_2MixtureMean
import IGBlueprint.Lib.N21_2EntranceRestart

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 RMk LQGMetric

theorem plane_cut_sealed_means (p : Seed) (hp : p.good) (s : ℝ)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {Q : Measure (PlaneRay×DiskField)} [IsProbabilityMeasure Q]
    (hQ : Q.map Prod.fst=p.rayLaw)
    (hG : Given Q (fun x=>x.1.record p.ρ s) (fun x=>(x.1.inward s,x.2)) (fun z=>L z.2.2)) :
    ∀ᵐ x∂Q,(x.1.inward s).valid ∧
      ∃ M : ℝ≥0→DiskField,(x.1.inward s).sealedMeans (x.1.initial p.ρ s) p.q p.b p.C M ∧
        ∀ φ : DiskTest,Continuous (fun t=>M t φ) := by
  obtain ⟨A,hA,E,hEm,hE,hSound⟩ := exists_reciprocal_mean_certificate p hp
  let F (x : PlaneRay×DiskField) := x.1.record p.ρ s
  let G (x : PlaneRay×DiskField) := (x.1.inward s,x.2)
  let U (x : PlaneRay×DiskField) := (F x,G x)
  let μ := Q.map F
  have hU : AEMeasurable U Q := hG.1.prodMk hG.2.1
  obtain ⟨κ,hκ,hκL,hlaw⟩ := N1_1.map_pair_eq_compProd hG
  letI := hκ
  let u (z : CutRec) : ℝ×ℝ := (-((z.2.1 s).1.arg),-((z.2.1 s).1.arg)-(z.2.1 s).2.1)
  have hum : Measurable u := by
    have h : Measurable (fun z : CutRec=>z.2.1 s) := (measurable_pi_apply s).comp measurable_snd.fst
    have hw := (Complex.measurable_arg.comp h.fst).neg
    exact hw.prodMk (hw.sub h.snd.fst)
  have hAE : ∀ᵐ x∂Q,x.1.generated := ae_of_ae_map measurable_fst.aemeasurable
    (hQ.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1)
  have hOld : ∀ᵐ z∂μ,z.2.2=CircleWord.reciprocal (u z).1 (u z).2 p.ρ ∧ (u z).1-(u z).2∈Icc 0 (2*π) := by
    apply (ae_map_iff hG.1 ((measurableSet_word_eq measurable_snd.snd ((measurable_reciprocal p.ρ).comp hum)).inter ((hum.fst.sub hum.snd) measurableSet_Icc))).2
    filter_upwards [hAE] with x hx
    refine ⟨(recordWordAt_eq p x.1 s).symm,?_⟩
    change (u (F x)).1-(u (F x)).2∈Icc 0 (2*π)
    have h := ((hx s).2.2.2 s le_rfl).1
    simpa [u,F,PlaneRay.record,PlaneRay.past,fullTurn] using h
  let V (z : CutRec×DiskPair) := (u z.1,z.2.1)
  have hVm : Measurable V := (hum.comp measurable_fst).prodMk measurable_snd.fst
  let good (z : CutRec×DiskPair) := V z∈E ∧ radialValidityEvent 1 z.2.1 ∧ z.2.1∈RadTransfer.Cont ∧ z.2.1.life=⊤
  have hgood : MeasurableSet {z | good z} :=
    (hVm hEm).inter ((measurable_snd.fst (measurableSet_setOfPred.2 (measurable_radialValidityEvent 1))).inter
      ((measurable_snd.fst RadTransfer.measurableSet_cont).inter
        (measurableSet_eq_fun (OneUnique.measurable_life.comp measurable_snd.fst) measurable_const)))
  have hGood : ∀ᵐ z∂μ ⊗ₘ κ,good z := by
    apply (Measure.ae_compProd_iff hgood).2
    filter_upwards [hOld,hκL] with z hz hk
    have ha : (CircleWord.reciprocal (u z).1 (u z).2 p.ρ).ordered := reciprocal_ordered hz.2
    have he : (κ z).map Prod.fst=radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal (u z).1 (u z).2 p.ρ) := by
      rw [hk,hz.1];exact (hL.2 _ ha).1.1
    have hh := hE hz.2
    have hV := ae_radialValidityEvent (μ:=p.b/Real.sqrt p.q) hp.1 ha
    have hC := ae_reciprocal_cont_live p hp hz.2
    rw [neg_seed_μ] at hC
    have hAll : ∀ᵐ r∂(κ z).map Prod.fst, (u z,r)∈E ∧ radialValidityEvent 1 r ∧ r∈RadTransfer.Cont ∧ r.life=⊤ := by
      rw [he]
      filter_upwards [hh,hV,hC] with r hr hv hc
      exact ⟨hr,hv,hc⟩
    exact ae_of_ae_map measurable_fst.aemeasurable hAll
  rw [← hlaw] at hGood
  filter_upwards [ae_of_ae_map hU hGood,hAE] with x hx hg
  have hv := radialValidityEvent_valid hx.2.2.1 hx.2.1
  have hM := hSound (u (F x)) (x.1.inward s) hx.1 hv hx.2.2.2 hx.2.2.1
  refine ⟨hv,fun t=>A ((u (F x),x.1.inward s),t),?_ ,hM.2⟩
  rw [← recordWordAt_eq p x.1 s]
  exact hM.1

theorem assembly_hasBanks (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : ∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    (hG : ∀ n,Given (Q.map (sequenceCut n ∘ Prod.fst)) (fun x=>x.1.record p.ρ (-(n:ℝ)))
      (fun x=>(x.1.inward (-(n:ℝ)),x.2)) (fun z=>L z.2.2))
    (hTrans : ∀ᵐ x∂Q,∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1))) :
    ∀ᵐ x∂Q,∀ t,(entranceJoin p x).1.hasBanks p t := by
  have hM (n : ℕ) : ∀ᵐ x∂Q,((sequenceCut n x.1).1.inward (-(n:ℝ))).valid ∧
      ∃ M : ℝ≥0→DiskField,((sequenceCut n x.1).1.inward (-(n:ℝ))).sealedMeans ((sequenceCut n x.1).1.initial p.ρ (-(n:ℝ))) p.q p.b p.C M ∧
        ∀ φ : DiskTest,Continuous (fun t=>M t φ) := by
    have hm := (measurable_sequenceCut n).comp (measurable_fst : Measurable (Prod.fst : EntranceSample→EntranceSequence))
    haveI : IsProbabilityMeasure (Q.map (sequenceCut n ∘ Prod.fst)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact ae_of_ae_map hm.aemeasurable (plane_cut_sealed_means p hp _ hL (hQ n) (hG n))
  have hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated := by
    have hm := (measurable_sequenceCut 0).comp (measurable_fst : Measurable (Prod.fst : EntranceSample→EntranceSequence))
    exact ae_of_ae_map hm.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable
      ((hQ 0).symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1))
  filter_upwards [ae_all_iff.2 hM,hGen,hTrans] with x hx hg hT
  have he (n : ℕ) : (sequenceCut n x.1).1=(entranceJoin p x).1 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg decodePlane (hT n).1).trans ih
  apply hasBanks_of_entrance_means p hp hg
  intro n
  exact he n ▸ hx n

end IGBlueprint.Lib.N21_2
