import IGBlueprint.Lib.N21_2MeasureLimit
import IGBlueprint.Lib.N21_2LiftCoupling
import IGBlueprint.Lib.N21_1DiskCommonStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair LQGMetric

/-- A shared radial sample can be used to compare the deterministic
stopped conditional mean read from two disk couplings. The completed
field martingale limit forces the two means to agree. -/
theorem exists_common_disk_mean {P₁ P₂ : Measure DiskPair} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {a : CircleWord} {q b C : ℝ} {t : ℝ≥0}
    (hpath : P₁.map Prod.fst=P₂.map Prod.fst)
    (hc : ∀ᵐ r∂P₁.map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont)
    {M₁ M₂ : Radial→DiskField}
    (hM₁ : AEMeasurable (fun x : DiskPair=>M₁ x.1) P₁)
    (hM₂ : AEMeasurable (fun x : DiskPair=>M₂ x.1) P₂)
    (h₁ : FieldMartAt P₁ (fun u x=>x.1.innovation a q b u) (fun _=>(t:ℝ≥0∞))
      (fun x u=>x.1.poisson u) (a.harmonic q C) (fun x=>x.1.residual t) (fun x=>M₁ x.1))
    (h₂ : FieldMartAt P₂ (fun u x=>x.1.innovation a q b u) (fun _=>(t:ℝ≥0∞))
      (fun x u=>x.1.poisson u) (a.harmonic q C) (fun x=>x.1.residual t) (fun x=>M₂ x.1)) :
    ∃ Q : Measure (DiskPair × DiskField),IsProbabilityMeasure Q ∧
      Q.map Prod.fst=P₁ ∧ Q.map (fun x=>(x.1.1,x.2))=P₂ ∧
      (∀ᵐ x∂Q,M₁ x.1.1=M₂ x.1.1) := by
  obtain ⟨Q,hQ,hQ₁,hQ₂⟩ := lift_coupling (P:=P₁) (T:=P₂) measurable_fst.aemeasurable hpath.symm
  letI := hQ
  have hComp (φ : DiskTest) (n : ℕ) (μ : Measure DiskPair)
      (hcont : ∀ᵐ r∂μ.map Prod.fst,r∈IGBlueprint.Lib.RadTransfer.Cont) :
      AEMeasurable (predictableSum (fun x : DiskPair=>fun u=>against (x.1.poisson u) φ)
        (fun u x=>x.1.innovation a q b u) (fun _=>(t:ℝ≥0∞)) n) μ := by
    have he := ae_of_ae_map measurable_fst.aemeasurable (ae_disk_raw_sum_eq_read (a:=a) (q:=q) (b:=b) hcont (fun _=>t) φ n)
    have hm : Measurable (fun x : DiskPair=>diskPredRead a q b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial x.1)) :=
      (measurable_diskPredRead a q b measurable_const φ n).comp (measurable_encodeRadial.comp measurable_fst)
    exact hm.aemeasurable.congr (Filter.EventuallyEq.symm he)
  have hEq (φ : DiskTest) : ∀ᵐ x∂Q,M₁ x.1.1 φ=M₂ x.1.1 φ := by
    let F n (x : DiskPair) := predictableSum (fun y : DiskPair=>fun u=>against (y.1.poisson u) φ)
          (fun u y=>y.1.innovation a q b u) (fun _=>(t:ℝ≥0∞)) n x
    let g₁ (x : DiskPair) := against (a.harmonic q C) φ-M₁ x.1 φ
    let g₂ (x : DiskPair) := against (a.harmonic q C) φ-M₂ x.1 φ
    have hm₁ : AEMeasurable g₁ P₁ := aemeasurable_const.sub ((measurable_distOn_apply φ).comp_aemeasurable hM₁)
    have hm₂ : AEMeasurable g₂ P₂ := aemeasurable_const.sub ((measurable_distOn_apply φ).comp_aemeasurable hM₂)
    have hlim₁ : TendstoInMeasure Q (fun n=>F n ∘ Prod.fst) atTop (g₁ ∘ Prod.fst) :=
      (tendstoInMeasure_map_iff_ae measurable_fst
        (fun n=>hQ₁.symm ▸ hComp φ n P₁ hc) (hQ₁.symm ▸ hm₁)).1
        (hQ₁.symm ▸ h₁.1 φ)
    let f₂ (x : DiskPair × DiskField) : DiskPair := (x.1.1,x.2)
    have hf₂ : Measurable f₂ := measurable_fst.fst.prodMk measurable_snd
    have hc₂ := hpath ▸ hc
    have hlim₂ : TendstoInMeasure Q (fun n=>F n ∘ f₂) atTop (g₂ ∘ f₂) :=
      (tendstoInMeasure_map_iff_ae hf₂
        (fun n=>hQ₂.symm ▸ hComp φ n P₂ hc₂) (hQ₂.symm ▸ hm₂)).1
        (hQ₂.symm ▸ h₂.1 φ)
    have hfEq : (fun n=>F n ∘ Prod.fst)=(fun n=>F n ∘ f₂) := by
      funext n x
      rfl
    rw [← hfEq] at hlim₂
    filter_upwards [tendstoInMeasure_ae_unique hlim₁ hlim₂] with x hx
    change against (a.harmonic q C) φ-M₁ x.1.1 φ=against (a.harmonic q C) φ-M₂ x.1.1 φ at hx
    linarith
  refine ⟨Q,hQ,hQ₁,hQ₂,?_⟩
  filter_upwards [ae_all_iff.2 (fun c : CoordJ=>hEq (comb dWin c))] with x hx
  apply injective_pairJ dWin
  funext c
  exact hx c

end IGBlueprint.Lib.N21_2
