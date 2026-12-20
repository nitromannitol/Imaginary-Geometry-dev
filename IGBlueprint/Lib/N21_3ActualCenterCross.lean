import IGBlueprint.Lib.N21_3CenterCrossStep
import IGBlueprint.Lib.N21_3CenterModeMart
import IGBlueprint.Lib.N21_3CenterReads

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito InteractingSLE QuantumZipper.CA.Koebe

theorem actual_center_mode_cross {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {δ : ℝ} {T : ℝ≥0} (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst*Real.exp (-(T:ℝ)))
    (b ψ : LQGMetric.TestOn puncPlane) (hbs : ∀ x,δ<‖x‖ → b x=0) (hbm : ∫ z,b z=0)
    (hψ0 : ∀ x,0 ≤ ψ x) (hψ1 : ∫ z,ψ z=1) (hψs : ∀ x,δ<‖x‖ → ψ x=0)
    (hψr : ∀ (c : Circle) (y : ℂ),ψ (c*y)=ψ y)
    {mval : ℝ → PlanePair p → ℝ}
    (hmode : ∀ u : ℝ,u ≤ T  →  ∀ᵐ x∂J,∀ (M : PlaneField) (n : ℤ),
      Represents M (x.1.outside u) (fun z=>x.1.mean p u z+n*p.r) → M (planeTest b)=mval u x)
    {w : ℝ} (hw : w≠0) (hwr : ∃ k : ℤ,p.r*w=2*π*(k:ℝ))
    {L Y : ℝ → PlanePair p → ℝ}
    (hLm : ∀ u,0 ≤ u → Measurable[recFilt J p.ρ u] (L u))
    (hLe : ∀ u,0 ≤ u → ∀ᵐ x∂J,(L u x:AddCircle p.r)=centerValue x.1 p u)
    (hB : IsFilteredBrownianReal (recFiltNN J p.ρ) (fun t x=>L t x-L 0 x) J)
    (hBs : IsSqMart (recFiltNN J p.ρ) J (fun t x=>L t x-L 0 x) (fun t _=>(t:ℝ)))
    (hYm : ∀ u : ℝ,0 ≤ u → u ≤ T → Measurable[recFilt J p.ρ u] (Y u))
    (hYe : ∀ u : ℝ,0 ≤ u → u ≤ T → Y u=ᵐ[J] mval u)
    {S : Set (PlanePair p)} (hS : MeasurableSet[recFilt J p.ρ 0] S)
    (hSa : ∀ x ∈ S,x.1.admissible) {U : ℝ≥0 → PlanePair p → ℝ}
    (hM : IsSqMart (recFiltNN J p.ρ) J (fun t=>S.indicator (Y (min (t:ℝ) T))) U)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hBd : ∀ u ∈ Icc 0 (T:ℝ),∀ x ∈ S,|mval u x| ≤ K ∧ |planeVar x.1 u b| ≤ K ∧
      |planeCross x.1 u b ψ| ≤ K ∧ |planeVar x.1 u ψ| ≤ K)
    (hRate : ∀ x ∈ S,∀ s t : ℝ,0 ≤ s → s ≤ t → t ≤ T → |planeCross x.1 s b ψ-planeCross x.1 t b ψ| ≤ D*(t-s)) :
    ∃ C : ℝ → PlanePair p → ℝ,
      (∀ u,u ∈ Icc 0 (T:ℝ) → Measurable[recFilt J p.ρ u] (C u)) ∧
      (∀ u,u ∈ Icc 0 (T:ℝ) → C u=ᵐ[J] fun x=>planeCross x.1 u b ψ) ∧
      Martingale (fun (t : ℝ≥0) x=>S.indicator (Y (min (t:ℝ) T)) x*(L (min (t:ℝ) T) x-L 0 x)+
        S.indicator (C (min (t:ℝ) T)) x) (recFiltNN J p.ρ) J := by
  haveI := hJ.1
  have hRead (u : ℝ) : ∃ V C : PlanePair p → ℝ,
      (u ∈ Icc 0 (T:ℝ) → StronglyMeasurable[recFilt J p.ρ u] V ∧ StronglyMeasurable[recFilt J p.ρ u] C ∧
        (V=ᵐ[J] fun x=>planeVar x.1 u ψ) ∧ (C=ᵐ[J] fun x=>planeCross x.1 u b ψ)) := by
    by_cases h : u ∈ Icc 0 (T:ℝ)
    · obtain ⟨⟨V,hVm,hVe⟩,⟨C,hCm,hCe⟩⟩ := plane_center_cross_reads hJ hδ b ψ hbm hψ1 hbs hψs hw hwr h.2
      exact ⟨V,C,fun _=>⟨hVm,hCm,hVe.symm,hCe.symm⟩⟩
    · exact ⟨0,0,fun h'=>False.elim (h h')⟩
  choose V C hVC using hRead
  have hVm (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) : Measurable[recFilt J p.ρ u] (V u) := (hVC u ⟨hu,huT⟩).1.measurable
  have hCm (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) : Measurable[recFilt J p.ρ u] (C u) := (hVC u ⟨hu,huT⟩).2.1.measurable
  have hVe (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) := (hVC u ⟨hu,huT⟩).2.2.1
  have hCe (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ T) := (hVC u ⟨hu,huT⟩).2.2.2
  refine ⟨C,fun u hu=>hCm u hu.1 hu.2,fun u hu=>hCe u hu.1 hu.2,?_⟩
  have hS' := (recFilt J p.ρ).le 0 _ hS
  have hBd' (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) : ∀ᵐ x∂J.restrict S,
      |Y s x| ≤ K ∧ |Y t x| ≤ K ∧ |C s x| ≤ K ∧ |C t x| ≤ K ∧ |C s x-C t x| ≤ D*((t:ℝ)-s) := by
    have hsT : (s:ℝ) ≤ T := NNReal.coe_le_coe.2 (hst.trans ht)
    have htT : (t:ℝ) ≤ T := NNReal.coe_le_coe.2 ht
    filter_upwards [ae_restrict_mem hS',ae_restrict_of_ae (hYe s s.2 hsT),ae_restrict_of_ae (hYe t t.2 htT),
      ae_restrict_of_ae (hCe s s.2 hsT),ae_restrict_of_ae (hCe t t.2 htT)] with x hx hys hyt hcs hct
    rw [hys,hyt,hcs,hct]
    have hs := hBd s ⟨s.2,hsT⟩ x hx
    have ht := hBd t ⟨t.2,htT⟩ x hx
    exact ⟨hs.1,ht.1,hs.2.2.1,ht.2.2.1,hRate x hx s t s.2 (NNReal.coe_le_coe.2 hst) htT⟩
  have hTw (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) (A : Set (PlanePair p)) (hA : MeasurableSet[recFiltNN J p.ρ s] A) :
      (∫ x in A∩S,cexp (I*((w*((L t x-L 0 x)-(L s x-L 0 x)):ℝ):ℂ))*(I*(Y t x:ℂ)-(w*C t x:ℝ))∂J)=
        (Real.exp (-(w^2*((t:ℝ)-s))/2):ℂ)*∫ x in A∩S,I*(Y s x:ℂ)-(w*C s x:ℝ)∂J := by
    have hh := center_mode_twist_step hJ hδ0 hδ b ψ hbs hbm hψ0 hψ1 hψs hψr hmode hw hwr
      hLm hLe hYm hYe hCm hCe hVm hVe hS hSa hK hBd s.2 (NNReal.coe_le_coe.2 hst) (NNReal.coe_le_coe.2 ht) hA
    simp_rw [sub_sub_sub_cancel_right]
    convert hh using 2 <;> rfl
  have h := center_mode_martingale hB hBs (T:=T)
    (Y:=fun t=>Y t) (C:=fun t=>C t)
    (fun t ht=>hYm t t.2 (NNReal.coe_le_coe.2 ht))
    (fun t ht=>hCm t t.2 (NNReal.coe_le_coe.2 ht)) hS
    (show IsSqMart (recFiltNN J p.ρ) J (fun t=>S.indicator (Y ((min t T:ℝ≥0):ℝ))) U by simpa only [NNReal.coe_min] using hM)
    hK hD hw hBd' hTw
  simpa only [NNReal.coe_min] using h

end IGBlueprint.Lib.N21_3
