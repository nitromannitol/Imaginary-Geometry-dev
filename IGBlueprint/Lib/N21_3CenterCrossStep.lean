import IGBlueprint.Lib.N21_3WeightedNormalize
import IGBlueprint.Lib.N21_3CircleCharLift
import IGBlueprint.Lib.N21_3BrownianTrig

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper.CA.Koebe

theorem center_mode_twist_step {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {δ T : ℝ} (hδ0 : 0≤δ) (hδ : δ < koebeCovConst*Real.exp (-T))
    (b ψ : LQGMetric.TestOn puncPlane) (hbs : ∀ x,δ<‖x‖→b x=0) (hbm : ∫ z,b z=0)
    (hψ0 : ∀ x,0≤ψ x) (hψ1 : ∫ z,ψ z=1) (hψs : ∀ x,δ<‖x‖→ψ x=0)
    (hψr : ∀ (c : Circle) (y : ℂ),ψ (c*y)=ψ y)
    {mval : ℝ→PlanePair p→ℝ}
    (hmode : ∀ u,u≤T → ∀ᵐ x∂J,∀ (M : PlaneField) (n : ℤ),
      Represents M (x.1.outside u) (fun z=>x.1.mean p u z+n*p.r)→M (planeTest b)=mval u x)
    {w : ℝ} (hw : w≠0) (hwr : ∃ k : ℤ,p.r*w=2*π*(k:ℝ))
    {L Y C V : ℝ→PlanePair p→ℝ}
    (hLm : ∀ u,0≤u→Measurable[recFilt J p.ρ u] (L u))
    (hLe : ∀ u,0≤u→∀ᵐ x∂J,(L u x:AddCircle p.r)=centerValue x.1 p u)
    (hYm : ∀ u,0≤u→u≤T→Measurable[recFilt J p.ρ u] (Y u))
    (hYe : ∀ u,0≤u→u≤T→Y u=ᵐ[J] mval u)
    (hCm : ∀ u,0≤u→u≤T→Measurable[recFilt J p.ρ u] (C u))
    (hCe : ∀ u,0≤u→u≤T→C u=ᵐ[J] fun x=>planeCross x.1 u b ψ)
    (hVm : ∀ u,0≤u→u≤T→Measurable[recFilt J p.ρ u] (V u))
    (hVe : ∀ u,0≤u→u≤T→V u=ᵐ[J] fun x=>planeVar x.1 u ψ)
    {S : Set (PlanePair p)} (hS : MeasurableSet[recFilt J p.ρ 0] S)
    (hSa : ∀ x∈S,x.1.admissible)
    {K : ℝ} (hK : 0≤K)
    (hBd : ∀ u∈Icc 0 T,∀ x∈S,|mval u x|≤K ∧ |planeVar x.1 u b|≤K ∧
      |planeCross x.1 u b ψ|≤K ∧ |planeVar x.1 u ψ|≤K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {A : Set (PlanePair p)} (hA : MeasurableSet[recFilt J p.ρ s] A) :
    (∫ x in A∩S,cexp (I*((w*(L t x-L s x):ℝ):ℂ))*(I*(Y t x:ℂ)-(w*C t x:ℝ))∂J)=
      ((Real.exp (-(w^2*(t-s))/2):ℝ):ℂ)*∫ x in A∩S,I*(Y s x:ℂ)-(w*C s x:ℝ)∂J := by
  letI := hJ.1
  have hS' : MeasurableSet S := (recFilt J p.ρ).le 0 S hS
  let P := J.restrict S
  have hP : ∀ᵐ x∂P,V t x=V s x-(t-s) := by
    filter_upwards [ae_restrict_of_ae (hVe s hs (hst.trans ht)),ae_restrict_of_ae (hVe t (hs.trans hst) ht),ae_restrict_mem hS'] with x hx hy hxS
    rw [hx,hy]
    have h := planeVar_center_sub (hSa x hxS) hst hδ0 hδ ht ψ hψ0 hψ1 hψs hψr
    exact h
  have hB : ∀ᵐ x∂P,|V s x|≤K ∧ |V t x|≤K ∧ |Y s x|≤K ∧ |Y t x|≤K ∧ |C s x|≤K ∧ |C t x|≤K := by
    filter_upwards [ae_restrict_of_ae (hVe s hs (hst.trans ht)),ae_restrict_of_ae (hVe t (hs.trans hst) ht),
      ae_restrict_of_ae (hYe s hs (hst.trans ht)),ae_restrict_of_ae (hYe t (hs.trans hst) ht),
      ae_restrict_of_ae (hCe s hs (hst.trans ht)),ae_restrict_of_ae (hCe t (hs.trans hst) ht),ae_restrict_mem hS'] with x h₁ h₂ h₃ h₄ h₅ h₆ hxS
    rw [h₁,h₂,h₃,h₄,h₅,h₆]
    have hₛ := hBd s ⟨hs,hst.trans ht⟩ x hxS
    have hₜ := hBd t ⟨hs.trans hst,ht⟩ x hxS
    exact ⟨hₛ.2.2.2,hₜ.2.2.2,hₛ.1,hₜ.1,hₛ.2.2.1,hₜ.2.2.1⟩
  have hTw (D : Set (PlanePair p)) (hD : MeasurableSet[recFilt J p.ρ s] D) :
      (∫ x in D,cexp (I*((w*L t x:ℝ):ℂ)-((w^2*V t x:ℝ):ℂ)/2)*(I*(Y t x:ℂ)-(w*C t x:ℝ))∂P)=
      ∫ x in D,cexp (I*((w*L s x:ℝ):ℂ)-((w^2*V s x:ℝ):ℂ)/2)*(I*(Y s x:ℂ)-(w*C s x:ℝ))∂P := by
    have hDS : MeasurableSet[recFilt J p.ρ s] (D∩S) := hD.inter ((recFilt J p.ρ).mono hs S hS)
    have hDS' := (recFilt J p.ρ).le s _ hDS
    have hBound : ∀ u,(u=s ∨ u=t)→∀ x∈D∩S,|mval u x|≤K ∧ |planeVar x.1 u b|≤K ∧ |planeCross x.1 u b ψ|≤K ∧ |planeVar x.1 u ψ|≤K := by
      intro u hu x hx
      rcases hu with hu|hu
      · rw [hu]
        exact hBd s ⟨hs,hst.trans ht⟩ x hx.2
      · rw [hu]
        exact hBd t ⟨hs.trans hst,ht⟩ x hx.2
    have h' := setIntegral_bracket_center hJ hδ b ψ hbs hbm hψ1 hψs hψr hmode w hwr hst ht hDS hK hBound
    have he (u : ℝ) (hu : u∈Icc 0 T) :
        (fun x=>cexp (I*((w*L u x:ℝ):ℂ)-((w^2*V u x:ℝ):ℂ)/2)*(I*(Y u x:ℂ)-(w*C u x:ℝ)))=ᵐ[J.restrict (D∩S)]
          fun x=>charGaussian (w*centerValue x.1 p u) (w^2*planeVar x.1 u ψ)*(I*(mval u x:ℂ)-(w*planeCross x.1 u b ψ:ℝ)) := by
      filter_upwards [ae_restrict_of_ae (hLe u hu.1),ae_restrict_of_ae (hYe u hu.1 hu.2),
        ae_restrict_of_ae (hCe u hu.1 hu.2),ae_restrict_of_ae (hVe u hu.1 hu.2)] with x hl hy hc hv
      rw [hy,hc,hv,charGaussian_circle_lift hl hwr]
      rfl
    change (∫ x, _ ∂((J.restrict S).restrict D))=∫ x,_∂((J.restrict S).restrict D)
    rw [Measure.restrict_restrict ((recFilt J p.ρ).le s _ hD),integral_congr_ae (he t ⟨hs.trans hst,ht⟩),integral_congr_ae (he s ⟨hs,hst.trans ht⟩)]
    exact h'
  have hh := normalize_twisted_weight (P:=P) ((recFilt J p.ρ).le s)
    (hLm s hs) (hVm s hs (hst.trans ht)) (hYm s hs (hst.trans ht)) (hCm s hs (hst.trans ht))
    ((hLm t (hs.trans hst)).mono ((recFilt J p.ρ).le t) le_rfl)
    ((hVm t (hs.trans hst) ht).mono ((recFilt J p.ρ).le t) le_rfl)
    ((hYm t (hs.trans hst) ht).mono ((recFilt J p.ρ).le t) le_rfl)
    ((hCm t (hs.trans hst) ht).mono ((recFilt J p.ρ).le t) le_rfl) hP hB hTw hA
  change (∫ x,_∂((J.restrict S).restrict A))=_ at hh
  rwa [Measure.restrict_restrict ((recFilt J p.ρ).le s _ hA)] at hh

end IGBlueprint.Lib.N21_3
