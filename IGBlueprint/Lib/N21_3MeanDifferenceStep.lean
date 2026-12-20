import IGBlueprint.Lib.N21_3MeanDifference
import IGBlueprint.Lib.N21_3CenterInnovation
import IGBlueprint.Lib.N21_3CancelTwist
import IGBlueprint.Lib.N21_3FourierStep

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem meanDifference_step {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (f : PlaneTest) (hf : mass f=0)
    {m n : ℝ→CenterRec→ℝ} (hm : ∀ t,Measurable (m t)) (hn : ∀ t,Measurable (n t))
    (hmE : ∀ t,J[fun x=>x.2.rep f|visibleFilt p J t]=ᵐ[J] m t ∘ VisibleRecord p t)
    (hnE : ∀ t,K[fun x=>x.2.rep f|visibleFilt p K t]=ᵐ[K] n t ∘ VisibleRecord p t)
    {s t : ℝ} (hst : s ≤ t) :
    J[meanDifference p m n t|visibleFilt p J s⊔observed (circleDelta p s t)]=ᵐ[J] meanDifference p m n s := by
  letI : Fact (0<p.r) := ⟨seed_r_pos hp⟩
  haveI := hJ.1
  have hD := meanDifference_integrable hp hJ hK f hm hn hmE hnE
  have hDm := meanDifference_adapted (J:=J) hm hn
  apply condExp_eq_of_fourier_step ((visibleFilt p J).le s)
    (measurable_circleDelta p s t) (hD t) (hD s) (hDm s)
  intro k
  obtain ⟨ψ,δ,hψ0,hψ1,hδ0,hδ,hsupp,hrad⟩ := exists_annulus_test t
  let ξ := 2*π*k/p.r
  let g := ξ • planeTest ψ
  have hξ : ∃ l : ℤ,p.r*ξ=2*π*l := ⟨k,by unfold ξ;field_simp [(seed_r_pos hp).ne']⟩
  have hg : resonant p.r g := resonant_smul_planeTest ψ hψ1 hξ
  obtain ⟨zS,hzSm,hzSJ,hzSK⟩ := reference_center_char hp hJ hK hKray ψ hψ1 hδ hsupp hrad hξ hst
  obtain ⟨zT,hzTm,hzTJ,hzTK⟩ := reference_center_char hp hJ hK hKray ψ hψ1 hδ hsupp hrad hξ le_rfl
  obtain ⟨cS,hcSm,hcSJ,hcSK⟩ := reference_cross_read hp hJ hK hKray s f g hf hg
  obtain ⟨cT,hcTm,hcTJ,hcTK⟩ := reference_cross_read hp hJ hK hKray t f g hf hg
  have hTw := meanDifference_twisted_martingale hp hJ hK f g hf hg hm hn hmE hnE hst
    hzSm hzTm hcSm hcTm hzSJ hzTJ hzSK hzTK hcSJ hcTJ hcSK hcTK
  let Z (x : PlanePair p) := zS (VisibleRecord p s x)*I
  let F (x : PlanePair p) := fourier k (circleDelta p s t x)
  let c := Real.exp (ξ^2*(t-s)/2)
  have hZm : StronglyMeasurable[visibleFilt p J s] Z :=
    ((measurable_readSigma J hzSm (hzSm.comp (measurable_visibleRecord p s)) (fun _=>rfl)).mul_const I).stronglyMeasurable
  have hFm : Measurable F := (fourier k).continuous.measurable.comp (measurable_circleDelta p s t)
  have hFb (x : PlanePair p) : ‖F x‖≤1 := by simp [F]
  have hZ := protected_char_nonzero_bounded hp hJ ψ hψ1 hδ hsupp hrad hst k hzSJ
  have hZne : ∀ᵐ x∂J,Z x≠0 := hZ.mono fun x hh=>mul_ne_zero hh.1 I_ne_zero
  have hZb : ∀ᵐ x∂J,‖Z x‖≤1 := hZ.mono fun x hh=>by simpa [Z,norm_mul] using hh.2
  have he := protected_char_increment hp hJ ψ hψ0 hψ1 hδ0 hδ hsupp hrad hst le_rfl k hzSJ hzTJ
  have hCE : J[fun x=>Z x*(c:ℂ)*F x*(meanDifference p m n t x:ℂ)|visibleFilt p J s]=ᵐ[J]
      fun x=>Z x*(meanDifference p m n s x:ℂ) := by
    apply (condExp_congr_ae (m:=visibleFilt p J s) ?_).trans hTw
    filter_upwards [he] with x hx
    change Z x*(c:ℂ)*F x*(meanDifference p m n t x:ℂ)=_
    rw [hx]
    dsimp [Z,F,c,ξ]
    ring
  have hF := center_fourier_condExp hp hJ hst k
  have hFc : J[F|visibleFilt p J s]=ᵐ[J] fun _=>((c⁻¹:ℝ):ℂ) := by
    filter_upwards [hF] with x hx
    rw [hx]
    congr 1
    rw [show c=Real.exp (ξ^2*(t-s)/2) from rfl,← Real.exp_neg]
    unfold ξ
    congr 1
    ring
  exact cancel_twisted_martingale ((visibleFilt p J).le s) (hD t) (hD s) (hDm s) hZm hZne hFm hFb hZb
    (Real.exp_pos _).ne' hCE hFc

end IGBlueprint.Lib.N21_3
