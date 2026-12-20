import IGBlueprint.Lib.N21_3VisibleTwist
import IGBlueprint.Lib.N21_3PullMean
import IGBlueprint.Lib.N21_3CircleInnovation

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem exists_visible_mean_family {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (f : PlaneTest) (hf : mass f=0) :
    ∃ m : ℝ→CenterRec→ℝ, (∀ t,Measurable (m t)) ∧ ∀ t,
      J[fun x=>x.2.rep f|visibleFilt p J t]=ᵐ[J] m t ∘ VisibleRecord p t := by
  haveI := hJ.1
  have h (t : ℝ) := exists_record_condExp (measurable_visibleRecord p t)
    (integrable_tested_field_zeroMass hp hJ f hf)
  choose m hm he using h
  exact ⟨m,hm,he⟩

def meanDifference (p : Seed) (m n : ℝ→CenterRec→ℝ) (t : ℝ) (x : PlanePair p) :=
  m t (VisibleRecord p t x)-n t (VisibleRecord p t x)

theorem meanDifference_adapted {p : Seed} {J : Measure (PlanePair p)} {m n : ℝ→CenterRec→ℝ}
    (hm : ∀ t,Measurable (m t)) (hn : ∀ t,Measurable (n t)) (t : ℝ) :
    StronglyMeasurable[visibleFilt p J t] (meanDifference p m n t) :=
  (measurable_readSigma J ((hm t).sub (hn t))
    (((hm t).sub (hn t)).comp (measurable_visibleRecord p t)) (fun _=>rfl)).stronglyMeasurable

theorem meanDifference_integrable {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K)
    (f : PlaneTest) {m n : ℝ→CenterRec→ℝ} (hm : ∀ t,Measurable (m t)) (hn : ∀ t,Measurable (n t))
    (hmE : ∀ t,J[fun x=>x.2.rep f|visibleFilt p J t]=ᵐ[J] m t ∘ VisibleRecord p t)
    (hnE : ∀ t,K[fun x=>x.2.rep f|visibleFilt p K t]=ᵐ[K] n t ∘ VisibleRecord p t)
    (t : ℝ) : Integrable (meanDifference p m n t) J := by
  let R := visibleRay p ∘ (Prod.fst : PlanePair p→PlaneRay)
  have hR : Measurable R := (measurable_visibleRay p).comp measurable_fst
  have hlaw := visible_ray_law_eq hp hJ hK
  have hF : Measurable (fun e : PlaneRay=>n t (e.record p.ρ t)) := (hn t).comp (measurable_fixed_record p t)
  have hNi : Integrable (n t ∘ VisibleRecord p t) K := integrable_condExp.congr (hnE t)
  have h := (integrable_map_measure hF.aestronglyMeasurable hR.aemeasurable).2 hNi
  rw [← hlaw] at h
  exact (integrable_condExp.congr (hmE t)).sub ((integrable_map_measure hF.aestronglyMeasurable hR.aemeasurable).1 h)

/-- The difference of the projected means has the twisted martingale identity,
since the covariance subtracts out on the common visible record. -/
theorem meanDifference_twisted_martingale {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K)
    (f g : PlaneTest) (hf : mass f=0) (hg : resonant p.r g)
    {m n : ℝ→CenterRec→ℝ} (hm : ∀ t,Measurable (m t)) (hn : ∀ t,Measurable (n t))
    (hmE : ∀ t,J[fun x=>x.2.rep f|visibleFilt p J t]=ᵐ[J] m t ∘ VisibleRecord p t)
    (hnE : ∀ t,K[fun x=>x.2.rep f|visibleFilt p K t]=ᵐ[K] n t ∘ VisibleRecord p t)
    {s t : ℝ} (hst : s ≤ t) {zS zT : CenterRec→ℂ} {cS cT : CenterRec→ℝ}
    (hzSm : Measurable zS) (hzTm : Measurable zT) (hcSm : Measurable cS) (hcTm : Measurable cT)
    (hzSJ : (fun x=>zS (VisibleRecord p s x))=ᵐ[J] J[fun x=>x.2.character g|recFilt J p.ρ s])
    (hzTJ : (fun x=>zT (VisibleRecord p t x))=ᵐ[J] J[fun x=>x.2.character g|recFilt J p.ρ t])
    (hzSK : (fun x=>zS (VisibleRecord p s x))=ᵐ[K] K[fun x=>x.2.character g|recFilt K p.ρ s])
    (hzTK : (fun x=>zT (VisibleRecord p t x))=ᵐ[K] K[fun x=>x.2.character g|recFilt K p.ρ t])
    (hcSJ : ∀ᵐ x∂J,cS (VisibleRecord p s x)=greenCov (x.1.outside s) f g)
    (hcTJ : ∀ᵐ x∂J,cT (VisibleRecord p t x)=greenCov (x.1.outside t) f g)
    (hcSK : ∀ᵐ x∂K,cS (VisibleRecord p s x)=greenCov (x.1.outside s) f g)
    (hcTK : ∀ᵐ x∂K,cT (VisibleRecord p t x)=greenCov (x.1.outside t) f g) :
    J[fun x=>zT (VisibleRecord p t x)*I*(meanDifference p m n t x:ℂ)|visibleFilt p J s]=ᵐ[J]
      fun x=>zS (VisibleRecord p s x)*I*(meanDifference p m n s x:ℂ) := by
  haveI := hJ.1
  haveI := hK.1
  let Y (x : PlanePair p) := x.2.character g*(I*(x.2.rep f:ℂ))
  have hYi (Q : Measure (PlanePair p)) (hQ : PlanePrescription p Q) : Integrable Y Q :=
    ((Complex.ofRealCLM.integrable_comp (integrable_tested_field_zeroMass hp hQ f hf)).const_mul I).bdd_mul
      ((measurable_character (seed_r_pos hp) hg).comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun x=>by unfold ModField.character;rw [IGBlueprint.Lib.norm_cis])
  let a (l : ℝ→CenterRec→ℝ) (z : CenterRec→ℂ) (c : CenterRec→ℝ) (u : ℝ) (v : CenterRec) :=
    z v*(I*(l u v:ℂ)-(c v:ℂ))
  have ham (l : ℝ→CenterRec→ℝ) (hl : ∀ u,Measurable (l u)) (z : CenterRec→ℂ)
      (hzm : Measurable z) (c : CenterRec→ℝ) (hcm : Measurable c) (u : ℝ) : Measurable (a l z c u) :=
    hzm.mul ((measurable_const.mul (Complex.measurable_ofReal.comp (hl u))).sub (Complex.measurable_ofReal.comp hcm))
  have hRead (Q : Measure (PlanePair p)) (hQ : PlanePrescription p Q)
      (l : ℝ→CenterRec→ℝ) (he : ∀ u,Q[fun x=>x.2.rep f|visibleFilt p Q u]=ᵐ[Q] l u ∘ VisibleRecord p u)
      (u : ℝ) (z : CenterRec→ℂ) (c : CenterRec→ℝ) (hzm : Measurable z) (hcm : Measurable c)
      (hz : (fun x=>z (VisibleRecord p u x))=ᵐ[Q] Q[fun x=>x.2.character g|recFilt Q p.ρ u])
      (hc : ∀ᵐ x∂Q,c (VisibleRecord p u x)=greenCov (x.1.outside u) f g) :
      Q[Y|visibleFilt p Q u]=ᵐ[Q] a l z c u ∘ VisibleRecord p u := by
    filter_upwards [visible_twisted_mean hp hQ u f g hf hg hzm hcm hz hc,he u] with x hx hy
    change _=z (VisibleRecord p u x)*(I*(l u (VisibleRecord p u x):ℂ)-(c (VisibleRecord p u x):ℂ))
    change Q[Y|visibleFilt p Q u] x=_ at hx
    rw [hx,show Q[fun x=>x.2.rep f|readSigma Q (VisibleRecord p u)] x=l u (VisibleRecord p u x) from hy]
  let R := visibleRay p ∘ (Prod.fst : PlanePair p→PlaneRay)
  have hR : Measurable R := (measurable_visibleRay p).comp measurable_fst
  have hlaw := visible_ray_law_eq hp hJ hK
  let F (u : ℝ) (e : PlaneRay) := e.record p.ρ u
  have hFm (u : ℝ) : Measurable (F u) := measurable_fixed_record p u
  have hle : observed (F s)≤observed (F t) := by
    rw [show F s=recMap p.ρ s ∘ F t from funext fun e=>record_eq e p.ρ hst]
    exact observed_comp_le (measurable_recMap p.ρ s)
  have hJ_s := hRead J hJ m hmE s zS cS hzSm hcSm hzSJ hcSJ
  have hJ_t := hRead J hJ m hmE t zT cT hzTm hcTm hzTJ hcTJ
  have hK_s := hRead K hK n hnE s zS cS hzSm hcSm hzSK hcSK
  have hK_t := hRead K hK n hnE t zT cT hzTm hcTm hzTK hcTK
  have hJtw := transfer_mean_tower (P:=J) (Q:=J) hR rfl (hFm s) (hFm t) hle (hYi J hJ)
    (ham m hm zS hzSm cS hcSm s) (ham m hm zT hzTm cT hcTm t) hJ_s hJ_t
  have hKtw := transfer_mean_tower (P:=J) (Q:=K) hR hlaw (hFm s) (hFm t) hle (hYi K hK)
    (ham n hn zS hzSm cS hcSm s) (ham n hn zT hzTm cT hcTm t) hK_s hK_t
  have hJti : Integrable (a m zT cT t ∘ F t ∘ R) J := integrable_condExp.congr hJ_t
  have hKtiQ : Integrable (a n zT cT t ∘ F t ∘ R) K := integrable_condExp.congr hK_t
  have hKtm := (ham n hn zT hzTm cT hcTm t).comp (hFm t)
  have hKti := (integrable_map_measure hKtm.aestronglyMeasurable hR.aemeasurable).2 hKtiQ
  rw [← hlaw] at hKti
  have hKtiJ := (integrable_map_measure hKtm.aestronglyMeasurable hR.aemeasurable).1 hKti
  have hsub := condExp_sub hJti hKtiJ (visibleFilt p J s)
  have he (u : ℝ) (z : CenterRec→ℂ) (c : CenterRec→ℝ) :
      (a m z c u ∘ F u ∘ R)-(a n z c u ∘ F u ∘ R)=
        fun x=>z (VisibleRecord p u x)*I*(meanDifference p m n u x:ℂ) := by
    funext x
    simp [a,F,R,VisibleRecord,meanDifference]
    ring
  rw [← he t zT cT,← he s zS cS]
  filter_upwards [hsub,hJtw,hKtw] with x hx hy hz
  change J[(a m zT cT t ∘ F t ∘ R)-(a n zT cT t ∘ F t ∘ R)|visibleFilt p J s] x=_ at hx
  rw [hx,Pi.sub_apply]
  change J[a m zT cT t ∘ F t ∘ R|readSigma J (F s ∘ R)] x-J[a n zT cT t ∘ F t ∘ R|readSigma J (F s ∘ R)] x=_
  rw [hy,hz]
  rfl

end IGBlueprint.Lib.N21_3
