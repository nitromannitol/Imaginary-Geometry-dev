import IGBlueprint.Lib.N21_3FullMeanUnique
import IGBlueprint.Lib.N21_3ProtectedReads

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem away_planeTest (ψ : LQGMetric.TestOn puncPlane) : 0∉tsupport (planeTest ψ) := by
  intro h
  exact ((SupercriticalConformalCovariance.ZBConformal.confPushTest invPlane ψ).tsupport_subset h) rfl

theorem full_char_unique_away {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (g : PlaneTest) (hg : resonant p.r g) (hAway : 0∉tsupport g) (t : ℝ) :
    ∃ c : CenterRec→ℂ,Measurable c ∧
      J[fun x=>x.2.character g|recFilt J p.ρ t]=ᵐ[J] c ∘ VisibleRecord p t ∧
      K[fun x=>x.2.character g|recFilt K p.ρ t]=ᵐ[K] c ∘ VisibleRecord p t := by
  haveI := hJ.1
  haveI := hK.1
  obtain ⟨ψ,δ,hψ0,hψ1,hδ0,hδ,hsupp,hrad⟩ := exists_annulus_test t
  let ξ := mass g
  let f := g-ξ • planeTest ψ
  have hmass : mass (planeTest ψ)=1 := (mass_planeTest ψ).trans hψ1
  have hf : mass f=0 := by rw [show f=g-ξ • planeTest ψ from rfl,mass_sub_smul,hmass,mul_one,sub_self]
  have hfaway : 0∉tsupport f := by
    intro h
    have hS : tsupport f⊆tsupport g∪tsupport (planeTest ψ) := by
      change tsupport (fun x=>g x-ξ*planeTest ψ x)⊆_
      exact (tsupport_sub g (fun x=>ξ*planeTest ψ x)).trans
        (union_subset_union_right _ (tsupport_smul_subset_right (fun _=>ξ) (planeTest ψ)))
    exact (hS h).elim hAway (away_planeTest ψ)
  obtain ⟨m,hmm,hmJ,hmK⟩ := full_mean_unique hp hJ hK hKray f hf hfaway t
  obtain ⟨c,hcm,hcJ,hcK⟩ := reference_variance_read hp hJ hK hKray t g hg
  have hξ : ∃ k : ℤ,p.r*ξ=2*π*k := hg
  have hcenter (Q : Measure (PlanePair p)) (hQ : PlanePrescription p Q)
      {M : PlanePair p→PlaneField}
      (hM : ∀ᵐ x∂Q,x.1.hasBanks p t ∧ ∃ n : ℤ,Represents (M x) (x.1.outside t) (fun z=>x.1.mean p t z+n*p.r)) :
      ∀ᵐ x∂Q,∃ n : ℤ,M x (planeTest ψ)=centerValue x.1 p t+n*p.r := by
    filter_upwards [hM,hQ.2.2.1] with x hx ha
    obtain ⟨n,hn⟩ := hx.2
    refine ⟨n,?_⟩
    rw [apply_fixed (reciprocalDisk_inv ha t) p (closedBall_subset_of_le ha hδ le_rfl) ψ hsupp hrad hn,hψ1,mul_one]
    rfl
  have hform (Q : Measure (PlanePair p)) (hQ : PlanePrescription p Q)
      (hmQ : Q[fun x=>x.2.rep f|recFilt Q p.ρ t]=ᵐ[Q] m ∘ VisibleRecord p t)
      (hcQ : ∀ᵐ x∂Q,c (VisibleRecord p t x)=greenCov (x.1.outside t) g g) :
      Q[fun x=>x.2.character g|recFilt Q p.ρ t]=ᵐ[Q] fun x=>
        charGaussian (m (VisibleRecord p t x)+ξ*centerValue x.1 p t) (c (VisibleRecord p t x)) := by
    obtain ⟨M,hM,hχ⟩ := exists_charMart Q hQ
    have hmf := plane_test_mean hp hQ t (hM t).2 f hf
    filter_upwards [(hχ g hg).2 t,hmQ,hmf,hcQ,hcenter Q hQ (hM t).1] with x hx hy hmfx hc ⟨n,hn⟩
    have hMf : M t x f=m (VisibleRecord p t x) := hmfx.symm.trans hy
    have he : M t x g=M t x f+ξ*M t x (planeTest ψ) := by
      rw [show f=g-ξ • planeTest ψ from rfl,map_sub,map_smul,smul_eq_mul]
      ring
    obtain ⟨k,hk⟩ := hξ
    rw [hx,he,hMf,hn,hc]
    have ha : m (VisibleRecord p t x)+ξ*(centerValue x.1 p t+n*p.r)=
        m (VisibleRecord p t x)+ξ*centerValue x.1 p t+2*π*((n*k:ℤ):ℝ) := by
      push_cast
      calc _=m (VisibleRecord p t x)+ξ*centerValue x.1 p t+(n:ℝ)*(p.r*ξ) := by ring
           _=_ := by rw [hk];ring
    rw [ha]
    unfold charGaussian
    let A := m (VisibleRecord p t x)+ξ*centerValue x.1 p t
    let V := greenCov (x.1.outside t) g g
    change Complex.exp (I*((A+2*π*(n*k:ℤ):ℝ):ℂ)-(V:ℂ)/2)=Complex.exp (I*(A:ℂ)-(V:ℂ)/2)
    rw [show I*((A+2*π*(n*k:ℤ):ℝ):ℂ)-(V:ℂ)/2=
      (I*(A:ℂ)-(V:ℂ)/2)+((2*π*(n*k:ℤ):ℝ):ℂ)*I by push_cast;ring,
      Complex.exp_add,show Complex.exp (((2*π*(n*k:ℤ):ℝ):ℂ)*I)=1 from cis_int _,mul_one]

  have hJform := hform J hJ hmJ hcJ
  have hKform := hform K hK hmK hcK
  have hgm : Measurable (fun x : PlanePair p=>x.2.character g) :=
    (measurable_character (seed_r_pos hp) hg).comp measurable_snd
  have hgi : Integrable (fun x : PlanePair p=>x.2.character g) K :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun x=>by unfold ModField.character; rw [IGBlueprint.Lib.norm_cis])
  obtain ⟨b,hbm,hb⟩ := exists_record_condExp ((measurable_fixed_record p t).comp measurable_fst) hgi
  let a := b ∘ fullRecordRead p t
  have ham := hbm.comp (measurable_fullRecordRead p t)
  have haK : K[fun x=>x.2.character g|recFilt K p.ρ t]=ᵐ[K] a ∘ VisibleRecord p t := by
    filter_upwards [hb,ae_fullRecordRead hp hKray t] with x hx hy
    change _=b (fullRecordRead p t (VisibleRecord p t x))
    rw [← show x.1.record p.ρ t=fullRecordRead p t (VisibleRecord p t x) from hy]
    exact hx
  have hKvis : ∀ᵐ x∂K,a ((visibleRay p x.1).record p.ρ t)=
      charGaussian (m ((visibleRay p x.1).record p.ρ t)+ξ*centerValue (visibleRay p x.1) p t)
        (c ((visibleRay p x.1).record p.ρ t)) := by
    filter_upwards [haK,hKform] with x hx hy
    rw [visible_centerValue]
    exact hx.symm.trans hy
  refine ⟨a,ham,?_,haK⟩
  filter_upwards [hJform,ae_visible_transfer hp hJ hK (P:=fun e=>a (e.record p.ρ t)=
    charGaussian (m (e.record p.ρ t)+ξ*centerValue e p t) (c (e.record p.ρ t))) hKvis] with x hx hy
  rw [visible_centerValue] at hy
  exact hx.trans hy.symm

end IGBlueprint.Lib.N21_3
