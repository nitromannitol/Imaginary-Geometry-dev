import IGBlueprint.Lib.N21_3CharUnique
import IGBlueprint.Lib.N21_2WPApprox
import IGBlueprint.Lib.N21_2GaussianConvergence
import IGBlueprint.Lib.N24_4FiniteLaw

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem visible_char_integral_away {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (g : PlaneTest) (hg : resonant p.r g) (hAway : 0∉tsupport g) (t : ℝ)
    {A : Set CenterRec} (hA : MeasurableSet A) :
    (∫ x in VisibleRecord p t ⁻¹' A,x.2.character g ∂J)=∫ x in VisibleRecord p t ⁻¹' A,x.2.character g ∂K := by
  haveI := hJ.1
  haveI := hK.1
  obtain ⟨c,hcm,hcJ,hcK⟩ := full_char_unique_away hp hJ hK hKray g hg hAway t
  have hχm : Measurable (fun x : PlanePair p=>x.2.character g) :=
    (measurable_character (seed_r_pos hp) hg).comp measurable_snd
  have hχi (Q : Measure (PlanePair p)) [IsProbabilityMeasure Q] : Integrable (fun x : PlanePair p=>x.2.character g) Q :=
    Integrable.of_bound hχm.aestronglyMeasurable 1 (ae_of_all _ fun x=>by unfold ModField.character;rw [IGBlueprint.Lib.norm_cis])
  have hAG (Q : Measure (PlanePair p)) : MeasurableSet[visibleFilt p Q t] (VisibleRecord p t ⁻¹' A) :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨measurable_visibleRecord p t hA,_,⟨A,hA,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  have hAH (Q : Measure (PlanePair p)) : MeasurableSet[recFilt Q p.ρ t] (VisibleRecord p t ⁻¹' A) :=
    visibleRecord_filtration_le p Q t _ (hAG Q)
  rw [← setIntegral_condExp ((recFilt J p.ρ).le t) (hχi J) (hAH J),
    ← setIntegral_condExp ((recFilt K p.ρ).le t) (hχi K) (hAH K),
    integral_congr_ae (ae_restrict_of_ae hcJ),integral_congr_ae (ae_restrict_of_ae hcK)]
  have hR : Measurable (visibleRay p ∘ (Prod.fst : PlanePair p→PlaneRay)) :=
    (measurable_visibleRay p).comp measurable_fst
  have hmap := congrArg (Measure.map (fun e : PlaneRay=>e.record p.ρ t)) (visible_ray_law_eq hp hJ hK)
  rw [Measure.map_map (measurable_fixed_record p t) hR,Measure.map_map (measurable_fixed_record p t) hR] at hmap
  change (∫ x in VisibleRecord p t ⁻¹' A,c (VisibleRecord p t x) ∂J)=∫ x in VisibleRecord p t ⁻¹' A,c (VisibleRecord p t x) ∂K
  rw [← setIntegral_map hA hcm.aestronglyMeasurable (measurable_visibleRecord p t).aemeasurable,
    ← setIntegral_map hA hcm.aestronglyMeasurable (measurable_visibleRecord p t).aemeasurable]
  exact congrArg (fun Q : Measure CenterRec=>∫ z in A,c z ∂Q) hmap

theorem visible_char_integral {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (g : PlaneTest) (hg : resonant p.r g) (t : ℝ) {A : Set CenterRec} (hA : MeasurableSet A) :
    (∫ x in VisibleRecord p t ⁻¹' A,x.2.character g ∂J)=∫ x in VisibleRecord p t ⁻¹' A,x.2.character g ∂K := by
  let D (n : ℕ) (x : PlanePair p) := x.2.rep (entranceDelta g n)
  have hConv (Q : Measure (PlanePair p)) (hQ : PlanePrescription p Q) :
      TendstoInMeasure Q D atTop 0 := by
    haveI := hQ.1
    exact centered_gaussian_tendstoInMeasure
      (fun n=>(tested_field_zeroMass_law hp hQ _ (entranceDelta_mass g n)).aemeasurable)
      (fun n=>planeCov_nonneg_zeroMass _ (entranceDelta_mass g n))
      (fun n=>(tested_field_zeroMass_law hp hQ _ (entranceDelta_mass g n)).map_eq)
      (entranceDelta_planeCov_tendsto g)
  obtain ⟨s,hs,hJs⟩ := (hConv J hJ).exists_seq_tendsto_ae
  obtain ⟨r,hr,hKr⟩ := ((hConv K hK).comp hs.tendsto_atTop).exists_seq_tendsto_ae
  let q := s ∘ r
  have hJq : ∀ᵐ x∂J,Tendsto (fun n=>D (q n) x) atTop (𝓝 0) :=
    hJs.mono fun x hx=>hx.comp hr.tendsto_atTop
  have hres (n : ℕ) : resonant p.r (entranceApprox g n) := by
    rw [resonant,entranceApprox,mass_eq,map_sub,← mass_eq,← mass_eq,entranceDelta_mass,sub_zero]
    exact hg
  have hlim (Q : Measure (PlanePair p)) (hQ : PlanePrescription p Q)
      (hAE : ∀ᵐ x∂Q,Tendsto (fun n=>D (q n) x) atTop (𝓝 0)) :
      Tendsto (fun n=>∫ x in VisibleRecord p t ⁻¹' A,x.2.character (entranceApprox g (q n)) ∂Q) atTop
        (𝓝 (∫ x in VisibleRecord p t ⁻¹' A,x.2.character g ∂Q)) := by
    haveI := hQ.1
    refine tendsto_integral_of_dominated_convergence (fun _=>1)
      (fun n=>((measurable_character (seed_r_pos hp) (hres (q n))).comp measurable_snd).aestronglyMeasurable)
      (integrable_const _) (fun n=>ae_of_all _ fun x=>(norm_cis _).le) ?_
    filter_upwards [ae_restrict_of_ae hAE] with x hx
    have hT := (tendsto_const_nhds (x:=x.2.rep g)).sub hx
    have hc := N21_2.continuous_cis.tendsto (x.2.rep g)
    exact hc.comp (by simpa [D,entranceApprox,map_sub] using hT)
  have h1 := hlim J hJ hJq
  have h2 := hlim K hK hKr
  have he : (fun n=>∫ x in VisibleRecord p t ⁻¹' A,x.2.character (entranceApprox g (q n)) ∂J)=
      (fun n=>∫ x in VisibleRecord p t ⁻¹' A,x.2.character (entranceApprox g (q n)) ∂K) :=
    funext fun n=>visible_char_integral_away hp hJ hK hKray _ (hres _) (entranceApprox_away _ _) t hA
  rw [he] at h1
  exact tendsto_nhds_unique h1 h2

theorem visible_joint_record_law {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (t : ℝ) :
    J.map (fun x=>(VisibleRecord p t x,x.2))=K.map (fun x=>(VisibleRecord p t x,x.2)) := by
  haveI := hJ.1
  haveI := hK.1
  let R (x : PlanePair p) := (VisibleRecord p t x,x.2)
  have hR : Measurable R := (measurable_visibleRecord p t).prodMk measurable_snd
  have rect (A : Set CenterRec) (hA : MeasurableSet A) (B : Set (WPField p.r)) (hB : MeasurableSet B) :
      J.map R (A×ˢB)=K.map R (A×ˢB) := by
    have he : (J.restrict (VisibleRecord p t ⁻¹' A)).map Prod.snd=
        (K.restrict (VisibleRecord p t ⁻¹' A)).map Prod.snd := by
      apply N24_4.finite_law (seed_r_pos hp)
      intro g hg
      have hgm := (measurable_character (seed_r_pos hp) hg).stronglyMeasurable
      rw [integral_map measurable_snd.aemeasurable hgm.aestronglyMeasurable,integral_map measurable_snd.aemeasurable hgm.aestronglyMeasurable]
      exact visible_char_integral hp hJ hK hKray g hg t hA
    have hh := congrArg (fun Q : Measure (WPField p.r)=>Q B) he
    rw [Measure.map_apply measurable_snd hB,Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (measurable_snd hB),Measure.restrict_apply (measurable_snd hB)] at hh
    rw [Measure.map_apply hR (hA.prod hB),Measure.map_apply hR (hA.prod hB)]
    have hEq : R ⁻¹' (A×ˢB)=Prod.snd ⁻¹' B∩VisibleRecord p t ⁻¹' A := by ext x; simp [R,and_comm]
    rwa [hEq]
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    exact rect A hA B hB
  · simpa using rect _ MeasurableSet.univ _ MeasurableSet.univ

end IGBlueprint.Lib.N21_3
