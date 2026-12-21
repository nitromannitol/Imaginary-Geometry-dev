import IGBlueprint.Lib.N22_1AbsoluteLaw
import IGBlueprint.Lib.N22_1ExitCandidate
import IGBlueprint.Lib.N22_1PlaneLocal
import IGBlueprint.Lib.N22_1TiltMarginal
import IGBlueprint.Lib.N22_1SeamResample
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N25_2 LQGMetric InteractingSLE.GFF

theorem sigmaFinite_local_unpinned {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : Measurable h) {A : Window} (hA : (points A).Nonempty) :
    SigmaFinite (((P.prod volume).map (model 1 h)).map (restrictDist A)) := by
  obtain ⟨φ,hφ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hA
  apply SigmaFinite.of_map _ (measurable_distOn_apply φ).aemeasurable
  rw [Measure.map_map (measurable_distOn_apply φ) (measurable_restrictDist A)]
  change SigmaFinite (((P.prod volume).map (model 1 h)).map (fun g=>g (testIncl A ⊤ φ)))
  have hφ' : mass (testIncl A ⊤ φ)=1 := by
    unfold mass at *
    rw [coe_testIncl le_top]
    exact hφ
  rw [unpinned_mass_one hh hφ']
  infer_instance

/-- The conditional exterior resampling of an observed marginal has the exact
target field law on the original tilted sample. -/
theorem compProd_resample_marginal {S Y Z : Type} [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Z} [IsProbabilityMeasure P]
    {H : S→Y} {G : Z→Y} (hH : Measurable H) (hG : Measurable G)
    (hLaw : Q.map H=P.map G) :
    (Q ⊗ₘ (condDistrib id G P).comap H hH).map Prod.snd=P := by
  let κ := condDistrib id G P
  have hκ : P.map G ⊗ₘ κ=P.map (fun z=>(G z,z)) :=
    compProd_map_condDistrib hG.aemeasurable measurable_id.aemeasurable
  ext B hB
  rw [Measure.map_apply measurable_snd hB,Measure.compProd_apply (measurable_snd hB)]
  change (∫⁻ z,κ (H z) B∂Q)=P B
  rw [←lintegral_map (κ.measurable_coe hB) hH,hLaw]
  have hh := congrArg (fun ν : Measure (Y×Z)=>ν (Prod.snd ⁻¹' B)) hκ
  rw [Measure.compProd_apply (measurable_snd hB),
    Measure.map_apply (show Measurable (fun z : Z=>(G z,z)) from hG.prodMk measurable_id) (measurable_snd hB)] at hh
  exact hh

/-- A normalized compact-exit candidate with exact proper field marginal.
The tilt is the Radon-Nikodym density of the retained local observation. -/
theorem candidate_law_of_absolute {p : Seed} (hp : p.good) {U V A B : Window}
    {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (hA : (points A).Nonempty) (hAB : insideCompactly A B)
    (hBU : B≤U) (hBb : Bornology.IsBounded (points B))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q] {F : EntranceSample→PlaneField}
    (hF : Measurable F) (hJoin : Q.map (entranceJoin p)=entrance p)
    (hMarg : (ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)).map Prod.snd=
      (P.prod volume).map (model 1 h)) :
    let S := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
    let H := restrictDist A ∘ Prod.snd ∘ absoluteSampler p F
    ∃ hH : Measurable H,
    let T := S.withDensity (((gffLaw U m).map (restrictDist A)).rnDeriv (S.map H) ∘ H)
    ∃ _ : IsProbabilityMeasure T,
    ∃ L : Kernel (Fld A) (Fld U), ∃ _ : IsMarkovKernel L,
    Given (gffLaw U m) (restrictDist A) id L ∧
    T.map H=(gffLaw U m).map (restrictDist A) ∧
    (T ⊗ₘ L.comap H hH).map Prod.snd=gffLaw U m ∧ T≪Q.prod (Measure.count : Measure ℤ) ∧ Equivalent T S ∧
    let J := (T ⊗ₘ L.comap H hH).map
      (fun x=>((liftRay (entranceJoin p x.1.1).1 x.1.2).exitRay V,x.2))
    GFF J Prod.snd m ∧ ∀ᵐ x∂J,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) := by
  let S := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
  let H := restrictDist A ∘ Prod.snd ∘ absoluteSampler p F
  have hS := measurable_absoluteSampler p hF
  have hH : Measurable H := (measurable_restrictDist A).comp (measurable_snd.comp hS)
  have hObs : S.map H=((P.prod volume).map (model 1 h)).map (restrictDist A) := by
    rw [←Measure.map_map (measurable_restrictDist A) (measurable_snd.comp hS),
      ←Measure.map_map measurable_snd hS,Measure.map_smul _ hS.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable]
    rw [←Measure.map_smul _ measurable_snd.aemeasurable,hMarg]
  haveI : SigmaFinite (S.map H) := hObs.symm ▸ sigmaFinite_local_unpinned hh.measurable hA
  have hAB' : A≤B := fun _ hz=>hAB.2 (subset_closure hz)
  have hBne : (points B).Nonempty := hA.mono hAB'
  have h₁ := proper_equiv_ref hU.1.2 hU.2.2.2.2 hBU hAB.1 hAB.2 hBne
  have h₂ := unpinned_local_equiv hBb hBne hAB hh
  have hBU' : (restrictField (U:=U) A) = restrictDist A := funext (restrictField_eq (hAB'.trans hBU))
  have hBB' : (restrictField (U:=B) A) = restrictDist A := funext (restrictField_eq hAB')
  rw [hBU',hBB'] at h₁
  have hAc : (gffLaw U m).map (restrictDist A) ≪ S.map H := by
    rw [hObs]
    exact h₁.1.trans h₂.2
  have hRev : S.map H ≪ (gffLaw U m).map (restrictDist A) := by
    rw [hObs]
    exact h₂.1.trans h₁.2
  have hm : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  letI := isProbabilityMeasure_gffLaw hU.1.2 hm
  haveI : IsProbabilityMeasure ((gffLaw U m).map (restrictDist A)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist A).aemeasurable).2 inferInstance
  obtain ⟨hT,hTmap,hTac⟩ := tilt_to_observation hH hAc
  letI := hT
  let L := condDistrib id (restrictDist A) (gffLaw U m)
  have hMargProper := compProd_resample_marginal hH (measurable_restrictDist A) hTmap
  have hTAC := hTac.trans Measure.smul_absolutelyContinuous
  have hd := Measure.measurable_rnDeriv ((gffLaw U m).map (restrictDist A)) (S.map H)
  have hpos := ae_of_ae_map hH.aemeasurable (hRev.ae_le (Measure.rnDeriv_pos hAc))
  have hTS : Equivalent (S.withDensity (((gffLaw U m).map (restrictDist A)).rnDeriv (S.map H)∘H)) S :=
    ⟨hTac,withDensity_absolutelyContinuous' (hd.comp hH).aemeasurable
      (hpos.mono fun x hx=>ne_of_gt hx)⟩
  have hJoinRay : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw := by
    change Q.map (Prod.fst ∘ entranceJoin p)=_
    rw [←Measure.map_map measurable_fst (measurable_entranceJoin p),hJoin]
    exact (Classical.epsilon_spec (n21_2 p hp).2 : IsEntrance p (entrance p)).1.1
  refine ⟨hH,hT,L,inferInstance,
    given_condDistrib (measurable_restrictDist A).aemeasurable measurable_id.aemeasurable,hTmap,
    hMargProper,hTAC,hTS,?_⟩
  exact exit_candidate_geometry hp hU hV hJoinRay hTAC (L.comap H hH) hMargProper


theorem exists_candidate_law {p : Seed} (hp : p.good) {U V A B : Window}
    {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (hA : (points A).Nonempty) (hAB : insideCompactly A B)
    (hBU : B≤U) (hBb : Bornology.IsBounded (points B))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) :
    ∃ Q : Measure EntranceSample, ∃ _ : IsProbabilityMeasure Q,
    ∃ F : EntranceSample→PlaneField, Measurable F ∧ Q.map (entranceJoin p)=entrance p ∧
    let S := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
    let H := restrictDist A ∘ Prod.snd ∘ absoluteSampler p F
    ∃ hH : Measurable H,
    let T := S.withDensity (((gffLaw U m).map (restrictDist A)).rnDeriv (S.map H) ∘ H)
    ∃ _ : IsProbabilityMeasure T,
    ∃ L : Kernel (Fld A) (Fld U), ∃ _ : IsMarkovKernel L,
    Given (gffLaw U m) (restrictDist A) id L ∧
    T.map H=(gffLaw U m).map (restrictDist A) ∧
    (T ⊗ₘ L.comap H hH).map Prod.snd=gffLaw U m ∧ T≪Q.prod (Measure.count : Measure ℤ) ∧
    let J := (T ⊗ₘ L.comap H hH).map
      (fun x=>((liftRay (entranceJoin p x.1.1).1 x.1.2).exitRay V,x.2))
    GFF J Prod.snd m ∧ ∀ᵐ x∂J,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) := by
  obtain ⟨Q,hQ,F,hF,hJoin,hMarg,_,_,_⟩ := exists_absolute_law p hp hh
  letI := hQ
  obtain ⟨hH,hT,L,hL,hGiven,hMap,hFmap,hAC,_,hGeom⟩ :=
    candidate_law_of_absolute hp hU hV hA hAB hBU hBb hh hF hJoin hMarg
  exact ⟨Q,hQ,F,hF,hJoin,hH,hT,L,hL,hGiven,hMap,hFmap,hAC,hGeom⟩

end IGBlueprint.Lib.N22_1
