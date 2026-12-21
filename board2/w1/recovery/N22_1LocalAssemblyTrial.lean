import IGBlueprint.Lib.N22_1AbsoluteLaw
import IGBlueprint.Lib.N22_1ExitCandidate
import IGBlueprint.Lib.N22_1PlaneLocal
import IGBlueprint.Lib.N22_1TiltMarginal
import IGBlueprint.Lib.N22_1SeamResample
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt
import IGBlueprint.Lib.N22_1CollarWindows
import IGBlueprint.Lib.N22_1AdmissibleBall
import Mathlib.Topology.Order.IntermediateValue
import IGBlueprint.Lib.N22_1AmbientIso
import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N22_1ReindexLaw
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1Restrict
import IGBlueprint.Lib.N22_1Exhaust
import IGBlueprint.Lib.N22_1MaxGraph

section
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
end

section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open LQGMetric LQGMetric.Blueprint
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Every positive-width collar of a nonempty compact set has an
actual nonempty open observation window. -/
theorem collarWindow_nonempty {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {a b : ℝ} (ha : 0<a) (hab : a<b) : (points (collarWindow K a b)).Nonempty := by
  obtain ⟨x,hx⟩ := hKne
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  let r := max R 0
  let y : ℂ := ((r+b+1:ℝ):ℂ)
  have hy : b+1≤infDist y K := by
    apply (le_infDist hKne).2
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 (hR hz)
    have hyn : ‖y‖=r+b+1 := by
      rw [show y=((r+b+1:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
      have := le_max_right R 0
      linarith
    have ht : ‖y‖≤dist y z+‖z‖ := by
      rw [dist_eq_norm]
      calc ‖y‖=‖y-z+z‖ := by rw [sub_add_cancel]
           _≤‖y-z‖+‖z‖ := norm_add_le _ _
    rw [hyn] at ht
    have := le_max_left R 0
    linarith
  have hxm : infDist x K=0 := infDist_zero_of_mem hx
  let m := (a+b)/2
  have ham : a<m := by dsimp [m];linarith
  have hmb : m<b := by dsimp [m];linarith
  have hm : m∈Icc (infDist x K) (infDist y K) := by rw [hxm];exact ⟨by linarith,by linarith⟩
  obtain ⟨z,hz⟩ := intermediate_value_univ x y (continuous_infDist_pt (s:=K)) hm
  refine ⟨z,?_,?_⟩
  · exact (mem_thickening_iff_infDist_lt hKne).2 (hz.symm ▸ hmb)
  · intro h
    have h' := cthickening_subset_thickening' (by linarith : 0<m) ham K h
    exact (lt_irrefl m) (hz ▸ (mem_thickening_iff_infDist_lt hKne).1 h')

/-- The open complement of a thinner collar is admissible by any
omitted ball, and its thin germ neighborhood fits in the larger collar. -/
theorem collar_germ_geometry {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {a b c d ε : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hcd : c<d) (hε : 0<ε) (hε₁ : a+ε<b) (hε₂ : c+ε<d) :
    let V : Window := ⟨thickening b K ∪ (cthickening c K)ᶜ,
      isOpen_thickening.union isClosed_cthickening.isOpen_compl⟩
    (points V).Nonempty ∧ ZBAdmissible V ∧
      Disjoint (points V) (points (collarWindow K b c)) ∧
      (nbhdO ε (points V)ᶜ:Set ℂ)⊆points (collarWindow K a d) ∧
      ∃ α : PlaneTest,mass α=1 ∧ tsupport α⊆points (collarWindow K b c) ∧
        tsupport α⊆(nbhdO ε (points V)ᶜ:Set ℂ) := by
  intro V
  have hVne : (points V).Nonempty := hKne.mono ((self_subset_thickening (by linarith : 0<b) K).trans subset_union_left)
  let Z := collarWindow K b c
  have hZne : (points Z).Nonempty := collarWindow_nonempty hK hKne (by linarith) hbc
  have hZV : Disjoint (points V) (points Z) := by
    apply Set.disjoint_left.2
    intro z hz hzZ
    rcases hz with hb'|hc'
    · exact hzZ.2 (thickening_subset_cthickening _ _ hb')
    · exact hc' (thickening_subset_cthickening _ _ hzZ.1)
  obtain ⟨z,hz⟩ := hZne
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 Z.isOpen z hz
  have hAdm := zbAdmissible_of_disjoint_ball hδ (hZV.mono_right hball)
  have hZsub : points Z⊆(points V)ᶜ := fun z hz hv=>Set.disjoint_left.1 hZV hv hz
  have hSub : (nbhdO ε (points V)ᶜ:Set ℂ)⊆points (collarWindow K a d) := by
    intro z hz
    obtain ⟨y,hy,hyz⟩ := mem_thickening_iff.1 hz
    have hyB : y∉thickening b K := fun h=>hy (Or.inl h)
    have hyC : y∈cthickening c K := by by_contra h;exact hy (Or.inr h)
    constructor
    · let c' := (c+(d-ε))/2
      have hc' : c<c' := by dsimp [c'];linarith
      have hc'd : c'+ε<d := by dsimp [c'];linarith
      obtain ⟨w,hw,hyw⟩ := mem_thickening_iff.1 (cthickening_subset_thickening' (by linarith : 0<c') hc' K hyC)
      exact mem_thickening_iff.2 ⟨w,hw,(dist_triangle z y w).trans_lt (by linarith)⟩
    · intro hzA
      let a' := (a+(b-ε))/2
      have ha' : a<a' := by dsimp [a'];linarith
      have ha'b : a'+ε<b := by dsimp [a'];linarith
      obtain ⟨w,hw,hzw⟩ := mem_thickening_iff.1 (cthickening_subset_thickening' (by linarith : 0<a') ha' K hzA)
      apply hyB
      refine mem_thickening_iff.2 ⟨w,hw,(dist_triangle y z w).trans_lt ?_⟩
      rw [dist_comm y z]
      linarith
  obtain ⟨α,hα⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hZne
  let A := InteractingSLE.GFF.testIncl Z (⊤:Window) α
  have hAe : (A:ℂ→ℝ)=α := InteractingSLE.GFF.coe_testIncl le_top α
  have hA : mass A=1 := by unfold mass;rw [hAe];exact hα
  have hAs : tsupport A⊆points Z := by rw [hAe];exact α.tsupport_subset
  refine ⟨hVne,hAdm,hZV,hSub,A,hA,hAs,?_⟩
  exact hAs.trans (hZsub.trans (self_subset_thickening hε _))

end IGBlueprint.Lib.N22_1
end

section
set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2AmbientCov

/-- The same compact test function has the same ambient Riesz energy
regardless of the larger test window in which it was packaged. -/
theorem ambientVector_congr_test {A U V : Window} (φ : Test U) (ψ : Test V)
    (h : (φ:ℂ→ℝ)=ψ) : ambientVector A φ=ambientVector A ψ := by
  apply Subtype.ext
  change ambientRiesz A φ=ambientRiesz A ψ
  unfold ambientRiesz
  rw [h]

end IGBlueprint.Lib.N22_1
end

section
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2

/-- A graph using an exterior observation whose conditional law depends
only on the interior observation factors through the interior. -/
theorem graph_of_conditional_exterior_sigmaFinite {Ω X Y Z : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [SigmaFinite P] {A : Ω→X} {B : Ω→Y} {C : Ω→Z}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    {K : Kernel Y Z} [IsMarkovKernel K]
    (hLaw : P.map (fun ω=>((A ω,B ω),C ω))=P.map (fun ω=>(A ω,B ω)) ⊗ₘ K.comap Prod.snd measurable_snd)
    {F : Y×Z→X} (hF : Measurable F) (hGraph : ∀ᵐ ω∂P,A ω=F (B ω,C ω)) : Recovers P B A := by
  let E : Set ((X×Y)×Z) := {z | z.1.1=F (z.1.2,z.2)}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst.fst (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  have hAll : ∀ᵐ z∂P.map (fun ω=>(A ω,B ω)),∀ᵐ y∂K z.2,z.1=F (z.2,y) := by
    have hh : ∀ᵐ z∂P.map (fun ω=>(A ω,B ω)) ⊗ₘ K.comap Prod.snd measurable_snd,z∈E := by
      rw [←hLaw]
      exact (ae_map_iff ((hA.prodMk hB).prodMk hC) hE).2 hGraph
    exact (Measure.ae_compProd_iff hE).1 hh
  let e := embeddingReal X
  have he := measurableEmbedding_embeddingReal X
  let g (y : Y) := ∫ z,Real.arctan (e (F (y,z)))∂K y
  have hgm : Measurable g := (Real.continuous_arctan.measurable.comp (he.measurable.comp hF)).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hval : ∀ᵐ w∂P,g (B w)=Real.arctan (e (A w)) := by
    filter_upwards [ae_of_ae_map (hA.prodMk hB) hAll] with w hw
    change (∫ z,Real.arctan (e (F (B w,z)))∂K (B w))=Real.arctan (e (A w))
    have hh : ∀ᵐ z∂K (B w),Real.arctan (e (F (B w,z)))=Real.arctan (e (A w)) :=
      hw.mono fun z hz=>congrArg (fun x=>Real.arctan (e x)) hz.symm
    rw [integral_congr_ae hh]
    simp
  have htan : Measurable Real.tan := by
    rw [show Real.tan=fun x=>Real.sin x/Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine ⟨hB,he.invFun ∘ Real.tan ∘ g,he.measurable_invFun.comp (htan.comp hgm),?_⟩
  filter_upwards [hval] with w hw
  change he.invFun (Real.tan (g (B w)))=A w
  rw [hw,Real.tan_arctan,he.leftInverse_invFun]

end IGBlueprint.Lib.N22_1
end

section
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2

/-- A graph for all integer lifts of a local field gives a single Borel
graph over its period quotient on the original entrance sample. -/
theorem period_graph_of_all_lifts {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {Q : Measure Ω} [SigmaFinite Q] {U : Window} {r : ℝ} (hr : 0<r)
    (φ : Test U) (hφ : mass φ=1) {F : Ω→Fld U} (hF : Measurable F)
    {A : Ω→X} {g : Fld U→X} (hg : Measurable g)
    (hGraph : ∀ᵐ z∂Q.prod (Measure.count : Measure ℤ),g (shift (F z.1) ((z.2:ℝ)*r))=A z.1) :
    Recovers Q (fun x=>reduceField r (F x)) A := by
  have hEach (i : ℤ) : ∀ᵐ x∂Q,g (shift (F x) ((i:ℝ)*r))=A x := by
    have hac := map_count_fiber_ac (Q:=Q) (F:=id) measurable_id i
    rw [Measure.map_id] at hac
    exact ae_of_ae_map measurable_prodMk_right.aemeasurable (hac.ae_le hGraph)
  let f (H : ModField U r) := g H.rep
  have hf : Measurable f := hg.comp (measurable_rep_window hr hφ)
  refine ⟨((show Measurable (reduceField (U:=U) r) from fun _ h=>h).comp hF).aemeasurable,f,hf,?_⟩
  filter_upwards [ae_all_iff.2 hEach] with x hx
  change g (reduceField r (F x)).rep=A x
  rw [rep_reduce_window hr hφ]
  exact hx (-⌊F x (unitTest U)/r⌋)

end IGBlueprint.Lib.N22_1
end

section
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 LQGMetric InteractingSLE.GFF

/-- A proper complementary Gaussian law is the restriction of the
intrinsic plane zero extension of that same surviving domain, plus its
entire proper distributional mean. This allows one common energy
regression proof for the plane and proper killed fields. -/
theorem proper_ambient_law_as_plane {U V : Window} (hV : ZBAdmissible V)
    {K : Measure (Fld U)} [IsProbabilityMeasure K] (M : Fld U)
    (hK : ∀ c : CoordJ,(∫ T,cis (T (comb U c))∂K)=
      charGaussian (M (comb U c)) (greenCov (points V) (comb U c) (comb U c))) :
    ∃ ν : Measure PlaneField,IsProbabilityMeasure ν ∧ IsZBGFFExtOn V ⊤ id ν ∧
      K=ν.map (fun T=>restrictDist U T+M) := by
  obtain ⟨ν,hν,hZ,hChar⟩ := exists_plane_ambient_zb_law hV
  letI := hν
  have hF : Measurable (fun T : PlaneField=>restrictDist U T+M) :=
    (measurable_add_fld M).comp (measurable_restrictDist U)
  haveI : IsProbabilityMeasure (ν.map (fun T=>restrictDist U T+M)) := inferInstance
  refine ⟨ν,hν,hZ,?_⟩
  apply fld_measure_eq_of_comb_char
  intro c
  let φ := comb U c
  let ψ := testIncl U ⊤ φ
  rw [hK c,integral_map hF.aemeasurable
    ((continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable)]
  change charGaussian (M φ) (greenCov (points V) φ φ)=
    ∫ T,cis (T ψ+M φ)∂ν
  simp_rw [cis_add]
  rw [integral_mul_const,hChar ψ,show (ψ:ℂ→ℝ)=φ from coe_testIncl le_top φ]
  unfold charGaussian cis
  rw [←Complex.exp_add]
  congr 1
  ring

end IGBlueprint.Lib.N22_1
end

section
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Exact frozen root assembly from local uniqueness and graph recovery.
All three posterior, consistency, and maximal clauses follow from
the already proved generic compact-exit restriction machinery. -/
theorem n22_1_assemble (p : Seed) (U : Window) (m : ℂ→ℝ) (hp : p.good) (hU : properData U m)
    (hLocal : ∀ V,exitWindow V U→∃! J : Measure (ExitPair U),ExitPrescription p m V J)
    (hGraph : ∀ V O,exitWindow V U→exitWindow O U→insideCompactly V O→PlaneGraph p→ExitGraph p m V O U) :
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m) := by
  have hSpec (V : Window) (hV : exitWindow V U) : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec (hLocal V hV).exists
  have hCons (V O : Window) (hV : exitWindow V U) (hO : exitWindow O U)
      (hVO : insideCompactly V O) :
      HasLawOn (exitJoint p m O U) (exitRestrict V) (exitJoint p m V U) := by
    have hVO' : points V⊆points O := subset_closure.trans hVO.2
    have hR := exitPrescription_restrict (hSpec O hO) hU.2.2.2.2 hV.1 hVO'
    obtain ⟨J,hJ,hUnique⟩ := hLocal V hV
    exact ⟨aemeasurable_exitRestrict (V:=V) (hSpec O hO),
      (hUnique _ hR).trans (hUnique _ (hSpec V hV)).symm⟩
  have hEx : ∃ V,Exhausts U V := exists_exhausts hU.2.1 hU.2.2.1
  have hMax (V : ℕ→Window) (hV : Exhausts U V) : ∃! J,Maximal p U m V J :=
    maximal_of_consistent hV.1 (fun n=>exitJoint p m (V n) U)
      (fun n=>hSpec _ (hV.1 n).1)
      (fun n=>hCons _ _ (hV.1 n).1 (hV.1 (n+1)).1 (hV.1 n).2)
  refine ⟨?_,hEx,hMax,?_⟩
  · intro V hV
    exact ⟨hLocal V hV,fun τ=>posterior_of_exit (hSpec V hV),fun O hO hVO=>
      ⟨hCons V O hV hO hVO,hGraph V O hV hO hVO⟩⟩
  · intro hPG
    let V := exhauster U
    have hV : Exhausts U V := Classical.epsilon_spec hEx
    have hJ : Maximal p U m V (maximal p U m) := Classical.epsilon_spec (hMax V hV).exists
    exact maximal_graph_of_local hp hU.1.1
      (fun n=>subset_closure.trans (hV.1 n).1.2.2.2)
      (fun n=>exitJoint p m (V n) U) hJ.2.2
      (fun n=>hGraph _ _ (hV.1 n).1 (hV.1 (n+1)).1 (hV.1 n).2 hPG)

end IGBlueprint.Lib.N22_1
end
