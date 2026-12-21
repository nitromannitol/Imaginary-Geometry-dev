import IGBlueprint.Lib.N22_1FieldChar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- Punctured test characteristic identities determine the full
sigma-finite joint law once arbitrary test evaluations admit common
almost-sure approximations on the two field marginals. -/
theorem joint_eq_of_punctured_char {R : Type} [MeasurableSpace R]
    {J J' : Measure (R×PlaneField)} [SigmaFinite (J.map Prod.fst)]
    (hRay : J.map Prod.fst=J'.map Prod.fst)
    (hApprox : ∀ φ : PlaneTest,∃ ψ : ℕ→PlaneTest,(∀ n,0∉tsupport (ψ n)) ∧
      (∀ᵐ x∂J,Tendsto (fun n=>x.2 (ψ n)) atTop (𝓝 (x.2 φ))) ∧
      (∀ᵐ x∂J',Tendsto (fun n=>x.2 (ψ n)) atTop (𝓝 (x.2 φ))))
    (hChar : ∀ φ : PlaneTest,0∉tsupport φ→∀ B : Set R,MeasurableSet B→
      J (Prod.fst ⁻¹' B)≠∞→
        ∫ x in Prod.fst ⁻¹' B,cis (x.2 φ)∂J=
          ∫ x in Prod.fst ⁻¹' B,cis (x.2 φ)∂J') :
    J=J' := by
  have hField (B : Set R) (hB : MeasurableSet B) (hBf : J (Prod.fst ⁻¹' B)≠∞) :
      (J.restrict (Prod.fst ⁻¹' B)).map Prod.snd=
        (J'.restrict (Prod.fst ⁻¹' B)).map Prod.snd := by
    have hBf' : J' (Prod.fst ⁻¹' B)≠∞ := by
      rw [←Measure.map_apply measurable_fst hB,←hRay,Measure.map_apply measurable_fst hB]
      exact hBf
    let P := J.restrict (Prod.fst ⁻¹' B)
    let Q := J'.restrict (Prod.fst ⁻¹' B)
    haveI : IsFiniteMeasure P := isFiniteMeasure_restrict.2 hBf
    haveI : IsFiniteMeasure Q := isFiniteMeasure_restrict.2 hBf'
    change P.map Prod.snd=Q.map Prod.snd
    apply fld_measure_eq_of_comb_char
    intro c
    let φ := comb (⊤:Window) c
    change (∫ y,(cis∘fun g : PlaneField=>g φ) y∂P.map Prod.snd)=
      ∫ y,(cis∘fun g : PlaneField=>g φ) y∂Q.map Prod.snd
    rw [integral_map measurable_snd.aemeasurable ((continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable),
      integral_map measurable_snd.aemeasurable ((continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable)]
    obtain ⟨ψ,hψ,hP,hQ⟩ := hApprox φ
    have hLimP : Tendsto (fun n=>∫ x,cis (x.2 (ψ n))∂P) atTop (𝓝 (∫ x,cis (x.2 φ)∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _=>1)
        (fun n=>(continuous_cis.measurable.comp ((measurable_distOn_apply _).comp measurable_snd)).aestronglyMeasurable)
        (integrable_const _) (fun n=>ae_of_all _ fun x=>(IGBlueprint.Lib.norm_cis _).le)
        ((ae_restrict_of_ae hP).mono fun x hx=>continuous_cis.continuousAt.tendsto.comp hx)
    have hLimQ : Tendsto (fun n=>∫ x,cis (x.2 (ψ n))∂Q) atTop (𝓝 (∫ x,cis (x.2 φ)∂Q)) :=
      tendsto_integral_of_dominated_convergence (fun _=>1)
        (fun n=>(continuous_cis.measurable.comp ((measurable_distOn_apply _).comp measurable_snd)).aestronglyMeasurable)
        (integrable_const _) (fun n=>ae_of_all _ fun x=>(IGBlueprint.Lib.norm_cis _).le)
        ((ae_restrict_of_ae hQ).mono fun x hx=>continuous_cis.continuousAt.tendsto.comp hx)
    exact tendsto_nhds_unique_of_eventuallyEq hLimP hLimQ
      (Eventually.of_forall fun n=>hChar (ψ n) (hψ n) B hB hBf)
  let ν := J.map (Prod.fst : R×PlaneField→R)
  let S (n : ℕ) := spanningSets ν n×ˢ(univ : Set PlaneField)
  have hSU : ⋃ n,S n=univ := by
    rw [←iUnion_prod_const,iUnion_spanningSets,univ_prod_univ]
  have hSf (n : ℕ) : J (S n)≠∞ := by
    have he : S n=Prod.fst ⁻¹' spanningSets ν n := by ext x; simp [S]
    rw [he]
    rw [←Measure.map_apply measurable_fst (measurableSet_spanningSets ν n)]
    exact (measure_spanningSets_lt_top ν n).ne
  refine Measure.ext_of_generateFrom_of_iUnion _ S generateFrom_prod.symm isPiSystem_prod hSU ?_ hSf ?_
  · intro n
    exact ⟨spanningSets ν n,measurableSet_spanningSets ν n,univ,(show (univ : Set PlaneField)∈{t : Set PlaneField|MeasurableSet t} from (MeasurableSet.univ : MeasurableSet (univ : Set PlaneField))),rfl⟩
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    change MeasurableSet A at hA
    change MeasurableSet B at hB
    change J (A×ˢB)=J' (A×ˢB)
    -- Infinite ray rectangles follow by exhausting their first factor.
    let A₀ (n : ℕ) := A∩spanningSets ν n
    have hm (n : ℕ) : MeasurableSet (A₀ n) := hA.inter (measurableSet_spanningSets ν n)
    have hmono : Monotone A₀ := fun n m hnm=>inter_subset_inter_right _ (monotone_spanningSets ν hnm)
    have hU : ⋃ n,A₀ n=A := by simp [A₀,←inter_iUnion,iUnion_spanningSets]
    have hEq (n : ℕ) : J (A₀ n×ˢB)=J' (A₀ n×ˢB) := by
      have hfin : J (Prod.fst ⁻¹' A₀ n)≠∞ := by
        rw [←Measure.map_apply measurable_fst (hm n)]
        exact (measure_mono (inter_subset_right : A₀ n⊆spanningSets ν n)).trans_lt (measure_spanningSets_lt_top ν n) |>.ne
      have hh := congrArg (fun m : Measure PlaneField=>m B) (hField (A₀ n) (hm n) hfin)
      rw [Measure.map_apply measurable_snd hB,Measure.map_apply measurable_snd hB,
        Measure.restrict_apply (measurable_snd hB),Measure.restrict_apply (measurable_snd hB)] at hh
      have he : Prod.snd ⁻¹' B ∩ Prod.fst ⁻¹' A₀ n=A₀ n×ˢB := by ext x; simp [and_comm]
      rwa [he] at hh
    have hMon : Monotone (fun n=>A₀ n×ˢB) := fun n m hnm=>Set.prod_mono (hmono hnm) Subset.rfl
    rw [←hU,iUnion_prod_const,hMon.measure_iUnion,hMon.measure_iUnion]
    simp_rw [hEq]

end IGBlueprint.Lib.N22_1
