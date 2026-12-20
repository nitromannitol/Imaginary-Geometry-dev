import IGBlueprint.Lib.N21_2EntranceWindow
import IGBlueprint.Lib.N21_2LiftCoupling
import IGBlueprint.Lib.N21_2SequenceUnique

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem asTest_apply_of_le {U V : Window} (h : V≤U) (φ : Test V) (z : ℂ) :
    asTest U φ z=φ z := by rw [N2_3R.asTest_eq h];simp [N2_3R.incl,TestFunction.monoCLM_apply,h]

theorem restrictField_trans {U V W : Window} (hWV : W≤V) (hVU : V≤U) (g : Fld U) :
    restrictField W (restrictField V g)=restrictField W g := by
  apply DFunLike.ext
  intro φ
  rw [N2_3R.restrictField_apply hWV,N2_3R.restrictField_apply hVU,N2_3R.restrictField_apply (hWV.trans hVU)]
  congr 1
  ext z
  rw [asTest_apply_of_le hVU,asTest_apply_of_le hWV,asTest_apply_of_le (hWV.trans hVU)]

theorem restrictField_self {U : Window} (g : Fld U) : restrictField U g=g := by
  apply DFunLike.ext
  intro φ
  rw [N2_3R.restrictField_apply le_rfl]
  congr 1
  ext z
  exact asTest_apply_of_le le_rfl φ z

/-- Adjacent consistency of the restrictions gives all pairwise
consistency on the countable physical exhaustion. -/
theorem entrance_sequence_restrict {g : ∀ n,Fld (entranceWindow n)}
    (h : ∀ n,restrictField (entranceWindow n) (g (n+1))=g n) :
    ∀ n m,n ≤ m → restrictField (entranceWindow n) (g m)=g n := by
  intro n m hnm
  induction m,hnm using Nat.le_induction with
  | base => exact restrictField_self _
  | succ m hnm ih =>
    rw [← h m] at ih
    rwa [restrictField_trans (entranceWindow_mono hnm) (entranceWindow_mono (Nat.le_succ m))] at ih

/-- A compatible sequence of physical field restrictions with the
reference marginal laws can be lifted to a full plane field, retaining
the original experiment and its joint law with every restriction. -/
theorem lift_entrance_field {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure PlaneField} [IsProbabilityMeasure ν]
    {F : Ω→∀ n,Fld (entranceWindow n)} (hF : Measurable F)
    (hCompat : ∀ᵐ ω∂P,∀ n,restrictField (entranceWindow n) (F ω (n+1))=F ω n)
    (hLaw : ∀ n,P.map (fun ω=>F ω n)=ν.map (restrictField (entranceWindow n))) :
    ∃ Q : Measure (Ω×PlaneField),IsProbabilityMeasure Q ∧ Q.map Prod.fst=P ∧ Q.map Prod.snd=ν ∧
      (∀ᵐ x∂Q,∀ n,restrictField (entranceWindow n) x.2=F x.1 n) := by
  let R (g : PlaneField) (n : ℕ) := restrictField (entranceWindow n) g
  have hR : Measurable R := Measurable.of_eval fun n=>N2_3R.measurable_restrictField le_top
  let μ := P.map F
  let νR := ν.map R
  have hset : MeasurableSet {x : ∀ n,Fld (entranceWindow n) | ∀ n m,n ≤ m → restrictField (entranceWindow n) (x m)=x n} := by
    simp only [Set.setOf_forall,← imp_iff_or_not]
    refine MeasurableSet.iInter fun n=>MeasurableSet.iInter fun m=>?_
    by_cases h : n ≤ m
    · simpa [h] using measurableSet_eq_fun ((N2_3R.measurable_restrictField (entranceWindow_mono h)).comp (measurable_pi_apply m)) (measurable_pi_apply n)
    · simp [h]
  have hEq : μ=νR := by
    apply compatible_sequence_unique (r:=fun n m=>restrictField (entranceWindow n))
    · intro n m h;exact N2_3R.measurable_restrictField (entranceWindow_mono h)
    · exact (ae_map_iff hF.aemeasurable hset).2 (hCompat.mono fun x hx=>entrance_sequence_restrict hx)
    · exact (ae_map_iff hR.aemeasurable hset).2 (ae_of_all _ fun g n m h=>restrictField_trans (entranceWindow_mono h) le_top g)
    · intro n
      rw [Measure.map_map (measurable_pi_apply n) hF,Measure.map_map (measurable_pi_apply n) hR]
      exact hLaw n
  let T := ν.map (fun g=>(R g,g))
  have hTm : Measurable (fun g : PlaneField=>(R g,g)) := hR.prodMk measurable_id
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 inferInstance
  have hTf : T.map Prod.fst=P.map F := by rw [Measure.map_map measurable_fst hTm];exact hEq.symm
  obtain ⟨Q,hQ,hQf,hQT⟩ := lift_coupling hF.aemeasurable hTf
  have hQm : Q.map Prod.snd=ν := by
    have he := congrArg (fun μ : Measure ((∀ n,Fld (entranceWindow n))×PlaneField)=>μ.map Prod.snd) hQT
    have hmap : Measurable (fun x : Ω×PlaneField=>(F x.1,x.2)) := (hF.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map measurable_snd hmap,
      Measure.map_map measurable_snd hTm] at he
    change Q.map Prod.snd=ν.map id at he
    rwa [Measure.map_id] at he
  refine ⟨Q,hQ,hQf,hQm,?_⟩
  have hgraph : MeasurableSet {x : (∀ n,Fld (entranceWindow n))×PlaneField | ∀ n,R x.2 n=x.1 n} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun n=>measurableSet_eq_fun ((measurable_pi_apply n).comp (hR.comp measurable_snd))
      ((measurable_pi_apply n).comp measurable_fst)
  have hfull : ∀ᵐ x∂T,∀ n,R x.2 n=x.1 n := (ae_map_iff hTm.aemeasurable hgraph).2 (ae_of_all _ fun _ _=>rfl)
  rw [← hQT] at hfull
  exact ae_of_ae_map ((hF.comp measurable_fst).prodMk measurable_snd).aemeasurable hfull

end IGBlueprint.Lib.N21_2
