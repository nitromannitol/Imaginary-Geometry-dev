import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N21_2GaussianConvergence

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Every full source event, including a non-Borel geometric
predicate, remains full for almost every actual identity kernel.
Use a measurable full subset of the event once. -/
theorem given_full_ae {X H : Type} [MeasurableSpace X] [MeasurableSpace H] [Nonempty X]
    {P : Measure X} [IsFiniteMeasure P] {R : X→H}
    {K : Kernel H X} [IsMarkovKernel K] (hK : Given P R id K)
    {Q : X→Prop} (hQ : ∀ᵐ x∂P,Q x) :
    ∀ᵐ y∂P.map R,∀ᵐ x∂K y,Q x := by
  obtain ⟨A,hAs,hAm,hA⟩:=exists_measurable_superset_of_null
    (s:={x|¬Q x}) (ae_iff.1 hQ)
  let S := Aᶜ
  have hS : MeasurableSet S := hAm.compl
  have hP : ∀ᵐ x∂P,x∈S := by
    rw [ae_iff]
    simpa [S] using hA
  obtain ⟨κ,hκ,hκK,hPair⟩:=N1_1.map_pair_eq_compProd hK
  letI:=hκ
  have he : P.map R ⊗ₘ K=P.map (fun x=>(R x,x)) := by
    rw [←Measure.compProd_congr hκK,←hPair]
    rfl
  have hAll : ∀ᵐ p∂P.map (fun x=>(R x,x)),p.2∈S :=
    (ae_map_iff (hK.1.prodMk aemeasurable_id) (measurable_snd hS)).2 hP
  rw [←he] at hAll
  filter_upwards [Measure.ae_ae_of_ae_compProd hAll] with y hy
  exact hy.mono fun x hx=>by by_contra hn;exact hx (hAs hn)

/-- A countably encoded identity history is concentrated on its
actual observed code in almost every full conditional fiber. The
raw time-indexed record need not have a Borel diagonal. -/
theorem given_concentrated_code {X H C : Type}
    [MeasurableSpace X] [MeasurableSpace H] [Nonempty X] [MeasurableSpace C] [MeasurableEq C]
    {P : Measure X} [IsFiniteMeasure P] {R : X→H}
    {K : Kernel H X} [IsMarkovKernel K] (hK : Given P R id K)
    {code : H→C} (hcode : Measurable code) :
    ∀ᵐ y∂P.map R,∀ᵐ x∂K y,code (R x)=code y := by
  let R' := hK.1.mk R
  have hRm := hK.1.measurable_mk
  have hEq := hK.1.ae_eq_mk
  obtain ⟨κ,hκ,hκK,hPair⟩:=N1_1.map_pair_eq_compProd hK
  letI:=hκ
  have he : P.map R ⊗ₘ K=P.map (fun x=>(R x,x)) := by
    rw [←Measure.compProd_congr hκK,←hPair]
    rfl
  let E : Set (H×X):={p | code (R' p.2)=code p.1}
  have hE : MeasurableSet E := measurableSet_eq_fun
    (hcode.comp (hRm.comp measurable_snd)) (hcode.comp measurable_fst)
  have hAll : ∀ᵐ p∂P.map (fun x=>(R x,x)),p∈E := by
    apply (ae_map_iff (hK.1.prodMk aemeasurable_id) hE).2
    filter_upwards [hEq] with x hx
    exact congrArg code hx.symm
  rw [←he] at hAll
  filter_upwards [Measure.ae_ae_of_ae_compProd hAll,given_full_ae hK hEq] with y hy hread
  filter_upwards [hy,hread] with x hx he
  change code (R' x)=code y at hx
  rwa [he]

/-- Integrate a countably measurable terminal failure event from
actual conditional kernels back to the original experiment. -/
theorem ae_of_identity_given {X H : Type} [MeasurableSpace X] [MeasurableSpace H] [Nonempty X]
    {P : Measure X} [IsFiniteMeasure P] {R : X→H}
    {K : Kernel H X} [IsMarkovKernel K] (hK : Given P R id K)
    {S : Set X} (hS : MeasurableSet S) (h : ∀ᵐ y∂P.map R,∀ᵐ x∂K y,x∈S) :
    ∀ᵐ x∂P,x∈S := by
  obtain ⟨κ,hκ,hκK,hPair⟩:=N1_1.map_pair_eq_compProd hK
  letI:=hκ
  have he : P.map R ⊗ₘ K=P.map (fun x=>(R x,x)) := by
    rw [←Measure.compProd_congr hκK,←hPair]
    rfl
  have hAll : ∀ᵐ p∂P.map R ⊗ₘ K,p.2∈S :=
    (Measure.ae_compProd_iff (measurable_snd hS)).2 h
  rw [he] at hAll
  exact (ae_map_iff (hK.1.prodMk aemeasurable_id) (measurable_snd hS)).1 hAll

end IGBlueprint.Lib.N25_6
