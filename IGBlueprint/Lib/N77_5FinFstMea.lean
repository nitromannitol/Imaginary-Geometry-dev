import IGBlueprint.Lib.N77_1FinMix

/-!
# Node 77.5, support of the first path: the measure theory of the assembly

`joint`: a pair `(Y, X)` with a kernel `K₁` for `X` given `Y`, and data `W X` on the event `X ∈ T`. If for almost every `Y`, outside a null
set of `X`, every point which is `Near` the data is in the support of the conditional law of `X` given `(W X, Y)` as soon as a null set of
`X` is avoided, then this holds for the conditional law of `X` given `Y` under almost every conditional law given the data.
The set of the pairs `(w, Y)` with a bad near point is the projection of a Borel set (`Ana`), so it passes from the fibres to the joint law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin

variable {D S : Type} [MeasurableSpace D] [StandardBorelSpace D] [MeasurableSpace S] [StandardBorelSpace S]

theorem ae_map_null {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ) {q : Y → Prop}
    (hq : NullMeasurableSet {y | q y} (μ.map f)) : (∀ᵐ y ∂μ.map f, q y) ↔ ∀ᵐ x ∂μ, q (f x) := by
  rw [ae_iff,ae_iff,show {y | ¬ q y} = {y | q y}ᶜ from rfl,Measure.map_apply₀ hf hq.compl]
  rfl

/-- Two disintegrations of one law agree almost everywhere. -/
theorem split_kernel {ν : Measure D} [IsFiniteMeasure ν] {K : Kernel D (S × S)} [IsMarkovKernel K] {κ : Kernel (D × S) S} [IsMarkovKernel κ]
    (h : (ν ⊗ₘ K).map (fun z => ((z.1,z.2.1),z.2.2)) = ((ν ⊗ₘ K).map fun z => (z.1,z.2.1)) ⊗ₘ κ) [Nonempty S] :
    ∀ᵐ w ∂ν, ∀ A B : Set S, MeasurableSet A → MeasurableSet B →
      K w (A ×ˢ B) = ∫⁻ y in A, κ (w,y) B ∂(K w).map Prod.fst := by
  have m1 : Measurable fun z : D × S × S => (z.1,z.2.1) := by fun_prop
  have m2 : Measurable fun z : D × S × S => ((z.1,z.2.1),z.2.2) := by fun_prop
  have e : (ν ⊗ₘ K).map (fun z => (z.1,z.2.1)) = ν ⊗ₘ K.fst := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply m1 (hA.prod hB),Measure.compProd_apply_prod hA hB,
      show (fun z : D × S × S => (z.1,z.2.1)) ⁻¹' A ×ˢ B = A ×ˢ (Prod.fst ⁻¹' B) by ext; simp,
      Measure.compProd_apply_prod hA (measurable_fst hB)]
    exact lintegral_congr fun w => (Kernel.fst_apply' K w hB).symm
  have h2 : ν ⊗ₘ K = ν ⊗ₘ (K.fst ⊗ₖ κ) := by
    refine Measure.ext_prod₃ fun {A B C} hA hB hC => ?_
    have h3 : (ν ⊗ₘ K) (A ×ˢ B ×ˢ C) = (((ν ⊗ₘ K).map fun z => (z.1,z.2.1)) ⊗ₘ κ) ((A ×ˢ B) ×ˢ C) := by
      rw [←h,Measure.map_apply m2 ((hA.prod hB).prod hC)]
      congr 1; ext z; simp [and_assoc]
    rw [h3,e,Measure.compProd_apply_prod (hA.prod hB) hC,Measure.setLIntegral_compProd (κ.measurable_coe hC) hA hB,
      Measure.compProd_apply_prod hA (hB.prod hC)]
    exact lintegral_congr fun w => (Kernel.compProd_apply_prod hB hC).symm
  filter_upwards [Kernel.ae_eq_of_compProd_eq h2] with w hw A B hA hB
  rw [hw,Kernel.compProd_apply_prod hA hB,←hw]
  rfl

theorem joint [Nonempty S] {P : Measure (S × S)} [IsProbabilityMeasure P] {K₁ : Kernel S S} [IsMarkovKernel K₁]
    (h₁ : Given P Prod.fst Prod.snd K₁) {W : S → D} (hW : Measurable W) {T : Set S} (hT : MeasurableSet T)
    {O : ℕ → Set S} (hO : ∀ n, MeasurableSet (O n)) {Near : (D × S) × S → Prop} (hN : Ana Near)
    (core : ∀ κ : Kernel (D × S) S, IsMarkovKernel κ →
      (∀ᵐ y ∂P.map Prod.fst, K₁ y {x | x ∈ T ∧ ∃ n, κ (W x,y) (O n) = 0 ∧ x ∈ O n} = 0) →
      ∀ᵐ y ∂P.map Prod.fst, ∀ᵐ x ∂K₁ y, x ∈ T → ∀ x', Near ((W x,y),x') → ∀ n, x' ∈ O n → κ (W x,y) (O n) ≠ 0)
    {K : Kernel D (S × S)} [IsMarkovKernel K]
    (hK : (((P.restrict {z | z.2 ∈ T}).map fun z => W z.2) ⊗ₘ K) = (P.restrict {z | z.2 ∈ T}).map fun z => (W z.2,z)) :
    ∀ᵐ w ∂((P.restrict {z | z.2 ∈ T}).map fun z => W z.2),
      Conditional (K w) Prod.fst Prod.snd fun y M => ∀ x', Near ((w,y),x') → ∀ n, x' ∈ O n → M (O n) ≠ 0 := by
  set Q := P.restrict {z | z.2 ∈ T} with hQ
  set ν := Q.map fun z => W z.2 with hν
  have hTm : MeasurableSet {z : S × S | z.2 ∈ T} := measurable_snd hT
  have mW : Measurable fun z : S × S => W z.2 := hW.comp measurable_snd
  have md : Measurable fun z : S × S => (W z.2,z.1) := mW.prodMk measurable_fst
  have hPd : P = P.map Prod.fst ⊗ₘ K₁ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB,setLIntegral_map hA (K₁.measurable_coe hB) measurable_fst]
    exact h₁.2.2.2.2 A B hA hB
  have : IsProbabilityMeasure (P.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let κ : Kernel (D × S) S := condDistrib Prod.snd (fun z : S × S => (W z.2,z.1)) Q
  have hκ : Q.map (fun z => (W z.2,z.1)) ⊗ₘ κ = Q.map fun z => ((W z.2,z.1),z.2) :=
    compProd_map_condDistrib md.aemeasurable measurable_snd.aemeasurable
  -- the bad points are a null set
  let B : Set ((D × S) × S) := {u | ∃ n, κ u.1 (O n) = 0 ∧ u.2 ∈ O n}
  have hB : MeasurableSet B := by
    have : B = ⋃ n, {u | κ u.1 (O n) = 0} ∩ {u | u.2 ∈ O n} := by ext; simp [B]
    rw [this]
    exact .iUnion fun n => (measurable_fst ((κ.measurable_coe (hO n)) (measurableSet_singleton 0))).inter (measurable_snd (hO n))
  have mt : Measurable fun z : S × S => ((W z.2,z.1),z.2) := md.prodMk measurable_snd
  have hB0 : P ({z | z.2 ∈ T} ∩ (fun z : S × S => ((W z.2,z.1),z.2)) ⁻¹' B) = 0 := by
    have h1 : (Q.map fun z => ((W z.2,z.1),z.2)) B = 0 := by
      rw [←hκ,Measure.compProd_apply hB]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hB)).2 (ae_of_all _ fun u => ?_)
      refine measure_mono_null (t := ⋃ n ∈ {n | κ u (O n) = 0}, O n) (fun x ⟨n,h1,h2⟩ => mem_biUnion (x := n) h1 h2) ?_
      exact (measure_biUnion_null_iff (to_countable _)).2 fun n hn => hn
    rwa [Measure.map_apply mt hB,hQ,Measure.restrict_apply' hTm,inter_comm] at h1
  have hB1 : ∀ᵐ y ∂P.map Prod.fst, K₁ y {x | x ∈ T ∧ ∃ n, κ (W x,y) (O n) = 0 ∧ x ∈ O n} = 0 := by
    have hm := hTm.inter (mt hB)
    rw [hPd,Measure.compProd_apply hm] at hB0
    exact ((lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hm)).1 hB0).mono fun y hy => hy
  -- from the fibres over `Y` to the joint law
  have ha : Ana fun z : S × S => z.2 ∈ T ∧ ∃ x', Near ((W z.2,z.1),x') ∧ ((W z.2,z.1),x') ∈ B := by
    refine (Ana.of_meas (measurableSet_setOfPred.1 hTm)).and (Ana.ex (P := fun u : (S × S) × S => Near ((W u.1.2,u.1.1),u.2) ∧
      ((W u.1.2,u.1.1),u.2) ∈ B) ?_)
    have mm : Measurable fun u : (S × S) × S => ((W u.1.2,u.1.1),u.2) := (md.comp measurable_fst).prodMk measurable_snd
    exact (hN.comp mm).and (Ana.of_meas (measurableSet_setOfPred.1 (mm hB)))
  have hj : ∀ᵐ z ∂P, ¬ (z.2 ∈ T ∧ ∃ x', Near ((W z.2,z.1),x') ∧ ((W z.2,z.1),x') ∈ B) := by
    refine ae_of_fibre h₁ (ha.null P).compl ?_
    refine ae_of_ae_map (f := Prod.fst) (p := fun y => ∀ᵐ x ∂K₁ y, ¬ (x ∈ T ∧ ∃ x', Near ((W x,y),x') ∧ ((W x,y),x') ∈ B))
      measurable_fst.aemeasurable ((core κ inferInstance hB1).mono fun y hy => hy.mono fun x hx => ?_)
    rintro ⟨h1,x',h2,n,h3,h4⟩
    exact hx h1 x' h2 n h4 h3
  -- to the conditional laws given the data
  have hj' : ∀ᵐ w ∂ν, ∀ᵐ z ∂K w, ¬ ∃ x', Near ((w,z.1),x') ∧ ((w,z.1),x') ∈ B := by
    refine Measure.ae_ae_of_ae_compProd (p := fun u : D × S × S => ¬ ∃ x', Near ((u.1,u.2.1),x') ∧ ((u.1,u.2.1),x') ∈ B) ?_
    rw [hK]
    have ha' : Ana fun u : D × S × S => ∃ x', Near ((u.1,u.2.1),x') ∧ ((u.1,u.2.1),x') ∈ B := by
      refine Ana.ex (P := fun u : (D × S × S) × S => Near ((u.1.1,u.1.2.1),u.2) ∧ ((u.1.1,u.1.2.1),u.2) ∈ B) ?_
      have mm : Measurable fun u : (D × S × S) × S => ((u.1.1,u.1.2.1),u.2) := by fun_prop
      exact (hN.comp mm).and (Ana.of_meas (measurableSet_setOfPred.1 (mm hB)))
    have mp : Measurable fun z : S × S => (W z.2,z) := mW.prodMk measurable_id
    refine (ae_map_null mp.aemeasurable (ha'.null _).compl).2 ?_
    exact (ae_restrict_iff' hTm).2 (hj.mono fun z hz h1 h2 => hz ⟨h1,h2⟩)
  have hs := split_kernel (ν := ν) (K := K) (κ := κ) (by
    have m1 : Measurable fun z : D × S × S => (z.1,z.2.1) := by fun_prop
    have m2 : Measurable fun z : D × S × S => ((z.1,z.2.1),z.2.2) := by fun_prop
    have mz : Measurable fun z : S × S => (W z.2,z) := mW.prodMk measurable_id
    have e2 : (Q.map fun z => (W z.2,z)).map (fun z : D × S × S => ((z.1,z.2.1),z.2.2)) = Q.map fun z => ((W z.2,z.1),z.2) :=
      Measure.map_map m2 mz
    have e1 : (Q.map fun z => (W z.2,z)).map (fun z : D × S × S => (z.1,z.2.1)) = Q.map fun z => (W z.2,z.1) := Measure.map_map m1 mz
    rw [hK,e1,e2]
    exact hκ.symm)
  filter_upwards [hj',hs] with w h1 h2
  have mκ : Measurable fun y => κ (w,y) := κ.measurable.comp (by fun_prop)
  refine ⟨fun y => κ (w,y),⟨measurable_fst.aemeasurable,measurable_snd.aemeasurable,mκ.aemeasurable,ae_of_all _ fun y => inferInstance,?_⟩,?_⟩
  · intro A C hA hC
    rw [show {z : S × S | z.1 ∈ A ∧ z.2 ∈ C} = A ×ˢ C from rfl,h2 A C hA hC,
      setLIntegral_map (f := fun y => κ (w,y) C) hA ((κ.measurable_coe hC).comp (measurable_const.prodMk measurable_id)) measurable_fst]
  · have ha' : Ana fun y : S => ∃ x', Near ((w,y),x') ∧ ((w,y),x') ∈ B := by
      refine Ana.ex (P := fun u : S × S => Near ((w,u.1),u.2) ∧ ((w,u.1),u.2) ∈ B) ?_
      have mm : Measurable fun u : S × S => ((w,u.1),u.2) := by fun_prop
      exact (hN.comp mm).and (Ana.of_meas (measurableSet_setOfPred.1 (mm hB)))
    refine ((ae_map_null measurable_fst.aemeasurable (ha'.null _).compl).2 h1).mono fun y hy x' h3 n h4 h5 => hy ⟨x',h3,n,h5,h4⟩

end IGBlueprint.Lib.N77_5FinFst
