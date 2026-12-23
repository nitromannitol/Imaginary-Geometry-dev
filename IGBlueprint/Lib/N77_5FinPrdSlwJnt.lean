import IGBlueprint.Lib.N77_5FinFstMea
import IGBlueprint.Lib.N77_5FinPrdMix

/-!
# 77.5, `SecondLaw`: measure theory of the assembly

`null_kernel`: two kernels with the same joint null sets are equivalent at almost every point. `pair_law`: a pair `(Y, X)`, data `W X` on the event
`X ∈ T`, and an observation `V (W X, X)`. If for almost every `Y` the observation, on the event `R`, has jointly with the data the null
events of the kernel `β`, then this holds for the conditional law of the observation given `Y`, under almost every conditional law given the data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N77_5FinPrd.Slw

open IGBlueprint IGBlueprint.Lib

theorem null_kernel {Z S : Type} [MeasurableSpace Z] [MeasurableSpace S] [StandardBorelSpace S] {Λ : Measure Z} [IsFiniteMeasure Λ] {κ β : Kernel Z S}
    [IsMarkovKernel κ] [IsMarkovKernel β] {C : Set Z} (hC : MeasurableSet C) {R : Set (Z × S)} (hR : MeasurableSet R)
    (h : ∀ N : Set (Z × S), MeasurableSet N → ((∀ᵐ z ∂Λ, z ∈ C → ∀ᵐ m ∂κ z, (z, m) ∈ R → (z, m) ∈ N) ↔
      ∀ᵐ z ∂Λ, z ∈ C → ∀ᵐ m ∂β z, (z, m) ∈ N)) :
    ∀ᵐ z ∂Λ, z ∈ C → Equivalent ((κ z).restrict {m | (z, m) ∈ R}) (β z) := by
  have hs : ∀ z : Z, MeasurableSet {m | (z, m) ∈ R} := fun z => measurable_prodMk_left hR
  have hf : Measurable (Function.uncurry fun (z : Z) (m : S) => R.indicator (1 : Z × S → ℝ≥0∞) (z, m)) := measurable_one.indicator hR
  set κ' := Kernel.withDensity κ fun z m => R.indicator (1 : Z × S → ℝ≥0∞) (z, m) with hκ'
  have e : ∀ z, κ' z = (κ z).restrict {m | (z, m) ∈ R} := fun z => by
    rw [hκ', Kernel.withDensity_apply κ hf, ← withDensity_indicator_one (hs z)]
    rfl
  have : IsFiniteKernel κ' := ⟨1, ENNReal.one_lt_top, fun z => by
    rw [e]; exact (Measure.restrict_apply_le _ _).trans prob_le_one⟩
  have key : ∀ N : Set (Z × S), MeasurableSet N → ((Λ.restrict C ⊗ₘ κ') Nᶜ = 0 ↔ (Λ.restrict C ⊗ₘ β) Nᶜ = 0) := by
    intro N hN
    have a1 : (Λ.restrict C ⊗ₘ κ') Nᶜ = 0 ↔ ∀ᵐ z ∂Λ, z ∈ C → ∀ᵐ m ∂κ z, (z, m) ∈ R → (z, m) ∈ N := by
      refine (Measure.ae_compProd_iff (p := fun x => x ∈ N) hN).trans ?_
      rw [ae_restrict_iff' hC]
      refine eventually_congr (Eventually.of_forall fun z => imp_congr_right fun _ => ?_)
      rw [e, ae_restrict_iff' (hs z)]
      rfl
    have a2 : (Λ.restrict C ⊗ₘ β) Nᶜ = 0 ↔ ∀ᵐ z ∂Λ, z ∈ C → ∀ᵐ m ∂β z, (z, m) ∈ N := by
      refine (Measure.ae_compProd_iff (p := fun x => x ∈ N) hN).trans ?_
      rw [ae_restrict_iff' hC]
    rw [a1, a2]; exact h N hN
  have k1 : Λ.restrict C ⊗ₘ κ' ≪ Λ.restrict C ⊗ₘ β := Measure.AbsolutelyContinuous.mk fun N hN h0 => by
    have := (key Nᶜ hN.compl).2; rw [compl_compl] at this; exact this h0
  have k2 : Λ.restrict C ⊗ₘ β ≪ Λ.restrict C ⊗ₘ κ' := Measure.AbsolutelyContinuous.mk fun N hN h0 => by
    have := (key Nᶜ hN.compl).1; rw [compl_compl] at this; exact this h0
  filter_upwards [(ae_restrict_iff' hC).1 k1.kernel_of_compProd, (ae_restrict_iff' hC).1 k2.kernel_of_compProd] with z b1 b2 hz
  rw [← e]
  exact ⟨b1 hz, b2 hz⟩

variable {D S : Type} [MeasurableSpace D] [StandardBorelSpace D] [MeasurableSpace S] [StandardBorelSpace S]

theorem pair_law [Nonempty S] {P : Measure (S × S)} [IsProbabilityMeasure P] {K₁ : Kernel S S} [IsMarkovKernel K₁]
    (h₁ : Given P Prod.fst Prod.snd K₁) {W : S → D} (hW : Measurable W) {T : Set S} (hT : MeasurableSet T)
    {V : D × S → S} (hV : Measurable V) {β : Kernel (D × S) S} [IsMarkovKernel β] {C : Set (D × S)} (hC : MeasurableSet C)
    {R : Set ((D × S) × S)} (hR : MeasurableSet R)
    (core : ∀ N : Set ((D × S) × S), MeasurableSet N → ∀ᵐ y ∂P.map Prod.fst,
      ((∀ᵐ x ∂K₁ y, x ∈ T → (W x, y) ∈ C → ((W x, y), V (W x, x)) ∈ R → ((W x, y), V (W x, x)) ∈ N) ↔
        ∀ᵐ x ∂K₁ y, x ∈ T → (W x, y) ∈ C → ∀ᵐ m ∂β (W x, y), ((W x, y), m) ∈ N))
    {K : Kernel D (S × S)} [IsMarkovKernel K]
    (hK : (((P.restrict {z | z.2 ∈ T}).map fun z => W z.2) ⊗ₘ K) = (P.restrict {z | z.2 ∈ T}).map fun z => (W z.2, z)) :
    ∀ᵐ w ∂((P.restrict {z | z.2 ∈ T}).map fun z => W z.2),
      Conditional (K w) Prod.fst (fun z => V (w, z.2)) fun y M => (w, y) ∈ C →
        Equivalent (M.restrict {m | ((w, y), m) ∈ R}) (β (w, y)) := by
  set Q := P.restrict {z | z.2 ∈ T} with hQ
  set ν := Q.map fun z => W z.2 with hν
  have hTm : MeasurableSet {z : S × S | z.2 ∈ T} := measurable_snd hT
  have mW : Measurable fun z : S × S => W z.2 := hW.comp measurable_snd
  have mU : Measurable fun z : S × S => (W z.2, z.1) := mW.prodMk measurable_fst
  have mG : Measurable fun z : S × S => V (W z.2, z.2) := hV.comp (mW.prodMk measurable_snd)
  have hPd : P = P.map Prod.fst ⊗ₘ K₁ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB, setLIntegral_map hA (K₁.measurable_coe hB) measurable_fst]
    exact h₁.2.2.2.2 A B hA hB
  have : IsProbabilityMeasure (P.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have fib : ∀ {q : S × S → Prop}, MeasurableSet {z | q z} → ((∀ᵐ z ∂P, q z) ↔ ∀ᵐ y ∂P.map Prod.fst, ∀ᵐ x ∂K₁ y, q (y, x)) := fun {q} hq => by
    conv_lhs => rw [hPd]
    exact Measure.ae_compProd_iff hq
  let κ : Kernel (D × S) S := condDistrib (fun z : S × S => V (W z.2, z.2)) (fun z : S × S => (W z.2, z.1)) Q
  have hκ : Q.map (fun z => (W z.2, z.1)) ⊗ₘ κ = Q.map fun z => ((W z.2, z.1), V (W z.2, z.2)) :=
    compProd_map_condDistrib mU.aemeasurable mG.aemeasurable
  -- equivalence of the two kernels
  have hE : ∀ᵐ u ∂Q.map fun z => (W z.2, z.1), u ∈ C → Equivalent ((κ u).restrict {m | (u, m) ∈ R}) (β u) := by
    refine null_kernel hC hR fun N hN => ?_
    have mp : Measurable fun z : S × S => ((W z.2, z.1), V (W z.2, z.2)) := mU.prodMk mG
    have hset : MeasurableSet {p : (D × S) × S | p.1 ∈ C → p ∈ R → p ∈ N} := by
      have : {p : (D × S) × S | p.1 ∈ C → p ∈ R → p ∈ N} = (Prod.fst ⁻¹' C)ᶜ ∪ (Rᶜ ∪ N) := by ext p; simp [imp_iff_not_or]
      rw [this]; exact (measurable_fst hC).compl.union (hR.compl.union hN)
    have hset2 : MeasurableSet {u : D × S | u ∈ C → ∀ᵐ m ∂β u, (u, m) ∈ N} := by
      have h0 : MeasurableSet {u : D × S | β u (Prod.mk u ⁻¹' Nᶜ) = 0} := (Kernel.measurable_kernel_prodMk_left hN.compl) (measurableSet_singleton 0)
      have : {u : D × S | u ∈ C → ∀ᵐ m ∂β u, (u, m) ∈ N} = Cᶜ ∪ {u : D × S | β u (Prod.mk u ⁻¹' Nᶜ) = 0} := by
        ext u; exact imp_iff_not_or
      rw [this]; exact hC.compl.union h0
    have a1 : (∀ᵐ u ∂Q.map (fun z => (W z.2, z.1)), u ∈ C → ∀ᵐ m ∂κ u, (u, m) ∈ R → (u, m) ∈ N) ↔
        ∀ᵐ z ∂P, z.2 ∈ T → (W z.2, z.1) ∈ C → ((W z.2, z.1), V (W z.2, z.2)) ∈ R → ((W z.2, z.1), V (W z.2, z.2)) ∈ N := by
      have := (Measure.ae_compProd_iff (μ := Q.map fun z => (W z.2, z.1)) (κ := κ) hset).symm
      simp only [eventually_imp_distrib_left] at this
      rw [this, hκ, ae_map_iff mp.aemeasurable hset, hQ, ae_restrict_iff' hTm]
      rfl
    have a2 : (∀ᵐ u ∂Q.map (fun z => (W z.2, z.1)), u ∈ C → ∀ᵐ m ∂β u, (u, m) ∈ N) ↔
        ∀ᵐ z ∂P, z.2 ∈ T → (W z.2, z.1) ∈ C → ∀ᵐ m ∂β (W z.2, z.1), ((W z.2, z.1), m) ∈ N := by
      rw [ae_map_iff mU.aemeasurable hset2, hQ, ae_restrict_iff' hTm]
      rfl
    rw [a1, a2, fib, fib]
    · constructor
      · intro H; filter_upwards [core N hN, H] with y b1 b2 using b1.1 b2
      · intro H; filter_upwards [core N hN, H] with y b1 b2 using b1.2 b2
    · have : {z : S × S | z.2 ∈ T → (W z.2, z.1) ∈ C → ∀ᵐ m ∂β (W z.2, z.1), ((W z.2, z.1), m) ∈ N} =
          {z : S × S | z.2 ∈ T}ᶜ ∪ (fun z : S × S => (W z.2, z.1)) ⁻¹' {u : D × S | u ∈ C → ∀ᵐ m ∂β u, (u, m) ∈ N} := by
        ext z; exact imp_iff_not_or
      rw [this]; exact hTm.compl.union (mU hset2)
    · have : {z : S × S | z.2 ∈ T → (W z.2, z.1) ∈ C → ((W z.2, z.1), V (W z.2, z.2)) ∈ R → ((W z.2, z.1), V (W z.2, z.2)) ∈ N} =
          {z : S × S | z.2 ∈ T}ᶜ ∪ (fun z : S × S => ((W z.2, z.1), V (W z.2, z.2))) ⁻¹' {p : (D × S) × S | p.1 ∈ C → p ∈ R → p ∈ N} := by
        ext z; exact imp_iff_not_or
      rw [this]; exact hTm.compl.union (mp hset)
  -- to the conditional laws given the data
  have m1 : Measurable fun z : D × S × S => (z.1, z.2.1) := by fun_prop
  have m2 : Measurable fun z : D × S × S => ((z.1, z.2.1), z.2.2) := by fun_prop
  have mg : Measurable fun z : D × S × S => (z.2.1, V (z.1, z.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (hV.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have mz : Measurable fun z : S × S => (W z.2, z) := mW.prodMk measurable_id
  have eΛ : (ν ⊗ₘ K).map (fun z => (z.1, z.2.1)) = Q.map fun z => (W z.2, z.1) := by rw [hK]; exact Measure.map_map m1 mz
  have hj : ∀ᵐ w ∂ν, ∀ᵐ z ∂K w, (w, z.1) ∈ C → Equivalent ((κ (w, z.1)).restrict {m | ((w, z.1), m) ∈ R}) (β (w, z.1)) := by
    rw [← eΛ] at hE
    exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map m1.aemeasurable hE)
  let K' : Kernel D (S × S) := (Kernel.id ×ₖ K).map fun z : D × S × S => (z.2.1, V (z.1, z.2.2))
  have mh : ∀ w : D, Measurable fun z : S × S => (z.1, V (w, z.2)) := fun w => mg.comp measurable_prodMk_left
  have eK : ∀ w, K' w = (K w).map fun z : S × S => (z.1, V (w, z.2)) := fun w => by
    show ((Kernel.id ×ₖ K).map _) w = _
    rw [Kernel.map_apply _ mg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map mg measurable_prodMk_left]
    rfl
  have : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ mg
  have mk : Measurable fun z : D × S × S => (z.1, (z.2.1, V (z.1, z.2.2))) := measurable_fst.prodMk mg
  have eν : ν ⊗ₘ K' = Q.map fun z => (W z.2, (z.1, V (W z.2, z.2))) := by
    have : ν ⊗ₘ K' = (ν ⊗ₘ K).map fun z : D × S × S => (z.1, (z.2.1, V (z.1, z.2.2))) := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply mk hA, Measure.compProd_apply hA, Measure.compProd_apply (mk hA)]
      refine lintegral_congr fun w => ?_
      rw [eK, Measure.map_apply (mh w) (measurable_prodMk_left hA)]
      rfl
    rw [this, hK]; exact Measure.map_map mk mz
  have mq : Measurable fun z : S × S => (W z.2, (z.1, V (W z.2, z.2))) := mW.prodMk (measurable_fst.prodMk mG)
  have hs := N77_5FinFst.split_kernel (ν := ν) (K := K') (κ := κ) (by
    have e2 : (Q.map fun z => (W z.2, (z.1, V (W z.2, z.2)))).map (fun z : D × S × S => ((z.1, z.2.1), z.2.2)) =
        Q.map fun z => ((W z.2, z.1), V (W z.2, z.2)) := Measure.map_map m2 mq
    have e1 : (Q.map fun z => (W z.2, (z.1, V (W z.2, z.2)))).map (fun z : D × S × S => (z.1, z.2.1)) = Q.map fun z => (W z.2, z.1) :=
      Measure.map_map m1 mq
    rw [eν, e1, e2]
    exact hκ.symm)
  filter_upwards [hj, hs] with w h1 h2
  have mκ : Measurable fun y => κ (w, y) := κ.measurable.comp (by fun_prop)
  have ef : (K' w).map Prod.fst = (K w).map Prod.fst := by rw [eK, Measure.map_map measurable_fst (mh w)]; rfl
  have hVw : Measurable fun z : S × S => V (w, z.2) := measurable_snd.comp (mh w)
  refine ⟨fun y => κ (w, y), ⟨measurable_fst.aemeasurable, hVw.aemeasurable, mκ.aemeasurable, ae_of_all _ fun y => inferInstance, ?_⟩, ?_⟩
  · intro A B hA hB
    have h3 := h2 A B hA hB
    rw [ef, eK, Measure.map_apply (mh w) (hA.prod hB),
      setLIntegral_map (f := fun y => κ (w, y) B) hA ((κ.measurable_coe hB).comp (measurable_const.prodMk measurable_id)) measurable_fst] at h3
    exact h3
  · exact ae_down measurable_fst h1

end IGBlueprint.Lib.N77_5FinPrd.Slw
