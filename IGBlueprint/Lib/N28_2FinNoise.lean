import IGBlueprint.Lib.N28_2FinDom
import IGBlueprint.Lib.N29_2Reindex
import Mathlib.Probability.Kernel.Representation

/-!
# Node 28.2: conditionally independent samples and conditional sampling

* `exists_noise_family`: countably many conditionally independent samples over one field, with
  prescribed pair laws.
* `exists_conditional_sample`: a sample space is put over a given observation, if the law of the
  observation is absolutely continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint

theorem map_graph {X S N : Type} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace N]
    (G : Measure X) [IsProbabilityMeasure G] (ν : Measure N) [IsProbabilityMeasure ν]
    (κ : Kernel X S) [IsMarkovKernel κ] {f : X → N → S} (hf : Measurable (Function.uncurry f))
    (h : ∀ g, ν.map (f g) = κ g) : (G.prod ν).map (fun p => (p.1, f p.1 p.2)) = G ⊗ₘ κ := by
  have hm : Measurable fun p : X × N => (p.1, f p.1 p.2) := measurable_fst.prodMk hf
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.compProd_apply hA]
  refine lintegral_congr fun g => ?_
  have hg : Measurable (f g) := hf.comp measurable_prodMk_left
  rw [← h g, Measure.map_apply hg (measurable_prodMk_left hA)]
  rfl

/-- **Countably many conditionally independent samples.** -/
theorem exists_noise_family {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] (G : Measure X) [IsProbabilityMeasure G]
    (π : ℕ → Measure (X × S)) (hp : ∀ i, IsProbabilityMeasure (π i))
    (hπ : ∀ i, (π i).map Prod.fst = G) :
    ∃ Λ : Measure (X × (ℕ → S)), IsProbabilityMeasure Λ ∧ Λ.map Prod.fst = G ∧
      (∀ i, Λ.map (fun e => (e.1, e.2 i)) = π i) ∧ IndependentOver Λ Prod.fst Prod.snd := by
  have hk : ∀ i, G ⊗ₘ (π i).condKernel = π i := fun i => by
    have := (π i).disintegrate (π i).condKernel
    rwa [Measure.fst, hπ i] at this
  choose f hf hfκ using fun i => (π i).condKernel.exists_measurable_map_eq_unitInterval
  let ν : Measure (ℕ → I) := Measure.infinitePi fun _ => volume
  let Φ : X → (ℕ → I) → ℕ → S := fun g u i => f i g (u i)
  have hΦ : Measurable (Function.uncurry Φ) := measurable_pi_iff.2 fun i =>
    (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hΦg : ∀ g, Measurable (Φ g) := fun g => hΦ.comp measurable_prodMk_left
  let T : X × (ℕ → I) → X × (ℕ → S) := fun p => (p.1, Φ p.1 p.2)
  have hT : Measurable T := measurable_fst.prodMk hΦ
  have hfst : ((G.prod ν).map T).map Prod.fst = G := by
    rw [Measure.map_map measurable_fst hT]
    show (G.prod ν).map Prod.fst = G
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨(G.prod ν).map T, inferInstance, hfst,
    fun i => ?_, ?_⟩
  · have hi : Measurable fun e : X × (ℕ → S) => (e.1, e.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    rw [Measure.map_map hi hT]
    show (G.prod ν).map (fun p => (p.1, f i p.1 (p.2 i))) = π i
    rw [← hk i, ← map_graph G (volume : Measure I) _ (hf i) (hfκ i)]
    have h1 : (G.prod ν).map (Prod.map id fun u : ℕ → I => u i) = G.prod volume := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i), Measure.map_id,
        Measure.infinitePi_map_eval]
    have h2 : Measurable fun p : X × I => (p.1, f i p.1 p.2) := measurable_fst.prodMk (hf i)
    have h3 : Measurable (Prod.map id fun u : ℕ → I => u i : X × (ℕ → I) → X × I) :=
      measurable_id.prodMap (measurable_pi_apply i)
    rw [← h1, Measure.map_map h2 h3]
    rfl
  · have hK : Measurable fun g => ν.map (Φ g) := by
      refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
      have e : (fun g => ν.map (Φ g) B) = fun g => ν (Prod.mk g ⁻¹' (Function.uncurry Φ ⁻¹' B)) := by
        funext g
        rw [Measure.map_apply (hΦg g) hB]
        rfl
      rw [e]
      exact measurable_measure_prodMk_left (hΦ hB)
    refine ⟨fun g => ν.map (Φ g), ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
      hK.aemeasurable, ?_, fun A B hA hB => ?_⟩, ?_⟩
    · exact ae_of_all _ fun g => inferInstance
    · have hm1 : MeasurableSet {ω : X × (ℕ → S) | ω.1 ∈ A ∧ ω.2 ∈ B} :=
        (measurable_fst hA).inter (measurable_snd hB)
      have hm2 : Measurable fun g => (ν.map (Φ g)) B := (Measure.measurable_coe hB).comp hK
      have hm3 : Measurable ((Prod.fst ⁻¹' A : Set (X × (ℕ → S))).indicator
          fun ω => (ν.map (Φ ω.1)) B) := (hm2.comp measurable_fst).indicator (measurable_fst hA)
      rw [Measure.map_apply hT hm1, Measure.prod_apply (hT hm1),
        ← lintegral_indicator (measurable_fst hA),
        lintegral_map hm3 hT, lintegral_prod (fun z => (Prod.fst ⁻¹' A : Set (X × (ℕ → S))).indicator
          (fun ω => (ν.map (Φ ω.1)) B) (T z)) (hm3.comp hT).aemeasurable]
      refine lintegral_congr fun g => ?_
      by_cases hg : g ∈ A
      · have e1 : Prod.mk g ⁻¹' (T ⁻¹' {ω : X × (ℕ → S) | ω.1 ∈ A ∧ ω.2 ∈ B}) = Φ g ⁻¹' B := by
          ext u; simp [T, hg]
        have e2 : ∀ u, (Prod.fst ⁻¹' A : Set (X × (ℕ → S))).indicator
            (fun ω => (ν.map (Φ ω.1)) B) (T (g, u)) = (ν.map (Φ g)) B := fun u =>
          indicator_of_mem (show T (g, u) ∈ Prod.fst ⁻¹' A from hg) _
        simp_rw [e2]
        rw [e1, lintegral_const, measure_univ, mul_one,
          Measure.map_apply (hΦg g) hB]
      · have e1 : Prod.mk g ⁻¹' (T ⁻¹' {ω : X × (ℕ → S) | ω.1 ∈ A ∧ ω.2 ∈ B}) = ∅ := by
          ext u; simp [T, hg]
        have e2 : ∀ u, (Prod.fst ⁻¹' A : Set (X × (ℕ → S))).indicator
            (fun ω => (ν.map (Φ ω.1)) B) (T (g, u)) = 0 := fun u =>
          indicator_of_notMem (show T (g, u) ∉ Prod.fst ⁻¹' A from hg) _
        simp_rw [e2]
        rw [e1, measure_empty, lintegral_zero]
    · refine ae_of_all _ fun g => ?_
      have hφ : ∀ i, Measurable (f i g) := fun i => (hf i).comp measurable_prodMk_left
      have hi : iIndepFun (fun i (u : ℕ → I) => f i g (u i)) ν := iIndepFun_infinitePi hφ
      show iIndepFun (fun (i : ℕ) (z : ℕ → S) => z i) (ν.map (Φ g))
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)] at hi
      rw [show (fun (ω : ℕ → S) i => ω i) = id from rfl, Measure.map_id]
      refine hi.trans ?_
      congr 1
      funext i
      rw [Measure.map_map (measurable_pi_apply i) (hΦg g)]
      rfl

/-- **Conditional sampling over an observation with absolutely continuous law.** -/
theorem exists_conditional_sample {Ω X S : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (P : Measure Ω) [IsProbabilityMeasure P] (Λ : Measure S) [IsProbabilityMeasure Λ]
    {F : Ω → X} (hF : AEMeasurable F P) {R : S → X} (hR : Measurable R)
    (hac : P.map F ≪ Λ.map R) :
    ∃ J : Measure (Ω × S), IsProbabilityMeasure J ∧ J.map Prod.fst = P ∧ J.map Prod.snd ≪ Λ ∧
      (∀ᵐ e ∂J, R e.2 = F e.1) ∧
      (∀ q : Ω × S → Prop, (∀ᵐ e ∂J, q e) → ∀ᵐ x ∂P, ∃ y, q (x, y)) ∧
      ∃ (κ : Kernel X S) (_ : IsMarkovKernel κ) (F' : Ω → X) (hF' : Measurable F'),
        (Λ.map fun s => (R s, s)) = Λ.map R ⊗ₘ κ ∧ F =ᵐ[P] F' ∧ J = P ⊗ₘ κ.comap F' hF' := by
  let κ : Kernel X S := condDistrib id R Λ
  let F' := hF.mk F
  have hF' : Measurable F' := hF.measurable_mk
  have hFe : F =ᵐ[P] F' := hF.ae_eq_mk
  have hd : Λ.map R ⊗ₘ κ = Λ.map fun s => (R s, s) :=
    compProd_map_condDistrib (Y := (id : S → S)) (X := R) hR.aemeasurable measurable_id.aemeasurable
  refine ⟨P ⊗ₘ (κ.comap F' hF'), inferInstance, ?_, ?_, ?_, fun q hq => ?_,
    κ, inferInstance, F', hF', hd.symm, hFe, rfl⟩
  · exact Measure.fst_compProd _ _
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply measurable_snd hA, Measure.compProd_apply (measurable_snd hA)]
    have h1 : ∀ᵐ x ∂Λ.map R, κ x A = 0 := by
      have h2 : (Λ.map R ⊗ₘ κ) (univ ×ˢ A) = 0 := by
        have h3 : Measurable fun s => (R s, s) := hR.prodMk measurable_id
        rw [hd, Measure.map_apply h3 (MeasurableSet.univ.prod hA)]
        have : (fun s => (R s, s)) ⁻¹' (univ ×ˢ A) = A := by ext; simp
        rw [this]; exact h0
      rw [Measure.compProd_apply (MeasurableSet.univ.prod hA), lintegral_eq_zero_iff
        (Kernel.measurable_kernel_prodMk_left (MeasurableSet.univ.prod hA))] at h2
      filter_upwards [h2] with x hx
      have : Prod.mk x ⁻¹' (univ ×ˢ A) = A := by ext; simp
      rw [this] at hx; exact hx
    have h3 : ∀ᵐ ω ∂P, κ (F' ω) A = 0 := by
      filter_upwards [ae_of_ae_map hF (hac.ae_le h1), hFe] with ω h4 h5
      rw [← h5]; exact h4
    refine (lintegral_eq_zero_iff ?_).2 ?_
    · exact Kernel.measurable_kernel_prodMk_left (measurable_snd hA)
    · filter_upwards [h3] with ω h4 using h4
  · have hm : MeasurableSet {e : X × S | R e.2 = e.1} :=
      measurableSet_eq_fun (hR.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ x ∂Λ.map R, ∀ᵐ s ∂κ x, R s = x := by
      have h2 : ∀ᵐ e ∂(Λ.map R ⊗ₘ κ), R e.2 = e.1 := by
        have h3 : Measurable fun s => (R s, s) := hR.prodMk measurable_id
        rw [hd, ae_map_iff h3.aemeasurable hm]
        exact ae_of_all _ fun s => rfl
      exact Measure.ae_ae_of_ae_compProd h2
    have h3 : ∀ᵐ ω ∂P, ∀ᵐ s ∂κ (F' ω), R s = F' ω := by
      filter_upwards [ae_of_ae_map hF (hac.ae_le h1), hFe] with ω h4 h5
      rw [← h5]; exact h4
    have h5 : ∀ᵐ e ∂(P ⊗ₘ (κ.comap F' hF')), R e.2 = F' e.1 := by
      refine (Measure.ae_compProd_iff (measurableSet_eq_fun (hR.comp measurable_snd)
        (hF'.comp measurable_fst))).2 ?_
      filter_upwards [h3] with ω h4
      rw [Kernel.comap_apply]; exact h4
    have h6 : ∀ᵐ e ∂(P ⊗ₘ (κ.comap F' hF')), F e.1 = F' e.1 := by
      have : (P ⊗ₘ (κ.comap F' hF')).map Prod.fst = P := Measure.fst_compProd _ _
      exact ae_of_ae_map measurable_fst.aemeasurable (by rw [this]; exact hFe)
    filter_upwards [h5, h6] with e h7 h8
    rw [h7, h8]
  · exact (Measure.ae_ae_of_ae_compProd hq).mono fun x hx => hx.exists

end IGBlueprint.Lib.N28_2Fin
