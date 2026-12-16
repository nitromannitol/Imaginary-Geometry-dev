import IGBlueprint.Lib.CoupledMix
import IGBlueprint.Lib.CurveBorel
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Node 17.2: measure-theoretic tools for the layout assembly

* `coupledOn_pi'`: countable products of couplings over any countable index, with a relation
  for each coordinate;
* `coupledOn_map`: pushing a coupling forward;
* `coupledOn_of_indep`: independent observations with coupled marginals have coupled joint laws;
* `coupledOn_bind_pi`: mixtures of couplings of sequences of curves (the closed-relation mixture
  lemma `CoupledOn.coupledOn_bind`, on `ι → Curve` with a product metric);
* `given_of_ae`, `conditional_of_ae`: a disintegration may be read through measurable versions of
  the observation and of the kernel;
* `eq_bind_of_given`: the law is the mixture of the kernel;
* `ae_given_preimage`: the kernel at `x` gives the event `F ∈ A'` mass `1_{A'}(x)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace IGBlueprint.Lib.N17_2Mix

open IGBlueprint IGBlueprint.Lib.CoupledOn

/-! ### Couplings -/

section Couple

variable {X : Type} [MeasurableSpace X]

/-- The coordinatewise relation. -/
def piRel {ι : Type} (E : ι → Set (X × X)) : Set ((ι → X) × (ι → X)) :=
  {p | ∀ i, (p.1 i, p.2 i) ∈ E i}

theorem coupledOn_pi' {ι : Type} [Countable ι] {E : ι → Set (X × X)}
    (hE : ∀ i, MeasurableSet (E i)) (μ ν : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (h : ∀ i, CoupledOn (E i) (μ i) (ν i)) :
    CoupledOn (piRel E) (Measure.infinitePi μ) (Measure.infinitePi ν) := by
  choose J hJ hJE using h
  haveI : ∀ i, IsProbabilityMeasure (J i) := fun i => isProb_of_coupling (hJ i)
  let Φ : (ι → X × X) → (ι → X) × (ι → X) := fun p => (fun i => (p i).1, fun i => (p i).2)
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
    · exact measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i)
  refine ⟨(Measure.infinitePi J).map Φ, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    have e : Prod.fst ∘ Φ = fun (p : ι → X × X) i => Prod.fst (p i) := rfl
    rw [e, Measure.infinitePi_map_pi J (fun _ => measurable_fst)]
    congr 1
    funext i
    exact (hJ i).1
  · rw [Measure.map_map measurable_snd hΦ]
    have e : Prod.snd ∘ Φ = fun (p : ι → X × X) i => Prod.snd (p i) := rfl
    rw [e, Measure.infinitePi_map_pi J (fun _ => measurable_snd)]
    congr 1
    funext i
    exact (hJ i).2
  · have hS : MeasurableSet (piRel E) := by
      have e : piRel E = ⋂ i, (fun p : (ι → X) × (ι → X) => (p.1 i, p.2 i)) ⁻¹' E i := by
        ext p
        simp [piRel]
      rw [e]
      exact MeasurableSet.iInter fun i =>
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)) (hE i)
    rw [Measure.map_apply hΦ hS.compl]
    have e : Φ ⁻¹' (piRel E)ᶜ = ⋃ i, (fun p : ι → X × X => p i) ⁻¹' (E i)ᶜ := by
      ext p
      simp [Φ, piRel]
    rw [e]
    refine measure_iUnion_null fun i => ?_
    rw [← Measure.map_apply (measurable_pi_apply i) (hE i).compl, Measure.infinitePi_map_eval]
    exact hJE i

theorem coupledOn_map {Y : Type} [MeasurableSpace Y] {E : Set (X × X)} {F : Set (Y × Y)}
    {μ ν : Measure X} {g : X → Y} (hg : Measurable g) (hF : MeasurableSet F)
    (hEF : ∀ p ∈ E, (g p.1, g p.2) ∈ F) (h : CoupledOn E μ ν) :
    CoupledOn F (μ.map g) (ν.map g) := by
  obtain ⟨J, hJ, hJE⟩ := h
  have hgg : Measurable fun p : X × X => (g p.1, g p.2) :=
    (hg.comp measurable_fst).prodMk (hg.comp measurable_snd)
  refine ⟨J.map fun p => (g p.1, g p.2), ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hgg, ← hJ.1, Measure.map_map hg measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hgg, ← hJ.2, Measure.map_map hg measurable_snd]
    rfl
  · rw [Measure.map_apply hgg hF.compl]
    exact measure_mono_null (fun p hp hpE => hp (hEF p hpE)) hJE

/-- **Independent observations.** -/
theorem coupledOn_of_indep {Ω : Type} [MeasurableSpace Ω] {S : Set ℕ} {μ₁ μ₂ : Measure Ω}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Y₁ Y₂ : ℕ → Ω → X}
    (hm₁ : ∀ i ∈ S, AEMeasurable (Y₁ i) μ₁) (hm₂ : ∀ i ∈ S, AEMeasurable (Y₂ i) μ₂)
    (hi₁ : iIndepFun (fun i : S => Y₁ i.val) μ₁) (hi₂ : iIndepFun (fun i : S => Y₂ i.val) μ₂)
    {E : Set (X × X)} (hE : MeasurableSet E)
    (hc : ∀ i ∈ S, CoupledOn E (μ₁.map (Y₁ i)) (μ₂.map (Y₂ i))) :
    CoupledOn (piRel fun _ : S => E) (μ₁.map fun ω (i : S) => Y₁ i.val ω)
      (μ₂.map fun ω (i : S) => Y₂ i.val ω) := by
  have e₁ : μ₁.map (fun ω (i : S) => Y₁ i.val ω) =
      Measure.infinitePi (fun i : S => μ₁.map (Y₁ i.val)) :=
    hi₁.map_fun_eq_infinitePi_map₀' fun i => hm₁ i.val i.2
  have e₂ : μ₂.map (fun ω (i : S) => Y₂ i.val ω) =
      Measure.infinitePi (fun i : S => μ₂.map (Y₂ i.val)) :=
    hi₂.map_fun_eq_infinitePi_map₀' fun i => hm₂ i.val i.2
  rw [e₁, e₂]
  exact coupledOn_pi' (fun _ => hE) _ _ fun i => hc i.val i.2

end Couple

/-- **Mixtures of couplings of sequences of curves.** -/
theorem coupledOn_bind_pi {ι : Type} [Encodable ι] {Λ : Type} [MeasurableSpace Λ]
    {E : ι → Set (Curve × Curve)} (hE : ∀ i, IsClosed (E i))
    (m : Measure Λ) [IsProbabilityMeasure m] (κ₁ κ₂ : Λ → Measure (ι → Curve))
    (h₁ : Measurable κ₁) (h₂ : Measurable κ₂)
    (hp : ∀ᵐ l ∂m, IsProbabilityMeasure (κ₁ l) ∧ IsProbabilityMeasure (κ₂ l))
    (hc : ∀ᵐ l ∂m, CoupledOn (piRel E) (κ₁ l) (κ₂ l)) :
    CoupledOn (piRel E) (m.bind κ₁) (m.bind κ₂) := by
  letI : MetricSpace (ι → Curve) := PiCountable.metricSpace
  haveI : CompleteSpace (ι → Curve) := inferInstance
  haveI : SecondCountableTopology (ι → Curve) := inferInstance
  haveI : BorelSpace (ι → Curve) := inferInstance
  have hcl : IsClosed (piRel E) := by
    have e : piRel E = ⋂ i, (fun p : (ι → Curve) × (ι → Curve) => (p.1 i, p.2 i)) ⁻¹' E i := by
      ext p
      simp [piRel]
    rw [e]
    exact isClosed_iInter fun i => (hE i).preimage
      (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))
  exact coupledOn_bind hcl m κ₁ κ₂ h₁ h₂ hp hc

/-! ### Disintegrations -/

section Given

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

theorem given_of_ae {P : Measure Ω} {F F' : Ω → Λ} {K K' : Λ → Measure Ω}
    (h : Given P F id K) (hF' : Measurable F') (hFF : F =ᵐ[P] F') (hK' : Measurable K')
    (hKK : K =ᵐ[P.map F] K') : Given P F' id K' := by
  have hmap : P.map F = P.map F' := Measure.map_congr hFF
  refine ⟨hF'.aemeasurable, h.2.1, hK'.aemeasurable, ?_, fun A B hA hB => ?_⟩
  · rw [← hmap]
    filter_upwards [h.2.2.2.1, hKK] with x hx hxe
    rw [← hxe]
    exact hx
  · have e1 : P {ω | F' ω ∈ A ∧ id ω ∈ B} = P {ω | F ω ∈ A ∧ id ω ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hFF] with ω hω
      show (F' ω ∈ A ∧ id ω ∈ B) = (F ω ∈ A ∧ id ω ∈ B)
      rw [hω]
    have hKF : ∀ᵐ ω ∂P, K (F ω) = K' (F ω) := ae_of_ae_map h.1 hKK
    have e2 : ∫⁻ ω in F' ⁻¹' A, K' (F' ω) B ∂P = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P := by
      have hset : F' ⁻¹' A =ᵐ[P] F ⁻¹' A := by
        filter_upwards [hFF] with ω hω
        show (F' ω ∈ A) = (F ω ∈ A)
        rw [hω]
      rw [Measure.restrict_congr_set hset]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hFF, hKF] with ω hω hk
      rw [← hω, hk]
    rw [e1, e2]
    exact h.2.2.2.2 A B hA hB

/-- A conditional law may be read through measurable versions. -/
theorem conditional_of_ae {P : Measure Ω} {F F' : Ω → Λ} {R : Λ → Measure Ω → Prop}
    (h : Conditional P F id R) (hF' : Measurable F') (hFF : F =ᵐ[P] F') :
    ∃ K : Λ → Measure Ω, Measurable K ∧ Given P F' id K ∧ ∀ᵐ x ∂P.map F', R x (K x) := by
  obtain ⟨K, hK, hR⟩ := h
  have hmap : P.map F = P.map F' := Measure.map_congr hFF
  refine ⟨hK.2.2.1.mk K, hK.2.2.1.measurable_mk,
    given_of_ae hK hF' hFF hK.2.2.1.measurable_mk hK.2.2.1.ae_eq_mk, ?_⟩
  rw [← hmap]
  filter_upwards [hR, hK.2.2.1.ae_eq_mk] with x hx hxe
  rw [← hxe]
  exact hx

/-- The law is the mixture of the kernel. -/
theorem eq_bind_of_given {P : Measure Ω} {F : Ω → Λ} {K : Λ → Measure Ω} (hF : Measurable F)
    (hK : Measurable K) (h : Given P F id K) : P = (P.map F).bind K := by
  ext B hB
  have hKB : Measurable fun x => K x B := (Measure.measurable_coe hB).comp hK
  rw [Measure.bind_apply hB hK.aemeasurable, lintegral_map hKB hF]
  have e := h.2.2.2.2 univ B MeasurableSet.univ hB
  have hs : {ω | F ω ∈ univ ∧ id ω ∈ B} = B := by
    ext ω
    simp
  rw [hs, preimage_univ, Measure.restrict_univ] at e
  exact e

/-- The kernel at `x` charges the event `F ∈ A'` exactly when `x ∈ A'`. -/
theorem ae_given_preimage {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Λ} {K : Λ → Measure Ω}
    (hF : Measurable F) (hK : Measurable K) (h : Given P F id K) {A' : Set Λ}
    (hA' : MeasurableSet A') : ∀ᵐ x ∂P.map F, K x (F ⁻¹' A') = A'.indicator 1 x := by
  have hB : MeasurableSet (F ⁻¹' A') := hF hA'
  have hKB : Measurable fun x => K x (F ⁻¹' A') := (Measure.measurable_coe hB).comp hK
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hKB
    (measurable_const.indicator hA') fun A hA _ => ?_
  rw [setLIntegral_map hA hKB hF]
  have e := h.2.2.2.2 A (F ⁻¹' A') hA hB
  have hset : {ω | F ω ∈ A ∧ id ω ∈ F ⁻¹' A'} = F ⁻¹' (A' ∩ A) := by
    ext ω
    simp only [mem_setOf_eq, id_eq, mem_preimage, mem_inter_iff]
    exact and_comm
  rw [← e, hset, lintegral_indicator_one hA', Measure.restrict_apply hA',
    Measure.map_apply hF (hA'.inter hA)]

end Given

end IGBlueprint.Lib.N17_2Mix
