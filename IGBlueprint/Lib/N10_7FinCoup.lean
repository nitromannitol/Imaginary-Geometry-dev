import IGBlueprint.Laws
import IGBlueprint.Lib.N10_6FinCoup
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Node 10.7: fresh samples coupled with a random element

`exists_ker`: when an observation `Y` has, given the past `F`, nearly the law of the same observation
`T'` of a sample of the reference law `κ (F ω)`, there is a sample with *exactly* the reference law given
the past whose observation is `Y` up to a small probability.
`exists_joint`: any family of such samples lives together on one space; `given_of_ker`: there they have
their conditional laws.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint

section Ker

variable {Ω Z C D : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]

/-- Lifting a comparison of observations to the sampled element. -/
theorem lift_splice {P₁ : Measure (Z × D)} [IsFiniteMeasure P₁] {Q : Measure ((Z × D) × C)}
    [IsFiniteMeasure Q] {e : ℝ≥0∞} (hfst : P₁.fst = Q.fst.fst)
    (hle : ∀ S : Set (Z × D), MeasurableSet S → P₁ S ≤ Q.fst S + e) :
    ∃ ζ : Kernel (Z × D) C, IsMarkovKernel ζ ∧
      (∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B →
        ∫⁻ x in Prod.fst ⁻¹' A, ζ x B ∂P₁ = Q ((Prod.fst ⁻¹' A) ×ˢ B)) ∧
      ∀ N : Set ((Z × D) × C), MeasurableSet N → Q N = 0 →
        ∫⁻ x, ζ x (Prod.mk x ⁻¹' N) ∂P₁ ≤ e := by
  obtain ⟨θ₀, hθ, h1, h2⟩ := N10_6Fin.exists_splice hfst hle
  have hm : Measurable fun x : (Z × D) × D => (x.1.1, x.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hR : (P₁ ⊗ₘ θ₀).map (fun x : (Z × D) × D => (x.1.1, x.2)) = Q.fst := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hm (hA.prod hB), ← h1 A B hA hB]
    have e1 : (fun x : (Z × D) × D => (x.1.1, x.2)) ⁻¹' A ×ˢ B = (Prod.fst ⁻¹' A) ×ˢ B := by
      ext x; simp
    rw [e1, Measure.compProd_apply_prod (measurable_fst hA) hB]
  set K : Kernel (Z × D) C := Q.condKernel with hK
  have hdis : Q.fst ⊗ₘ K = Q := Q.disintegrate _
  have hint : ∀ g : Z × D → ℝ≥0∞, Measurable g →
      ∫⁻ x, ∫⁻ d, g (x.1, d) ∂θ₀ x ∂P₁ = ∫⁻ x, g x ∂Q.fst := by
    intro g hg'
    rw [← hR, lintegral_map hg' hm,
      Measure.lintegral_compProd (f := fun a : (Z × D) × D => g (a.1.1, a.2)) (hg'.comp hm)]
  set ζ : Kernel (Z × D) C := (K.comap (fun x : (Z × D) × D => (x.1.1, x.2)) hm) ∘ₖ
    (Kernel.id ×ₖ θ₀) with hζ
  have hζa : ∀ (x : Z × D) (B : Set C), MeasurableSet B →
      ζ x B = ∫⁻ d, K (x.1, d) B ∂θ₀ x := by
    intro x B hB
    have hm' : Measurable fun b : (Z × D) × D => K (b.1.1, b.2) B :=
      (Kernel.measurable_coe K hB).comp hm
    rw [hζ, Kernel.comp_apply' _ _ _ hB, Kernel.prod_apply, Kernel.id_apply]
    simp only [Kernel.comap_apply]
    rw [lintegral_prod _ hm'.aemeasurable, lintegral_dirac' _ hm'.lintegral_prod_right']
  refine ⟨ζ, inferInstance, fun A B hA hB => ?_, fun N hN h0 => ?_⟩
  · have hg := (Kernel.measurable_coe K hB).indicator (measurable_fst (α := Z) (β := D) hA)
    have e1 : Q ((Prod.fst ⁻¹' A) ×ˢ B) = ∫⁻ x in Prod.fst ⁻¹' A, K x B ∂Q.fst := by
      rw [← Measure.compProd_apply_prod (measurable_fst hA) hB, hdis]
    rw [e1, ← lintegral_indicator (measurable_fst hA), ← lintegral_indicator (measurable_fst hA)]
    refine Eq.trans ?_ (hint _ hg)
    refine lintegral_congr fun x => ?_
    by_cases h : x.1 ∈ A
    · rw [indicator_of_mem (show x ∈ Prod.fst ⁻¹' A from h), hζa _ _ hB]
      exact lintegral_congr fun d => by rw [indicator_of_mem (show (x.1, d) ∈ Prod.fst ⁻¹' A from h)]
    · rw [indicator_of_notMem (show x ∉ Prod.fst ⁻¹' A from h)]
      simp [indicator, h]
  · have h0' : ∫⁻ x, K x (Prod.mk x ⁻¹' N) ∂Q.fst = 0 := by
      rw [← Measure.compProd_apply hN, hdis, h0]
    have hNN : Measurable fun x : Z × D => K x (Prod.mk x ⁻¹' N) :=
      Kernel.measurable_kernel_prodMk_left hN
    calc ∫⁻ x, ζ x (Prod.mk x ⁻¹' N) ∂P₁
        ≤ ∫⁻ x, (θ₀ x {x.2}ᶜ + ∫⁻ d, K (x.1, d) (Prod.mk (x.1, d) ⁻¹' N) ∂θ₀ x) ∂P₁ := by
          refine lintegral_mono fun x => ?_
          rw [hζa _ _ (measurable_prodMk_left hN),
            ← lintegral_indicator_one (measurableSet_singleton x.2).compl,
            ← lintegral_add_left (measurable_one.indicator (measurableSet_singleton x.2).compl)]
          refine lintegral_mono fun d => ?_
          by_cases hd : d = x.2
          · subst hd
            exact le_add_left le_rfl
          · rw [indicator_of_mem (show d ∈ ({x.2} : Set D)ᶜ from hd)]
            exact le_add_right prob_le_one
      _ = ∫⁻ x, θ₀ x {x.2}ᶜ ∂P₁ + ∫⁻ x, ∫⁻ d, K (x.1, d) (Prod.mk (x.1, d) ⁻¹' N) ∂θ₀ x ∂P₁ := by
          refine lintegral_add_right _ ?_
          refine Measurable.lintegral_kernel_prod_right' (κ := θ₀)
            (f := fun x : (Z × D) × D => K (x.1.1, x.2) (Prod.mk (x.1.1, x.2) ⁻¹' N)) ?_
          exact hNN.comp hm
      _ ≤ e := by rw [hint _ hNN, h0', add_zero]; exact h2

/-- `exists_ker` for measurable maps and a Markov kernel. -/
theorem exists_ker_aux {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → Z} (hF : Measurable F) {Y : Ω → D}
    (hY : Measurable Y) (κ : Kernel Z C) [IsMarkovKernel κ] {T' : Z × C → D} (hT : Measurable T')
    {e : ℝ≥0∞} (hle : ∀ S : Set (Z × D), MeasurableSet S →
      μ {ω | (F ω, Y ω) ∈ S} ≤ ∫⁻ ω, κ (F ω) {c | (F ω, T' (F ω, c)) ∈ S} ∂μ + e) :
    ∃ θ : Kernel Ω C, IsMarkovKernel θ ∧
      (∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B →
        ∫⁻ ω in F ⁻¹' A, θ ω B ∂μ = ∫⁻ ω in F ⁻¹' A, κ (F ω) B ∂μ) ∧
      ∫⁻ ω, θ ω {c | T' (F ω, c) ≠ Y ω} ∂μ ≤ e := by
  set P₁ : Measure (Z × D) := μ.map fun ω => (F ω, Y ω) with hP₁
  set Q : Measure (Z × C) := (μ.map F) ⊗ₘ κ with hQ
  have hg : Measurable fun p : Z × C => ((p.1, T' p), p.2) :=
    (measurable_fst.prodMk hT).prodMk measurable_snd
  set Q' : Measure ((Z × D) × C) := Q.map fun p => ((p.1, T' p), p.2) with hQ'
  have hQapp : ∀ S : Set (Z × C), MeasurableSet S →
      Q S = ∫⁻ ω, κ (F ω) (Prod.mk (F ω) ⁻¹' S) ∂μ := by
    intro S hS
    rw [hQ, Measure.compProd_apply hS, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hF]
  have hfst : P₁.fst = Q'.fst.fst := by
    have e1 : P₁.fst = μ.map F := by
      rw [hP₁, Measure.fst, Measure.map_map measurable_fst (hF.prodMk hY)]
      rfl
    have e2 : Q'.fst.fst = Q.fst := by
      rw [hQ', Measure.fst, Measure.fst, Measure.map_map measurable_fst hg, Measure.map_map
        measurable_fst (measurable_fst.comp hg)]
      rfl
    rw [e1, e2, hQ, Measure.fst_compProd]
  have hQfin : IsFiniteMeasure Q' := Measure.isFiniteMeasure_map _ _
  obtain ⟨ζ, hζ, h1, h2⟩ := lift_splice (P₁ := P₁) (Q := Q') (e := e) hfst (by
    intro S hS
    rw [hP₁, Measure.map_apply (hF.prodMk hY) hS, Measure.fst_apply hS, hQ',
      Measure.map_apply hg (measurable_fst hS), hQapp _ (hg (measurable_fst hS))]
    exact hle S hS)
  have hFY := hF.prodMk hY
  refine ⟨ζ.comap (fun ω => (F ω, Y ω)) hFY, inferInstance, fun A B hA hB => ?_, ?_⟩
  · have e1 : ∫⁻ ω in F ⁻¹' A, ζ (F ω, Y ω) B ∂μ = ∫⁻ x in Prod.fst ⁻¹' A, ζ x B ∂P₁ := by
      rw [hP₁, setLIntegral_map (measurable_fst hA) (Kernel.measurable_coe ζ hB) hFY]
      rfl
    show ∫⁻ ω in F ⁻¹' A, ζ (F ω, Y ω) B ∂μ = _
    rw [e1, h1 A B hA hB, hQ', Measure.map_apply hg ((measurable_fst hA).prod hB),
      show (fun p : Z × C => ((p.1, T' p), p.2)) ⁻¹' ((Prod.fst ⁻¹' A) ×ˢ B) = A ×ˢ B by ext p; simp,
      hQapp _ (hA.prod hB), ← lintegral_indicator (hF hA)]
    refine lintegral_congr fun ω => ?_
    by_cases h : F ω ∈ A
    · rw [indicator_of_mem (show ω ∈ F ⁻¹' A from h)]
      congr 1
      ext c; simp [h]
    · rw [indicator_of_notMem (show ω ∉ F ⁻¹' A from h),
        show Prod.mk (F ω) ⁻¹' A ×ˢ B = ∅ by ext c; simp [h], measure_empty]
  · set N : Set ((Z × D) × C) := {p | T' (p.1.1, p.2) ≠ p.1.2} with hN
    have hNm : MeasurableSet N := by
      have h3 : Measurable fun p : (Z × D) × C => T' (p.1.1, p.2) :=
        hT.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      exact (measurableSet_eq_fun h3 (measurable_snd.comp measurable_fst)).compl
    have h0 : Q' N = 0 := by
      rw [hQ', Measure.map_apply hg hNm]
      have : (fun p : Z × C => ((p.1, T' p), p.2)) ⁻¹' N = ∅ := by
        ext p; simp [hN]
      rw [this, measure_empty]
    refine le_trans (le_of_eq ?_) (h2 N hNm h0)
    rw [hP₁, lintegral_map (Kernel.measurable_kernel_prodMk_left hNm) hFY]
    rfl

/-- **A sample with a prescribed conditional law whose observation is close to `Y`.** -/
theorem exists_ker {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → Z} (hF : AEMeasurable F μ) {Y : Ω → D}
    (hY : AEMeasurable Y μ) {κ : Z → Measure C} (hκ : Measurable κ)
    (hκ1 : ∀ᵐ ω ∂μ, IsProbabilityMeasure (κ (F ω))) {T' : Z × C → D} (hT : Measurable T')
    {e : ℝ≥0∞} (hle : ∀ S : Set (Z × D), MeasurableSet S →
      μ {ω | (F ω, Y ω) ∈ S} ≤ ∫⁻ ω, κ (F ω) {c | (F ω, T' (F ω, c)) ∈ S} ∂μ + e) :
    ∃ θ : Kernel Ω C, IsMarkovKernel θ ∧
      (∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B →
        ∫⁻ ω in F ⁻¹' A, θ ω B ∂μ = ∫⁻ ω in F ⁻¹' A, κ (F ω) B ∂μ) ∧
      ∫⁻ ω, θ ω {c | T' (F ω, c) ≠ Y ω} ∂μ ≤ e := by
  set G : Set Z := {z | κ z univ = 1} with hG
  have hGm : MeasurableSet G :=
    (Measure.measurable_coe MeasurableSet.univ).comp hκ (measurableSet_singleton 1)
  let κ' : Kernel Z C := ⟨fun z => if z ∈ G then κ z else Measure.dirac (Classical.arbitrary C),
    Measurable.ite hGm hκ measurable_const⟩
  have hκa : ∀ z, κ' z = if z ∈ G then κ z else Measure.dirac (Classical.arbitrary C) := fun _ => rfl
  have hM : IsMarkovKernel κ' := ⟨fun z => by
    rw [hκa]
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance⟩
  set F' := hF.mk F with hF'
  set Y' := hY.mk Y with hY'
  have hFe : ∀ᵐ ω ∂μ, F ω = F' ω := hF.ae_eq_mk
  have hYe : ∀ᵐ ω ∂μ, Y ω = Y' ω := hY.ae_eq_mk
  have hke : ∀ᵐ ω ∂μ, κ' (F' ω) = κ (F ω) := by
    filter_upwards [hFe, hκ1] with ω h1 h2
    rw [← h1, hκa, ite_eq_left (show F ω ∈ G from h2.measure_univ)]
  obtain ⟨θ, h0, h1, h2⟩ := exists_ker_aux (μ := μ) hF.measurable_mk hY.measurable_mk κ' hT (e := e)
    (by
      intro S hS
      refine le_trans (le_of_eq (measure_congr ?_)) ((hle S hS).trans (le_of_eq ?_))
      · filter_upwards [hFe, hYe] with ω h1 h2
        show ((F' ω, Y' ω) ∈ S) = ((F ω, Y ω) ∈ S)
        rw [h1, h2]
      · congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hFe, hke] with ω h1 h2
        rw [h2, h1])
  refine ⟨θ, h0, fun A B hA hB => ?_, ?_⟩
  · have hs : (F ⁻¹' A : Set Ω) =ᵐ[μ] F' ⁻¹' A := by
      filter_upwards [hFe] with ω h
      show (F ω ∈ A) = (F' ω ∈ A)
      rw [h]
    rw [setLIntegral_congr hs, setLIntegral_congr hs, h1 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hke] with ω h
    rw [h]
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h2
    filter_upwards [hFe, hYe] with ω h1 h2
    rw [h1, h2]

/-- **A family of samples on one space.** -/
theorem exists_joint {J : Type} (μ : Measure Ω) [IsProbabilityMeasure μ] (θ : J → Kernel Ω C)
    [∀ i, IsMarkovKernel (θ i)] :
    ∃ P : Measure (Ω × (J → C)), IsProbabilityMeasure P ∧ P.map Prod.fst = μ ∧
      ∀ i, ∀ S : Set (Ω × C), MeasurableSet S →
        P {p | (p.1, p.2 i) ∈ S} = ∫⁻ ω, θ i ω (Prod.mk ω ⁻¹' S) ∂μ := by
  choose f hf hfe using fun i => (θ i).exists_measurable_map_eq_unitInterval
  have hg : Measurable fun q : Ω × unitInterval => (q.1, fun i => f i q.1 q.2) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i => hf i)
  refine ⟨(μ.prod volume).map fun q => (q.1, fun i => f i q.1 q.2),
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_,
    fun i S hS => ?_⟩
  · rw [Measure.map_map measurable_fst hg]
    show (μ.prod volume).map Prod.fst = μ
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · have hc : Measurable fun p : Ω × (J → C) => (p.1, p.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have h1 : MeasurableSet {q : Ω × unitInterval | (q.1, f i q.1 q.2) ∈ S} := (hc.comp hg) hS
    rw [show {p : Ω × (J → C) | (p.1, p.2 i) ∈ S} = (fun p => (p.1, p.2 i)) ⁻¹' S from rfl,
      Measure.map_apply hg (hc hS)]
    show (μ.prod volume) {q : Ω × unitInterval | (q.1, f i q.1 q.2) ∈ S} = _
    rw [Measure.prod_apply h1]
    refine lintegral_congr fun ω => ?_
    have h2 : Measurable (f i ω) := (hf i).comp measurable_prodMk_left
    rw [← hfe i ω, Measure.map_apply h2 (measurable_prodMk_left hS)]
    rfl

omit [StandardBorelSpace C] [Nonempty C] in
/-- **The conditional law of one sample of the family.** -/
theorem given_of_ker {J : Type} {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (Ω × (J → C))}
    (hP : P.map Prod.fst = μ) {i : J} {θ : Kernel Ω C} (hθ : ∀ S : Set (Ω × C), MeasurableSet S →
      P {p | (p.1, p.2 i) ∈ S} = ∫⁻ ω, θ ω (Prod.mk ω ⁻¹' S) ∂μ)
    {E : Set Ω} (hE : NullMeasurableSet E μ) {F : Ω → Z} (hF : AEMeasurable F (μ.restrict E))
    {κ κ' : Z → Measure C} (hκ : Measurable κ') {N : Set Z} (hN : MeasurableSet N)
    (hFN : ∀ᵐ ω ∂μ.restrict E, F ω ∈ N) (hκe : ∀ z ∈ N, κ z = κ' z)
    (hκ1 : ∀ z ∈ N, IsProbabilityMeasure (κ z))
    (h : ∀ (A : Set Z) (B : Set C), MeasurableSet A → MeasurableSet B →
      ∫⁻ ω in F ⁻¹' A, θ ω B ∂(μ.restrict E) = ∫⁻ ω in F ⁻¹' A, κ' (F ω) B ∂(μ.restrict E)) :
    Given (P.restrict {p | p.1 ∈ E}) (fun p => F p.1) (fun p => p.2 i) κ := by
  have hq : Measure.QuasiMeasurePreserving (Prod.fst : Ω × (J → C) → Ω) P μ :=
    ⟨measurable_fst, by rw [hP]⟩
  have hE' : NullMeasurableSet {p : Ω × (J → C) | p.1 ∈ E} P := hE.preimage hq
  have hr : (P.restrict {p | p.1 ∈ E}).map Prod.fst = μ.restrict E := by
    have := Measure.restrict_map_of_aemeasurable (μ := P) (f := Prod.fst)
      measurable_fst.aemeasurable (s := toMeasurable μ E) (measurableSet_toMeasurable _ _)
    have e1 : μ.restrict (toMeasurable μ E) = μ.restrict E :=
      Measure.restrict_congr_set hE.toMeasurable_ae_eq
    have e2 : P.restrict (Prod.fst ⁻¹' toMeasurable μ E) = P.restrict {p | p.1 ∈ E} :=
      Measure.restrict_congr_set (hq.preimage_ae_eq hE.toMeasurable_ae_eq)
    rw [hP, e1, e2] at this
    exact this.symm
  have hF' : AEMeasurable (fun p : Ω × (J → C) => F p.1) (P.restrict {p | p.1 ∈ E}) := by
    have : AEMeasurable F ((P.restrict {p | p.1 ∈ E}).map Prod.fst) := by rw [hr]; exact hF
    exact this.comp_measurable measurable_fst
  have hmap : (P.restrict {p | p.1 ∈ E}).map (fun p => F p.1) = (μ.restrict E).map F := by
    rw [← hr, AEMeasurable.map_map_of_aemeasurable (by rw [hr]; exact hF)
      measurable_fst.aemeasurable]
    rfl
  have hNm : ∀ᵐ z ∂(μ.restrict E).map F, z ∈ N := (ae_map_iff hF hN).2 hFN
  refine ⟨hF', ((measurable_pi_apply i).comp measurable_snd).aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [hmap]
    refine hκ.aemeasurable.congr ?_
    filter_upwards [hNm] with z hz using (hκe z hz).symm
  · rw [hmap]
    filter_upwards [hNm] with z hz using hκ1 z hz
  · set F₀ := hF.mk F with hF₀
    have hFe : ∀ᵐ ω ∂μ.restrict E, F ω = F₀ ω := hF.ae_eq_mk
    set E₀ := toMeasurable μ E with hE₀
    have hEe : E₀ =ᵐ[μ] E := hE.toMeasurable_ae_eq
    have hA0 : MeasurableSet (E₀ ∩ F₀ ⁻¹' A) :=
      (measurableSet_toMeasurable _ _).inter (hF.measurable_mk hA)
    have hse : ∀ᵐ ω ∂μ, (ω ∈ E ∧ F ω ∈ A) ↔ ω ∈ E₀ ∩ F₀ ⁻¹' A := by
      filter_upwards [(ae_restrict_iff'₀ hE).1 hFe, hEe] with ω h1 h2
      have h3 : ω ∈ E₀ ↔ ω ∈ E := iff_of_eq h2
      constructor
      · exact fun h4 => ⟨h3.2 h4.1, by show F₀ ω ∈ A; rw [← h1 h4.1]; exact h4.2⟩
      · exact fun h4 => ⟨h3.1 h4.1, by rw [h1 (h3.1 h4.1)]; exact h4.2⟩
    have e1 : (P.restrict {p | p.1 ∈ E}) {p | F p.1 ∈ A ∧ p.2 i ∈ B} =
        P {p | (p.1, p.2 i) ∈ (E₀ ∩ F₀ ⁻¹' A) ×ˢ B} := by
      rw [Measure.restrict_apply₀' hE']
      refine measure_congr ?_
      filter_upwards [hq.ae hse] with p hp
      refine propext ?_
      show ((F p.1 ∈ A ∧ p.2 i ∈ B) ∧ p.1 ∈ E) ↔ (p.1 ∈ E₀ ∩ F₀ ⁻¹' A ∧ p.2 i ∈ B)
      rw [← hp]; tauto
    rw [e1, hθ _ (hA0.prod hB)]
    have e2 : ∫⁻ ω, θ ω (Prod.mk ω ⁻¹' ((E₀ ∩ F₀ ⁻¹' A) ×ˢ B)) ∂μ =
        ∫⁻ ω in E₀ ∩ F₀ ⁻¹' A, θ ω B ∂μ := by
      rw [← lintegral_indicator hA0]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ E₀ ∩ F₀ ⁻¹' A
      · rw [indicator_of_mem hω]; congr 1; ext c; simp [hω.1, show F₀ ω ∈ A from hω.2]
      · rw [indicator_of_notMem hω]
        rw [show Prod.mk ω ⁻¹' ((E₀ ∩ F₀ ⁻¹' A) ×ˢ B) = ∅ by
          ext c; simp only [mem_preimage, mem_prod, mem_empty_iff_false, iff_false]; tauto, measure_empty]
    have e3 : ∫⁻ ω in F ⁻¹' A, κ' (F ω) B ∂(μ.restrict E) =
        ∫⁻ ω in F ⁻¹' A, κ (F ω) B ∂(μ.restrict E) :=
      lintegral_congr_ae (ae_restrict_of_ae (by
        filter_upwards [hFN] with ω h1; rw [hκe _ h1]))
    have hAn : NullMeasurableSet (F ⁻¹' A) (μ.restrict E) := hF.nullMeasurableSet_preimage hA
    have e4 : (μ.restrict E).restrict (F ⁻¹' A) = μ.restrict (E₀ ∩ F₀ ⁻¹' A) := by
      rw [Measure.restrict_restrict₀ hAn]
      refine Measure.restrict_congr_set ?_
      filter_upwards [hse] with ω h1
      exact propext ⟨fun h2 => h1.1 ⟨h2.2, h2.1⟩, fun h2 => ⟨(h1.2 h2).2, (h1.2 h2).1⟩⟩
    rw [e2, ← e4, h A B hA hB, e3]
    set g : Ω → ℝ≥0∞ := (F₀ ⁻¹' A).indicator fun ω => κ' (F₀ ω) B with hg
    have hgm : Measurable g := (((Measure.measurable_coe hB).comp hκ).comp hF.measurable_mk).indicator
      (hF.measurable_mk hA)
    have e5 : ∀ᵐ ω ∂μ.restrict E, (F ⁻¹' A).indicator (fun ω => κ (F ω) B) ω = g ω := by
      filter_upwards [hFe, hFN] with ω h1 h2
      by_cases h3 : F ω ∈ A
      · rw [indicator_of_mem (show ω ∈ F ⁻¹' A from h3), hg,
          indicator_of_mem (show ω ∈ F₀ ⁻¹' A by show F₀ ω ∈ A; rwa [← h1]), ← h1, hκe _ h2]
      · rw [indicator_of_notMem (show ω ∉ F ⁻¹' A from h3), hg,
          indicator_of_notMem (show ω ∉ F₀ ⁻¹' A by show ¬ F₀ ω ∈ A; rwa [← h1])]
    have hq' : Measure.QuasiMeasurePreserving (Prod.fst : Ω × (J → C) → Ω)
        (P.restrict {p | p.1 ∈ E}) (μ.restrict E) := ⟨measurable_fst, by rw [hr]⟩
    rw [← lintegral_indicator₀ hAn, lintegral_congr_ae e5, ← hr, lintegral_map hgm measurable_fst,
      ← lintegral_indicator₀ (hF'.nullMeasurableSet_preimage hA)]
    refine lintegral_congr_ae ?_
    filter_upwards [hq'.ae e5] with p hp
    exact hp.symm

end Ker

end IGBlueprint.Lib.N10_7Fin
