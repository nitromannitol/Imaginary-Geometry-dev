import IGBlueprint.Lib.N20_0Given
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Measure theory of continuing a random state by a disintegration kernel:
absolute continuity, quantitative domination, and passage of conditional laws. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.N20_0

variable {Ω Z A Δ Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace A]
  [MeasurableSpace Δ] [MeasurableSpace Γ]

theorem prob_map {μ : Measure A} [IsProbabilityMeasure μ] {f : A → Δ} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

theorem measurable_graph {z : A → Z} (hz : Measurable z) : Measurable fun a => (z a, a) :=
  hz.prodMk measurable_id

theorem measurable_pull {ζ : Ω → Z} (hζ : Measurable ζ) : Measurable fun x : Ω × A => (ζ x.1, x.2) :=
  (hζ.comp measurable_fst).prodMk measurable_snd

/-! ### Domination up to a small mass -/

/-- `μ` is at most `c` times `ν` up to a part of mass at most `ε`. -/
def Dom (c ε : ℝ≥0∞) (μ ν : Measure A) : Prop :=
  ∃ μ₁ μ₂ : Measure A, μ = μ₁ + μ₂ ∧ μ₁ ≤ c • ν ∧ μ₂ univ ≤ ε

theorem Dom.apply {c ε : ℝ≥0∞} {μ ν : Measure A} (h : Dom c ε μ ν) (S : Set A) :
    μ S ≤ c * ν S + ε := by
  obtain ⟨μ₁, μ₂, rfl, h1, h2⟩ := h
  rw [Measure.add_apply]
  refine add_le_add ((h1 S).trans_eq ?_) ((measure_mono (subset_univ _)).trans h2)
  rfl

theorem Dom.lintegral {c ε : ℝ≥0∞} {μ ν : Measure A} (h : Dom c ε μ ν) {f : A → ℝ≥0∞}
    (hf : ∀ x, f x ≤ 1) : ∫⁻ x, f x ∂μ ≤ c * ∫⁻ x, f x ∂ν + ε := by
  obtain ⟨μ₁, μ₂, rfl, h1, h2⟩ := h
  rw [lintegral_add_measure]
  refine add_le_add ((lintegral_mono' h1 le_rfl).trans_eq (lintegral_smul_measure _ _)) ?_
  exact (lintegral_mono hf).trans (by simpa using h2)

theorem Dom.map {c ε : ℝ≥0∞} {μ ν : Measure A} (h : Dom c ε μ ν) {f : A → Δ} (hf : Measurable f) :
    Dom c ε (μ.map f) (ν.map f) := by
  obtain ⟨μ₁, μ₂, rfl, h1, h2⟩ := h
  refine ⟨μ₁.map f, μ₂.map f, Measure.map_add _ _ hf, ?_, ?_⟩
  · rw [← Measure.map_smul _ hf.aemeasurable]
    exact Measure.map_mono h1 hf
  · rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ]

theorem Dom.compProd {c ε : ℝ≥0∞} {μ ν : Measure A} [IsFiniteMeasure μ] [SFinite ν]
    (h : Dom c ε μ ν) (K : Kernel A Δ) [IsMarkovKernel K] : Dom c ε (μ ⊗ₘ K) (ν ⊗ₘ K) := by
  obtain ⟨μ₁, μ₂, he, h1, h2⟩ := h
  haveI : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ (he ▸ Measure.le_add_right le_rfl)
  haveI : IsFiniteMeasure μ₂ := isFiniteMeasure_of_le μ (he ▸ Measure.le_add_left le_rfl)
  refine ⟨μ₁ ⊗ₘ K, μ₂ ⊗ₘ K, ?_, ?_, ?_⟩
  · rw [he, Measure.compProd_add_left]
  · rw [← Measure.compProd_smul_left]
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
    exact lintegral_mono' h1 le_rfl
  · rwa [Measure.compProd_apply_univ]

theorem exists_dom {μ ν : Measure A} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ Dom c ε μ ν := by
  let f := μ.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv μ ν
  have hd : ν.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ ν h
  let B (n : ℕ) : Set A := {x | (n : ℝ≥0∞) < f x}
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_lt measurable_const hf
  have hanti : Antitone B := fun m n hmn x hx => (Nat.cast_le.2 hmn).trans_lt (show (n : ℝ≥0∞) < f x from hx)
  have hlim : Tendsto (fun n => μ (B n)) atTop (𝓝 (μ (⋂ n, B n))) :=
    tendsto_measure_iInter_atTop (fun n => (hB n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hzero : μ (⋂ n, B n) = 0 := by
    apply h
    have hfin : ∀ᵐ x ∂ν, f x < ⊤ := Measure.rnDeriv_lt_top μ ν
    refine measure_eq_zero_iff_ae_notMem.2 (hfin.mono fun x hx hmem => ?_)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.ne
    exact absurd (mem_iInter.1 hmem n) (not_lt.2 hn.le)
  rw [hzero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  refine ⟨n, ENNReal.natCast_ne_top n, μ.restrict (B n)ᶜ, μ.restrict (B n), ?_, ?_, ?_⟩
  · rw [add_comm, Measure.restrict_add_restrict_compl (hB n)]
  · refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs, ← hd, withDensity_apply _ (hs.inter (hB n).compl), Measure.smul_apply,
      smul_eq_mul]
    calc ∫⁻ x in s ∩ (B n)ᶜ, f x ∂ν ≤ ∫⁻ x in s ∩ (B n)ᶜ, (n : ℝ≥0∞) ∂ν :=
          setLIntegral_mono measurable_const fun x hx => not_lt.1 hx.2
      _ = n * ν (s ∩ (B n)ᶜ) := by rw [setLIntegral_const]
      _ ≤ n * ν s := by gcongr; exact inter_subset_left
  · rw [Measure.restrict_apply_univ]
    exact le_of_lt hn

/-! ### Mixtures -/

/-- Continue the state `ζ ω` by the kernel `K`. -/
def mix (ν : Measure Ω) (K : Kernel Z A) {ζ : Ω → Z} (hζ : Measurable ζ) : Measure (Ω × A) :=
  ν ⊗ₘ K.comap ζ hζ

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {K : Kernel Z A} [IsMarkovKernel K] {ζ : Ω → Z}
  {hζ : Measurable ζ} {P : Measure A} [IsProbabilityMeasure P] {z : A → Z}

instance : IsProbabilityMeasure (mix ν K hζ) := by unfold mix; infer_instance

theorem mix_apply {S : Set (Ω × A)} (hS : MeasurableSet S) :
    mix ν K hζ S = ∫⁻ ω, K (ζ ω) (Prod.mk ω ⁻¹' S) ∂ν := by
  unfold mix
  rw [Measure.compProd_apply hS]
  rfl

theorem mix_fst : (mix ν K hζ).map Prod.fst = ν := Measure.fst_compProd _ _

/-- The pair of state and continuation. -/
theorem mix_map_state : (mix ν K hζ).map (fun x => (ζ x.1, x.2)) = (ν.map ζ) ⊗ₘ K := by
  have hm : Measurable fun x : Ω × A => (ζ x.1, x.2) := (hζ.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure (ν.map ζ) := prob_map hζ.aemeasurable
  ext S hS
  rw [Measure.map_apply hm hS, mix_apply (hm hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hζ]
  rfl

/-- The hypothesis that `K` disintegrates `P` along `z`. -/
def Disint (P : Measure A) (z : A → Z) (K : Kernel Z A) : Prop :=
  (P.map z) ⊗ₘ K = P.map fun a => (z a, a)

theorem Disint.dom (hK : Disint P z K) (hz : Measurable z) {c ε : ℝ≥0∞} (h : Dom c ε (ν.map ζ) (P.map z)) :
    Dom c ε ((mix ν K hζ).map (fun x => (ζ x.1, x.2))) (P.map fun a => (z a, a)) := by
  haveI : IsProbabilityMeasure (ν.map ζ) := prob_map hζ.aemeasurable
  haveI : IsProbabilityMeasure (P.map z) := prob_map hz.aemeasurable
  rw [mix_map_state, ← hK]
  exact h.compProd K

theorem Disint.dom_snd (hK : Disint P z K) (hz : Measurable z) {c ε : ℝ≥0∞}
    (h : Dom c ε (ν.map ζ) (P.map z)) : Dom c ε ((mix ν K hζ).map Prod.snd) P := by
  have h1 := (hK.dom (hζ := hζ) hz h).map (f := Prod.snd) measurable_snd
  rw [Measure.map_map measurable_snd (measurable_pull hζ),
    Measure.map_map measurable_snd (measurable_graph hz)] at h1
  have e1 : (Prod.snd ∘ fun a : A => (z a, a)) = id := rfl
  rw [e1, Measure.map_id] at h1
  exact h1

theorem Disint.ac (hK : Disint P z K) (hz : Measurable z) (h : ν.map ζ ≪ P.map z) :
    (mix ν K hζ).map (fun x => (ζ x.1, x.2)) ≪ P.map fun a => (z a, a) := by
  haveI : IsProbabilityMeasure (P.map z) := prob_map hz.aemeasurable
  rw [mix_map_state, ← hK]
  exact h.compProd_left K

theorem Disint.ac_snd (hK : Disint P z K) (hz : Measurable z) (h : ν.map ζ ≪ P.map z) :
    (mix ν K hζ).map Prod.snd ≪ P := by
  have h1 := (hK.ac (hζ := hζ) hz h).map (f := Prod.snd) measurable_snd
  rw [Measure.map_map measurable_snd (measurable_pull hζ),
    Measure.map_map measurable_snd (measurable_graph hz)] at h1
  have e1 : (Prod.snd ∘ fun a : A => (z a, a)) = id := rfl
  rw [e1, Measure.map_id] at h1
  exact h1

/-- Any almost sure property of `P`, measurable or not, holds for the continuation. -/
theorem Disint.ae_snd (hK : Disint P z K) (hz : Measurable z) (h : ν.map ζ ≪ P.map z) {p : A → Prop}
    (hp : ∀ᵐ a ∂P, p a) : ∀ᵐ x ∂mix ν K hζ, p x.2 :=
  ae_of_ae_map measurable_snd.aemeasurable ((hK.ac_snd hz h).ae_le hp)

theorem ae_fst {p : Ω → Prop} (hp : ∀ᵐ ω ∂ν, p ω) : ∀ᵐ x ∂mix ν K hζ, p x.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (by rwa [mix_fst])

theorem Disint.ae_state [MeasurableEq Z] (hK : Disint P z K) (hz : Measurable z)
    (h : ν.map ζ ≪ P.map z) : ∀ᵐ x ∂mix ν K hζ, ζ x.1 = z x.2 := by
  have hS : MeasurableSet {y : Z × A | y.1 = z y.2} :=
    measurableSet_eq_fun measurable_fst (hz.comp measurable_snd)
  have h0 : ∀ᵐ y ∂P.map fun a => (z a, a), y.1 = z y.2 :=
    (ae_map_iff (measurable_graph hz).aemeasurable hS).2 (ae_of_all _ fun _ => rfl)
  exact ae_of_ae_map (measurable_pull hζ).aemeasurable
    ((hK.ac (hζ := hζ) hz h).ae_le h0)

/-- The conditional law of the continuation passes to the mixture, with the
whole first coordinate added to the conditioning. -/
theorem Disint.given (hK : Disint P z K) (hz : Measurable z) (h : ν.map ζ ≪ P.map z)
    {D : A → Δ} {G : A → Γ} (hD : Measurable D) (hG : Measurable G) {k : Δ → Measure Γ}
    (hk : Measurable k) (hkp : ∀ d, IsProbabilityMeasure (k d)) {p : Δ → Z} (hp : Measurable p)
    (hpz : ∀ᵐ a ∂P, p (D a) = z a) (hg : Given P D G k) :
    Given (mix ν K hζ) (fun x => (x.1, D x.2)) (fun x => G x.2) (fun y => k y.2) := by
  have hF : Measurable fun x : Ω × A => (x.1, D x.2) := measurable_fst.prodMk (hD.comp measurable_snd)
  have hG2 : Measurable fun x : Ω × A => G x.2 := hG.comp measurable_snd
  refine ⟨hF.aemeasurable, hG2.aemeasurable, (hk.comp measurable_snd).aemeasurable,
    ae_of_all _ fun _ => hkp _, fun E C hE hC => ?_⟩
  have hkC : Measurable fun d => k d C := (Measure.measurable_coe hC).comp hk
  haveI : IsProbabilityMeasure (P.map z) := prob_map hz.aemeasurable
  -- the identity for almost every state
  have hstate (B : Set Δ) (hB : MeasurableSet B) : ∀ᵐ y ∂P.map z,
      K y {a | D a ∈ B ∧ G a ∈ C} = ∫⁻ a in D ⁻¹' B, k (D a) C ∂K y := by
    have hBC : MeasurableSet {a | D a ∈ B ∧ G a ∈ C} := (hD hB).inter (hG hC)
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe K hBC) ?_ fun Y hY _ => ?_
    · have : Measurable fun y => ∫⁻ a, (D ⁻¹' B).indicator (fun a => k (D a) C) a ∂K y :=
        ((hkC.comp hD).indicator (hD hB)).lintegral_kernel
      simpa only [lintegral_indicator (hD hB)] using this
    · have h1 : ∫⁻ y in Y, K y {a | D a ∈ B ∧ G a ∈ C} ∂P.map z = P {a | z a ∈ Y ∧ D a ∈ B ∧ G a ∈ C} := by
        rw [← Measure.compProd_apply_prod hY hBC, hK, Measure.map_apply (measurable_graph hz) (hY.prod hBC)]
        rfl
      have h2 : ∫⁻ y in Y, (∫⁻ a in D ⁻¹' B, k (D a) C ∂K y) ∂P.map z =
          ∫⁻ a in z ⁻¹' Y ∩ D ⁻¹' B, k (D a) C ∂P := by
        rw [← Measure.setLIntegral_compProd (f := fun y : Z × A => k (D y.2) C)
          (hkC.comp (hD.comp measurable_snd)) hY (hD hB), hK,
          setLIntegral_map (hY.prod (hD hB)) (show Measurable fun y : Z × A => k (D y.2) C from hkC.comp (hD.comp measurable_snd)) (measurable_graph hz)]
        rfl
      rw [h1, h2]
      have h3 := hg.2.2.2.2 (p ⁻¹' Y ∩ B) C ((hp hY).inter hB) hC
      have e1 : P {a | z a ∈ Y ∧ D a ∈ B ∧ G a ∈ C} = P {a | D a ∈ p ⁻¹' Y ∩ B ∧ G a ∈ C} := by
        refine measure_congr (hpz.mono fun a ha => propext ?_)
        change (z a ∈ Y ∧ D a ∈ B ∧ G a ∈ C) ↔ ((p (D a) ∈ Y ∧ D a ∈ B) ∧ G a ∈ C)
        rw [ha, and_assoc]
      have e2 : (z ⁻¹' Y ∩ D ⁻¹' B : Set A) =ᵐ[P] D ⁻¹' (p ⁻¹' Y ∩ B) := by
        refine hpz.mono fun a ha => propext ?_
        change (z a ∈ Y ∧ D a ∈ B) ↔ (p (D a) ∈ Y ∧ D a ∈ B)
        rw [ha]
      rw [e1, h3, setLIntegral_congr e2]
  -- two finite measures agreeing on rectangles
  let M := mix ν K hζ
  let M₁ := (M.restrict {x | G x.2 ∈ C}).map fun x => (x.1, D x.2)
  let M₂ := (M.map fun x => (x.1, D x.2)).withDensity fun y => k y.2 C
  have hCm : MeasurableSet {x : Ω × A | G x.2 ∈ C} := hG2 hC
  have hkC2 : Measurable fun y : Ω × Δ => k y.2 C := hkC.comp measurable_snd
  haveI : IsProbabilityMeasure (M.map fun x => (x.1, D x.2)) := prob_map hF.aemeasurable
  haveI : IsFiniteMeasure M₁ := by dsimp only [M₁]; infer_instance
  have hM₁ (E : Set (Ω × Δ)) (hE : MeasurableSet E) : M₁ E = M {x | (x.1, D x.2) ∈ E ∧ G x.2 ∈ C} := by
    rw [Measure.map_apply hF hE, Measure.restrict_apply (hF hE)]
    rfl
  have hM₂ (E : Set (Ω × Δ)) (hE : MeasurableSet E) :
      M₂ E = ∫⁻ x in (fun x => (x.1, D x.2)) ⁻¹' E, k (D x.2) C ∂M := by
    rw [withDensity_apply _ hE, setLIntegral_map hE hkC2 hF]
  have heq : M₁ = M₂ := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    have hst := hs.prod ht
    rw [hM₁ _ hst, hM₂ _ hst]
    have e1 : M {x | (x.1, D x.2) ∈ s ×ˢ t ∧ G x.2 ∈ C} = ∫⁻ ω in s, K (ζ ω) {a | D a ∈ t ∧ G a ∈ C} ∂ν := by
      have hBC : MeasurableSet {a | D a ∈ t ∧ G a ∈ C} := (hD ht).inter (hG hC)
      have : {x : Ω × A | (x.1, D x.2) ∈ s ×ˢ t ∧ G x.2 ∈ C} = s ×ˢ {a | D a ∈ t ∧ G a ∈ C} := by
        ext x; simp only [mem_setOf_eq, mem_prod, and_assoc]
      rw [this]
      exact Measure.compProd_apply_prod hs hBC
    have e2 : (∫⁻ x in (fun x : Ω × A => (x.1, D x.2)) ⁻¹' s ×ˢ t, k (D x.2) C ∂M) =
        ∫⁻ ω in s, ∫⁻ a in D ⁻¹' t, k (D a) C ∂K (ζ ω) ∂ν := by
      have : (fun x : Ω × A => (x.1, D x.2)) ⁻¹' s ×ˢ t = s ×ˢ (D ⁻¹' t) := rfl
      rw [this]
      exact Measure.setLIntegral_compProd (f := fun x : Ω × A => k (D x.2) C)
        (hkC.comp (hD.comp measurable_snd)) hs (hD ht)
    rw [e1, e2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    exact ae_of_ae_map hζ.aemeasurable (h.ae_le (hstate t ht))
  have := congrArg (fun m => m E) heq
  simp only [hM₁ E hE, hM₂ E hE] at this
  exact this

/-! ### Images of standard Borel spaces -/

/-- A finite measure which is the image of one on a standard Borel space. -/
def StdIm (M : Measure A) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
    (f : S → A), Measurable f ∧ M = Q.map f

/-- A kernel which factors through a standard Borel space. -/
def StdKer (K : Kernel Z A) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (κ : Kernel Z S) (_ : IsMarkovKernel κ)
    (R : S → A), Measurable R ∧ K = κ.map R

omit [IsProbabilityMeasure ν] [IsMarkovKernel K] in
theorem StdIm.mix (h : StdIm ν) (hK : StdKer K) (hζ : Measurable ζ) : StdIm (mix ν K hζ) := by
  obtain ⟨S, hS, hSB, Q, hQ, f, hf, rfl⟩ := h
  obtain ⟨S', hS', hSB', κ, hκ, R, hR, rfl⟩ := hK
  haveI : IsProbabilityMeasure (Q.map f) := prob_map hf.aemeasurable
  haveI : IsMarkovKernel (κ.map R) := Kernel.IsMarkovKernel.map _ hR
  refine ⟨S × S', inferInstance, inferInstance, N73_1Fin.mix Q κ (hζ.comp hf), inferInstance, Prod.map f R,
    hf.prodMap hR, ?_⟩
  ext E hE
  rw [Measure.map_apply (hf.prodMap hR) hE, mix_apply hE, mix_apply ((hf.prodMap hR) hE),
    lintegral_map ?_ hf]
  · refine lintegral_congr fun x => ?_
    rw [Kernel.map_apply' _ hR _ (measurable_prodMk_left hE)]
    rfl
  · exact Kernel.measurable_kernel_prodMk_left (κ := (κ.map R).comap ζ hζ) hE

/-- Conditional laws may be read from less information as long as the kernel is
a function of it. -/
theorem given_push {F : Ω → Δ} {G : Ω → Γ} {k : Δ → Measure Γ} (hg : Given ν F G k) {F' : Ω → A}
    {g : Δ → A} (hgm : Measurable g) (he : F' =ᵐ[ν] g ∘ F) {k' : A → Measure Γ} (hk' : Measurable k')
    (hkp : ∀ d, IsProbabilityMeasure (k' d)) (hkk : ∀ᵐ ω ∂ν, k' (g (F ω)) = k (F ω)) : Given ν F' G k' := by
  refine RMk.given_congr ?_ he.symm (EventuallyEq.refl _ G)
  refine ⟨hgm.comp_aemeasurable hg.1, hg.2.1, hk'.aemeasurable, ae_of_all _ hkp, fun E C hE hC => ?_⟩
  refine (hg.2.2.2.2 (g ⁻¹' E) C (hgm hE) hC).trans ?_
  refine lintegral_congr_ae (ae_restrict_of_ae (hkk.mono fun ω hω => ?_))
  change k (F ω) C = k' (g (F ω)) C
  rw [hω]

end IGBlueprint.Lib.N73_1Fin
