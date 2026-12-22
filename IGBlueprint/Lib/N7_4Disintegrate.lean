import IGBlueprint.Lib.N7_4FreeLeft
import IGBlueprint.Lib.N7_4Stationary

/-!
# Node 7.4, Module 9 (board draft): Measure-theoretic disintegration & involution-reversal lemmas

Pure measure theory (strict standard axioms only, zero sorry) powering the multi-stage
`upPass` → reverse → `downPass` → reverse exchange for `Profile.balanced`:
1. **`given_map_invol`**: conjugating the output of `Given ν F G K` by a measurable involution
   `e : X → X` (`e ∘ e = id`, e.g., `c ↦ c.rev.map exchange`) transports the kernel `K` to
   `fun y => (K y).map e`.
2. **`given_of_disintegrate_snd`**: if `J` on `X × (Y × Z)` has conditional law `K_Y y` of `(x, z)`
   given `y`, and for `y`-a.e. fiber `K_Y y` has conditional law `R (y, z)` of `x` given `z`,
   then `Given J Prod.snd Prod.fst R` (chaining the `upPass` conditional with the `downPass`
   conditional inside each `upPass` fiber!).
3. **`given_prod_split`**: splitting `Given J Prod.fst Prod.snd (fun x => (K₁ x).prod (K₂ x))`
   into the marginal `Given J Prod.fst (Prod.fst ∘ Prod.snd) K₁` and conditional independence
   `Given J (fun p => (p.1, p.2.1)) (Prod.snd ∘ Prod.snd) (fun q => K₂ q.1)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib

/-! ### Conjugating a `Given` output by a measurable involution -/

theorem given_map_invol {Ω A X : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    {ν : Measure Ω} {F : Ω → A} {G : Ω → X} {K : A → Measure X}
    {e : X → X} (he : Measurable e) (hinv : ∀ x, e (e x) = x)
    (hG : Given ν F (e ∘ G) K) :
    Given ν F G (fun a => (K a).map e) := by
  have hGm : AEMeasurable G ν := by
    have hcomp : G = e ∘ (e ∘ G) := funext fun ω => (hinv (G ω)).symm
    rw [hcomp]
    exact he.comp_aemeasurable hG.2.1
  have hpush_m : Measurable (fun μ : Measure X => μ.map e) :=
    Measure.measurable_of_measurable_coe _ fun B hB => by
      have : (fun μ : Measure X => μ.map e B) = fun μ => μ (e ⁻¹' B) :=
        funext fun μ => Measure.map_apply he hB
      rw [this]
      exact Measure.measurable_coe (he hB)
  have hKm : AEMeasurable (fun a => (K a).map e) (ν.map F) :=
    hpush_m.comp_aemeasurable hG.2.2.1
  have hKp : ∀ᵐ a ∂ν.map F, IsProbabilityMeasure ((K a).map e) := by
    filter_upwards [hG.2.2.2.1] with a ha
    exact (Measure.isProbabilityMeasure_map_iff (μ := K a) he.aemeasurable).2 ha
  refine ⟨hG.1, hGm, hKm, hKp, fun S B hS hB => ?_⟩
  have hset : {ω : Ω | F ω ∈ S ∧ G ω ∈ B} = {ω : Ω | F ω ∈ S ∧ (e ∘ G) ω ∈ e ⁻¹' B} := by
    ext ω; simp only [mem_setOf_eq, Function.comp_apply, mem_preimage, hinv]
  rw [hset, hG.2.2.2.2 S (e ⁻¹' B) hS (he hB)]
  exact lintegral_congr fun ω => (Measure.map_apply he hB).symm

/-! ### Chaining a two-stage disintegration on `X × (Y × Z)` -/

theorem given_of_disintegrate_snd {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {J : Measure (X × (Y × Z))} [IsProbabilityMeasure J]
    {K_Y : Y → Measure (X × Z)} {R : Y × Z → Measure X}
    (hKY : Given J (Prod.fst ∘ Prod.snd) (fun p => (p.1, p.2.2)) K_Y)
    (hRm : AEMeasurable R (J.map Prod.snd))
    (hRp : ∀ᵐ yz ∂J.map Prod.snd, IsProbabilityMeasure (R yz))
    (hfib : ∀ᵐ y ∂J.map (Prod.fst ∘ Prod.snd),
      Given (K_Y y) Prod.snd Prod.fst (fun z => R (y, z))) :
    Given J Prod.snd Prod.fst R := by
  let pY : X × (Y × Z) → Y := Prod.fst ∘ Prod.snd
  have hY : Measurable pY := measurable_fst.comp measurable_snd
  have hXZ : Measurable (fun p : X × (Y × Z) => (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  haveI : Nonempty Z := by
    by_contra h
    have hE : (univ : Set (X × (Y × Z))) = ∅ := by
      ext ⟨_, _, z⟩; exact (h ⟨z⟩).elim
    have h1 := measure_univ (μ := J)
    rw [hE, measure_empty] at h1
    exact zero_ne_one h1
  haveI : IsProbabilityMeasure (J.map pY) :=
    (Measure.isProbabilityMeasure_map_iff (μ := J) hY.aemeasurable).2 inferInstance
  let K_Z : Y → Measure Z := fun y => (K_Y y).map Prod.snd
  have hKZm : AEMeasurable K_Z (J.map pY) := by
    have hm_snd : Measurable (fun μ : Measure (X × Z) => μ.map Prod.snd) :=
      Measure.measurable_of_measurable_coe _ fun S hS => by
        have : (fun μ : Measure (X × Z) => μ.map Prod.snd S) = fun μ => μ (Prod.snd ⁻¹' S) :=
          funext fun μ => Measure.map_apply measurable_snd hS
        rw [this]; exact Measure.measurable_coe (measurable_snd hS)
    exact hm_snd.comp_aemeasurable hKY.2.2.1
  have hKZp : ∀ᵐ y ∂J.map pY, IsProbabilityMeasure (K_Z y) := by
    filter_upwards [hKY.2.2.2.1] with y hy
    exact (Measure.isProbabilityMeasure_map_iff (μ := K_Y y) measurable_snd.aemeasurable).2 hy
  obtain ⟨κZ, hκZM, hκZae⟩ := exists_markov_kernel_ae hKZm hKZp
  haveI : IsMarkovKernel κZ := hκZM
  have hprod_eq : J.map Prod.snd = (J.map pY) ⊗ₘ κZ := by
    refine Measure.ext_prod fun {S₁ S₂} hS₁ hS₂ => ?_
    rw [Measure.map_apply measurable_snd (hS₁.prod hS₂), Measure.compProd_apply_prod hS₁ hS₂]
    have hs' : Prod.snd ⁻¹' (S₁ ×ˢ S₂) =
        {p : X × (Y × Z) | pY p ∈ S₁ ∧ (p.1, p.2.2) ∈ univ ×ˢ S₂} := by
      ext ⟨x, y, z⟩; simp [pY, mem_prod]
    rw [hs', hKY.2.2.2.2 S₁ (univ ×ˢ S₂) hS₁ (MeasurableSet.univ.prod hS₂)]
    have hkm' : AEMeasurable (fun y => K_Y y (univ ×ˢ S₂)) (J.map pY) :=
      (Measure.measurable_coe (MeasurableSet.univ.prod hS₂)).comp_aemeasurable hKY.2.2.1
    rw [← setLIntegral_map_ae hS₁ hkm' hY]
    refine setLIntegral_congr_fun_ae hS₁ ?_
    filter_upwards [hκZae] with y hy _
    rw [hy]
    change K_Y y (univ ×ˢ S₂) = (K_Y y).map Prod.snd S₂
    rw [Measure.map_apply measurable_snd hS₂]
    congr 1; ext ⟨x, z⟩; simp
  refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hRm, hRp, fun A B hA hB => ?_⟩
  have hrect : ∀ (A₁ : Set Y) (A₂ : Set Z), MeasurableSet A₁ → MeasurableSet A₂ →
      J {p : X × (Y × Z) | p.2 ∈ A₁ ×ˢ A₂ ∧ p.1 ∈ B} =
      ∫⁻ p in Prod.snd ⁻¹' (A₁ ×ˢ A₂), R p.2 B ∂J := by
    intro A₁ A₂ hA₁ hA₂
    have hset : {p : X × (Y × Z) | p.2 ∈ A₁ ×ˢ A₂ ∧ p.1 ∈ B} =
        {p : X × (Y × Z) | pY p ∈ A₁ ∧ (p.1, p.2.2) ∈ B ×ˢ A₂} := by
      ext ⟨x, y, z⟩; simp [pY, mem_prod]; tauto
    rw [hset, hKY.2.2.2.2 A₁ (B ×ˢ A₂) hA₁ (hB.prod hA₂)]
    have hkm1 : AEMeasurable (fun y => K_Y y (B ×ˢ A₂)) (J.map pY) :=
      (Measure.measurable_coe (hB.prod hA₂)).comp_aemeasurable hKY.2.2.1
    rw [← setLIntegral_map_ae hA₁ hkm1 hY]
    have hstep1 : ∫⁻ y in A₁, K_Y y (B ×ˢ A₂) ∂J.map pY =
        ∫⁻ y in A₁, ∫⁻ q in Prod.snd ⁻¹' A₂, R (y, q.2) B ∂K_Y y ∂J.map pY := by
      refine setLIntegral_congr_fun_ae hA₁ ?_
      filter_upwards [hfib] with y hy _
      have heq : B ×ˢ A₂ = {q : X × Z | q.2 ∈ A₂ ∧ q.1 ∈ B} := by
        ext ⟨x, z⟩; simp [mem_prod, and_comm]
      rw [heq, hy.2.2.2.2 A₂ B hA₂ hB]
    rw [hstep1]
    let R₀ : Y × Z → Measure X := hRm.mk R
    have hR₀m : Measurable R₀ := hRm.measurable_mk
    have hR₀ae : R =ᵐ[J.map Prod.snd] R₀ := hRm.ae_eq_mk
    have hR₀_f : Measurable (fun yz : Y × Z => R₀ yz B) := (Measure.measurable_coe hB).comp hR₀m
    have hdis_f : ∀ (f : Y × Z → ℝ≥0∞), Measurable f →
        ∫⁻ p in Prod.snd ⁻¹' (A₁ ×ˢ A₂), f p.2 ∂J =
        ∫⁻ y in A₁, ∫⁻ q in Prod.snd ⁻¹' A₂, f (y, q.2) ∂K_Y y ∂J.map pY := by
      intro f hf
      rw [← setLIntegral_map_ae (hA₁.prod hA₂) hf.aemeasurable measurable_snd, hprod_eq,
        ← lintegral_indicator (hA₁.prod hA₂),
        Measure.lintegral_compProd (hf.indicator (hA₁.prod hA₂)),
        ← lintegral_indicator hA₁]
      refine lintegral_congr_ae ?_
      filter_upwards [hκZae] with y hy
      by_cases hyA : y ∈ A₁
      · rw [indicator_of_mem hyA, hy]
        have h1 : (fun z => (A₁ ×ˢ A₂).indicator f (y, z)) = A₂.indicator (fun z => f (y, z)) := by
          funext z; by_cases hz : z ∈ A₂ <;> simp [hyA, hz]
        rw [h1, lintegral_indicator hA₂]
        exact setLIntegral_map_ae hA₂ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable measurable_snd
      · rw [indicator_of_notMem hyA]
        have h0 : (fun z => (A₁ ×ˢ A₂).indicator f (y, z)) = fun _ => 0 := by
          funext z; simp [hyA]
        rw [h0, lintegral_zero]
    have hR_eq_R0 : ∫⁻ p in Prod.snd ⁻¹' (A₁ ×ˢ A₂), R p.2 B ∂J =
        ∫⁻ p in Prod.snd ⁻¹' (A₁ ×ˢ A₂), R₀ p.2 B ∂J := by
      refine setLIntegral_congr_fun_ae (measurable_snd (hA₁.prod hA₂)) ?_
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hR₀ae] with p hp _
      rw [hp]
    rw [hR_eq_R0, hdis_f (fun yz => R₀ yz B) hR₀_f]
    have hfib_eq : ∀ᵐ y ∂J.map pY,
        ∀ᵐ q ∂K_Y y, R (y, q.2) B = R₀ (y, q.2) B := by
      obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hR₀ae)
      rw [hprod_eq, Measure.compProd_apply hNm] at hN0
      have h0' := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hNm)).1 hN0
      filter_upwards [h0', hκZae] with y hy0 hy
      rw [hy] at hy0
      change (K_Y y).map Prod.snd (Prod.mk y ⁻¹' N) = 0 at hy0
      rw [Measure.map_apply measurable_snd (measurable_prodMk_left hNm)] at hy0
      have hnotN : ∀ᵐ q ∂K_Y y, (y, q.2) ∉ N := measure_eq_zero_iff_ae_notMem.1 hy0
      filter_upwards [hnotN] with q hq
      have heq : R (y, q.2) = R₀ (y, q.2) := by
        by_contra hne; exact hq (hNsub hne)
      rw [heq]
    refine setLIntegral_congr_fun_ae hA₁ ?_
    filter_upwards [hfib_eq] with y hy _
    exact setLIntegral_congr_fun_ae (measurable_snd hA₂) (hy.mono fun q hq _ => hq)
  let μ₁ : Measure (Y × Z) := (J.restrict (Prod.fst ⁻¹' B)).map Prod.snd
  let μ₂ : Measure (Y × Z) := (J.map Prod.snd).withDensity (fun yz => R yz B)
  haveI : IsFiniteMeasure μ₁ := by
    haveI : IsFiniteMeasure (J.restrict (Prod.fst ⁻¹' B)) := inferInstance
    exact Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    unfold μ₂
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ yz, R yz B ∂J.map Prod.snd ≤ ∫⁻ _yz, (1 : ℝ≥0∞) ∂J.map Prod.snd := by
      refine lintegral_mono_ae ?_
      filter_upwards [hRp] with yz hyz
      haveI := hyz
      exact prob_le_one
    refine hle.trans_lt ?_
    rw [lintegral_const, one_mul, Measure.map_apply measurable_snd MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
    exact ENNReal.one_lt_top
  have heq_μ : μ₁ = μ₂ := by
    refine Measure.ext_prod fun {A₁ A₂} hA₁ hA₂ => ?_
    unfold μ₁ μ₂
    rw [Measure.map_apply measurable_snd (hA₁.prod hA₂),
      Measure.restrict_apply (measurable_snd (hA₁.prod hA₂)),
      withDensity_apply _ (hA₁.prod hA₂)]
    have hfm : AEMeasurable (fun yz => R yz B) (J.map Prod.snd) :=
      (Measure.measurable_coe hB).comp_aemeasurable hRm
    rw [setLIntegral_map_ae (hA₁.prod hA₂) hfm measurable_snd]
    exact hrect A₁ A₂ hA₁ hA₂
  have hA_eq : μ₁ A = μ₂ A := congrArg (fun ν => ν A) heq_μ
  unfold μ₁ μ₂ at hA_eq
  rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA),
    withDensity_apply _ hA] at hA_eq
  have hfm : AEMeasurable (fun yz => R yz B) (J.map Prod.snd) :=
    (Measure.measurable_coe hB).comp_aemeasurable hRm
  rw [setLIntegral_map_ae hA hfm measurable_snd] at hA_eq
  exact hA_eq

/-! ### Splitting a conditionally independent product kernel on `X × (Y × Z)` -/

theorem given_prod_split {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {J : Measure (X × (Y × Z))} [IsProbabilityMeasure J]
    {K₁ : X → Measure Y} {K₂ : X → Measure Z}
    (hK₁m : AEMeasurable K₁ (J.map Prod.fst))
    (hK₁p : ∀ᵐ x ∂J.map Prod.fst, IsProbabilityMeasure (K₁ x))
    (hK₂m : AEMeasurable K₂ (J.map Prod.fst))
    (hK₂p : ∀ᵐ x ∂J.map Prod.fst, IsProbabilityMeasure (K₂ x))
    (hG : Given J Prod.fst Prod.snd (fun x => (K₁ x).prod (K₂ x))) :
    Given J Prod.fst (Prod.fst ∘ Prod.snd) K₁ ∧
    Given J (fun p => (p.1, p.2.1)) (Prod.snd ∘ Prod.snd) (fun q => K₂ q.1) := by
  let pY : X × (Y × Z) → Y := Prod.fst ∘ Prod.snd
  have hY : Measurable pY := measurable_fst.comp measurable_snd
  let pZ : X × (Y × Z) → Z := Prod.snd ∘ Prod.snd
  have hZ : Measurable pZ := measurable_snd.comp measurable_snd
  let pXY : X × (Y × Z) → X × Y := fun p => (p.1, p.2.1)
  have hXY : Measurable pXY := measurable_fst.prodMk hY
  constructor
  · refine ⟨measurable_fst.aemeasurable, hY.aemeasurable, hK₁m, hK₁p, fun A B hA hB => ?_⟩
    have h1 : {ω : X × (Y × Z) | ω.1 ∈ A ∧ (Prod.fst ∘ Prod.snd) ω ∈ B} =
        {ω : X × (Y × Z) | ω.1 ∈ A ∧ ω.2 ∈ B ×ˢ univ} := by
      ext ⟨x, y, z⟩; simp
    rw [h1, hG.2.2.2.2 A (B ×ˢ univ) hA (hB.prod MeasurableSet.univ)]
    refine setLIntegral_congr_fun_ae (measurable_fst hA) ?_
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hK₂p] with p hp _
    haveI := hp
    rw [Measure.prod_prod, measure_univ, mul_one]
  · have hmap_fst : (J.map pXY).map Prod.fst = J.map Prod.fst := by
      rw [Measure.map_map measurable_fst hXY]; rfl
    have hK₂m' : AEMeasurable (fun q : X × Y => K₂ q.1) (J.map pXY) :=
      (hmap_fst ▸ hK₂m).comp_measurable measurable_fst
    have hK₂p' : ∀ᵐ q ∂J.map pXY, IsProbabilityMeasure (K₂ q.1) := by
      have h' : ∀ᵐ p ∂J, IsProbabilityMeasure (K₂ p.1) :=
        ae_of_ae_map measurable_fst.aemeasurable hK₂p
      -- Transfer via `hK₂m'.mk`
      let κ₀ := hK₂m'.mk (fun q : X × Y => K₂ q.1)
      have hκ₀ae : (fun q : X × Y => K₂ q.1) =ᵐ[J.map pXY] κ₀ := hK₂m'.ae_eq_mk
      have hκ₀u : ∀ᵐ q ∂J.map pXY, κ₀ q univ = 1 := by
        refine (ae_map_iff hXY.aemeasurable
          (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hK₂m'.measurable_mk)
            measurable_const)).2 ?_
        filter_upwards [h', ae_of_ae_map hXY.aemeasurable hκ₀ae] with p hp hpe
        change (κ₀ (pXY p)) univ = 1
        rw [← hpe]; exact hp.measure_univ
      filter_upwards [hκ₀u, hκ₀ae] with q hqu hqe
      exact ⟨hqe.symm ▸ hqu⟩
    refine ⟨hXY.aemeasurable, hZ.aemeasurable, hK₂m', hK₂p', fun A B hA hB => ?_⟩
    -- Prove for rectangles `A = A₁ ×ˢ A₂`, then extend by `Measure.ext_prod`!
    let μ₁ : Measure (X × Y) := (J.restrict (pZ ⁻¹' B)).map pXY
    let μ₂ : Measure (X × Y) := (J.map pXY).withDensity (fun q => K₂ q.1 B)
    haveI : IsFiniteMeasure μ₁ := by
      haveI : IsFiniteMeasure (J.restrict (pZ ⁻¹' B)) := inferInstance
      exact Measure.isFiniteMeasure_map _ _
    haveI : IsFiniteMeasure μ₂ := by
      refine ⟨?_⟩
      unfold μ₂
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hle : ∫⁻ q, K₂ q.1 B ∂J.map pXY ≤ ∫⁻ _q, (1 : ℝ≥0∞) ∂J.map pXY := by
        refine lintegral_mono_ae ?_
        filter_upwards [hK₂p'] with q hq; haveI := hq; exact prob_le_one
      refine hle.trans_lt ?_
      rw [lintegral_const, one_mul, Measure.map_apply hXY MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
      exact ENNReal.one_lt_top
    have heq_μ : μ₁ = μ₂ := by
      refine Measure.ext_prod fun {A₁ A₂} hA₁ hA₂ => ?_
      unfold μ₁ μ₂
      rw [Measure.map_apply hXY (hA₁.prod hA₂), Measure.restrict_apply (hXY (hA₁.prod hA₂)),
        withDensity_apply _ (hA₁.prod hA₂)]
      have hfm : AEMeasurable (fun q : X × Y => K₂ q.1 B) (J.map pXY) :=
        (Measure.measurable_coe hB).comp_aemeasurable hK₂m'
      rw [setLIntegral_map_ae (hA₁.prod hA₂) hfm hXY]
      -- LHS = `J {p | p.1 ∈ A₁ ∧ p.2 ∈ A₂ ×ˢ B} = ∫⁻ p in A₁, K₁ p.1 A₂ * K₂ p.1 B ∂J`
      have hL : J (pXY ⁻¹' (A₁ ×ˢ A₂) ∩ pZ ⁻¹' B) =
          ∫⁻ p in Prod.fst ⁻¹' A₁, K₁ p.1 A₂ * K₂ p.1 B ∂J := by
        have hset : pXY ⁻¹' (A₁ ×ˢ A₂) ∩ pZ ⁻¹' B =
            {p : X × (Y × Z) | p.1 ∈ A₁ ∧ p.2 ∈ A₂ ×ˢ B} := by
          ext ⟨x, y, z⟩; simp [pXY, pZ]; tauto
        rw [hset, hG.2.2.2.2 A₁ (A₂ ×ˢ B) hA₁ (hA₂.prod hB)]
        refine setLIntegral_congr_fun_ae (measurable_fst hA₁) ?_
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hK₁p,
          ae_of_ae_map measurable_fst.aemeasurable hK₂p] with p h1 h2 _
        haveI := h1; haveI := h2
        rw [Measure.prod_prod]
      -- RHS = `∫⁻ p in pXY ⁻¹' (A₁ ×ˢ A₂), K₂ p.1 B ∂J = ∫⁻ x in A₁, K₁ x A₂ * K₂ x B ∂J.map Prod.fst`
      have hR : ∫⁻ p in pXY ⁻¹' (A₁ ×ˢ A₂), K₂ p.1 B ∂J =
          ∫⁻ p in Prod.fst ⁻¹' A₁, K₁ p.1 A₂ * K₂ p.1 B ∂J := by
        have h1 : pXY ⁻¹' (A₁ ×ˢ A₂) = {p : X × (Y × Z) | p.1 ∈ A₁ ∧ p.2 ∈ A₂ ×ˢ univ} := by
          ext ⟨x, y, z⟩; simp [pXY]
        -- Disintegrate `J.map pXY` via `K₁`: for measurable `g : X → ℝ≥0∞`,
        -- `∫⁻ p in pXY ⁻¹' (A₁ ×ˢ A₂), g p.1 ∂J = ∫⁻ p in Prod.fst ⁻¹' A₁, K₁ p.1 A₂ * g p.1 ∂J`
        have hdis : ∀ (g : X → ℝ≥0∞), Measurable g →
            ∫⁻ p in pXY ⁻¹' (A₁ ×ˢ A₂), g p.1 ∂J =
            ∫⁻ p in Prod.fst ⁻¹' A₁, K₁ p.1 A₂ * g p.1 ∂J := by
          intro g hg
          -- Build `μ_g` on `X`: `(J.restrict (pY ⁻¹' A₂)).map Prod.fst = (J.map Prod.fst).withDensity (fun x => K₁ x A₂)`!
          have hmeas_eq : (J.restrict (pY ⁻¹' A₂)).map Prod.fst =
              (J.map Prod.fst).withDensity (fun x => K₁ x A₂) := by
            ext S hS
            rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS),
              withDensity_apply _ hS]
            have hset' : Prod.fst ⁻¹' S ∩ pY ⁻¹' A₂ =
                {p : X × (Y × Z) | p.1 ∈ S ∧ p.2 ∈ A₂ ×ˢ univ} := by
              ext ⟨x, y, z⟩; simp [pY]
            rw [hset', hG.2.2.2.2 S (A₂ ×ˢ univ) hS (hA₂.prod MeasurableSet.univ)]
            have hfm1 : AEMeasurable (fun x => K₁ x A₂) (J.map Prod.fst) :=
              (Measure.measurable_coe hA₂).comp_aemeasurable hK₁m
            rw [setLIntegral_map_ae hS hfm1 measurable_fst]
            refine setLIntegral_congr_fun_ae (measurable_fst hS) ?_
            filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hK₂p] with p hp _
            haveI := hp
            rw [Measure.prod_prod, measure_univ, mul_one]
          have hL1 : ∫⁻ p in pXY ⁻¹' (A₁ ×ˢ A₂), g p.1 ∂J =
              ∫⁻ x in A₁, g x ∂((J.restrict (pY ⁻¹' A₂)).map Prod.fst) := by
            rw [setLIntegral_map_ae hA₁ hg.aemeasurable measurable_fst,
              Measure.restrict_restrict (measurable_fst hA₁)]
            congr 1
          rw [hL1, hmeas_eq, restrict_withDensity hA₁,
            lintegral_withDensity_eq_lintegral_mul₀ (f := fun x => K₁ x A₂)
              ((Measure.measurable_coe hA₂).comp_aemeasurable hK₁m).restrict hg.aemeasurable.restrict]
          have hfm_mul : AEMeasurable (fun x => K₁ x A₂ * g x) (J.map Prod.fst) :=
            ((Measure.measurable_coe hA₂).comp_aemeasurable hK₁m).mul hg.aemeasurable
          exact setLIntegral_map_ae hA₁ hfm_mul measurable_fst
        let g₀ : X → ℝ≥0∞ := ((Measure.measurable_coe hB).comp_aemeasurable hK₂m).mk (fun x => K₂ x B)
        have hg₀m : Measurable g₀ := ((Measure.measurable_coe hB).comp_aemeasurable hK₂m).measurable_mk
        have hg₀ae : (fun x => K₂ x B) =ᵐ[J.map Prod.fst] g₀ :=
          ((Measure.measurable_coe hB).comp_aemeasurable hK₂m).ae_eq_mk
        have hcon1 : ∫⁻ p in pXY ⁻¹' (A₁ ×ˢ A₂), K₂ p.1 B ∂J =
            ∫⁻ p in pXY ⁻¹' (A₁ ×ˢ A₂), g₀ p.1 ∂J :=
          setLIntegral_congr_fun_ae (hXY (hA₁.prod hA₂))
            ((ae_of_ae_map measurable_fst.aemeasurable hg₀ae).mono fun _ h _ => h)
        have hcon2 : ∫⁻ p in Prod.fst ⁻¹' A₁, K₁ p.1 A₂ * g₀ p.1 ∂J =
            ∫⁻ p in Prod.fst ⁻¹' A₁, K₁ p.1 A₂ * K₂ p.1 B ∂J :=
          setLIntegral_congr_fun_ae (measurable_fst hA₁)
            ((ae_of_ae_map measurable_fst.aemeasurable hg₀ae).mono fun _ h _ => by dsimp only at h; rw [h])
        rw [hcon1, hdis g₀ hg₀m, hcon2]
      rw [hL, hR]
    have hA_eq : μ₁ A = μ₂ A := congrArg (fun ν => ν A) heq_μ
    unfold μ₁ μ₂ at hA_eq
    rw [Measure.map_apply hXY hA, Measure.restrict_apply (hXY hA), withDensity_apply _ hA] at hA_eq
    have hfm : AEMeasurable (fun q : X × Y => K₂ q.1 B) (J.map pXY) :=
      (Measure.measurable_coe hB).comp_aemeasurable hK₂m'
    rw [setLIntegral_map_ae hA hfm hXY] at hA_eq
    exact hA_eq

end IGBlueprint.Lib.N7_4
