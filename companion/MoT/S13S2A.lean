import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# 13.S2, part A: general facts on laws

* `law_pad`: a conditional law with independent extra randomness.
* `merge_law`: an i.i.d. family on a subset of `ℕ`, filled up by an independent i.i.d. sequence, is an i.i.d. sequence.
* `regroup`: independent pairs (point, sequence) are independent points and one sequence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal Classical

namespace MoT.S13S2

section Laws

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω}

theorem law_comp {F : Ω → X} {μ : Measure X} (h : HasLawOn P F μ) {g : X → Y} (hg : Measurable g) :
    HasLawOn P (fun ω => g (F ω)) (μ.map g) :=
  ⟨hg.comp_aemeasurable h.1, by rw [← h.2, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h.1]; rfl⟩

theorem law_congr {F G : Ω → X} {μ : Measure X} (h : HasLawOn P F μ) (hG : ∀ᵐ ω ∂P, G ω = F ω) : HasLawOn P G μ :=
  ⟨h.1.congr (hG.mono fun _ e => e.symm), by rw [← h.2]; exact Measure.map_congr hG⟩

theorem law_snd {F : Ω → X × Y} {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [SFinite ν] (h : HasLawOn P F (μ.prod ν)) :
    HasLawOn P (fun ω => (F ω).2) ν := by
  have := law_comp h measurable_snd
  rwa [Measure.map_snd_prod, measure_univ, one_smul] at this

/-- A law on the image of the space. -/
theorem law_map {g : Ω → X} (hg : Measurable g) {F : X → Y} {μ : Measure Y} (h : HasLawOn (P.map g) F μ) :
    HasLawOn P (fun ω => F (g ω)) μ :=
  ⟨h.1.comp_measurable hg, by rw [← h.2, AEMeasurable.map_map_of_aemeasurable h.1 hg.aemeasurable]; rfl⟩

theorem prod_map_snd {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {g : Y → Z} (hg : Measurable g) :
    (μ.prod ν).map (fun p => (p.1, g p.2)) = μ.prod (ν.map g) := by
  have := Measure.map_prod_map μ ν (f := id) measurable_id hg
  rw [Measure.map_id] at this
  exact this.symm

/-- **Extra randomness is forgotten**: a law on `Ω × Y`, of a function of the first coordinate. The function is then a.e. measurable. -/
theorem law_drop {ν : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {F : Ω → X} {μ : Measure X}
    (h : HasLawOn (P.prod ν) (fun p => F p.1) μ) : HasLawOn P F μ := by
  obtain ⟨G, hG, he⟩ := h.1
  have h1 : ∀ᵐ y ∂ν, ∀ᵐ ω ∂P, F ω = G (ω, y) := by
    have h2 : ∀ᵐ p ∂ν.prod P, F p.2 = G (p.2, p.1) := by
      have h3 := he
      rw [← Measure.prod_swap] at h3
      exact ae_of_ae_map measurable_swap.aemeasurable h3
    exact Measure.ae_ae_of_ae_prod h2
  obtain ⟨y, hy⟩ := h1.exists
  have hF : AEMeasurable F P := ⟨fun ω => G (ω, y), hG.comp (measurable_id.prodMk measurable_const), hy⟩
  refine ⟨hF, ?_⟩
  have e : (P.prod ν).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hF' : AEMeasurable F ((P.prod ν).map Prod.fst) := by rwa [e]
  rw [← h.2]
  conv_lhs => rw [← e]
  rw [AEMeasurable.map_map_of_aemeasurable hF' measurable_fst.aemeasurable]
  rfl

/-- A conditional law `κ` with independent extra randomness `ξ`. -/
theorem law_pad {U E : Type} [MeasurableSpace U] [MeasurableSpace E] [IsProbabilityMeasure P] {F : Ω → Z} {G : Ω → U} (hF : Measurable F)
    (hG : Measurable G) {κ : Kernel Z U} [IsMarkovKernel κ] (h : P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ κ) {ξ : Measure E}
    [IsProbabilityMeasure ξ] {Ψ : Z × U × E → X} (hΨ : Measurable Ψ) {ν : Measure X} [IsProbabilityMeasure ν]
    (hK : ∀ᵐ z ∂P.map F, ((κ z).prod ξ).map (fun q => Ψ (z, q)) = ν) :
    (P.prod ξ).map (fun p => (F p.1, Ψ (F p.1, G p.1, p.2))) = (P.map F).prod ν := by
  have hP : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hm : Measurable fun p : Ω × E => (F p.1, Ψ (F p.1, G p.1, p.2)) :=
    (hF.comp measurable_fst).prodMk (hΨ.comp ((hF.comp measurable_fst).prodMk ((hG.comp measurable_fst).prodMk measurable_snd)))
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  have hS : MeasurableSet {q : (Z × U) × E | q.1.1 ∈ A ∧ Ψ (q.1.1, q.1.2, q.2) ∈ B} :=
    ((measurable_fst.comp measurable_fst) hA).inter ((hΨ.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) hB)
  rw [Measure.map_apply hm (hA.prod hB), Measure.prod_apply (hm (hA.prod hB))]
  have h1 : ∀ ω, ξ (Prod.mk ω ⁻¹' ((fun p : Ω × E => (F p.1, Ψ (F p.1, G p.1, p.2))) ⁻¹' A ×ˢ B)) =
      (fun w : Z × U => ξ (Prod.mk w ⁻¹' {q : (Z × U) × E | q.1.1 ∈ A ∧ Ψ (q.1.1, q.1.2, q.2) ∈ B})) (F ω, G ω) := fun ω => rfl
  simp_rw [h1]
  have hm2 := measurable_measure_prodMk_left (ν := ξ) hS
  rw [← lintegral_map hm2 (hF.prodMk hG), h, Measure.lintegral_compProd hm2]
  have h2 : ∀ᵐ z ∂P.map F, (∫⁻ u, ξ (Prod.mk (z, u) ⁻¹' {q : (Z × U) × E | q.1.1 ∈ A ∧ Ψ (q.1.1, q.1.2, q.2) ∈ B}) ∂κ z) =
      A.indicator (fun _ => ν B) z := by
    filter_upwards [hK] with z hz
    have hz' : Measurable fun q : U × E => Ψ (z, q) := hΨ.comp (measurable_const.prodMk measurable_id)
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA, ← hz, Measure.map_apply hz' hB, Measure.prod_apply (hz' hB)]
      refine lintegral_congr fun u => ?_
      congr 1
      ext e; simp [hzA]
    · rw [indicator_of_notMem hzA]
      simp [hzA]
  rw [lintegral_congr_ae h2, lintegral_indicator_const hA, mul_comm]

/-- An i.i.d. family on `K`, filled up by an independent i.i.d. sequence. -/
theorem merge_law {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν] (K : Set ℕ) {b : ℕ → Ω → Y}
    (hb : ∀ k, Measurable (b k)) (h : μ.map (fun u (k : K) => b k u) = Measure.infinitePi fun _ : K => ν) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => ν)).map (fun p k => if k ∈ K then b k p.1 else p.2 k) = Measure.infinitePi fun _ : ℕ => ν := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable fun (p : Ω × (ℕ → Y)) k => if k ∈ K then b k p.1 else p.2 k := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k ∈ K
    · simp only [hk, ite_true]; exact (hb k).comp measurable_fst
    · simp only [hk, ite_false]; exact (measurable_pi_apply k).comp measurable_snd
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ => ht _)]
  have e : (fun (p : Ω × (ℕ → Y)) k => if k ∈ K then b k p.1 else p.2 k) ⁻¹' (s : Set ℕ).pi t =
      ((fun u (k : K) => b k u) ⁻¹' (((s.subtype (· ∈ K) : Finset K) : Set K).pi fun k => t k)) ×ˢ
        (((s.filter (· ∉ K) : Finset ℕ) : Set ℕ).pi t) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_subtype, Finset.mem_filter, Subtype.forall]
    constructor
    · intro H
      exact ⟨fun k hk hs => by simpa [hk] using H k hs, fun k hk => by simpa [hk.2] using H k hk.1⟩
    · rintro ⟨H1, H2⟩ k hs
      by_cases hk : k ∈ K
      · simpa [hk] using H1 k hk hs
      · simpa [hk] using H2 k ⟨hs, hk⟩
  have hb' : Measurable fun u (k : K) => b k u := measurable_pi_iff.2 fun k => hb k
  rw [e, Measure.prod_prod, ← Measure.map_apply hb' (.pi (Finset.countable_toSet _) fun _ _ => ht _), h,
    Measure.infinitePi_pi _ (fun _ _ => ht _), Measure.infinitePi_pi _ (fun _ _ => ht _),
    Finset.prod_subtype_eq_prod_filter (fun k => ν (t k)), Finset.prod_filter_mul_prod_filter_not]

/-- Independent pairs: the first coordinates and the second ones. -/
theorem unzip_law {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ => μ.prod ν).map (fun b => (fun i => (b i).1, fun i => (b i).2)) =
      (Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν) := by
  have hz : Measurable fun (p : (ℕ → X) × (ℕ → Y)) i => (p.1 i, p.2 i) := by fun_prop
  have key : ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν)).map (fun p i => (p.1 i, p.2 i)) =
      Measure.infinitePi fun _ : ℕ => μ.prod ν := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply hz (.pi s.countable_toSet fun _ _ => ht _)]
    have hS : MeasurableSet {p : (s → X) × (s → Y) | ∀ i : s, (p.1 i, p.2 i) ∈ t i} :=
      measurableSet_setOfPred.2 (Measurable.forall fun i => (measurableSet_setOfPred.1 (ht i)).comp (by fun_prop))
    have e : (fun (p : (ℕ → X) × (ℕ → Y)) i => (p.1 i, p.2 i)) ⁻¹' (s : Set ℕ).pi t =
        (Prod.map s.restrict s.restrict) ⁻¹' {p : (s → X) × (s → Y) | ∀ i : s, (p.1 i, p.2 i) ∈ t i} := by
      ext p; simp [Set.mem_pi]
    have hr : Measurable (Prod.map s.restrict s.restrict : (ℕ → X) × (ℕ → Y) → (s → X) × (s → Y)) :=
      (Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s)
    rw [e, ← Measure.map_apply hr hS, ← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
      Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict,
      ← (measurePreserving_arrowProdEquivProdArrow X Y s (fun _ => μ) fun _ => ν).map_eq,
      Measure.map_apply (MeasurableEquiv.measurable _) hS]
    have e2 : (MeasurableEquiv.arrowProdEquivProdArrow X Y s) ⁻¹' {p : (s → X) × (s → Y) | ∀ i : s, (p.1 i, p.2 i) ∈ t i} =
        Set.pi univ fun i : s => t i := by
      ext p; simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    rw [e2, Measure.pi_pi, Finset.prod_coe_sort s fun i => (μ.prod ν) (t i)]
  rw [← key, Measure.map_map (by fun_prop) hz]
  exact Measure.map_id

/-- Independent sequences are one sequence. -/
theorem flat_law {ν : Measure Y} [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν).map (fun y m => y (Nat.unpair m).1 (Nat.unpair m).2) =
      Measure.infinitePi fun _ : ℕ => ν := by
  have h1 := Measure.infinitePi_map_curry_symm (fun _ _ : ℕ => ν)
  have h2 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ => ν) (f := Nat.unpair) (Nat.pairEquiv.symm.injective)
  rw [← h1, Measure.map_map (measurable_pi_iff.2 fun i => measurable_pi_apply _) (MeasurableEquiv.measurable _)] at h2
  exact h2

/-- Independent pairs (point, sequence): the points, and all sequences as one. -/
theorem regroup {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ => μ.prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (fun b => (fun i => (b i).1, fun m => (b (Nat.unpair m).1).2 (Nat.unpair m).2)) =
      (Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν) := by
  have hf : Measurable fun (y : ℕ → ℕ → Y) m => y (Nat.unpair m).1 (Nat.unpair m).2 :=
    measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have h1 := unzip_law (μ := μ) (ν := Measure.infinitePi fun _ : ℕ => ν)
  have h2 : (Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν) = _ :=
    (congrArg _ (flat_law (ν := ν)).symm).trans (prod_map_snd hf).symm
  have h3 : Measurable fun p : (ℕ → X) × (ℕ → ℕ → Y) => (p.1, fun m => p.2 (Nat.unpair m).1 (Nat.unpair m).2) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  rw [h2, ← h1, Measure.map_map h3 (by fun_prop)]
  rfl

end Laws

end MoT.S13S2
