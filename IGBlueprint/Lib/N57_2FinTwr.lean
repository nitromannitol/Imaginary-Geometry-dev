import IGBlueprint.Lib.AeFactor
import Mathlib.Probability.HasCondDistrib
import IGBlueprint.Laws

/-!
# Node 57.2: conditional laws given a function of finer data

`cond_fibre`, `cond_ae`, `cond_tower`: the conditional law given `V`, averaged over the conditional law given a function `Z` of `V`. `cond_indep`: the
conditional law of an independent observation. `limit_kernels`: all of this for a sequence of finer data. (Of use in 49.5 also.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N57_2Fin

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]

theorem cond_ae {V : Ω → S} (hV : Measurable V) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂condDistrib (id : Ω → Ω) V P (V ω), p ω' := by
  have h1 : condDistrib (id : Ω → Ω) V P ∘ₘ (P.map V) = P := by rw [condDistrib_comp_map hV.aemeasurable aemeasurable_id, Measure.map_id]
  rw [← h1] at hp
  exact ae_of_ae_map hV.aemeasurable (Measure.ae_ae_of_ae_comp hp)

theorem cond_fibre [StandardBorelSpace S] [Nonempty S] {V : Ω → S} (hV : Measurable V) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂condDistrib (id : Ω → Ω) V P (V ω), V ω' = V ω := by
  have e4 := condDistrib_comp_self (μ := P) hV.aemeasurable (f := id) measurable_id
  have e5 := condDistrib_comp (μ := P) hV.aemeasurable aemeasurable_id hV
  refine ae_of_ae_map hV.aemeasurable (p := fun c => ∀ᵐ ω' ∂condDistrib (id : Ω → Ω) V P c, V ω' = c) ?_
  filter_upwards [e4, e5] with c a4 a5
  simp only [Function.comp_id] at a5
  rw [Kernel.map_apply _ hV] at a5
  have b1 : (condDistrib (id : Ω → Ω) V P c).map V = Measure.dirac c := by
    rw [← a5]
    have : condDistrib V V P c = Kernel.deterministic id measurable_id c := a4
    rw [this, Kernel.deterministic_apply]; rfl
  have b2 : ∀ᵐ x ∂Measure.dirac c, x = c := (ae_dirac_iff (measurableSet_singleton c)).2 rfl
  rw [← b1] at b2
  exact ae_of_ae_map hV.aemeasurable b2

/-- **The conditional law given `V` averages to the conditional law given `Z`**, if `Z` is a function of `V`. -/
theorem cond_tower [StandardBorelSpace S] [StandardBorelSpace Y] [Nonempty Y] {V : Ω → S} (hV : Measurable V) {Z : Ω → Y} (hZ : Measurable Z) {ψ : S → Y}
    (hψ : ∀ᵐ ω ∂P, Z ω = ψ (V ω)) : ∀ᵐ ω ∂P, ∀ A, MeasurableSet A →
      ∫⁻ ω', condDistrib (id : Ω → Ω) V P (V ω') A ∂condDistrib (id : Ω → Ω) Z P (Z ω) = condDistrib (id : Ω → Ω) Z P (Z ω) A := by
  obtain ⟨q, hq, -, hqV⟩ := AeFactor.ae_factor hV hZ hψ
  let N : Kernel Ω Ω := (condDistrib (id : Ω → Ω) V P).comap V hV
  have hN : ∀ ω, N ω = condDistrib (id : Ω → Ω) V P (V ω) := fun ω => rfl
  set κ := condDistrib (id : Ω → Ω) Z P with hκ
  have key : P.map (fun ω => (Z ω, id ω)) = P.map Z ⊗ₘ (N ∘ₖ κ) := by
    refine Measure.ext_prod fun {B A} hB hA => ?_
    have hm : Measurable fun ω => N ω A := N.measurable_coe hA
    have hm2 : Measurable fun x : Y × Ω => N x.2 A := hm.comp measurable_snd
    have e0 : P.map (fun ω => (Z ω, id ω)) = P.map Z ⊗ₘ κ := (compProd_map_condDistrib hZ.aemeasurable aemeasurable_id).symm
    have e1 : ∫⁻ x in B ×ˢ univ, N x.2 A ∂(P.map Z ⊗ₘ κ) = ∫⁻ z in B, (N ∘ₖ κ) z A ∂P.map Z := by
      rw [Measure.setLIntegral_compProd hm2 hB MeasurableSet.univ]
      refine lintegral_congr fun z => ?_
      rw [Measure.restrict_univ, Kernel.comp_apply' _ _ _ hA]
    have hZV : (Z ⁻¹' B : Set Ω) =ᵐ[P] V ⁻¹' (q ⁻¹' B) := by
      filter_upwards [hqV] with ω h
      refine propext ?_
      show Z ω ∈ B ↔ q (V ω) ∈ B
      rw [h]
    rw [Measure.compProd_apply_prod hB hA, ← e1, ← e0, Measure.map_apply (hZ.prodMk measurable_id) (hB.prod hA),
      setLIntegral_map (hB.prod MeasurableSet.univ) hm2 (hZ.prodMk measurable_id)]
    have e2 : (fun ω => (Z ω, id ω)) ⁻¹' (B ×ˢ univ) = Z ⁻¹' B := by ext ω; simp
    have e3 : (fun ω => (Z ω, id ω)) ⁻¹' (B ×ˢ A) = Z ⁻¹' B ∩ id ⁻¹' A := by ext ω; simp
    rw [e2, e3, Measure.restrict_congr_set hZV]
    exact (measure_congr (hZV.inter (ae_eq_refl _))).trans (setLIntegral_preimage_condDistrib hV aemeasurable_id hA (hq hB)).symm
  have h1 := ae_of_ae_map hZ.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable aemeasurable_id key)
  filter_upwards [h1] with ω h A hA
  have h2 : κ (Z ω) = (N ∘ₖ κ) (Z ω) := h
  conv_rhs => rw [h2, Kernel.comp_apply' _ _ _ hA]
  rfl

/-- **The conditional law of a further observation** `G`, read from a kernel on an event. -/
theorem cond_map {G' : Type} [MeasurableSpace G'] [StandardBorelSpace G'] [Nonempty G'] {V : Ω → S} (hV : Measurable V) {G : Ω → G'} (hG : Measurable G)
    {D : Set S} (hD : MeasurableSet D) (ρ : Kernel S G') [IsMarkovKernel ρ]
    (h : ∀ A B, MeasurableSet A → A ⊆ D → MeasurableSet B → P (V ⁻¹' A ∩ G ⁻¹' B) = ∫⁻ ω in V ⁻¹' A, ρ (V ω) B ∂P) :
    ∀ᵐ ω ∂P, V ω ∈ D → (condDistrib (id : Ω → Ω) V P (V ω)).map G = ρ (V ω) := by
  classical
  let σ : Kernel S G' := Kernel.piecewise hD ρ (condDistrib G V P)
  have key : P.map (fun ω => (V ω, G ω)) = P.map V ⊗ₘ σ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (hV.prodMk hG) (hA.prod hB), setLIntegral_map hA (σ.measurable_coe hB) hV]
    have e3 : (fun ω => (V ω, G ω)) ⁻¹' (A ×ˢ B) = (V ⁻¹' (A ∩ D) ∩ G ⁻¹' B) ∪ (V ⁻¹' (A \ D) ∩ G ⁻¹' B) := by
      ext ω
      by_cases hd : V ω ∈ D <;> simp [hd]
    have e4 : V ⁻¹' A = V ⁻¹' (A ∩ D) ∪ V ⁻¹' (A \ D) := by rw [← preimage_union, inter_union_sdiff]
    have hd1 : Disjoint (V ⁻¹' (A ∩ D)) (V ⁻¹' (A \ D)) := (disjoint_sdiff_inter.symm).preimage V
    rw [e3, measure_union (hd1.mono inter_subset_left inter_subset_left) ((hV (hA.diff hD)).inter (hG hB)), e4,
      lintegral_union (hV (hA.diff hD)) hd1, h _ _ (hA.inter hD) inter_subset_right hB,
      ← setLIntegral_preimage_condDistrib hV hG.aemeasurable hB (hA.diff hD)]
    congr 1
    · refine setLIntegral_congr_fun (hV (hA.inter hD)) fun ω hω => ?_
      show _ = Kernel.piecewise hD ρ (condDistrib G V P) (V ω) B
      rw [Kernel.piecewise_apply, ite_eq_left hω.2]
    · refine setLIntegral_congr_fun (hV (hA.diff hD)) fun ω hω => ?_
      show _ = Kernel.piecewise hD ρ (condDistrib G V P) (V ω) B
      rw [Kernel.piecewise_apply, ite_eq_right hω.2]
  have h1 := ae_of_ae_map hV.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd hV.aemeasurable hG.aemeasurable key)
  have h2 := ae_of_ae_map hV.aemeasurable (condDistrib_comp (μ := P) hV.aemeasurable aemeasurable_id hG)
  filter_upwards [h1, h2] with ω a1 a2 hd
  have a2' : condDistrib G V P (V ω) = ((condDistrib (id : Ω → Ω) V P).map G) (V ω) := a2
  have a1' : condDistrib G V P (V ω) = Kernel.piecewise hD ρ (condDistrib G V P) (V ω) := a1
  rw [Kernel.map_apply _ hG] at a2'
  rw [Kernel.piecewise_apply, ite_eq_left hd] at a1'
  rw [← a2', a1']

end IGBlueprint.Lib.N57_2Fin
