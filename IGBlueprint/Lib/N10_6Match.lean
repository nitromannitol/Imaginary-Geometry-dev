import IGBlueprint.Lib.N8_1_Common
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 10.6: matching a conditional law with a nearby one

Let `(Z, G)` be sampled on an event `E`, let `G` have the conditional law `K Z`, and let `κ` be a
kernel of the first coordinate of `Z` with `tv (K Z) (κ Z.1) ≤ D`. Then `G` agrees, off an event of
mass `D`, with a variable whose conditional law given `Z.1` is exactly `κ`.

The new variable keeps `G` with the density of the common part of the two joint laws and is drawn
from the disintegrated remainder otherwise (`exists_matching_kernel`). The first marginal of the
sample is never changed and the event `E` only has to be null measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N10_6

open IGBlueprint IGBlueprint.Lib.N8_1StageAlign

variable {Ω X V Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace V]
  [MeasurableSpace Y]

/-! ### The matching kernel -/

/-- Two finite laws on pairs with the same first marginal: a kernel that turns the first into the
second, never moves the first coordinate, and moves the second one with probability at most the
distance of the laws. -/
theorem exists_matching_kernel [StandardBorelSpace Y] [Nonempty Y] (α β : Measure (X × Y))
    [IsFiniteMeasure α] [IsFiniteMeasure β] (hm : α.map Prod.fst = β.map Prod.fst) :
    ∃ η : Kernel (X × Y) Y, IsMarkovKernel η ∧
      (∀ C : Set (X × Y), MeasurableSet C → ∫⁻ z, η z (Prod.mk z.1 ⁻¹' C) ∂α = β C) ∧
      ∫⁻ z, η z {z.2}ᶜ ∂α ≤ ENNReal.ofReal (tv α β) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = infMeasure α β := ⟨_, rfl⟩
  have hγα : γ ≤ α := hγ ▸ infMeasure_le_left
  have hγβ : γ ≤ β := hγ ▸ infMeasure_le_right
  haveI : IsFiniteMeasure γ := isFiniteMeasure_of_le α hγα
  haveI : IsFiniteMeasure (β - γ) := isFiniteMeasure_of_le β Measure.sub_le
  haveI : IsFiniteMeasure (α - γ) := isFiniteMeasure_of_le α Measure.sub_le
  have hα : α - γ + γ = α := Measure.sub_add_cancel_of_le hγα
  have hβ : β - γ + γ = β := Measure.sub_add_cancel_of_le hγβ
  have hfst : (α - γ).map Prod.fst = (β - γ).map Prod.fst := by
    ext A hA
    have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (X × Y)) := measurable_fst hA
    have h : α.map Prod.fst A = β.map Prod.fst A := by rw [hm]
    rw [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_fst hA] at h
    rw [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_fst hA,
      Measure.sub_apply hA' hγα, Measure.sub_apply hA' hγβ, h]
  obtain ⟨ξ, hξm, hξ⟩ : ∃ ξ : Kernel X Y, IsMarkovKernel ξ ∧
      (β - γ).map Prod.fst ⊗ₘ ξ = β - γ :=
    ⟨(β - γ).condKernel, inferInstance, (β - γ).disintegrate _⟩
  obtain ⟨ρ, hρm, hρ1, hρ⟩ : ∃ ρ : X × Y → ℝ≥0∞, Measurable ρ ∧ (∀ z, ρ z ≤ 1) ∧
      α.withDensity ρ = γ := by
    refine ⟨fun z => min (γ.rnDeriv α z) 1, (Measure.measurable_rnDeriv γ α).min measurable_const,
      fun z => min_le_right _ _, ?_⟩
    have h1 : (fun z => min (γ.rnDeriv α z) 1) =ᵐ[α] γ.rnDeriv α := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hγα] with z hz
      exact min_eq_left hz
    rw [withDensity_congr_ae h1]
    exact Measure.withDensity_rnDeriv_eq γ α (Measure.absolutelyContinuous_of_le hγα)
  have hcm : Measurable fun z => 1 - ρ z := measurable_const.sub hρm
  have hηe : ∀ (z : X × Y) (B : Set Y),
      (ρ z • Measure.dirac z.2 + (1 - ρ z) • ξ z.1) B =
        ρ z * Measure.dirac z.2 B + (1 - ρ z) * ξ z.1 B := fun z B => by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  have hηm : Measurable fun z : X × Y =>
      (ρ z • Measure.dirac z.2 + (1 - ρ z) • ξ z.1 : Measure Y) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : Measurable fun z : X × Y => (Measure.dirac z.2 : Measure Y) B :=
      (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp measurable_snd)
    have h2 : Measurable fun z : X × Y => ξ z.1 B := (ξ.measurable_coe hB).comp measurable_fst
    have h3 : Measurable fun z : X × Y => ρ z * Measure.dirac z.2 B + (1 - ρ z) * ξ z.1 B :=
      (hρm.mul h1).add (hcm.mul h2)
    have h4 := congrArg (fun f : X × Y → ℝ≥0∞ => Measurable f) (funext fun z => hηe z B)
    exact h4.mpr h3
  let η : Kernel (X × Y) Y := ⟨_, hηm⟩
  have hηa : ∀ (z : X × Y) (B : Set Y),
      η z B = ρ z * Measure.dirac z.2 B + (1 - ρ z) * ξ z.1 B := hηe
  -- integrals against the unmatched part
  have hres : ∀ h : X × Y → ℝ≥0∞, Measurable h → (∀ z, h z ≤ 1) →
      ∫⁻ z, (1 - ρ z) * h z ∂α = ∫⁻ z, h z ∂(α - γ) := by
    intro h hh h1
    have hg : ∫⁻ z, ρ z * h z ∂α = ∫⁻ z, h z ∂γ := by
      have e := lintegral_withDensity_eq_lintegral_mul α hρm hh
      rw [hρ] at e
      exact e.symm
    have hfin : ∫⁻ z, h z ∂γ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (measure_ne_top γ univ) ?_
      calc ∫⁻ z, h z ∂γ ≤ ∫⁻ _, 1 ∂γ := lintegral_mono fun z => h1 z
        _ = γ univ := lintegral_one
    have hm1 : Measurable fun z => (1 - ρ z) * h z := hcm.mul hh
    have hsum : ∫⁻ z, (1 - ρ z) * h z ∂α + ∫⁻ z, ρ z * h z ∂α = ∫⁻ z, h z ∂α := by
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun z => ?_
      rw [← add_mul, tsub_add_cancel_of_le (hρ1 z), one_mul]
    have hsplit : ∫⁻ z, h z ∂α = ∫⁻ z, h z ∂(α - γ) + ∫⁻ z, h z ∂γ := by
      rw [← lintegral_add_measure, hα]
    have e : ∫⁻ z, (1 - ρ z) * h z ∂α + ∫⁻ z, h z ∂γ =
        ∫⁻ z, h z ∂(α - γ) + ∫⁻ z, h z ∂γ := by
      rw [← hsplit, ← hsum, hg]
    exact (ENNReal.add_left_inj hfin).1 e
  refine ⟨η, ⟨fun z => ⟨?_⟩⟩, fun C hC => ?_, ?_⟩
  · rw [hηa, measure_univ, measure_univ, mul_one, mul_one, add_tsub_cancel_of_le (hρ1 z)]
  · have hh0 : Measurable fun x => ξ x (Prod.mk x ⁻¹' C) :=
      Kernel.measurable_kernel_prodMk_left hC
    have hh : Measurable fun z : X × Y => ξ z.1 (Prod.mk z.1 ⁻¹' C) := hh0.comp measurable_fst
    have hi : Measurable (C.indicator (1 : X × Y → ℝ≥0∞)) := measurable_one.indicator hC
    have hd : ∀ z : X × Y,
        Measure.dirac z.2 (Prod.mk z.1 ⁻¹' C) = C.indicator (1 : X × Y → ℝ≥0∞) z := fun z => by
      rw [Measure.dirac_apply' _ (measurable_prodMk_left hC)]
      rfl
    have e1 : ∫⁻ z, ρ z * C.indicator (1 : X × Y → ℝ≥0∞) z ∂α = γ C := by
      have h2 := lintegral_withDensity_eq_lintegral_mul α hρm hi
      rw [hρ, lintegral_indicator_one hC] at h2
      exact h2.symm
    have e2 : ∫⁻ z, (1 - ρ z) * ξ z.1 (Prod.mk z.1 ⁻¹' C) ∂α = (β - γ) C := by
      rw [hres _ hh fun z => prob_le_one]
      have e3 : ∫⁻ z, ξ z.1 (Prod.mk z.1 ⁻¹' C) ∂(α - γ) =
          ∫⁻ x, ξ x (Prod.mk x ⁻¹' C) ∂((α - γ).map Prod.fst) :=
        (lintegral_map hh0 measurable_fst).symm
      have e4 : ((β - γ).map Prod.fst ⊗ₘ ξ) C = (β - γ) C := by rw [hξ]
      rw [Measure.compProd_apply hC] at e4
      rw [e3, hfst, e4]
    calc ∫⁻ z, η z (Prod.mk z.1 ⁻¹' C) ∂α
        = ∫⁻ z, (ρ z * C.indicator (1 : X × Y → ℝ≥0∞) z +
            (1 - ρ z) * ξ z.1 (Prod.mk z.1 ⁻¹' C)) ∂α :=
          lintegral_congr fun z => by rw [hηa, hd]
      _ = ∫⁻ z, ρ z * C.indicator (1 : X × Y → ℝ≥0∞) z ∂α +
            ∫⁻ z, (1 - ρ z) * ξ z.1 (Prod.mk z.1 ⁻¹' C) ∂α :=
          lintegral_add_left (f := fun z => ρ z * C.indicator (1 : X × Y → ℝ≥0∞) z)
            (hρm.mul hi) _
      _ = γ C + (β - γ) C := by rw [e1, e2]
      _ = β C := by rw [add_comm, ← Measure.add_apply, hβ]
  · calc ∫⁻ z, η z {z.2}ᶜ ∂α ≤ ∫⁻ z, (1 - ρ z) * 1 ∂α := by
          refine lintegral_mono fun z => ?_
          show η z {z.2}ᶜ ≤ (1 - ρ z) * 1
          have h0 : Measure.dirac z.2 ({z.2}ᶜ : Set Y) = 0 := by
            rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
            simp
          rw [hηa, h0, mul_zero, zero_add]
          gcongr
          exact prob_le_one
      _ = (α - γ) univ := by
          rw [hres (fun _ => 1) measurable_const fun _ => le_rfl, lintegral_one]
      _ = α univ - γ univ := Measure.sub_apply MeasurableSet.univ hγα
      _ ≤ ENNReal.ofReal (tv α β) := by
          rw [ENNReal.le_ofReal_iff_toReal_le
              (ne_top_of_le_ne_top (measure_ne_top α univ) tsub_le_self) N25_2.tv_nonneg,
            ENNReal.toReal_sub_of_le (hγα univ) (measure_ne_top α univ), hγ]
          exact sub_infMeasure_univ_le_tv

/-! ### Conditional laws -/

theorem given_congr {P : Measure Ω} {F F' : Ω → X} {G G' : Ω → Y} {K K' : X → Measure Y}
    (h : Given P F G K) (hF : F =ᵐ[P] F') (hG : G =ᵐ[P] G')
    (hK : ∀ᵐ x ∂P.map F, K x = K' x) : Given P F' G' K' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm : P.map F = P.map F' := Measure.map_congr hF
  have h4' : ∀ᵐ x ∂P.map F, IsProbabilityMeasure (K' x) := by
    filter_upwards [h4, hK] with x a b
    rw [← b]
    exact a
  refine ⟨h1.congr hF, h2.congr hG, hm ▸ h3.congr hK, hm ▸ h4', fun A B hA hB => ?_⟩
  have e : ({ω | F' ω ∈ A ∧ G' ω ∈ B} : Set Ω) =ᵐ[P] {ω | F ω ∈ A ∧ G ω ∈ B} := by
    filter_upwards [hF, hG] with ω a b
    show (F' ω ∈ A ∧ G' ω ∈ B) = (F ω ∈ A ∧ G ω ∈ B)
    rw [a, b]
  have es : F' ⁻¹' A =ᵐ[P] F ⁻¹' A := by
    filter_upwards [hF] with ω a
    show (F' ω ∈ A) = (F ω ∈ A)
    rw [a]
  rw [measure_congr e, h5 A B hA hB, Measure.restrict_congr_set es]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hF, ae_of_ae_map h1 hK] with ω a b
  show K (F ω) B = K' (F' ω) B
  rw [← a, b]

/-- A disintegration of the joint law gives the conditional law. -/
theorem given_of_law {P : Measure Ω} {F : Ω → X} {G : Ω → Y} (hF : Measurable F)
    (hG : Measurable G) (m : Measure X) [IsFiniteMeasure m] (κ : Kernel X Y) [IsMarkovKernel κ]
    (h : P.map (fun ω => (F ω, G ω)) = m ⊗ₘ κ) : Given P F G κ := by
  have hFG : Measurable fun ω => (F ω, G ω) := hF.prodMk hG
  have hm : P.map F = m := by
    calc P.map F = (P.map fun ω => (F ω, G ω)).map Prod.fst :=
          (Measure.map_map measurable_fst hFG).symm
      _ = m := by rw [h]; exact Measure.fst_compProd m κ
  refine ⟨hF.aemeasurable, hG.aemeasurable, κ.measurable.aemeasurable,
    Eventually.of_forall fun x => inferInstance, fun A B hA hB => ?_⟩
  have e : P.map (fun ω => (F ω, G ω)) (A ×ˢ B) = (m ⊗ₘ κ) (A ×ˢ B) := by rw [h]
  rw [Measure.map_apply hFG (hA.prod hB), Measure.compProd_apply_prod hA hB, ← hm,
    setLIntegral_map hA (κ.measurable_coe hB) hF] at e
  exact e

/-- Restriction to an event of the first coordinate passes through the composition. -/
theorem restrict_compProd_fst {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω}
    (hE : NullMeasurableSet E μ) (θ : Kernel Ω Y) [IsMarkovKernel θ] :
    (μ ⊗ₘ θ).restrict (Prod.fst ⁻¹' E) = (μ.restrict E) ⊗ₘ θ := by
  obtain ⟨t, -, ht, hte⟩ := hE.exists_measurable_superset_ae_eq
  have h1 : (Prod.fst ⁻¹' t : Set (Ω × Y)) =ᵐ[μ ⊗ₘ θ] (Prod.fst ⁻¹' E : Set (Ω × Y)) := by
    have h : ∀ᵐ a ∂(μ ⊗ₘ θ).map Prod.fst, a ∈ t ↔ a ∈ E := by
      rw [show (μ ⊗ₘ θ).map Prod.fst = μ from Measure.fst_compProd μ θ]
      exact hte.mem_iff
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with p hp
    show (p.1 ∈ t) = (p.1 ∈ E)
    exact propext hp
  rw [← Measure.restrict_congr_set h1, ← Measure.restrict_congr_set hte]
  ext C hC
  rw [Measure.restrict_apply hC, Measure.compProd_apply hC,
    Measure.compProd_apply (hC.inter (measurable_fst ht)), ← lintegral_indicator ht]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ t
  · have e : Prod.mk a ⁻¹' (C ∩ Prod.fst ⁻¹' t) = Prod.mk a ⁻¹' C := by
      ext y
      simp [ha]
    rw [indicator_of_mem ha, e]
  · have e : Prod.mk a ⁻¹' (C ∩ Prod.fst ⁻¹' t) = (∅ : Set Y) := by
      ext y
      simp [ha]
    rw [indicator_of_notMem ha, e, measure_empty]

/-! ### The distance of the joint laws -/

theorem le_add_ofReal {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) {D : ℝ}
    (h : |x.toReal - y.toReal| ≤ D) : x ≤ y + ENNReal.ofReal D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans h
  have h1 : x.toReal ≤ y.toReal + D := by linarith [(abs_le.1 h).2]
  calc x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
    _ ≤ ENNReal.ofReal (y.toReal + D) := ENNReal.ofReal_le_ofReal h1
    _ = y + ENNReal.ofReal D := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hD, ENNReal.ofReal_toReal hy]

theorem toReal_le_add {x y : ℝ≥0∞} (hy : y ≠ ⊤) {D : ℝ} (hD : 0 ≤ D)
    (h : x ≤ y + ENNReal.ofReal D) : x.toReal ≤ y.toReal + D := by
  have e := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hy, ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add hy ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hD] at e

/-- A joint law with a kernel in the second coordinate, read on a set. -/
theorem compProd_map_apply {Q : Measure Ω} [IsFiniteMeasure Q] {F : Ω → X} (hF : AEMeasurable F Q)
    (κ : Kernel X Y) [IsMarkovKernel κ] {C : Set (X × Y)} (hC : MeasurableSet C) :
    ((Q.map F) ⊗ₘ κ) C = ∫⁻ a, κ (F a) (Prod.mk (F a) ⁻¹' C) ∂Q := by
  rw [Measure.compProd_apply hC,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hC).aemeasurable hF]

/-- Close conditional laws give close joint laws with the first coordinate of the record. -/
theorem joint_tv_le [Nonempty Y] {Q : Measure Ω} [IsFiniteMeasure Q] (hQ : Q univ ≤ 1)
    {Z : Ω → X × V} {G : Ω → Y} {K : X × V → Measure Y} (hG : Given Q Z G K)
    (κ : Kernel X Y) [IsMarkovKernel κ] {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ᵐ a ∂Q, tv (K (Z a)) (κ (Z a).1) ≤ D) :
    tv (Q.map fun a => ((Z a).1, G a)) ((Q.map fun a => (Z a).1) ⊗ₘ κ) ≤ D := by
  obtain ⟨K', hK', hKK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hZ : AEMeasurable Z Q := hG.1
  have hZ1 : AEMeasurable (fun a => (Z a).1) Q := measurable_fst.comp_aemeasurable hZ
  have hKa : ∀ᵐ a ∂Q, K' (Z a) = K (Z a) := ae_of_ae_map hZ hKK
  refine N25_2.tv_le fun C hC => ?_
  have hC' : MeasurableSet {q : (X × V) × Y | (q.1.1, q.2) ∈ C} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hC
  have e1 : Q.map (fun a => ((Z a).1, G a)) C =
      ∫⁻ a, K' (Z a) (Prod.mk (Z a).1 ⁻¹' C) ∂Q := by
    have h1 : Q.map (fun a => ((Z a).1, G a)) C =
        Q.map (fun a => (Z a, G a)) {q : (X × V) × Y | (q.1.1, q.2) ∈ C} := by
      rw [Measure.map_apply_of_aemeasurable (hZ1.prodMk hG.2.1) hC,
        Measure.map_apply_of_aemeasurable (hZ.prodMk hG.2.1) hC']
      rfl
    rw [h1, hlaw, compProd_map_apply hZ K' hC']
    rfl
  have e2 := compProd_map_apply hZ1 κ hC
  have hpt : ∀ᵐ a ∂Q,
      |(K' (Z a) (Prod.mk (Z a).1 ⁻¹' C)).toReal -
        (κ (Z a).1 (Prod.mk (Z a).1 ⁻¹' C)).toReal| ≤ D := by
    filter_upwards [hKa, hc] with a h1 h2
    rw [← h1] at h2
    exact (N25_2.le_tv (measurable_prodMk_left hC)).trans h2
  have hint : ∀ f g : Ω → ℝ≥0∞, (∀ᵐ a ∂Q, f a ≤ g a + ENNReal.ofReal D) →
      ∫⁻ a, f a ∂Q ≤ ∫⁻ a, g a ∂Q + ENNReal.ofReal D := by
    intro f g h
    calc ∫⁻ a, f a ∂Q ≤ ∫⁻ a, (g a + ENNReal.ofReal D) ∂Q := lintegral_mono_ae h
      _ = ∫⁻ a, g a ∂Q + ENNReal.ofReal D * Q univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ ≤ ∫⁻ a, g a ∂Q + ENNReal.ofReal D * 1 := by gcongr
      _ = ∫⁻ a, g a ∂Q + ENNReal.ofReal D := by rw [mul_one]
  have i1 : Q.map (fun a => ((Z a).1, G a)) C ≤
      ((Q.map fun a => (Z a).1) ⊗ₘ κ) C + ENNReal.ofReal D := by
    rw [e1, e2]
    refine hint _ _ ?_
    filter_upwards [hpt] with a ha
    exact le_add_ofReal (measure_ne_top _ _) (measure_ne_top _ _) ha
  have i2 : ((Q.map fun a => (Z a).1) ⊗ₘ κ) C ≤
      Q.map (fun a => ((Z a).1, G a)) C + ENNReal.ofReal D := by
    rw [e1, e2]
    refine hint _ _ ?_
    filter_upwards [hpt] with a ha
    rw [abs_sub_comm] at ha
    exact le_add_ofReal (measure_ne_top _ _) (measure_ne_top _ _) ha
  have j1 := toReal_le_add (measure_ne_top _ _) hD i1
  have j2 := toReal_le_add (measure_ne_top _ _) hD i2
  rw [abs_le]
  constructor <;> linarith

/-! ### The match -/

/-- **Matching a conditional law with a nearby one.** The sample keeps its law, the new variable
has the conditional law `κ` given the first coordinate of the record, and it differs from `G` with
probability at most `D`. Events that are unlikely for `κ` are unlikely for `G`. -/
theorem exists_match [StandardBorelSpace Y] [Nonempty Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : NullMeasurableSet E μ) {Z : Ω → X × V} {G : Ω → Y} {K : X × V → Measure Y}
    {κ : X → Measure Y} (hG : Given (μ.restrict E) Z G K)
    (hκ : AEMeasurable κ ((μ.restrict E).map fun a => (Z a).1))
    (hp : ∀ᵐ x ∂(μ.restrict E).map (fun a => (Z a).1), IsProbabilityMeasure (κ x))
    {D : ℝ} (hD : 0 ≤ D) (hc : ∀ᵐ a ∂μ.restrict E, tv (K (Z a)) (κ (Z a).1) ≤ D) :
    (∃ J : Measure (Ω × Y), J.map Prod.fst = μ ∧
      Given (J.restrict (Prod.fst ⁻¹' E)) (fun q => (Z q.1).1) Prod.snd κ ∧
      J {q | q.1 ∈ E ∧ G q.1 ≠ q.2} ≤ ENNReal.ofReal D) ∧
    ∀ (A : Set (X × Y)) (p : ℝ), MeasurableSet A → 0 ≤ p →
      (∀ᵐ a ∂μ.restrict E, (κ (Z a).1).real {c | ((Z a).1, c) ∈ A} ≤ p) →
      (μ.restrict E).real {a | ((Z a).1, G a) ∈ A} ≤ p + D := by
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = μ.restrict E := ⟨_, rfl⟩
  rw [← hQe] at hG hκ hp hc
  haveI : IsFiniteMeasure Q := hQe ▸ inferInstance
  have hQ : Q univ ≤ 1 := by
    rw [hQe]
    exact (Measure.restrict_le_self univ).trans_eq measure_univ
  have hX : AEMeasurable (fun a => (Z a).1) Q := measurable_fst.comp_aemeasurable hG.1
  have hXG : AEMeasurable (fun a => ((Z a).1, G a)) Q := hX.prodMk hG.2.1
  obtain ⟨κ', hκ', hκκ⟩ := N1_1.exists_markov_version hκ hp
  have hκa : ∀ᵐ a ∂Q, κ' (Z a).1 = κ (Z a).1 := ae_of_ae_map hX hκκ
  have hc' : ∀ᵐ a ∂Q, tv (K (Z a)) (κ' (Z a).1) ≤ D := by
    filter_upwards [hc, hκa] with a h1 h2
    rw [h2]
    exact h1
  have htv := joint_tv_le hQ hG κ' hD hc'
  obtain ⟨α, hα⟩ : ∃ α, α = Q.map fun a => ((Z a).1, G a) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (Q.map fun a => (Z a).1) ⊗ₘ κ' := ⟨_, rfl⟩
  rw [← hα, ← hβ] at htv
  haveI : IsFiniteMeasure α := hα ▸ inferInstance
  haveI : IsFiniteMeasure β := hβ ▸ inferInstance
  constructor
  · have hmarg : α.map Prod.fst = β.map Prod.fst := by
      have h1 : α.map Prod.fst = Q.map fun a => (Z a).1 := by
        rw [hα]
        exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXG
      have h2 : β.map Prod.fst = Q.map fun a => (Z a).1 := by
        rw [hβ]
        exact Measure.fst_compProd _ κ'
      rw [h1, h2]
    obtain ⟨η, hη, hη1, hη2⟩ := exists_matching_kernel α β hmarg
    obtain ⟨X', hX'm, hX'⟩ := hX
    obtain ⟨G', hG'm, hG'⟩ := hG.2.1
    have hr : Measurable fun a => (X' a, G' a) := hX'm.prodMk hG'm
    have hrα : Q.map (fun a => (X' a, G' a)) = α := by
      rw [hα]
      refine Measure.map_congr ?_
      filter_upwards [hX', hG'] with a h1 h2
      show (X' a, G' a) = ((Z a).1, G a)
      rw [← h1, ← h2]
    let θ : Kernel Ω Y := η.comap (fun a => (X' a, G' a)) hr
    haveI : IsMarkovKernel θ := Kernel.IsMarkovKernel.comap η hr
    have hθ : ∀ a, θ a = η (X' a, G' a) := fun a => rfl
    have hfst : (μ ⊗ₘ θ).map Prod.fst = μ := Measure.fst_compProd μ θ
    have hJE : (μ ⊗ₘ θ).restrict (Prod.fst ⁻¹' E) = Q ⊗ₘ θ := by
      rw [hQe]
      exact restrict_compProd_fst hE θ
    have hQfst : (Q ⊗ₘ θ).map Prod.fst = Q := Measure.fst_compProd Q θ
    have hread : ∀ {p : Ω → Prop}, (∀ᵐ a ∂Q, p a) → ∀ᵐ q ∂(Q ⊗ₘ θ), p q.1 := by
      intro p h
      rw [← hQfst] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    have hΦ : Measurable fun q : Ω × Y => (X' q.1, q.2) :=
      (hX'm.comp measurable_fst).prodMk measurable_snd
    have hlaw : (Q ⊗ₘ θ).map (fun q => (X' q.1, q.2)) = β := by
      ext C hC
      have ht : MeasurableSet {q : (X × Y) × Y | (q.1.1, q.2) ∈ C} :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hC
      have hs : Measurable fun z : X × Y => η z (Prod.mk z.1 ⁻¹' C) :=
        Kernel.measurable_kernel_prodMk_left ht
      rw [Measure.map_apply hΦ hC, Measure.compProd_apply (hΦ hC), ← hη1 C hC, ← hrα,
        lintegral_map hs hr]
      rfl
    refine ⟨μ ⊗ₘ θ, hfst, ?_, ?_⟩
    · rw [hJE]
      have hmid : Given (Q ⊗ₘ θ) (fun q => X' q.1) Prod.snd κ' :=
        given_of_law (hX'm.comp measurable_fst) measurable_snd (Q.map fun a => (Z a).1) κ'
          (hlaw.trans hβ)
      have hmap : (Q ⊗ₘ θ).map (fun q => X' q.1) = Q.map fun a => (Z a).1 := by
        calc (Q ⊗ₘ θ).map (fun q => X' q.1) = ((Q ⊗ₘ θ).map Prod.fst).map X' :=
              (Measure.map_map hX'm measurable_fst).symm
          _ = Q.map X' := by rw [hQfst]
          _ = Q.map fun a => (Z a).1 := (Measure.map_congr hX').symm
      refine given_congr hmid ?_ (ae_eq_refl _) ?_
      · filter_upwards [hread hX'] with q hq
        exact hq.symm
      · rw [hmap]
        exact hκκ
    · have hneq : MeasurableSet {q : Ω × Y | G' q.1 ≠ q.2} :=
        (measurableSet_eq_fun (hG'm.comp measurable_fst) measurable_snd).compl
      have ht : MeasurableSet {q : (X × Y) × Y | q.1.2 ≠ q.2} :=
        (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_snd).compl
      have hsec : ∀ z : X × Y,
          Prod.mk z ⁻¹' {q : (X × Y) × Y | q.1.2 ≠ q.2} = ({z.2}ᶜ : Set Y) := fun z => by
        ext y
        simp [eq_comm]
      have hs : Measurable fun z : X × Y => η z {z.2}ᶜ := by
        have h := Kernel.measurable_kernel_prodMk_left (κ := η) ht
        simpa only [hsec] using h
      calc (μ ⊗ₘ θ) {q | q.1 ∈ E ∧ G q.1 ≠ q.2}
          ≤ (μ ⊗ₘ θ).restrict (Prod.fst ⁻¹' E) {q | G q.1 ≠ q.2} :=
            (measure_mono (show {q : Ω × Y | q.1 ∈ E ∧ G q.1 ≠ q.2} ⊆
              {q : Ω × Y | G q.1 ≠ q.2} ∩ Prod.fst ⁻¹' E from fun q hq => ⟨hq.2, hq.1⟩)).trans
              (Measure.le_restrict_apply _ _)
        _ = (Q ⊗ₘ θ) {q | G q.1 ≠ q.2} := by rw [hJE]
        _ = (Q ⊗ₘ θ) {q | G' q.1 ≠ q.2} := by
            refine measure_congr ?_
            filter_upwards [hread hG'] with q hq
            show (G q.1 ≠ q.2) = (G' q.1 ≠ q.2)
            rw [hq]
        _ = ∫⁻ a, η (X' a, G' a) {G' a}ᶜ ∂Q := by
            rw [Measure.compProd_apply hneq]
            refine lintegral_congr fun a => ?_
            have e : Prod.mk a ⁻¹' {q : Ω × Y | G' q.1 ≠ q.2} = ({G' a}ᶜ : Set Y) := by
              ext y
              simp [eq_comm]
            rw [e, hθ]
        _ = ∫⁻ z, η z {z.2}ᶜ ∂α := by rw [← hrα, lintegral_map hs hr]
        _ ≤ ENNReal.ofReal (tv α β) := hη2
        _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal htv
  · intro A p hA hp0 hle
    rw [← hQe] at hle ⊢
    have h1 := (abs_le.1 ((N25_2.le_tv (μ := α) (ν := β) hA).trans htv)).2
    have h2 : (β A).toReal ≤ p := by
      refine ENNReal.toReal_le_of_le_ofReal hp0 ?_
      rw [hβ, compProd_map_apply hX κ' hA]
      calc ∫⁻ a, κ' (Z a).1 (Prod.mk (Z a).1 ⁻¹' A) ∂Q ≤ ∫⁻ _, ENNReal.ofReal p ∂Q := by
            refine lintegral_mono_ae ?_
            filter_upwards [hle, hκa] with a h hk
            rw [← hk] at h
            exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp0).2 h
        _ = ENNReal.ofReal p * Q univ := lintegral_const _
        _ ≤ ENNReal.ofReal p * 1 := by gcongr
        _ = ENNReal.ofReal p := mul_one _
    have h3 : Q.real {a | ((Z a).1, G a) ∈ A} = (α A).toReal := by
      rw [hα, Measure.map_apply_of_aemeasurable hXG hA]
      rfl
    rw [h3]
    linarith

end IGBlueprint.Lib.N10_6
