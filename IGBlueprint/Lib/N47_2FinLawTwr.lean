import IGBlueprint.Lib.AeFactor
import Mathlib.Probability.HasCondDistrib
import IGBlueprint.Laws

/-!
# Node 47.2, step `LawStep`: two observations, one after the other

`tower`: a property of the pair `(d, W)` holds almost surely if it holds for the conditional law of `Y` given `W` under almost all
conditional laws given `d`. `conditional_fac`: a conditional law given `F`, where `F` is a function of `V` and `V` one of `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {C G Y : Type} [MeasurableSpace C] [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- **The chain rule for conditional laws.** -/
theorem chain {d : Ω → C} {W : Ω → G} {y : Ω → Y} (hd : Measurable d) (hW : Measurable W) (hy : Measurable y) :
    condDistrib (fun ω => (W ω, y ω)) d P =ᵐ[P.map d] condDistrib W d P ⊗ₖ condDistrib y (fun ω => (d ω, W ω)) P := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hd (hW.prodMk hy) ?_
  rw [← Measure.compProd_assoc', compProd_map_condDistrib hd.aemeasurable hW.aemeasurable,
    compProd_map_condDistrib (hd.prodMk hW).aemeasurable hy.aemeasurable,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hd.prodMk hW).prodMk hy)]
  rfl

/-- **A property of two observations.** -/
theorem tower {d : Ω → C} {W : Ω → G} {y : Ω → Y} (hd : Measurable d) (hW : Measurable W) (hy : Measurable y) {p : C × G → Prop}
    (hN : NullMeasurableSet {x | p x} (P.map fun ω => (d ω, W ω)))
    (h : ∀ᵐ c ∂P.map d, ∀ θ : Kernel G Y, IsMarkovKernel θ → (∀ g, θ g = condDistrib y (fun ω => (d ω, W ω)) P (c, g)) →
      condDistrib (fun ω => (W ω, y ω)) d P c = condDistrib W d P c ⊗ₘ θ → ∀ᵐ g ∂condDistrib W d P c, p (c, g)) :
    ∀ᵐ ω ∂P, p (d ω, W ω) := by
  have h1 : ∀ᵐ x ∂P.map (fun ω => (d ω, W ω)), p x := by
    obtain ⟨t, h2, ht, h3⟩ := hN.exists_measurable_superset_ae_eq
    have h4 := h3.mem_iff
    have h5 : ∀ᵐ x ∂P.map (fun ω => (d ω, W ω)), x ∈ t := by
      rw [← compProd_map_condDistrib hd.aemeasurable hW.aemeasurable] at h4 ⊢
      refine (Measure.ae_compProd_iff ht).2 ?_
      filter_upwards [h, chain (P := P) hd hW hy, Measure.ae_ae_of_ae_compProd h4] with c a1 a2 a3
      have a4 := a1 ((condDistrib y (fun ω => (d ω, W ω)) P).comap (fun g => (c, g)) measurable_prodMk_left) inferInstance (fun g => rfl) (by
        rw [a2]
        ext s hs
        rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
        rfl)
      filter_upwards [a4, a3] with g b1 b2 using b2.2 b1
    filter_upwards [h5, h4] with x a1 a2 using a2.1 a1
  exact ae_of_ae_map (hd.prodMk hW).aemeasurable h1

/-- The law of the pair, if one observation is a function of the other on the fibre. -/
theorem pair_fibre [StandardBorelSpace Ω] [Nonempty Ω] {d : Ω → C} {W : Ω → G} {y : Ω → Y} (hd : Measurable d) (hW : Measurable W)
    (hy : Measurable y) [StandardBorelSpace C] [Nonempty C] {live : C → Prop} {f : C → Y → G} (hf : ∀ᵐ ω ∂P, live (d ω) → W ω = f (d ω) (y ω)) :
    ∀ᵐ c ∂P.map d, live c → AEMeasurable (f c) (condDistrib y d P c) →
      condDistrib (fun ω => (W ω, y ω)) d P c = (condDistrib y d P c).map (fun h => (f c h, h)) ∧
        condDistrib W d P c = (condDistrib y d P c).map (f c) := by
  have e1 := condDistrib_comp (μ := P) hd.aemeasurable aemeasurable_id (hW.prodMk hy)
  have e2 := condDistrib_comp (μ := P) hd.aemeasurable aemeasurable_id hy
  have e3 := condDistrib_comp (μ := P) hd.aemeasurable aemeasurable_id hW
  have e4 := condDistrib_comp_self (μ := P) hd.aemeasurable (f := id) measurable_id
  have e5 := condDistrib_comp (μ := P) hd.aemeasurable aemeasurable_id hd
  have hf' : ∀ᵐ c ∂P.map d, ∀ᵐ ω ∂condDistrib (id : Ω → Ω) d P c, live (d ω) → W ω = f (d ω) (y ω) := by
    have h0 : ∀ᵐ x ∂P.map (fun ω => (d ω, id ω)), live (d x.2) → W x.2 = f (d x.2) (y x.2) := by
      have h1 : (P.map (fun ω => (d ω, id ω))).map Prod.snd = P := by
        rw [Measure.map_map measurable_snd (hd.prodMk measurable_id)]
        exact Measure.map_id
      rw [← h1] at hf
      exact ae_of_ae_map measurable_snd.aemeasurable hf
    rw [← compProd_map_condDistrib hd.aemeasurable aemeasurable_id] at h0
    exact Measure.ae_ae_of_ae_compProd h0
  filter_upwards [e1, e2, e3, e4, e5, hf'] with c a1 a2 a3 a4 a5 a6 hl hm
  simp only [Function.comp_id] at a1 a2 a3 a4 a5
  rw [Kernel.map_apply _ (hW.prodMk hy)] at a1
  rw [Kernel.map_apply _ hy] at a2
  rw [Kernel.map_apply _ hW] at a3
  rw [Kernel.map_apply _ hd] at a5
  have a7 : ∀ᵐ ω ∂condDistrib (id : Ω → Ω) d P c, d ω = c := by
    have b1 : (condDistrib (id : Ω → Ω) d P c).map d = Measure.dirac c := by
      rw [← a5]
      have : condDistrib d d P c = Kernel.deterministic id measurable_id c := a4
      rw [this, Kernel.deterministic_apply]; rfl
    have b2 : ∀ᵐ x ∂Measure.dirac c, x = c := (ae_dirac_iff (measurableSet_singleton c)).2 rfl
    rw [← b1] at b2
    exact ae_of_ae_map hd.aemeasurable b2
  have a8 : ∀ᵐ ω ∂condDistrib (id : Ω → Ω) d P c, W ω = f c (y ω) := by
    filter_upwards [a6, a7] with ω b1 b2
    rw [b2] at b1
    exact b1 hl
  rw [a2] at hm ⊢
  have hm2 : AEMeasurable (fun h => (f c h, h)) ((condDistrib (id : Ω → Ω) d P c).map y) := hm.prodMk aemeasurable_id
  constructor
  · rw [a1, AEMeasurable.map_map_of_aemeasurable hm2 hy.aemeasurable]
    exact Measure.map_congr (a8.mono fun ω h => Prod.ext h rfl)
  · rw [a3, AEMeasurable.map_map_of_aemeasurable hm hy.aemeasurable]
    exact Measure.map_congr a8

/-- **A conditional law given `F`, where `F` and `V` are functions of one another.** No measurability of these functions is used. -/
theorem conditional_fac [StandardBorelSpace Ω] [Nonempty Ω] {S S' X : Type} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace S'] [StandardBorelSpace S'] [Nonempty S'] [MeasurableSpace X] {V : Ω → S} (hV : Measurable V) {A : Set Ω} (hA : NullMeasurableSet A P)
    {F : Ω → X} (hF : AEMeasurable F (P.restrict A)) {a : S → Prop} {φ : S → X}
    (hφ : ∀ᵐ ω ∂P, (ω ∈ A ↔ a (V ω)) ∧ (ω ∈ A → F ω = φ (V ω))) {ρ : X → S'} (hρ : Measurable ρ) {ψ : S' → S}
    (hψ : ∀ᵐ ω ∂P, ω ∈ A → V ω = ψ (ρ (F ω))) {R : S' → Measure Ω → Prop}
    (hR : ∀ᵐ ω ∂P, ω ∈ A → R (ρ (F ω)) (condDistrib id V P (V ω))) :
    Conditional (P.restrict A) F id fun x => R (ρ x) := by
  have hπ : AEMeasurable (fun ω => ρ (F ω)) (P.restrict A) := hρ.comp_aemeasurable hF
  have hψ' : ∀ᵐ ω ∂P.restrict A, V ω = ψ (hπ.mk _ ω) := by
    filter_upwards [(ae_restrict_iff'₀ hA).2 hψ, hπ.ae_eq_mk] with ω e1 e2
    rw [e1, ← e2]
  obtain ⟨g, hg, -, hgV⟩ := AeFactor.ae_factor hπ.measurable_mk hV hψ'
  set κ := condDistrib (id : Ω → Ω) V P with hκ
  have hgF : ∀ᵐ ω ∂P.restrict A, V ω = g (ρ (F ω)) := by
    filter_upwards [hgV, hπ.ae_eq_mk] with ω e1 e2
    rw [e1, ← e2]
  refine ⟨fun x => κ (g (ρ x)), ⟨hF, aemeasurable_id, (κ.measurable.comp (hg.comp hρ)).aemeasurable, Eventually.of_forall fun x => inferInstance,
    fun A₁ B hA₁ hB => ?_⟩, ?_⟩
  · -- the event in terms of `V`
    have hF1 : NullMeasurableSet (F ⁻¹' A₁) (P.restrict A) := hF.nullMeasurableSet_preimage hA₁
    have hD : NullMeasurableSet (F ⁻¹' A₁ ∩ A) P := by
      obtain ⟨t, -, ht, h1⟩ := hF1.exists_measurable_superset_ae_eq
      refine (ht.nullMeasurableSet.inter hA).congr ?_
      filter_upwards [(ae_restrict_iff'₀ hA).1 h1.mem_iff] with ω e1
      exact propext ⟨fun e => ⟨(e1 e.2).1 e.1, e.2⟩, fun e => ⟨(e1 e.2).2 e.1, e.2⟩⟩
    obtain ⟨D', -, hD', hDe⟩ := hD.exists_measurable_superset_ae_eq
    classical
    obtain ⟨q, hq, -, hqV⟩ := AeFactor.ae_factor (P := P) hV (φ := fun ω => if ω ∈ D' then (1 : ℝ) else 0)
      (Measurable.ite hD' measurable_const measurable_const) (ψ := fun s => if a s ∧ φ s ∈ A₁ then (1 : ℝ) else 0) (by
        filter_upwards [hDe.mem_iff, hφ] with ω e1 e2
        refine if_congr (e1.trans ?_) rfl rfl
        constructor
        · rintro ⟨e3, e4⟩
          exact ⟨e2.1.1 e4, by rw [← e2.2 e4]; exact e3⟩
        · rintro ⟨e3, e4⟩
          have e5 := e2.1.2 e3
          exact ⟨by rw [mem_preimage, e2.2 e5]; exact e4, e5⟩)
    have hT : MeasurableSet (q ⁻¹' {1}) := hq (measurableSet_singleton 1)
    have hTe : (F ⁻¹' A₁ ∩ A : Set Ω) =ᵐ[P] V ⁻¹' (q ⁻¹' {1}) := by
      filter_upwards [hDe.mem_iff, hqV] with ω e1 e2
      refine propext (e1.symm.trans ?_)
      show ω ∈ D' ↔ q (V ω) = 1
      rw [← e2]
      by_cases h : ω ∈ D' <;> simp [h]
    calc (P.restrict A) {ω | F ω ∈ A₁ ∧ id ω ∈ B} = P ((F ⁻¹' A₁ ∩ A) ∩ B) := by
          rw [Measure.restrict_apply₀' hA]
          congr 1
          ext ω
          exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
      _ = P (V ⁻¹' (q ⁻¹' {1}) ∩ id ⁻¹' B) := measure_congr (hTe.inter (ae_eq_refl _))
      _ = ∫⁻ ω in V ⁻¹' (q ⁻¹' {1}), κ (V ω) B ∂P := (setLIntegral_preimage_condDistrib hV aemeasurable_id hB hT).symm
      _ = ∫⁻ ω in F ⁻¹' A₁ ∩ A, κ (V ω) B ∂P := by rw [Measure.restrict_congr_set hTe]
      _ = ∫⁻ ω in F ⁻¹' A₁, κ (g (ρ (F ω))) B ∂P.restrict A := by
          rw [Measure.restrict_restrict₀ hF1]
          refine lintegral_congr_ae ?_
          have h1 := ae_restrict_of_ae (μ := P.restrict A) (s := F ⁻¹' A₁) hgF
          rw [Measure.restrict_restrict₀ hF1] at h1
          filter_upwards [h1] with ω e1
          rw [e1]
  · refine ae_of_ae_map (f := ρ) (p := fun s => R s (κ (g s))) hρ.aemeasurable ?_
    rw [AEMeasurable.map_map_of_aemeasurable hρ.aemeasurable hF, Measure.map_congr (show ρ ∘ F =ᵐ[P.restrict A] _ from hπ.ae_eq_mk)]
    refine AeFactor.ae_map_of_ae hπ.measurable_mk ?_
    filter_upwards [(ae_restrict_iff'₀ hA).2 hR, hgV, hπ.ae_eq_mk] with ω e1 e2 e3
    rw [← e2, ← e3]
    exact e1

end IGBlueprint.Lib.N47_2FinLaw
