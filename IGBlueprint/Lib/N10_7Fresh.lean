import IGBlueprint.Lib.N10_7Defs

/-!
# Bounds from a conditional law

If the conditional law of a variable is known, a bound that holds for that law at every
good value of the past holds for the whole event.  The second statement applies this to
one step of a walk, whose field is fresh given the history of the walk.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N10_7
open IGBlueprint

theorem given_bound {H P C : Type} [MeasurableSpace H] [MeasurableSpace P]
    [MeasurableSpace C] (μ : Measure H) [IsFiniteMeasure μ] (pj : H → P) (a : H → C)
    (κ : P → Measure C) (h : Given μ pj a κ) (M : Set (P × C)) (hM : MeasurableSet M)
    (G : Set P) (q : ℝ≥0∞) (hq : ∀ p ∈ G, κ p (Prod.mk p ⁻¹' M) ≤ q) :
    μ {x | pj x ∈ G ∧ (pj x, a x) ∈ M} ≤ q * μ univ := by
  obtain ⟨hpj, ha, hκ, hprob, hrect⟩ := h
  rcases eq_or_ne μ 0 with h0 | h0
  · simp [h0]
  have : Nonempty H := by
    by_contra hh
    rw [not_nonempty_iff] at hh
    exact h0 (Measure.eq_zero_of_isEmpty μ)
  have : Nonempty C := this.map a
  set m := μ.map pj with hm
  obtain ⟨c0⟩ := ‹Nonempty C›
  set κ0 := hκ.mk κ with hκ0
  set Z : Set P := {p | κ0 p univ = 1} with hZ
  have hZm : MeasurableSet Z :=
    (Measure.measurable_coe MeasurableSet.univ).comp hκ.measurable_mk
      (measurableSet_singleton 1)
  set κ1 : Kernel P C := ⟨fun p => if p ∈ Z then κ0 p else Measure.dirac c0,
    Measurable.ite hZm hκ.measurable_mk measurable_const⟩ with hκ1
  have hMarkov : IsMarkovKernel κ1 := by
    refine ⟨fun p => ⟨?_⟩⟩
    show (if p ∈ Z then κ0 p else Measure.dirac c0) univ = 1
    split_ifs with hp
    · exact hp
    · simp
  have hae : ∀ᵐ p ∂m, κ1 p = κ p := by
    filter_upwards [hκ.ae_eq_mk, hprob] with p hp hp1
    have : p ∈ Z := by
      show κ0 p univ = 1
      have hp' : κ p = κ0 p := hp
      rw [← hp']; exact hp1.measure_univ
    show (if p ∈ Z then κ0 p else Measure.dirac c0) = κ p
    have hp' : κ p = κ0 p := hp
    rw [if_pos this, ← hp']
  have hjoint : μ.map (fun x => (pj x, a x)) = m ⊗ₘ κ1 := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply_of_aemeasurable (hpj.prodMk ha) (hA.prod hB),
      Measure.compProd_apply_prod hA hB]
    have hpre : (fun x => (pj x, a x)) ⁻¹' (A ×ˢ B) = {x | pj x ∈ A ∧ a x ∈ B} := rfl
    rw [hpre, hrect A B hA hB, lintegral_congr_ae (ae_restrict_of_ae ((ae_of_ae_map hpj hae).mono fun x hx =>
      (show κ (pj x) B = κ1 (pj x) B by rw [hx]))), hm,
      Measure.restrict_map_of_aemeasurable hpj hA,
      lintegral_map' (Kernel.measurable_coe κ1 hB).aemeasurable hpj.restrict]
  set Gq : Set P := {p | κ1 p (Prod.mk p ⁻¹' M) ≤ q} with hGq
  have hGqm : MeasurableSet Gq :=
    (Kernel.measurable_kernel_prodMk_left hM) measurableSet_Iic
  have hsub : {x | pj x ∈ G ∧ (pj x, a x) ∈ M} ≤ᵐ[μ]
      (fun x => (pj x, a x)) ⁻¹' (M ∩ Gq ×ˢ univ) := by
    filter_upwards [ae_of_ae_map hpj hae] with x hx
    intro hh
    refine ⟨hh.2, ?_, mem_univ _⟩
    show κ1 (pj x) (Prod.mk (pj x) ⁻¹' M) ≤ q
    rw [hx]; exact hq _ hh.1
  refine (measure_mono_ae hsub).trans ((Measure.le_map_apply (hpj.prodMk ha) _).trans ?_)
  rw [hjoint, Measure.compProd_apply (hM.inter (hGqm.prod MeasurableSet.univ))]
  have hle : ∀ p, κ1 p (Prod.mk p ⁻¹' (M ∩ Gq ×ˢ univ)) ≤ q := by
    intro p
    by_cases hp : p ∈ Gq
    · exact (measure_mono (preimage_mono inter_subset_left)).trans hp
    · have : Prod.mk p ⁻¹' (M ∩ Gq ×ˢ univ) = ∅ := by
        ext c; simp [hp]
      simp [this]
  refine (lintegral_mono hle).trans_eq ?_
  rw [lintegral_const, hm, Measure.map_apply_of_aemeasurable hpj MeasurableSet.univ, preimage_univ]

/-- One step of a walk. A bound for the fresh field at every good record of the history
bounds the probability of the event at that step. -/
theorem fresh_step_bound {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsFiniteMeasure P] (k : ℝ) (prior : Ω → X) (F : Ω → Pass)
    (hF : Pass.fresh P k prior F) (n : ℕ) :
    let pj := fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w)
    ∀ (M : Set _) (G : Set _) (q : ℝ≥0∞), MeasurableSet M →
      (∀ p ∈ G, (p.2.2.field k) (Prod.mk p ⁻¹' M) ≤ q) →
      P {ω | ((F ω).cursor n).done = false ∧ pj ω ∈ G ∧
        (pj ω, ((F ω).cursor n).h) ∈ M} ≤ q * P univ := by
  intro pj M G q hM hq
  set S : Set Ω := {ω | ((F ω).cursor n).done = false} with hS
  have h := given_bound (P.restrict S) pj (fun ω => ((F ω).cursor n).h)
    (fun p => p.2.2.field k) (hF.1 n) M hM G q hq
  have h1 : P {ω | ((F ω).cursor n).done = false ∧ pj ω ∈ G ∧
      (pj ω, ((F ω).cursor n).h) ∈ M} ≤
      P.restrict S {ω | pj ω ∈ G ∧ (pj ω, ((F ω).cursor n).h) ∈ M} := by
    refine (measure_mono fun ω hω => ?_).trans (Measure.le_restrict_apply _ _)
    exact ⟨hω.2, hω.1⟩
  refine h1.trans (h.trans (mul_le_mul_right ?_ q))
  rw [Measure.restrict_apply_univ]
  exact measure_mono (subset_univ _)

end IGBlueprint.Lib.N10_7
