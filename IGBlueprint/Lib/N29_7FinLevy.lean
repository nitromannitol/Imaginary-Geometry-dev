import IGBlueprint.Lib.N22_1FinCGB
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Martingale.Convergence

/-! Conditional characters along an increasing sequence of σ-algebras converge to those of the
conditional law given the limit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

variable {Ω C : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Complex form of the upward theorem. -/
theorem tendsto_condExp_complex {G : ℕ → MeasurableSpace Ω} (hmono : Monotone G) (hle : ∀ k, G k ≤ mΩ)
    {Z : Ω → ℂ} (hZ : Integrable Z P) :
    ∀ᵐ x ∂P, Tendsto (fun k => (P[Z | G k]) x) atTop (𝓝 ((P[Z | ⨆ k, G k]) x)) := by
  let ℱ : Filtration ℕ mΩ := ⟨G, hmono, hle⟩
  have h1 := tendsto_ae_condExp (μ := P) (ℱ := ℱ) fun x => (Z x).re
  have h2 := tendsto_ae_condExp (μ := P) (ℱ := ℱ) fun x => (Z x).im
  have r1 : ∀ k, _ := fun k => Complex.reCLM.comp_condExp_comm (m := G k) hZ
  have r2 : ∀ k, _ := fun k => Complex.imCLM.comp_condExp_comm (m := G k) hZ
  have r3 := Complex.reCLM.comp_condExp_comm (m := ⨆ k, G k) hZ
  have r4 := Complex.imCLM.comp_condExp_comm (m := ⨆ k, G k) hZ
  filter_upwards [h1, h2, ae_all_iff.2 r1, ae_all_iff.2 r2, r3, r4] with x a1 a2 b1 b2 b3 b4
  have c1 : Tendsto (fun k => ((P[Z | G k]) x).re) atTop (𝓝 ((P[Z | ⨆ k, G k]) x).re) := by
    refine Tendsto.congr (fun k => (b1 k).symm) ?_
    refine Eq.subst (motive := fun y => Tendsto _ atTop (𝓝 y)) b3.symm ?_
    exact a1
  have c2 : Tendsto (fun k => ((P[Z | G k]) x).im) atTop (𝓝 ((P[Z | ⨆ k, G k]) x).im) := by
    refine Tendsto.congr (fun k => (b2 k).symm) ?_
    refine Eq.subst (motive := fun y => Tendsto _ atTop (𝓝 y)) b4.symm ?_
    exact a2
  have c3 := (Complex.continuous_ofReal.tendsto _).comp c1
  have c4 := (Complex.continuous_ofReal.tendsto _).comp c2
  have c5 := c3.add (c4.mul_const Complex.I)
  rw [Complex.re_add_im] at c5
  exact c5.congr fun k => Complex.re_add_im _

/-- The sets which are read from `X` up to null sets. -/
@[instance_reducible] def seen (P : Measure Ω) (X : Ω → C) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ B, MeasurableSet B ∧ ∀ᵐ x ∂P, x ∈ A ↔ X x ∈ B
  measurableSet_empty := ⟨∅, MeasurableSet.empty, Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl s h := by
    obtain ⟨B, hB, h1⟩ := h
    exact ⟨Bᶜ, hB.compl, h1.mono fun x hx => not_congr hx⟩
  measurableSet_iUnion s h := by
    choose B hB h1 using h
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB, ?_⟩
    filter_upwards [ae_all_iff.2 h1] with x hx
    simp only [mem_iUnion]
    exact exists_congr hx

/-- **The upward theorem for a conditional law.** -/
theorem tendsto_condLaw {E : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {G : ℕ → MeasurableSpace Ω} (hmono : Monotone G) (hle : ∀ k, G k ≤ mΩ) {X : Ω → C} (hX : Measurable X)
    (hG : ∀ k, G k ≤ seen P X) {X' : Ω → C} (hX' : Measurable[⨆ k, G k] X') (hXX : X =ᵐ[P] X')
    {Y : Ω → E} (hY : AEMeasurable Y P) {f : E → ℂ} (hf : Measurable f) (hb : ∀ g, ‖f g‖ ≤ 1) :
    ∀ᵐ x ∂P, Tendsto (fun k => (P[fun x => f (Y x) | G k]) x) atTop
      (𝓝 (∫ g, f g ∂condDistrib Y X P (X x))) := by
  have hZ : Integrable (fun x => f (Y x)) P :=
    Integrable.of_bound (hf.comp_aemeasurable hY).aestronglyMeasurable 1 (Eventually.of_forall fun x => hb _)
  have hsup : ⨆ k, G k ≤ mΩ := iSup_le hle
  have hker : StronglyMeasurable fun c => ∫ g, f g ∂condDistrib Y X P c :=
    hf.stronglyMeasurable.integral_kernel
  have key : (fun x => ∫ g, f g ∂condDistrib Y X P (X x)) =ᵐ[P] P[fun x => f (Y x) | ⨆ k, G k] := by
    have e1 := condExp_ae_eq_integral_condDistrib (μ := P) hX hY hf.stronglyMeasurable hZ
    refine ae_eq_condExp_of_forall_setIntegral_eq hsup hZ (fun s _ _ => ?_) (fun s hs _ => ?_) ?_
    · exact (integrable_condExp.congr e1).integrableOn
    · obtain ⟨B, hB, hsB⟩ := (iSup_le hG) s hs
      have hs' : s =ᵐ[P] X ⁻¹' B := by
        filter_upwards [hsB] with x hx
        exact propext hx
      rw [setIntegral_congr_set hs', setIntegral_congr_set hs',
        ← setIntegral_condExp hX.comap_le hZ ⟨B, hB, rfl⟩]
      exact integral_congr_ae (ae_restrict_of_ae (e1.mono fun x hx => hx.symm))
    · refine ⟨fun x => ∫ g, f g ∂condDistrib Y X P (X' x), hker.comp_measurable hX', ?_⟩
      filter_upwards [hXX] with x hx
      rw [hx]
  filter_upwards [tendsto_condExp_complex hmono hle hZ, key] with x h1 h2
  rw [h2]; exact h1

end IGBlueprint.Lib.N29_7Fin
