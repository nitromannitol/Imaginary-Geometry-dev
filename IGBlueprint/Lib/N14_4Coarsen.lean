import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.CurveBorel

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-- A conditional law which depends only on a coarser observation is also a conditional law
given that observation. No global measurability of the specified kernel on the smaller
observation space is required: the standard-Borel factor theorem supplies an a.e. version. -/
theorem given_coarsen {Ω X Y Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {T : X → Z} (hF : Measurable F) (hG : Measurable G)
    (hT : Measurable T) {K : Z → Measure Y} (h : Given P F G (K ∘ T)) : Given P (T ∘ F) G K := by
  let U := T ∘ F
  have hU : Measurable U := hT.comp hF
  have hA : AEMeasurable (fun ω => K (U ω)) P := h.2.2.1.comp_measurable hF
  let Q := hA.mk (fun ω => K (U ω))
  have hQ : Measurable Q := hA.measurable_mk
  have heq : ∀ᵐ ω ∂P, Q ω = K (U ω) := hA.ae_eq_mk.symm
  have hrect (A : Set Z) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      P {ω | U ω ∈ A ∧ G ω ∈ B} = ∫⁻ ω in U ⁻¹' A, Q ω B ∂P := by
    have hh := h.2.2.2.2 (T ⁻¹' A) B (hA.preimage hT) hB
    change P {ω | F ω ∈ T ⁻¹' A ∧ G ω ∈ B} = _
    rw [hh]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae heq] with ω hω
    exact congrArg (fun m : Measure Y => m B) hω.symm
  have hcond := AeFactor.conditional_of_ae (π := id) measurable_id hU (G := G) hG
    (Eventually.of_forall fun _ => rfl) (fun B hB => (Measure.measurable_coe hB).comp hQ)
    heq hrect (R := fun z Q => Q = K z) heq
  simp only [Measure.map_id] at hcond
  obtain ⟨κ, hκ, hκK⟩ := hcond
  exact N14_1.given_kernel_congr hκ hκK

/-- Erasing one site is a measurable coordinate operation. -/
theorem measurable_eraseAt {n : ℕ} (i : Fin n) : Measurable (eraseAt i : (Fin n → Curve) → Fin n → Curve) := by
  classical
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst j
    simp only [eraseAt, Function.update_self]
    exact measurable_const
  · simp only [eraseAt, Function.update_of_ne h]
    exact measurable_pi_apply j

/-- In an ordered stack of at least two sites the law of the leftmost curve given its first
neighbor is the outside-left shore law. The other sites can be discarded from the
conditioning data without a global measurable version of the shore kernel. -/
theorem given_first_neighbor {n : ℕ} (hn : 2 ≤ n) {k : ℝ} {w : Word} {μ : Measure (Fin n → Curve)}
    (h : OrderedLaw k w μ) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    Given μ (fun a => a i1) (fun a => a i0) (fun y => shoreLaw k w (alongRay .left) y true false) := by
  intro i0 i1
  haveI := h.1
  let T := fun a : Fin n → Curve => a i1
  let K := fun y : Curve => shoreLaw k w (alongRay .left) y true false
  have heq : resample k w i0 = K ∘ T := by
    funext a
    have hn1 : 1 < n := by omega
    have hn' : 1 ≠ n := by omega
    simp [resample, i0, i1, K, T, hn1, hn']
  have hgiven := h.2.2 i0
  rw [heq] at hgiven
  have hcoarse := given_coarsen (measurable_eraseAt i0) (measurable_pi_apply i0) (measurable_pi_apply i1) hgiven
  have hT : T ∘ eraseAt i0 = T := by
    funext a
    change Function.update a i0 (Curve.const (pt 0)) i1 = a i1
    exact Function.update_of_ne (show i1 ≠ i0 by intro h; have := congrArg Fin.val h; contradiction) _ _
  rw [hT] at hcoarse
  exact hcoarse

end IGBlueprint.Lib.N14_4
