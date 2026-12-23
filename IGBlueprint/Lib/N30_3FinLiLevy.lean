import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N7_3FinGiven
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Martingale.Convergence

/-!
# Node 30.3, law at the limit: conditional laws along increasing observations

`pos_of_given`: the value which is taken has positive conditional probability. `null_of_given`: values which
are excluded by the observation have conditional probability zero. `levy_kernel`: if each observation is read
from the next one, the conditional laws of a discrete variable converge to its conditional law given all
observations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N30_3FinLi

open IGBlueprint IGBlueprint.Lib.N42_1Fin

variable {Ω X C : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C]
  {P : Measure Ω} {F : Ω → X} {J : Ω → C} {K : X → Measure C}

section Discrete

variable [Countable C] [MeasurableSingletonClass C]

omit [Countable C] in
theorem measurable_sing (hK : Measurable K) (k : C) : Measurable fun z => K z {k} :=
  (Measure.measurable_coe (measurableSet_singleton k)).comp hK

/-- **The value which is taken has positive conditional probability.** -/
theorem pos_of_given (h : Given P F J K) (hK : Measurable K) : ∀ᵐ x ∂P, K (F x) {J x} ≠ 0 := by
  have h1 : ∀ k : C, ∀ᵐ x ∂P, ¬ (F x ∈ {z | K z {k} = 0} ∧ J x ∈ ({k} : Set C)) := fun k => by
    have hm : MeasurableSet {z | K z {k} = 0} := measurable_sing hK k (measurableSet_singleton 0)
    have h2 := h.2.2.2.2 {z | K z {k} = 0} {k} hm (measurableSet_singleton k)
    have h3 : ∫⁻ x in F ⁻¹' {z | K z {k} = 0}, K (F x) {k} ∂P = 0 := by
      have h4 : (fun x => K (F x) {k}) =ᵐ[P.restrict (F ⁻¹' {z | K z {k} = 0})] fun _ => 0 :=
        (ae_restrict_mem₀ (h.1.nullMeasurableSet_preimage hm)).mono fun x hx => hx
      rw [lintegral_congr_ae h4, lintegral_zero]
    rw [h3] at h2
    exact measure_eq_zero_iff_ae_notMem.1 h2
  filter_upwards [ae_all_iff.2 h1] with x hx h0
  exact hx (J x) ⟨h0, rfl⟩

/-- **Excluded values** have conditional probability zero. -/
theorem null_of_given (h : Given P F J K) (hK : Measurable K) {E : C → Set X} (hE : ∀ k, MeasurableSet (E k))
    (hx : ∀ᵐ x ∂P, F x ∉ E (J x)) : ∀ᵐ x ∂P, ∀ k, F x ∈ E k → K (F x) {k} = 0 := by
  refine ae_all_iff.2 fun k => ?_
  have h2 := h.2.2.2.2 (E k) {k} (hE k) (measurableSet_singleton k)
  have h3 : P {ω | F ω ∈ E k ∧ J ω ∈ ({k} : Set C)} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hx.mono fun x h1 h4 => h1 ?_)
    rw [show J x = k from h4.2]
    exact h4.1
  rw [h3] at h2
  have h5 : AEMeasurable (fun x => K (F x) {k}) (P.restrict (F ⁻¹' E k)) :=
    ((measurable_sing hK k).comp_aemeasurable h.1).restrict
  have h6 := (lintegral_eq_zero_iff' h5).1 h2.symm
  exact (ae_restrict_iff'₀ (h.1.nullMeasurableSet_preimage (hE k))).1 h6

end Discrete

/-- A conditional probability given a σ-algebra which is read from `F`. -/
theorem cond_of_given {Ω X C : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace C] [MeasurableSingletonClass C] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X}
    {J : Ω → C} {K : X → Measure C} (h : Given P F J K) (hK : Measurable K) (hle : G ≤ mΩ)
    (hs : ∀ s, MeasurableSet[G] s → ∃ B : Set X, MeasurableSet B ∧ ∀ᵐ x ∂P, x ∈ s ↔ F x ∈ B)
    {F' : Ω → X} (hF' : Measurable[G] F') (he : ∀ᵐ x ∂P, F' x = F x) (k : C) :
    (fun x => (K (F x) {k}).toReal) =ᵐ[P] P[fun x => if J x = k then (1 : ℝ) else 0 | G] := by
  have hJk : NullMeasurableSet {x | J x = k} P := h.2.1.nullMeasurableSet_preimage (measurableSet_singleton k)
  have hJi : (fun x => if J x = k then (1 : ℝ) else 0) = {x | J x = k}.indicator fun _ => 1 := by
    funext x; by_cases hx : J x = k <;> simp [hx]
  have hf : Integrable (fun x => if J x = k then (1 : ℝ) else 0) P := by
    rw [hJi]; exact (integrable_const 1).indicator₀ hJk
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) := ae_of_ae_map h.1 h.2.2.2.1
  have hKF : AEMeasurable (fun x => K (F x) {k}) P := (measurable_sing hK k).comp_aemeasurable h.1
  have hg : Integrable (fun x => (K (F x) {k}).toReal) P := by
    refine Integrable.of_bound hKF.ennreal_toReal.aestronglyMeasurable 1 ?_
    filter_upwards [hp] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hf (fun s _ _ => hg.integrableOn) (fun s hsm _ => ?_) ?_
  · obtain ⟨B, hB, hsB⟩ := hs s hsm
    have e : s =ᵐ[P] F ⁻¹' B := hsB.mono fun x hx => propext hx
    rw [setIntegral_congr_set e, setIntegral_congr_set e]
    have h1 := h.2.2.2.2 B {k} hB (measurableSet_singleton k)
    have h2 : ∫ x in F ⁻¹' B, (K (F x) {k}).toReal ∂P = (∫⁻ x in F ⁻¹' B, K (F x) {k} ∂P).toReal :=
      integral_toReal hKF.restrict (ae_restrict_of_ae (hp.mono fun x hx => measure_lt_top _ _))
    have hJr : NullMeasurableSet {x | J x = k} (P.restrict (F ⁻¹' B)) :=
      hJk.mono_ac Measure.restrict_le_self.absolutelyContinuous
    rw [h2, ← h1, hJi, integral_indicator₀ hJr, Measure.restrict_restrict₀ hJr]
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    rw [inter_comm]
    rfl
  · have h3 : Measurable[G] fun x => (K (F' x) {k}).toReal := ((measurable_sing hK k).comp hF').ennreal_toReal
    exact ⟨_, h3.stronglyMeasurable, he.mono fun x hx => by
      show (K (F x) {k}).toReal = (K (F' x) {k}).toReal
      rw [hx]⟩

/-- **Conditional laws along increasing observations** converge to the conditional law given all of them. -/
theorem levy_kernel [Countable C] [MeasurableSingletonClass C] [StandardBorelSpace C] [Nonempty C]
    [IsProbabilityMeasure P] {Z : ℕ → Ω → X} {L : ℕ → X → Measure C} (h : ∀ j, Given P (Z j) J (L j))
    (hL : ∀ j, Measurable (L j)) (hr : ∀ j, Recovers P (Z (j + 1)) (Z j)) :
    ∃ K : (ℕ → X) → Measure C, Given P (fun x j => Z j x) J K ∧ Measurable K ∧
      (∀ w, IsProbabilityMeasure (K w)) ∧ ∀ᵐ x ∂P, ∀ k, Tendsto (fun j => (L j (Z j x) {k}).toReal) atTop
        (𝓝 (K (fun j => Z j x) {k}).toReal) := by
  have hZ : ∀ j, AEMeasurable (Z j) P := fun j => (h j).1
  have hJ : AEMeasurable J P := (h 0).2.1
  let Z' : ℕ → Ω → X := fun j => (hZ j).mk (Z j)
  have hZ' : ∀ j, Measurable (Z' j) := fun j => (hZ j).measurable_mk
  have heZ : ∀ j, ∀ᵐ x ∂P, Z' j x = Z j x := fun j => (hZ j).ae_eq_mk.mono fun x hx => hx.symm
  let R' : Ω → ℕ → X := fun x j => Z' j x
  have hR' : Measurable R' := measurable_pi_iff.2 hZ'
  have heR : ∀ᵐ x ∂P, R' x = fun j => Z j x := (ae_all_iff.2 heZ).mono fun x hx => funext hx
  have hJ' : Measurable (hJ.mk J) := hJ.measurable_mk
  let K : Kernel (ℕ → X) C := condDistrib (hJ.mk J) R' P
  have hG' : N7_3Fin.CL P (fun x j => Z j x) J K := by
    refine N7_3Fin.CL.congr (F := R') (G := hJ.mk J) (N7_3Fin.cl_of_map_eq hR'.aemeasurable hJ'.aemeasurable ?_)
      heR hJ.ae_eq_mk.symm
    exact (compProd_map_condDistrib hR'.aemeasurable hJ'.aemeasurable).symm
  have hG : Given P (fun x j => Z j x) J K := hG'.given
  refine ⟨fun w => K w, hG, K.measurable, fun w => inferInstance, ae_all_iff.2 fun k => ?_⟩
  let ℱ : Filtration ℕ mΩ := ⟨fun j => readSigma P (Z j), monotone_nat_of_le_succ fun j => by
    obtain ⟨-, f, hf, he⟩ := hr j
    exact readSigma_mono_of hf (he.mono fun x hx => hx.symm), fun j => readSigma_le _⟩
  have hsup : ⨆ j, (ℱ j : MeasurableSpace Ω) ≤ readSigma P fun x j => Z j x := iSup_le fun j =>
    readSigma_mono_of (measurable_pi_apply j) (ae_of_all _ fun x => rfl)
  have hseen : ∀ {Y : Type} [MeasurableSpace Y] {Q : Ω → Y} (s : Set Ω), MeasurableSet[readSigma P Q] s →
      ∃ B : Set Y, MeasurableSet B ∧ ∀ᵐ x ∂P, x ∈ s ↔ Q x ∈ B := fun s hs => by
    obtain ⟨-, _, ⟨B, hB, rfl⟩, h1⟩ := mem_readSigma.1 hs
    exact ⟨B, hB, h1⟩
  have hF : ∀ j, Measurable[ℱ j] (Z' j) := fun j =>
    measurable_readSigma_of measurable_id (hZ' j) (heZ j)
  have h1 := ae_all_iff.2 fun j => cond_of_given (h j) (hL j) (ℱ.le j) hseen (hF j) (heZ j) k
  have h2 := cond_of_given (K := fun w => K w) hG K.measurable (iSup_le ℱ.le) (fun s hs => hseen s (hsup s hs))
    (F' := R') (@measurable_pi_iff _ _ _ (⨆ j, (ℱ j : MeasurableSpace Ω)) _ _ |>.2 fun j =>
      (hF j).mono (le_iSup (fun j => (ℱ j : MeasurableSpace Ω)) j) le_rfl) heR k
  have h3 := tendsto_ae_condExp (μ := P) (ℱ := ℱ) fun x => if J x = k then (1 : ℝ) else 0
  filter_upwards [h1, h2, h3] with x a1 a2 a3
  rw [← a2] at a3
  exact a3.congr fun j => (a1 j).symm

end IGBlueprint.Lib.N30_3FinLi
