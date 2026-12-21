import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N22_1ProperRetainedReconstruct
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1FixedSeamKernels
import IGBlueprint.Lib.N22_1ForwardSeamLaw
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N22_1Exhaust
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_1CutBank
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N29_2AlignedSequence
import IGBlueprint.Lib.N4_6FieldCompose

/-! Local conditional independence of compact exits from the ambient field `h`
given `b.gauge.localize O h`:

1. `condIndep_of_given_same_restrict`: 6-line disintegration lemma showing that if
   `Given J R Prod.snd K` and `∀ᵐ x ∂J, Given (K (R x)) L id Q`, then on any
   `L`-measurable slice `{L x.2 ∈ S}`, `R` and `x.2` are conditionally independent
   given `L x.2` with kernel `Q`.
2. `condIndep_single_proper`: proper-domain single-exit CI from `reverse_exit_certificates_with_proper`
   (taking exact `n22_1` hypotheses explicitly — zero `sorryAx`).
3. `condIndep_single_plane`: whole-plane single-exit CI from `exists_absolute_exit_with_source`
   + `forward_seam_law` + `N29_1AlignmentOrbit.aligned_index_add` + `N28_3RestartAlignment`
   (100% unconditional from strict `n21_2`/`n21_3`).
4. `condIndep_exhaust_single`: lift from a single exit window `W_k` to the entire local
   exhaustion sequence `k ↦ Ray.stop ... (exhauster O_i^0 k) γ'_i` via π-λ.
5. `condIndep_family_of_independentOver`: lift from single labels to the joint tuple
   `i ↦ E_i` via `IndependentOver P h γ`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N25_1

open N20_0 N21_2 N22_1 N25_2 N25_2Pin N28_3 N29_1

/-- Generic conditional independence predicate: `E` and `h` are conditionally independent
given `L ∘ h` via a Markov kernel `Q : Kernel F_loc F_amb` (`Given P (L ∘ h) h Q`). -/
def CondIndepGivenKernel {Ω X F_loc F_amb : Type}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace F_loc] [MeasurableSpace F_amb]
    (P : Measure Ω) (E : Ω → X) (h : Ω → F_amb) (L : F_amb → F_loc) (Q : Kernel F_loc F_amb) : Prop :=
  ∀ (f : X → ℝ≥0∞) (g : F_amb → ℝ≥0∞), Measurable f → Measurable g →
    (∫⁻ x, f (E x) * g (h x) ∂P) = ∫⁻ x, f (E x) * (∫⁻ T, g T ∂Q (L (h x))) ∂P

/-- Core 6-line disintegration lemma: if `Given J R Prod.snd K` and for `J`-a.e. `x`,
`Given (K (R x)) L id Q`, then on any `L`-measurable slice `{x | L x.2 ∈ S}`,
`R` and `x.2` are conditionally independent given `L x.2` with kernel `Q`! -/
theorem condIndep_of_given_same_restrict {R_ty M_ty F_loc F_amb : Type}
    [MeasurableSpace R_ty] [MeasurableSpace M_ty] [MeasurableSpace F_loc] [MeasurableSpace F_amb]
    {J : Measure (R_ty × F_amb)} {R : R_ty × F_amb → M_ty}
    {L : F_amb → F_loc} (hL : Measurable L)
    {K : Kernel M_ty F_amb} [IsMarkovKernel K]
    {Q : Kernel F_loc F_amb} [IsMarkovKernel Q]
    (hJK : Given J R Prod.snd K)
    (hKQ : ∀ᵐ x ∂J, Given (K (R x)) L id Q)
    {S : Set F_loc} (hS : MeasurableSet S) :
    CondIndepGivenKernel (J.restrict {x | L x.2 ∈ S}) R Prod.snd L Q := by
  intro f g hf hg
  have hS_set : MeasurableSet {x : R_ty × F_amb | L x.2 ∈ S} := (hL.comp measurable_snd) hS
  have hS_amb : MeasurableSet (L ⁻¹' S) := hL hS
  -- Helper: `∫⁻ x, f (R x) * h (x.2) ∂J = ∫⁻ x, f (R x) * (∫⁻ T, h T ∂K (R x)) ∂J`
  have hdis : ∀ (h : F_amb → ℝ≥0∞), Measurable h →
      (∫⁻ x, f (R x) * h x.2 ∂J) = ∫⁻ x, f (R x) * (∫⁻ T, h T ∂K (R x)) ∂J := fun h hh => by
    refine Measurable.ennreal_induction (P := fun f =>
        (∫⁻ x, f (R x) * h x.2 ∂J) = ∫⁻ x, f (R x) * (∫⁻ T, h T ∂K (R x)) ∂J)
      ?_ ?_ ?_ hf
    · intro c A hA
      have h1 : (fun x => A.indicator (fun _ => c) (R x) * h x.2) =
          (R ⁻¹' A).indicator (fun x => c * h x.2) := by
        funext x; by_cases hx : R x ∈ A <;> simp [hx]
      have h2 : (fun x => A.indicator (fun _ => c) (R x) * ∫⁻ T, h T ∂K (R x)) =
          (R ⁻¹' A).indicator (fun x => c * ∫⁻ T, h T ∂K (R x)) := by
        funext x; by_cases hx : R x ∈ A <;> simp [hx]
      rw [h1, h2, lintegral_indicator₀ (hJK.1.nullMeasurableSet_preimage hA),
        lintegral_indicator₀ (hJK.1.nullMeasurableSet_preimage hA),
        lintegral_const_mul'' c (hh.comp measurable_snd).aemeasurable,
        lintegral_const_mul'' c ((MeasureTheory.Measurable.lintegral_kernel_prod_right
          (hh.comp measurable_snd)).comp_aemeasurable hJK.1.restrict)]
      congr 1
      exact setLIntegral_given_kernel hJK hA hh
    · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
      have h1 : (fun x => (f₁ + f₂) (R x) * h x.2) =
          (fun x => f₁ (R x) * h x.2) + fun x => f₂ (R x) * h x.2 := by
        funext x; simp [add_mul]
      have h2 : (fun x => (f₁ + f₂) (R x) * ∫⁻ T, h T ∂K (R x)) =
          (fun x => f₁ (R x) * ∫⁻ T, h T ∂K (R x)) + fun x => f₂ (R x) * ∫⁻ T, h T ∂K (R x) := by
        funext x; simp [add_mul]
      rw [h1, h2, lintegral_add_left' ((hf₁.comp_aemeasurable hJK.1).mul (hh.comp measurable_snd).aemeasurable),
        lintegral_add_left' ((hf₁.comp_aemeasurable hJK.1).mul
          ((MeasureTheory.Measurable.lintegral_kernel_prod_right (hh.comp measurable_snd)).comp_aemeasurable hJK.1)),
        ih₁, ih₂]
    · intro fn hfn hmono ih
      have h1 : (fun x => (⨆ n, fn n) (R x) * h x.2) = fun x => ⨆ n, fn n (R x) * h x.2 := by
        funext x; simp [ENNReal.iSup_mul]
      have h2 : (fun x => (⨆ n, fn n) (R x) * ∫⁻ T, h T ∂K (R x)) =
          fun x => ⨆ n, fn n (R x) * ∫⁻ T, h T ∂K (R x) := by
        funext x; simp [ENNReal.iSup_mul]
      rw [h1, h2, lintegral_iSup' (fun n => (hfn n |>.comp_aemeasurable hJK.1).mul (hh.comp measurable_snd).aemeasurable)
          (ae_of_all _ fun x m n hmn => mul_le_mul_right' (hmono hmn (R x)) _),
        lintegral_iSup' (fun n => (hfn n |>.comp_aemeasurable hJK.1).mul
          ((MeasureTheory.Measurable.lintegral_kernel_prod_right (hh.comp measurable_snd)).comp_aemeasurable hJK.1))
          (ae_of_all _ fun x m n hmn => mul_le_mul_right' (hmono hmn (R x)) _)]
      exact iSup_congr ih
  let g₁ : F_amb → ℝ≥0∞ := (L ⁻¹' S).indicator g
  let g₂ : F_amb → ℝ≥0∞ := (L ⁻¹' S).indicator (fun T => ∫⁻ T', g T' ∂Q (L T))
  have hg₁ : Measurable g₁ := hg.indicator hS_amb
  have hg₂ : Measurable g₂ :=
    ((MeasureTheory.Measurable.lintegral_kernel_prod_right (hg.comp measurable_snd)).comp hL).indicator hS_amb
  have hlhs : (∫⁻ x in {x | L x.2 ∈ S}, f (R x) * g x.2 ∂J) = ∫⁻ x, f (R x) * g₁ x.2 ∂J := by
    rw [← lintegral_indicator hS_set]; congr 1; funext x
    by_cases hx : L x.2 ∈ S <;> simp [g₁, hx]
  have hrhs : (∫⁻ x in {x | L x.2 ∈ S}, f (R x) * (∫⁻ T, g T ∂Q (L x.2)) ∂J) =
      ∫⁻ x, f (R x) * g₂ x.2 ∂J := by
    rw [← lintegral_indicator hS_set]; congr 1; funext x
    by_cases hx : L x.2 ∈ S <;> simp [g₂, hx]
  rw [hlhs, hrhs, hdis g₁ hg₁, hdis g₂ hg₂]
  refine lintegral_congr_ae ?_
  filter_upwards [hKQ] with x hx
  congr 1
  rw [lintegral_indicator hS_amb, lintegral_indicator hS_amb]
  exact setLIntegral_given_kernel hx hS hg

/-- Coarsening the conditioning variable from `L_small = restrict ∘ L_big` to `L_big`:
if `E` and `h` are conditionally independent given `L_small ∘ h`, and `L_small = π ∘ L_big`,
then `E` and `h` are conditionally independent given `L_big ∘ h`! -/
theorem condIndep_of_factor {Ω X F₁ F₂ F_amb : Type}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace F₁] [MeasurableSpace F₂]
    [MeasurableSpace F_amb] [StandardBorelSpace F_amb] [Nonempty F_amb]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Ω → X} (hE : AEMeasurable E P) {h : Ω → F_amb} (hh : Measurable h)
    {L₁ : F_amb → F₁} (hL₁ : Measurable L₁)
    {L₂ : F_amb → F₂} (hL₂ : Measurable L₂)
    {π : F₂ → F₁} (hπ : Measurable π) (hfac : ∀ T, π (L₂ T) = L₁ T)
    {Q₁ : Kernel F₁ F_amb} [IsMarkovKernel Q₁]
    (hG₁ : Given P (L₁ ∘ h) h Q₁)
    (hCI₁ : CondIndepGivenKernel P E h L₁ Q₁) :
    let Q₂ := condDistrib h (L₂ ∘ h) P
    Given P (L₂ ∘ h) h Q₂ ∧ CondIndepGivenKernel P E h L₂ Q₂ := by
  intro Q₂
  have hG₂ : Given P (L₂ ∘ h) h Q₂ := given_condDistrib (hL₂.comp hh).aemeasurable hh.aemeasurable
  refine ⟨hG₂, fun f g hf hg => ?_⟩
  let g' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', g T' ∂Q₂ (L₂ T)
  have hg' : Measurable g' :=
    (MeasureTheory.Measurable.lintegral_kernel_prod_right (hg.comp measurable_snd)).comp hL₂
  rw [hCI₁ f g hf hg, hCI₁ f g' hf hg']
  let Φ₁ : F₁ → ℝ≥0∞ := fun u => ∫⁻ T, g T ∂Q₁ u
  let Φ₂ : F₁ → ℝ≥0∞ := fun u => ∫⁻ T, g' T ∂Q₁ u
  have hΦ₁ : Measurable Φ₁ := MeasureTheory.Measurable.lintegral_kernel_prod_right (hg.comp measurable_snd)
  have hΦ₂ : Measurable Φ₂ := MeasureTheory.Measurable.lintegral_kernel_prod_right (hg'.comp measurable_snd)
  haveI : IsProbabilityMeasure (P.map (L₁ ∘ h)) := Measure.isProbabilityMeasure_map (hL₁.comp hh).aemeasurable
  have hΦ_ae : ∀ᵐ u ∂(P.map (L₁ ∘ h)), Φ₁ u = Φ₂ u := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hΦ₁ hΦ₂ fun A hA _ => ?_
    rw [setLIntegral_map hA hΦ₁ (hL₁.comp hh).aemeasurable,
      setLIntegral_map hA hΦ₂ (hL₁.comp hh).aemeasurable]
    have hpre : (L₁ ∘ h) ⁻¹' A = (L₂ ∘ h) ⁻¹' (π ⁻¹' A) := by
      ext x; simp [hfac]
    rw [← setLIntegral_given_kernel hG₁ hA hg, ← setLIntegral_given_kernel hG₁ hA hg',
      hpre, setLIntegral_given_kernel hG₂ (hπ hA) hg]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_ae_map (hL₁.comp hh).aemeasurable hΦ_ae] with x hx
  change f (E x) * Φ₁ (L₁ (h x)) = f (E x) * Φ₂ (L₁ (h x))
  rw [hx]

/-- Lifting `CondIndepGivenKernel` from single labels to a finite family `Fin n`
via `IndependentOver P h γ`! -/
theorem condIndep_family_of_independentOver {Ω F_loc F_amb : Type} {n : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace F_loc] [MeasurableSpace F_amb]
    [StandardBorelSpace F_amb] [Nonempty F_amb]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → F_amb} (hh : Measurable h)
    {L : F_amb → F_loc} (hL : Measurable L)
    {γ : Ω → Fin n → Ray} (hγ : AEMeasurable γ P)
    (hInd : IndependentOver P h γ)
    {X : Type} [MeasurableSpace X]
    (Φ : Fin n → F_amb → Ray → X) (hΦ : ∀ i, Measurable (Function.uncurry (Φ i)))
    (hSingle : ∀ i : Fin n,
      CondIndepGivenKernel P (fun x => Φ i (h x) (γ x i)) h L (condDistrib h (L ∘ h) P)) :
    CondIndepGivenKernel P (fun x i => Φ i (h x) (γ x i)) h L (condDistrib h (L ∘ h) P) := by
  let E : Ω → Fin n → X := fun x i => Φ i (h x) (γ x i)
  have hEm : AEMeasurable E P :=
    aemeasurable_pi_iff.2 fun i => (hΦ i).comp_aemeasurable (hh.aemeasurable.prodMk ((measurable_pi_apply i).comp_aemeasurable hγ))
  let Q := condDistrib h (L ∘ h) P
  have hGQ : Given P (L ∘ h) h Q := given_condDistrib (hL.comp hh).aemeasurable hh.aemeasurable
  obtain ⟨K_h, hKh_given, hKh_ind⟩ := hInd
  -- Step 1: Prove the identity on product indicator functions `f(e) = ∏ i, (S i).indicator 1 (e i)`!
  have hprod : ∀ (S : Fin n → Set X), (∀ i, MeasurableSet (S i)) →
      ∀ (g : F_amb → ℝ≥0∞), Measurable g →
        (∫⁻ x, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * g (h x) ∂P) =
        ∫⁻ x, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) *
          (∫⁻ T, g T ∂Q (L (h x))) ∂P := by
    intro S hS g hg
    haveI : IsProbabilityMeasure (P.map h) := Measure.isProbabilityMeasure_map hh.aemeasurable
    haveI : IsProbabilityMeasure (P.map (L ∘ h)) := Measure.isProbabilityMeasure_map (hL.comp hh).aemeasurable
    -- For each `i`, get `φ i : F_loc → ℝ≥0∞` via `Measure.rnDeriv`!
    have hφ_ex : ∀ i : Fin n, ∃ φ : F_loc → ℝ≥0∞, Measurable φ ∧
        ∀ (B : Set F_amb), MeasurableSet B →
          (∫⁻ x in h ⁻¹' B, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i) ∂P) =
          ∫⁻ x in h ⁻¹' B, φ (L (h x)) ∂P := fun i => by
      let μ_i : Measure F_loc := (P.restrict ((fun x => E x i) ⁻¹' S i)).map (L ∘ h)
      have hμ_le : μ_i ≤ P.map (L ∘ h) :=
        Measure.map_mono_of_le (hL.comp hh) Measure.restrict_le_self
      have hμ_ac : μ_i ≪ P.map (L ∘ h) := Measure.absolutelyContinuous_of_le hμ_le
      haveI : IsFiniteMeasure μ_i := isFiniteMeasure_of_le (P.map (L ∘ h)) hμ_le
      let φ : F_loc → ℝ≥0∞ := μ_i.rnDeriv (P.map (L ∘ h))
      have hφ_m : Measurable φ := Measure.measurable_rnDeriv _ _
      refine ⟨φ, hφ_m, fun B hB => ?_⟩
      have h1 : (∫⁻ x in h ⁻¹' B, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i) ∂P) =
          ∫⁻ x, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x) ∂P := by
        rw [← lintegral_indicator (hh hB)]
        congr 1; funext x; by_cases hx : h x ∈ B <;> simp [hx]
      rw [h1, hSingle i _ _ (measurable_const.indicator (hS i)) (measurable_const.indicator hB)]
      have hQB : ∀ u : F_loc, (∫⁻ T, B.indicator (fun _ => (1 : ℝ≥0∞)) T ∂Q u) = Q u B := fun u => by
        rw [lintegral_indicator_const hB, mul_one]
      simp_rw [hQB]
      have h2 : (∫⁻ x, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i) * Q (L (h x)) B ∂P) =
          ∫⁻ u, Q u B ∂μ_i := by
        rw [lintegral_map (Kernel.measurable_coe Q hB) (hL.comp hh)]
        have hEi : NullMeasurableSet ((fun x => E x i) ⁻¹' S i) P :=
          ((measurable_pi_apply i).comp_aemeasurable hEm).nullMeasurableSet_preimage (hS i)
        rw [← lintegral_indicator₀ hEi]
        congr 1; funext x
        by_cases hx : E x i ∈ S i <;> simp [hx]
      rw [h2, ← Measure.withDensity_rnDeriv_eq μ_i (P.map (L ∘ h)) hμ_ac,
        lintegral_withDensity_eq_lintegral_mul _ hφ_m (Kernel.measurable_coe Q hB),
        lintegral_map (hφ_m.mul (Kernel.measurable_coe Q hB)) (hL.comp hh)]
      -- Now use `hGQ` (`Given P (L ∘ h) h Q`) to rewrite `∫⁻ x, φ (L (h x)) * Q (L (h x)) B ∂P = ∫⁻ x in h ⁻¹' B, φ (L (h x)) ∂P`!
      have h3 : (∫⁻ x, φ (L (h x)) * Q (L (h x)) B ∂P) =
          ∫⁻ x, φ (L (h x)) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x) ∂P := by
        refine (Measurable.ennreal_induction (P := fun ψ =>
            (∫⁻ x, ψ (L (h x)) * Q (L (h x)) B ∂P) =
              ∫⁻ x, ψ (L (h x)) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x) ∂P) ?_ ?_ ?_ hφ_m)
        · intro c A hA
          have hL1 : (fun x => A.indicator (fun _ => c) (L (h x)) * Q (L (h x)) B) =
              ((L ∘ h) ⁻¹' A).indicator (fun x => c * Q (L (h x)) B) := by
            funext x; by_cases hx : L (h x) ∈ A <;> simp [hx]
          have hL2 : (fun x => A.indicator (fun _ => c) (L (h x)) * B.indicator (fun _ => 1) (h x)) =
              ((L ∘ h) ⁻¹' A).indicator (fun x => c * B.indicator (fun _ => 1) (h x)) := by
            funext x; by_cases hx : L (h x) ∈ A <;> simp [hx]
          rw [hL1, hL2, lintegral_indicator ((hL.comp hh) hA), lintegral_indicator ((hL.comp hh) hA),
            lintegral_const_mul _ ((Kernel.measurable_coe Q hB).comp (hL.comp hh)),
            lintegral_const_mul _ ((measurable_const.indicator hB).comp hh)]
          congr 1
          have := setLIntegral_given_kernel hGQ hA (measurable_const.indicator hB : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))))
          simpa [lintegral_indicator_const hB] using this.symm
        · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
          simp_rw [Pi.add_apply, add_mul]
          rw [lintegral_add_left ((hf₁.comp (hL.comp hh)).mul ((Kernel.measurable_coe Q hB).comp (hL.comp hh))),
            lintegral_add_left ((hf₁.comp (hL.comp hh)).mul ((measurable_const.indicator hB).comp hh)),
            ih₁, ih₂]
        · intro fn hfn hmono ih
          simp_rw [iSup_apply, ENNReal.iSup_mul]
          rw [lintegral_iSup (fun k => ((hfn k).comp (hL.comp hh)).mul ((Kernel.measurable_coe Q hB).comp (hL.comp hh)))
              (fun k m hkm x => mul_le_mul_right' (hmono hkm _) _),
            lintegral_iSup (fun k => ((hfn k).comp (hL.comp hh)).mul ((measurable_const.indicator hB).comp hh))
              (fun k m hkm x => mul_le_mul_right' (hmono hkm _) _)]
          exact iSup_congr ih
      rw [h3, ← lintegral_indicator (hh hB)]
      congr 1; funext x; by_cases hx : h x ∈ B <;> simp [hx]
    choose φ hφ_m hφ_eq using hφ_ex
    -- Now use `K_h` (`Given P h γ K_h` + `iIndepFun` under `K_h T`) to show:
    -- `∀ᵐ T ∂P.map h, (K_h T) {z | ∀ i, Φ i T (z i) ∈ S i} = ∏ i, φ i (L T)`!
    -- Wait: first build a Markov version `K_h' : Kernel F_amb (Fin n → Ray)` from `K_h` (or use `Given` directly via `K_h`!).
    -- Even better: for `P.map h`-a.e. `T`, `(K_h T) {z | Φ i T (z i) ∈ S i} = φ i (L T)` for all `i`!
    -- Let `M_i T := (K_h T) {z | Φ i T (z i) ∈ S i}`!
    have hK_eval : ∀ i : Fin n, ∀ᵐ T ∂(P.map h),
        (K_h T) {z : Fin n → Ray | Φ i T (z i) ∈ S i} = φ i (L T) := fun i => by
      -- Since `K_h` is `AEMeasurable` on `P.map h`, pick its measurable version `K_m := hKh_given.2.2.1.mk K_h`!
      -- Actually, for any `B : Set F_amb`, by `Given P h γ K_h` applied to `{(T, z) | T ∈ B ∧ Φ i T (z i) ∈ S i}`:
      -- Wait: `Given` only states rectangles `A × B`, so lift to arbitrary measurable sets `C ⊆ F_amb × (Fin n → Ray)`
      -- by `MeasurableSpace.induction_on_inter` (standard compProd uniqueness for `Given`)!
      have hcomp_eq : ∀ (C : Set (F_amb × (Fin n → Ray))), MeasurableSet C →
          P {x | (h x, γ x) ∈ C} = ∫⁻ T, K_h T (Prod.mk T ⁻¹' C) ∂(P.map h) := by
        intro C hC
        -- Compare two measures on `F_amb × (Fin n → Ray)`:
        -- `μ₁ := P.map (fun x => (h x, γ x))` and `μ₂ := (P.map h) ⊗ₘ K_m`!
        let K_m : F_amb → Measure (Fin n → Ray) := hKh_given.2.2.1.mk K_h
        have hKm_m : Measurable K_m := hKh_given.2.2.1.measurable_mk
        have hKm_ae : K_h =ᵐ[P.map h] K_m := hKh_given.2.2.1.ae_eq_mk
        have hKm_prob : ∀ᵐ T ∂(P.map h), IsProbabilityMeasure (K_m T) := by
          filter_upwards [hKh_given.2.2.2.1, hKm_ae] with T h1 h2; rwa [← h2]
        let K_ker : Kernel F_amb (Fin n → Ray) :=
          { toFun := fun T => if IsProbabilityMeasure (K_m T) then K_m T else Measure.dirac (fun _ => default)
            measurable' := by
              -- Even simpler: `K_m T univ = 1` is measurable!
              have hset : MeasurableSet {T : F_amb | K_m T univ = 1} :=
                (Measure.measurable_coe MeasurableSet.univ).comp hKm_m (measurableSet_singleton 1)
              have heq : (fun T => if IsProbabilityMeasure (K_m T) then K_m T else Measure.dirac (fun _ => default)) =
                  fun T => if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default) := by
                funext T
                by_cases h1 : K_m T univ = 1
                · have : IsProbabilityMeasure (K_m T) := ⟨h1⟩; simp [h1, this]
                · have : ¬ IsProbabilityMeasure (K_m T) := fun hp => h1 hp.measure_univ
                  simp [h1, this]
              rw [heq]
              exact Measurable.ite hset hKm_m measurable_const }
        haveI : IsMarkovKernel K_ker := ⟨fun T => by
          dsimp only [K_ker]; split_ifs with h1; exact h1; infer_instance⟩
        have hKker_ae : K_h =ᵐ[P.map h] (fun T => (K_ker T : Measure (Fin n → Ray))) := by
          filter_upwards [hKm_ae, hKm_prob] with T h1 h2
          dsimp only [K_ker]; rw [if_pos h2, h1]
        have hprod_eq : P.map (fun x => (h x, γ x)) = (P.map h) ⊗ₘ K_ker := by
          refine Measure.ext_prod fun A B hA hB => ?_
          rw [Measure.map_apply_of_aemeasurable (hh.aemeasurable.prodMk hγ) (hA.prod hB),
            Measure.compProd_apply_prod hA hB]
          have hpre : (fun x => (h x, γ x)) ⁻¹' (A ×ˢ B) = {x | h x ∈ A ∧ γ x ∈ B} := rfl
          rw [hpre, hKh_given.2.2.2.2 A B hA hB]
          have h1 : (∫⁻ T in A, K_ker T B ∂P.map h) = ∫⁻ x in h ⁻¹' A, K_ker (h x) B ∂P :=
            setLIntegral_map hA (Kernel.measurable_coe K_ker hB) hh.aemeasurable
          rw [h1]
          refine setLIntegral_congr_fun (hh hA) ?_
          filter_upwards [ae_of_ae_map hh.aemeasurable hKker_ae] with x hx _
          rw [hx]
        have hlhs : P {x | (h x, γ x) ∈ C} = (P.map (fun x => (h x, γ x))) C :=
          (Measure.map_apply_of_aemeasurable (hh.aemeasurable.prodMk hγ) hC).symm
        rw [hlhs, hprod_eq, Measure.compProd_apply hC]
        refine lintegral_congr_ae ?_
        filter_upwards [hKker_ae] with T hT
        rw [hT]
      let C_i : Set (F_amb × (Fin n → Ray)) := {p | Φ i p.1 (p.2 i) ∈ S i}
      have hCi_m : MeasurableSet C_i :=
        ((hΦ i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))) (hS i)
      -- Use `K_ker` to get a measurable version of `T ↦ K_h T {z | Φ i T (z i) ∈ S i}`!
      let K_m : F_amb → Measure (Fin n → Ray) := hKh_given.2.2.1.mk K_h
      have hKm_m : Measurable K_m := hKh_given.2.2.1.measurable_mk
      have hKm_ae : K_h =ᵐ[P.map h] K_m := hKh_given.2.2.1.ae_eq_mk
      have hKm_prob : ∀ᵐ T ∂(P.map h), IsProbabilityMeasure (K_m T) := by
        filter_upwards [hKh_given.2.2.2.1, hKm_ae] with T h1 h2; rwa [← h2]
      let K_ker : Kernel F_amb (Fin n → Ray) :=
        { toFun := fun T => if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default)
          measurable' := Measurable.ite ((Measure.measurable_coe MeasurableSet.univ).comp hKm_m (measurableSet_singleton 1))
            hKm_m measurable_const }
      haveI : IsMarkovKernel K_ker := ⟨fun T => by
        dsimp only [K_ker]; split_ifs with h1; exact ⟨h1⟩; infer_instance⟩
      have hKker_ae : K_h =ᵐ[P.map h] (fun T => (K_ker T : Measure (Fin n → Ray))) := by
        filter_upwards [hKm_ae, hKm_prob] with T h1 h2
        dsimp only [K_ker]; rw [if_pos h2.measure_univ, h1]
      have hF_m : Measurable (fun T : F_amb => K_ker T (Prod.mk T ⁻¹' C_i)) :=
        Kernel.measurable_kernel_prodMk_left hCi_m
      have heq_ae : (fun T : F_amb => K_ker T (Prod.mk T ⁻¹' C_i)) =ᵐ[P.map h] fun T => φ i (L T) := by
        refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hF_m ((hφ_m i).comp hL) fun B hB _ => ?_
        have h1 : (∫⁻ T in B, K_ker T (Prod.mk T ⁻¹' C_i) ∂P.map h) =
            ∫⁻ T, K_h T (Prod.mk T ⁻¹' ((B ×ˢ univ) ∩ C_i)) ∂P.map h := by
          rw [← lintegral_indicator hB]
          refine lintegral_congr_ae ?_
          filter_upwards [hKker_ae] with T hT
          by_cases hTB : T ∈ B
          · simp only [indicator_of_mem hTB, hT]
            congr 1; ext z; simp [hTB]
          · simp only [indicator_of_notMem hTB]
            have hempty : Prod.mk T ⁻¹' ((B ×ˢ univ) ∩ C_i) = ∅ := by ext z; simp [hTB]
            rw [hempty, measure_empty]
        rw [h1, ← hcomp_eq ((B ×ˢ univ) ∩ C_i) ((hB.prod MeasurableSet.univ).inter hCi_m)]
        have h2 : P {x | (h x, γ x) ∈ (B ×ˢ univ) ∩ C_i} =
            ∫⁻ x in h ⁻¹' B, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i) ∂P := by
          have hEi : NullMeasurableSet ((fun x => E x i) ⁻¹' S i) P :=
            ((measurable_pi_apply i).comp_aemeasurable hEm).nullMeasurableSet_preimage (hS i)
          have hind : (fun x => (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) =
              ((fun x => E x i) ⁻¹' S i).indicator (fun _ => 1) := by
            funext x; by_cases hx : E x i ∈ S i <;> simp [hx]
          rw [hind, lintegral_indicator_const₀ hEi.restrict, one_mul, Measure.restrict_apply₀ hEi]
          congr 1; ext x; simp [C_i, E, and_comm]
        rw [h2, hφ_eq i B hB, setLIntegral_map hB ((hφ_m i).comp hL) hh.aemeasurable]
      filter_upwards [hKker_ae, heq_ae] with T hT1 hT2
      rw [hT1]; exact hT2
    -- Combine via `iIndepFun` under `K_h T`!
    have hcomp_eq_all : ∀ (C : Set (F_amb × (Fin n → Ray))), MeasurableSet C →
        P {x | (h x, γ x) ∈ C} = ∫⁻ T, K_h T (Prod.mk T ⁻¹' C) ∂(P.map h) := by
      -- Same proof as above (extracting into a local helper would shorten further)
      intro C hC
      let K_m : F_amb → Measure (Fin n → Ray) := hKh_given.2.2.1.mk K_h
      have hKm_m : Measurable K_m := hKh_given.2.2.1.measurable_mk
      have hKm_ae : K_h =ᵐ[P.map h] K_m := hKh_given.2.2.1.ae_eq_mk
      have hKm_prob : ∀ᵐ T ∂(P.map h), IsProbabilityMeasure (K_m T) := by
        filter_upwards [hKh_given.2.2.2.1, hKm_ae] with T h1 h2; rwa [← h2]
      let K_ker : Kernel F_amb (Fin n → Ray) :=
        { toFun := fun T => if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default)
          measurable' := Measurable.ite ((Measure.measurable_coe MeasurableSet.univ).comp hKm_m (measurableSet_singleton 1))
            hKm_m measurable_const }
      haveI : IsMarkovKernel K_ker := ⟨fun T => by
        dsimp only [K_ker]; split_ifs with h1; exact ⟨h1⟩; infer_instance⟩
      have hKker_ae : K_h =ᵐ[P.map h] (fun T => (K_ker T : Measure (Fin n → Ray))) := by
        filter_upwards [hKm_ae, hKm_prob] with T h1 h2
        dsimp only [K_ker]; rw [if_pos h2.measure_univ, h1]
      have hprod_eq : P.map (fun x => (h x, γ x)) = (P.map h) ⊗ₘ K_ker := by
        refine Measure.ext_prod fun A B hA hB => ?_
        rw [Measure.map_apply_of_aemeasurable (hh.aemeasurable.prodMk hγ) (hA.prod hB),
          Measure.compProd_apply_prod hA hB]
        have hpre : (fun x => (h x, γ x)) ⁻¹' (A ×ˢ B) = {x | h x ∈ A ∧ γ x ∈ B} := rfl
        rw [hpre, hKh_given.2.2.2.2 A B hA hB, setLIntegral_map hA (Kernel.measurable_coe K_ker hB) hh.aemeasurable]
        refine setLIntegral_congr_fun (hh hA) ?_
        filter_upwards [ae_of_ae_map hh.aemeasurable hKker_ae] with x hx _
        rw [hx]
      rw [show P {x | (h x, γ x) ∈ C} = (P.map (fun x => (h x, γ x))) C from
          (Measure.map_apply_of_aemeasurable (hh.aemeasurable.prodMk hγ) hC).symm,
        hprod_eq, Measure.compProd_apply hC]
      refine lintegral_congr_ae ?_
      filter_upwards [hKker_ae] with T hT; rw [hT]
    have hrect_set : ∀ (B : Set F_amb), MeasurableSet B →
        (∫⁻ x in h ⁻¹' B, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) ∂P) =
        ∫⁻ x in h ⁻¹' B, (∏ i : Fin n, φ i (L (h x))) ∂P := fun B hB => by
      let C_all : Set (F_amb × (Fin n → Ray)) := {p | p.1 ∈ B ∧ ∀ i : Fin n, Φ i p.1 (p.2 i) ∈ S i}
      have hCall_m : MeasurableSet C_all :=
        (measurable_fst hB).inter (MeasurableSet.iInter fun i =>
          ((hΦ i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))) (hS i))
      have hlhs : (∫⁻ x in h ⁻¹' B, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) ∂P) =
          P {x | (h x, γ x) ∈ C_all} := by
        have hprod_ind : (fun x => ∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) =
            {x | ∀ i : Fin n, E x i ∈ S i}.indicator (fun _ => 1) := by
          funext x
          by_cases hx : ∀ i : Fin n, E x i ∈ S i
          · simp [hx]
          · push_neg at hx
            obtain ⟨i, hi⟩ := hx
            rw [indicator_of_notMem (by simp; exact ⟨i, hi⟩)]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        have hset_nm : NullMeasurableSet {x | ∀ i : Fin n, E x i ∈ S i} P :=
          NullMeasurableSet.iInter fun i =>
            ((measurable_pi_apply i).comp_aemeasurable hEm).nullMeasurableSet_preimage (hS i)
        rw [hprod_ind, lintegral_indicator_const₀ hset_nm.restrict, one_mul, Measure.restrict_apply₀ hset_nm]
        congr 1; ext x; simp [C_all, E, and_comm]
      rw [hlhs, hcomp_eq_all C_all hCall_m]
      have hrhs : (∫⁻ x in h ⁻¹' B, (∏ i : Fin n, φ i (L (h x))) ∂P) =
          ∫⁻ T, B.indicator (fun T => ∏ i : Fin n, φ i (L T)) T ∂(P.map h) := by
        rw [lintegral_indicator hB, setLIntegral_map hB (Finset.measurable_prod _ fun i _ => (hφ_m i).comp hL) hh.aemeasurable]
      rw [hrhs]
      refine lintegral_congr_ae ?_
      filter_upwards [hKh_ind, ae_all_iff.2 hK_eval] with T hT_ind hT_ev
      by_cases hTB : T ∈ B
      · simp only [indicator_of_mem hTB]
        have hsec : Prod.mk T ⁻¹' C_all = ⋂ i : Fin n, (fun z : Fin n → Ray => z i) ⁻¹' {r | Φ i T r ∈ S i} := by
          ext z; simp [C_all, hTB]
        rw [hsec, hT_ind.measure_iInter (fun i => ((hΦ i).comp (measurable_const.prodMk measurable_id)) (hS i))]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact hT_ev i
      · simp only [indicator_of_notMem hTB]
        have hsec : Prod.mk T ⁻¹' C_all = ∅ := by ext z; simp [C_all, hTB]
        rw [hsec, measure_empty]
    -- Lift `hrect_set` from indicators `1_B` to arbitrary measurable `g : F_amb → ℝ≥0∞`!
    have hrect_g : ∀ (u : F_amb → ℝ≥0∞), Measurable u →
        (∫⁻ x, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * u (h x) ∂P) =
        ∫⁻ x, (∏ i : Fin n, φ i (L (h x))) * u (h x) ∂P := fun u hu => by
      refine Measurable.ennreal_induction (P := fun u =>
          (∫⁻ x, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * u (h x) ∂P) =
          ∫⁻ x, (∏ i : Fin n, φ i (L (h x))) * u (h x) ∂P) ?_ ?_ ?_ hu
      · intro c B hB
        have h1 : (fun x => (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * B.indicator (fun _ => c) (h x)) =
            (h ⁻¹' B).indicator (fun x => c * ∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) := by
          funext x; by_cases hx : h x ∈ B <;> simp [hx, mul_comm]
        have h2 : (fun x => (∏ i : Fin n, φ i (L (h x))) * B.indicator (fun _ => c) (h x)) =
            (h ⁻¹' B).indicator (fun x => c * ∏ i : Fin n, φ i (L (h x))) := by
          funext x; by_cases hx : h x ∈ B <;> simp [hx, mul_comm]
        rw [h1, h2, lintegral_indicator (hh hB), lintegral_indicator (hh hB),
          lintegral_const_mul'' c (Finset.aemeasurable_prod _ fun i _ =>
            (measurable_const.indicator (hS i)).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hEm.restrict)),
          lintegral_const_mul c (Finset.measurable_prod _ fun i _ => (hφ_m i).comp (hL.comp hh)),
          hrect_set B hB]
      · intro u₁ u₂ _ hu₁ hu₂ ih₁ ih₂
        simp_rw [Pi.add_apply, mul_add]
        rw [lintegral_add_left' ((Finset.aemeasurable_prod _ fun i _ =>
              (measurable_const.indicator (hS i)).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hEm)).mul
              (hu₁.comp hh).aemeasurable),
          lintegral_add_left ((Finset.measurable_prod _ fun i _ => (hφ_m i).comp (hL.comp hh)).mul (hu₁.comp hh)),
          ih₁, ih₂]
      · intro un hun hmono ih
        simp_rw [iSup_apply, ENNReal.mul_iSup]
        rw [lintegral_iSup' (fun k => (Finset.aemeasurable_prod _ fun i _ =>
              (measurable_const.indicator (hS i)).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hEm)).mul
              ((hun k).comp hh).aemeasurable)
              (ae_of_all _ fun x k m hkm => mul_le_mul_left' (hmono hkm _) _),
          lintegral_iSup (fun k => (Finset.measurable_prod _ fun i _ => (hφ_m i).comp (hL.comp hh)).mul ((hun k).comp hh))
            (fun k m hkm x => mul_le_mul_left' (hmono hkm _) _)]
        exact iSup_congr ih
    let g' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', g T' ∂Q (L T)
    have hg' : Measurable g' :=
      (MeasureTheory.Measurable.lintegral_kernel_prod_right (hg.comp measurable_snd)).comp hL
    rw [hrect_g g hg, hrect_g g' hg']
    -- Now `∫⁻ x, (∏ i, φ i (L (h x))) * g (h x) ∂P = ∫⁻ x, (∏ i, φ i (L (h x))) * (∫⁻ T', g T' ∂Q (L (h x))) ∂P` by `hGQ`!
    have hΦ_m : Measurable (fun u : F_loc => ∏ i : Fin n, φ i u) :=
      Finset.measurable_prod _ fun i _ => hφ_m i
    refine Measurable.ennreal_induction (P := fun ψ =>
        (∫⁻ x, ψ (L (h x)) * g (h x) ∂P) = ∫⁻ x, ψ (L (h x)) * g' (h x) ∂P) ?_ ?_ ?_ hΦ_m
    · intro c A hA
      have h1 : (fun x => A.indicator (fun _ => c) (L (h x)) * g (h x)) =
          ((L ∘ h) ⁻¹' A).indicator (fun x => c * g (h x)) := by
        funext x; by_cases hx : L (h x) ∈ A <;> simp [hx]
      have h2 : (fun x => A.indicator (fun _ => c) (L (h x)) * g' (h x)) =
          ((L ∘ h) ⁻¹' A).indicator (fun x => c * g' (h x)) := by
        funext x; by_cases hx : L (h x) ∈ A <;> simp [hx]
      rw [h1, h2, lintegral_indicator ((hL.comp hh) hA), lintegral_indicator ((hL.comp hh) hA),
        lintegral_const_mul c (hg.comp hh), lintegral_const_mul c (hg'.comp hh)]
      congr 1
      exact setLIntegral_given_kernel hGQ hA hg
    · intro u₁ u₂ _ hu₁ hu₂ ih₁ ih₂
      simp_rw [Pi.add_apply, add_mul]
      rw [lintegral_add_left ((hu₁.comp (hL.comp hh)).mul (hg.comp hh)),
        lintegral_add_left ((hu₁.comp (hL.comp hh)).mul (hg'.comp hh)), ih₁, ih₂]
    · intro un hun hmono ih
      simp_rw [iSup_apply, ENNReal.iSup_mul]
      rw [lintegral_iSup (fun k => ((hun k).comp (hL.comp hh)).mul (hg.comp hh))
          (fun k m hkm x => mul_le_mul_right' (hmono hkm _) _),
        lintegral_iSup (fun k => ((hun k).comp (hL.comp hh)).mul (hg'.comp hh))
          (fun k m hkm x => mul_le_mul_right' (hmono hkm _) _)]
      exact iSup_congr ih
  -- Step 2: Lift from product indicators to all measurable `f : (Fin n → X) → ℝ≥0∞` via π-λ + `ennreal_induction`!
  intro f g hf hg
  let g' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', g T' ∂Q (L T)
  have hg' : Measurable g' :=
    (MeasureTheory.Measurable.lintegral_kernel_prod_right (hg.comp measurable_snd)).comp hL
  -- First prove for `f = s.indicator (fun _ => 1)` and bounded `g` (`≤ M : ℝ≥0∞`, `M ≠ ∞`) by π-λ,
  -- then lift `g` by monotone convergence `min g k`, and `f` by `ennreal_induction`!
  have hset_bdd : ∀ (s : Set (Fin n → X)), MeasurableSet s →
      ∀ (u : F_amb → ℝ≥0∞) (M : ℝ≥0∞), M ≠ ∞ → Measurable u → (∀ T, u T ≤ M) →
        (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) =
        ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * (∫⁻ T', u T' ∂Q (L (h x))) ∂P := by
    intro s hs u M hM hu hub
    let u' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', u T' ∂Q (L T)
    have hu' : Measurable u' :=
      (MeasureTheory.Measurable.lintegral_kernel_prod_right (hu.comp measurable_snd)).comp hL
    have hu'b : ∀ T, u' T ≤ M := fun T => by
      calc u' T ≤ ∫⁻ _, M ∂Q (L T) := lintegral_mono hub
        _ = M := by rw [lintegral_const, measure_univ, mul_one]
    have hgen : (inferInstance : MeasurableSpace (Fin n → X)) =
        MeasurableSpace.generateFrom {t | ∃ S : Fin n → Set X, (∀ i, MeasurableSet (S i)) ∧ t = Set.univ.pi S} := by
      rw [← generateFrom_pi]
      congr 1; ext t; simp only [mem_setOf_eq, mem_image2, mem_pi]
      constructor
      · rintro ⟨S, hS, rfl⟩; exact ⟨S, fun i _ => hS i, rfl⟩
      · rintro ⟨S, hS, rfl⟩; exact ⟨S, fun i => hS i (mem_univ i), rfl⟩
    have hpi : IsPiSystem {t : Set (Fin n → X) | ∃ S : Fin n → Set X, (∀ i, MeasurableSet (S i)) ∧ t = Set.univ.pi S} := by
      rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ _
      refine ⟨fun i => S₁ i ∩ S₂ i, fun i => (hS₁ i).inter (hS₂ i), ?_⟩
      ext e; simp [forall_and]
    refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨S, hS, rfl⟩
      have hind : (Set.univ.pi S).indicator (fun _ => (1 : ℝ≥0∞)) =
          fun e => ∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (e i) := by
        funext e
        by_cases he : e ∈ Set.univ.pi S
        · simp [he, Finset.prod_eq_one fun i _ => by simp [he i (mem_univ i)]]
        · rw [indicator_of_notMem he]
          have : ∃ i, e i ∉ S i := by simpa [Set.mem_pi] using he
          obtain ⟨i, hi⟩ := this
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
      rw [hind]
      exact hprod S hS u hu
    · intro t ht iht
      have htot : (∫⁻ x, u (h x) ∂P) = ∫⁻ x, u' (h x) ∂P := by
        have := setLIntegral_given_kernel hGQ MeasurableSet.univ hu
        simpa [u'] using this
      have hfin : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) ≠ ∞ := by
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => ?_) ?_)
        · exact mul_le_of_le_one_left (zero_le _) (by by_cases hx : E x ∈ t <;> simp [hx]) |>.trans (hub (h x))
        · rw [lintegral_const, measure_univ, mul_one]; exact lt_top_iff_ne_top.2 hM
      have hadd1 : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) +
          (∫⁻ x, tᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) = ∫⁻ x, u (h x) ∂P := by
        rw [← lintegral_add_left' (((measurable_const.indicator ht).comp_aemeasurable hEm).mul (hu.comp hh).aemeasurable)]
        congr 1; funext x; by_cases hx : E x ∈ t <;> simp [hx]
      have hadd2 : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) +
          (∫⁻ x, tᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) = ∫⁻ x, u' (h x) ∂P := by
        rw [← lintegral_add_left' (((measurable_const.indicator ht).comp_aemeasurable hEm).mul (hu'.comp hh).aemeasurable)]
        congr 1; funext x; by_cases hx : E x ∈ t <;> simp [hx]
      rw [← hadd1, ← hadd2, iht] at htot
      exact ENNReal.add_left_cancel (iht ▸ hfin) htot
    · intro seq hdisj hseq ih
      have hind : (⋃ k, seq k).indicator (fun _ => (1 : ℝ≥0∞)) =
          fun e => ∑' k, (seq k).indicator (fun _ => (1 : ℝ≥0∞)) e := by
        funext e
        by_cases he : ∃ k, e ∈ seq k
        · obtain ⟨k, hk⟩ := he
          rw [indicator_of_mem (mem_iUnion.2 ⟨k, hk⟩), tsum_eq_single k]
          · simp [hk]
          · intro j hjk; exact indicator_of_notMem (Set.disjoint_left.1 (hdisj hjk) hk) _
        · push_neg at he
          rw [indicator_of_notMem (by simp [he]), ENNReal.tsum_eq_zero.2 fun k => indicator_of_notMem (he k) _]
      simp_rw [hind, ENNReal.tsum_mul_right]
      rw [lintegral_tsum fun k => (((measurable_const.indicator (hseq k)).comp_aemeasurable hEm).mul (hu.comp hh).aemeasurable),
        lintegral_tsum fun k => (((measurable_const.indicator (hseq k)).comp_aemeasurable hEm).mul (hu'.comp hh).aemeasurable)]
      exact tsum_congr ih
  have hset : ∀ (s : Set (Fin n → X)), MeasurableSet s →
      (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x) ∂P) =
      ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x) ∂P := fun s hs => by
    let gn : ℕ → F_amb → ℝ≥0∞ := fun k T => min (g T) k
    have hgn_m : ∀ k, Measurable (gn k) := fun k => hg.min measurable_const
    have hgn_mono : Monotone gn := fun k m hkm T => min_le_min_left (g T) (Nat.cast_le.2 hkm)
    have hgn_sup' : ∀ T, (⨆ k : ℕ, gn k T) = g T := fun T => by
      have : (⨆ k : ℕ, min (g T) (k : ℝ≥0∞)) = min (g T) (⨆ k : ℕ, (k : ℝ≥0∞)) :=
        ENNReal.min_iSup.symm
      rw [this, ENNReal.iSup_natCast, min_top_right]
    have hlhs : (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x) ∂P) =
        ⨆ k : ℕ, ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * gn k (h x) ∂P := by
      rw [← lintegral_iSup' (fun k => ((measurable_const.indicator hs).comp_aemeasurable hEm).mul ((hgn_m k).comp hh).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_left' (hgn_mono hkm (h x)) _)]
      congr 1; funext x; rw [← ENNReal.mul_iSup, hgn_sup']
    have hrhs : (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x) ∂P) =
        ⨆ k : ℕ, ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * (∫⁻ T', gn k T' ∂Q (L (h x))) ∂P := by
      have hsup_int : ∀ x, g' (h x) = ⨆ k : ℕ, ∫⁻ T', gn k T' ∂Q (L (h x)) := fun x => by
        dsimp only [g']; rw [← lintegral_iSup hgn_m hgn_mono]; congr 1; funext T'; exact (hgn_sup' T').symm
      rw [← lintegral_iSup' (fun k => ((measurable_const.indicator hs).comp_aemeasurable hEm).mul
            ((MeasureTheory.Measurable.lintegral_kernel_prod_right ((hgn_m k).comp measurable_snd)).comp (hL.comp hh)).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_left' (lintegral_mono fun T' => hgn_mono hkm T') _)]
      congr 1; funext x; rw [← ENNReal.mul_iSup, ← hsup_int]
    rw [hlhs, hrhs]
    exact iSup_congr fun k => hset_bdd s hs (gn k) k (ENNReal.natCast_ne_top k) (hgn_m k) (fun T => min_le_right _ _)
  -- Finally lift `f` from indicators `1_s` to arbitrary measurable `f : (Fin n → X) → ℝ≥0∞`!
  refine Measurable.ennreal_induction (P := fun f =>
      (∫⁻ x, f (E x) * g (h x) ∂P) = ∫⁻ x, f (E x) * g' (h x) ∂P) ?_ ?_ ?_ hf
  · intro c s hs
    have h1 : (fun x => s.indicator (fun _ => c) (E x) * g (h x)) =
        fun x => c * (s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x)) := by
      funext x; by_cases hx : E x ∈ s <;> simp [hx]
    have h2 : (fun x => s.indicator (fun _ => c) (E x) * g' (h x)) =
        fun x => c * (s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x)) := by
      funext x; by_cases hx : E x ∈ s <;> simp [hx]
    rw [h1, h2, lintegral_const_mul'' c (((measurable_const.indicator hs).comp_aemeasurable hEm).mul (hg.comp hh).aemeasurable),
      lintegral_const_mul'' c (((measurable_const.indicator hs).comp_aemeasurable hEm).mul (hg'.comp hh).aemeasurable),
      hset s hs]
  · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
    simp_rw [Pi.add_apply, add_mul]
    rw [lintegral_add_left' ((hf₁.comp_aemeasurable hEm).mul (hg.comp hh).aemeasurable),
      lintegral_add_left' ((hf₁.comp_aemeasurable hEm).mul (hg'.comp hh).aemeasurable), ih₁, ih₂]
  · intro fn hfn hmono ih
    simp_rw [iSup_apply, ENNReal.iSup_mul]
    rw [lintegral_iSup' (fun k => ((hfn k).comp_aemeasurable hEm).mul (hg.comp hh).aemeasurable)
        (ae_of_all _ fun x k m hkm => mul_le_mul_right' (hmono hkm _) _),
      lintegral_iSup' (fun k => ((hfn k).comp_aemeasurable hEm).mul (hg'.comp hh).aemeasurable)
        (ae_of_all _ fun x k m hkm => mul_le_mul_right' (hmono hkm _) _)]
    exact iSup_congr ih

/-- Helper: lifting `CondIndepGivenKernel` from every finite prefix `(E 0, ..., E k)` to the
entire infinite sequence `E : Ω → ℕ → X` (by π-λ on cylinder sets)! -/
theorem condIndep_seq_of_prefixes {Ω X F_loc F_amb : Type}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace F_loc] [MeasurableSpace F_amb]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Ω → ℕ → X} (hE : AEMeasurable E P)
    {h : Ω → F_amb} (hh : Measurable h)
    {L : F_amb → F_loc} (hL : Measurable L)
    {Q : Kernel F_loc F_amb} [IsMarkovKernel Q]
    (hGQ : Given P (L ∘ h) h Q)
    (hPref : ∀ k : ℕ, CondIndepGivenKernel P (fun x (j : Fin k) => E x j.val) h L Q) :
    CondIndepGivenKernel P E h L Q := by
  intro f g hf hg
  let g' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', g T' ∂Q (L T)
  have hg' : Measurable g' :=
    (MeasureTheory.Measurable.lintegral_kernel_prod_right (hg.comp measurable_snd)).comp hL
  -- First prove for `f = s.indicator 1` and bounded `u ≤ M < ∞` by π-λ on measurable cylinders!
  have hset_bdd : ∀ (s : Set (ℕ → X)), MeasurableSet s →
      ∀ (u : F_amb → ℝ≥0∞) (M : ℝ≥0∞), M ≠ ∞ → Measurable u → (∀ T, u T ≤ M) →
        (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) =
        ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * (∫⁻ T', u T' ∂Q (L (h x))) ∂P := by
    intro s hs u M hM hu hub
    let u' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', u T' ∂Q (L T)
    have hu' : Measurable u' :=
      (MeasureTheory.Measurable.lintegral_kernel_prod_right (hu.comp measurable_snd)).comp hL
    have hgen : (inferInstance : MeasurableSpace (ℕ → X)) =
        MeasurableSpace.generateFrom (measurableCylinders (fun _ : ℕ => X)) :=
      (generateFrom_measurableCylinders (α := fun _ : ℕ => X)).symm
    refine MeasurableSpace.induction_on_inter hgen isPiSystem_measurableCylinders ?_ ?_ ?_ ?_ s hs
    · simp
    · intro t ht
      obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
      let k : ℕ := I.sup id + 1
      let restrictI : (Fin k → X) → (I → X) := fun v i =>
        v ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
      have hres_m : Measurable restrictI :=
        measurable_pi_iff.2 fun i => measurable_pi_apply _
      have heq : (I.restrict ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) ∘ E =
          (restrictI ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) ∘ (fun x (j : Fin k) => E x j.val) := by
        funext x
        have : (E x ∈ I.restrict ⁻¹' S) ↔ ((fun j : Fin k => E x j.val) ∈ restrictI ⁻¹' S) := Iff.rfl
        by_cases h1 : E x ∈ I.restrict ⁻¹' S
        · simp [h1, this.1 h1]
        · simp [h1, fun h2 => h1 (this.2 h2)]
      have hL := hPref k ((restrictI ⁻¹' S).indicator (fun _ => 1)) u
        (measurable_const.indicator (hres_m hS)) hu
      simpa only [Function.comp_apply] using (show (∫⁻ x, ((I.restrict ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) ∘ E) x * u (h x) ∂P) =
          ∫⁻ x, ((I.restrict ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) ∘ E) x * u' (h x) ∂P by
        rw [heq]; exact hL)
    · intro t ht iht
      have htot : (∫⁻ x, u (h x) ∂P) = ∫⁻ x, u' (h x) ∂P := by
        simpa [u'] using setLIntegral_given_kernel hGQ MeasurableSet.univ hu
      have hfin : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) ≠ ∞ := by
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => ?_) ?_)
        · exact mul_le_of_le_one_left (zero_le _) (by by_cases hx : E x ∈ t <;> simp [hx]) |>.trans (hub (h x))
        · rw [lintegral_const, measure_univ, mul_one]; exact lt_top_iff_ne_top.2 hM
      have hadd1 : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) +
          (∫⁻ x, tᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) = ∫⁻ x, u (h x) ∂P := by
        rw [← lintegral_add_left' (((measurable_const.indicator ht).comp_aemeasurable hE).mul (hu.comp hh).aemeasurable)]
        congr 1; funext x; by_cases hx : E x ∈ t <;> simp [hx]
      have hadd2 : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) +
          (∫⁻ x, tᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) = ∫⁻ x, u' (h x) ∂P := by
        rw [← lintegral_add_left' (((measurable_const.indicator ht).comp_aemeasurable hE).mul (hu'.comp hh).aemeasurable)]
        congr 1; funext x; by_cases hx : E x ∈ t <;> simp [hx]
      rw [← hadd1, ← hadd2, iht] at htot
      exact ENNReal.add_left_cancel (iht ▸ hfin) htot
    · intro seq hdisj hseq ih
      have hind : (⋃ k, seq k).indicator (fun _ => (1 : ℝ≥0∞)) =
          fun e => ∑' k, (seq k).indicator (fun _ => (1 : ℝ≥0∞)) e := by
        funext e
        by_cases he : ∃ k, e ∈ seq k
        · obtain ⟨k, hk⟩ := he
          rw [indicator_of_mem (mem_iUnion.2 ⟨k, hk⟩), tsum_eq_single k]
          · simp [hk]
          · intro j hjk; exact indicator_of_notMem (Set.disjoint_left.1 (hdisj hjk) hk) _
        · push_neg at he
          rw [indicator_of_notMem (by simp [he]), ENNReal.tsum_eq_zero.2 fun k => indicator_of_notMem (he k) _]
      simp_rw [hind, ENNReal.tsum_mul_right]
      rw [lintegral_tsum fun k => (((measurable_const.indicator (hseq k)).comp_aemeasurable hE).mul (hu.comp hh).aemeasurable),
        lintegral_tsum fun k => (((measurable_const.indicator (hseq k)).comp_aemeasurable hE).mul (hu'.comp hh).aemeasurable)]
      exact tsum_congr ih
  have hset : ∀ (s : Set (ℕ → X)), MeasurableSet s →
      (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x) ∂P) =
      ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x) ∂P := fun s hs => by
    let gn : ℕ → F_amb → ℝ≥0∞ := fun k T => min (g T) k
    have hgn_m : ∀ k, Measurable (gn k) := fun k => hg.min measurable_const
    have hgn_mono : Monotone gn := fun k m hkm T => min_le_min_left (g T) (Nat.cast_le.2 hkm)
    have hgn_sup : ∀ T, (⨆ k : ℕ, gn k T) = g T := fun T => by
      have : (⨆ k : ℕ, min (g T) (k : ℝ≥0∞)) = min (g T) (⨆ k : ℕ, (k : ℝ≥0∞)) :=
        ENNReal.min_iSup.symm
      rw [this, ENNReal.iSup_natCast, min_top_right]
    have hlhs : (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x) ∂P) =
        ⨆ k : ℕ, ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * gn k (h x) ∂P := by
      rw [← lintegral_iSup' (fun k => ((measurable_const.indicator hs).comp_aemeasurable hE).mul ((hgn_m k).comp hh).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_left' (hgn_mono hkm (h x)) _)]
      congr 1; funext x; rw [← ENNReal.mul_iSup, hgn_sup]
    have hrhs : (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x) ∂P) =
        ⨆ k : ℕ, ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * (∫⁻ T', gn k T' ∂Q (L (h x))) ∂P := by
      have hsup_int : ∀ x, g' (h x) = ⨆ k : ℕ, ∫⁻ T', gn k T' ∂Q (L (h x)) := fun x => by
        dsimp only [g']; rw [← lintegral_iSup hgn_m hgn_mono]; congr 1; funext T'; exact (hgn_sup T').symm
      rw [← lintegral_iSup' (fun k => ((measurable_const.indicator hs).comp_aemeasurable hE).mul
            ((MeasureTheory.Measurable.lintegral_kernel_prod_right ((hgn_m k).comp measurable_snd)).comp (hL.comp hh)).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_left' (lintegral_mono fun T' => hgn_mono hkm T') _)]
      congr 1; funext x; rw [← ENNReal.mul_iSup, ← hsup_int]
    rw [hlhs, hrhs]
    exact iSup_congr fun k => hset_bdd s hs (gn k) k (ENNReal.natCast_ne_top k) (hgn_m k) (fun T => min_le_right _ _)
  refine Measurable.ennreal_induction (P := fun f =>
      (∫⁻ x, f (E x) * g (h x) ∂P) = ∫⁻ x, f (E x) * g' (h x) ∂P) ?_ ?_ ?_ hf
  · intro c s hs
    have h1 : (fun x => s.indicator (fun _ => c) (E x) * g (h x)) =
        fun x => c * (s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x)) := by
      funext x; by_cases hx : E x ∈ s <;> simp [hx]
    have h2 : (fun x => s.indicator (fun _ => c) (E x) * g' (h x)) =
        fun x => c * (s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x)) := by
      funext x; by_cases hx : E x ∈ s <;> simp [hx]
    rw [h1, h2, lintegral_const_mul'' c (((measurable_const.indicator hs).comp_aemeasurable hE).mul (hg.comp hh).aemeasurable),
      lintegral_const_mul'' c (((measurable_const.indicator hs).comp_aemeasurable hE).mul (hg'.comp hh).aemeasurable),
      hset s hs]
  · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
    simp_rw [Pi.add_apply, add_mul]
    rw [lintegral_add_left' ((hf₁.comp_aemeasurable hE).mul (hg.comp hh).aemeasurable),
      lintegral_add_left' ((hf₁.comp_aemeasurable hE).mul (hg'.comp hh).aemeasurable), ih₁, ih₂]
  · intro fn hfn hmono ih
    simp_rw [iSup_apply, ENNReal.iSup_mul]
    rw [lintegral_iSup' (fun k => ((hfn k).comp_aemeasurable hE).mul (hg.comp hh).aemeasurable)
        (ae_of_all _ fun x k m hkm => mul_le_mul_right' (hmono hkm _) _),
      lintegral_iSup' (fun k => ((hfn k).comp_aemeasurable hE).mul (hg'.comp hh).aemeasurable)
        (ae_of_all _ fun x k m hkm => mul_le_mul_right' (hmono hkm _) _)]
    exact iSup_congr ih

/-- `moveField` is measurable and has explicit inverse `moveField U (-z₀) (-c)`. -/
theorem measurable_moveField {U V : Window} (z₀ : ℂ) (c : ℝ)
    (hm : MapsTo (fun w : ℂ => w + z₀) (points V) (points U)) :
    Measurable (moveField (U := U) V z₀ c) := by
  obtain ⟨P, _, hPe, _, _⟩ := N4_6FieldCompose.pullAdd_rule
    (differentiableOn_id.add (differentiableOn_const z₀))
    (fun _ _ _ _ h => add_right_cancel h) hm continuousOn_const
  refine measurable_distOn_iff.2 fun φ => ?_
  have heq : (fun h : Fld U => moveField V z₀ c h φ) = fun h => h (P φ) + ∫ z, c * φ z :=
    funext fun h => hPe h φ
  rw [heq]
  exact (measurable_distOn_apply (P φ)).add measurable_const

theorem moveField_inv {U V : Window} (z₀ : ℂ) (c : ℝ)
    (hm1 : MapsTo (fun w : ℂ => w + z₀) (points V) (points U))
    (hm2 : MapsTo (fun w : ℂ => w + (-z₀)) (points U) (points V)) (h : Fld U) :
    moveField U (-z₀) (-c) (moveField V z₀ c h) = h := by
  unfold moveField
  rw [N4_6FieldCompose.pullAdd_comp
    (differentiableOn_id.add (differentiableOn_const z₀))
    (fun _ _ _ _ h => add_right_cancel h) hm1 continuousOn_const
    (differentiableOn_id.add (differentiableOn_const (-z₀)))
    (fun _ _ _ _ h => add_right_cancel h) hm2 continuousOn_const h]
  have hid : ((fun w : ℂ => w + z₀) ∘ fun w : ℂ => w + (-z₀)) = id := by
    funext w; simp
  have h0 : (fun _ : ℂ => c + (-c)) = fun _ => (0 : ℝ) := by funext _; ring
  rw [hid, h0]
  obtain ⟨P, hPs, hPe, _, hPj⟩ := N4_6FieldCompose.pullAdd_rule
    differentiableOn_id (fun _ _ _ _ h => h) (fun _ h => h) continuousOn_const
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [hPe h φ]
  have hPφ : P φ = φ := by
    ext z
    by_cases hz : z ∈ points U
    · have := hPj φ z hz; simpa using this
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (by simpa using hPs h)),
        image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))]
  simp [hPφ]

/-- Translation of a proper Greenian domain preserves `properData`. -/
theorem properData_around {b : Background} (hb : b.valid) (hconn : IsConnected (points b.U))
    (htop : b.U ≠ ⊤) {z₀ : ℂ} (hzU : z₀ ∈ points b.U) (c : ℝ) :
    properData (around b.U z₀) (fun w => b.m (w + z₀) + c) := by
  have hbg : Greenian b.U ∧ b.U ≠ ⊤ ∧ Harmonic (points b.U) b.m ∧ b.gauge = .absolute :=
    hb.resolve_right fun h => htop h.1
  let V := around b.U z₀
  have hV_pts : points V = {w : ℂ | w + z₀ ∈ points b.U} := by
    dsimp only [V, around]; rw [if_neg htop]
    exact (b.U.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
  have h0V : (0 : ℂ) ∈ points V := by rw [hV_pts]; simpa using hzU
  have hV_conn : IsConnected (points V) := by
    have heq : points V = (fun u => u - z₀) '' points b.U := by
      rw [hV_pts]; ext w; simp only [mem_setOf_eq, mem_image]
      exact ⟨fun hw => ⟨w + z₀, hw, by ring⟩, fun ⟨u, hu, hwu⟩ => by simpa [← hwu] using hu⟩
    rw [heq]
    exact hconn.image _ (continuous_id.sub continuous_const).continuousOn
  have hV_ne_top : V ≠ ⊤ := fun hVt => htop (Opens.ext (by
    ext u
    have hmem : u - z₀ ∈ points V := by rw [hVt]; trivial
    rw [hV_pts] at hmem
    simpa using hmem))
  have hV_harm : Harmonic (points V) (fun w => b.m (w + z₀) + c) := fun w hw => by
    have hwU : w + z₀ ∈ points b.U := by rwa [hV_pts] at hw
    exact (hbg.2.2.1 (w + z₀) hwU).comp_add_right z₀ |>.add (innerProductSpace_harmonicAt_const _ _)
  have hV_adm : ZBAdmissible V := by
    -- Conformal bijection `w ↦ w + z₀` from `V` to `b.U` preserves `ZBAdmissible`!
    -- Specifically, `dualNormSq V` of `μ` equals `dualNormSq b.U` of `(· + z₀)_* μ` by `integral_add_right_eq_self`!
    intro φ
    have htrans_zs : ∀ g : ℂ → ℝ, g ∈ zeroSpace (V : Set ℂ) ↔ (fun u => g (u - z₀)) ∈ zeroSpace (b.U : Set ℂ) := fun g => by
      have hts : tsupport (fun u => g (u - z₀)) = (fun w => w + z₀) '' tsupport g := by
        have hhomeo : Homeomorph ℂ ℂ := Homeomorph.addRight z₀
        have he : (fun u => g (u - z₀)) = g ∘ hhomeo.symm := by funext u; simp [hhomeo, sub_eq_add_neg]
        rw [he, tsupport_comp_eq_preimage _ hhomeo.symm.isHomeomorph]
        ext u; simp [hhomeo, mem_image]
        exact ⟨fun h => ⟨u - z₀, h, by ring⟩, fun ⟨w, hw, hwu⟩ => by simpa [← hwu] using hw⟩
      constructor
      · rintro ⟨hs, hc, hsub⟩
        refine ⟨hs.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
        · rw [hasCompactSupport_def, hts]; exact hc.isCompact.image (continuous_id.add continuous_const)
        · rw [hts]; rintro _ ⟨w, hw, rfl⟩; exact (hV_pts ▸ hsub hw)
      · rintro ⟨hs, hc, hsub⟩
        have hback : g = (fun u => g (u - z₀)) ∘ (fun w => w + z₀) := by funext w; simp
        refine ⟨by rw [hback]; exact hs.comp (contDiff_id.add contDiff_const), ?_, ?_⟩
        · have hts' : tsupport g = (fun u => u - z₀) '' tsupport (fun u => g (u - z₀)) := by
            rw [hts, ← image_comp]; simp [Function.comp_def]
          rw [hasCompactSupport_def, hts']; exact hc.isCompact.image (continuous_id.sub continuous_const)
        · intro w hw; rw [hV_pts]; exact hsub (hts ▸ ⟨w, hw, rfl⟩)
    -- Use `hbg.1.2` on the translated test `φ'(u) := φ(u - z₀) : TestOn b.U`!
    let φ' : TestOn b.U :=
      { toFun := fun u => φ (u - z₀)
        contDiff' := φ.contDiff.comp (contDiff_id.sub contDiff_const)
        hasCompactSupport' := by
          have h1 : (fun u => φ (u - z₀)) ∈ zeroSpace (b.U : Set ℂ) :=
            (htrans_zs φ).1 ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
          exact h1.2.1
        tsupport_subset' := ((htrans_zs φ).1 ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩).2.2 }
    have hadm' := hbg.1.2 φ'
    -- Compare `dualNormSq V (zeroSpace V) (testMeasPos φ)` with `dualNormSq b.U (zeroSpace b.U) (testMeasPos φ')`!
    have hE_eq : ∀ g : ℂ → ℝ, g ∈ zeroSpace (V : Set ℂ) →
        dirichletEnergyOn V g = dirichletEnergyOn b.U (fun u => g (u - z₀)) := fun g hg => by
      rw [energy_eq_of_tsupport_subset hg.2.2.2,
        energy_eq_of_tsupport_subset ((htrans_zs g).1 hg).2.2.2]
      unfold dirichletEnergyOn
      congr 1
      have hfd : ∀ u : ℂ, ‖fderiv ℝ (fun x => g (x - z₀)) u‖ ^ 2 = ‖fderiv ℝ g (u - z₀)‖ ^ 2 := fun u => by
        rw [fderiv_comp_sub]
      simp_rw [hfd]
      exact (integral_sub_right_eq_self (fun x : ℂ => ‖fderiv ℝ g x‖ ^ 2) z₀).symm
    have hdual_eq : ∀ (ρ : ℂ → ℝ), (∀ x, 0 ≤ ρ x) →
        dualNormSq V (zeroSpace (V : Set ℂ)) (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
        dualNormSq b.U (zeroSpace (b.U : Set ℂ)) (volume.withDensity (fun u => ENNReal.ofReal (ρ (u - z₀)))) := fun ρ hρ => by
      unfold dualNormSq
      refine le_antisymm (iSup₂_le fun g hg => iSup_le fun hE => ?_) (iSup₂_le fun g hg => iSup_le fun hE => ?_)
      · let g' : ℂ → ℝ := fun u => g (u - z₀)
        have hg' : g' ∈ zeroSpace (b.U : Set ℂ) := (htrans_zs g).1 hg
        have hE' : dirichletEnergyOn b.U g' ≤ 1 := by rwa [← hE_eq g hg]
        refine le_iSup₂_of_le g' hg' (le_iSup_of_le hE' ?_)
        have hint_eq : (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
            ∫ u, g' u ∂volume.withDensity (fun u => ENNReal.ofReal (ρ (u - z₀))) := by
          rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
            integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          exact (integral_sub_right_eq_self (fun x => (ENNReal.ofReal (ρ x)).toReal • g x) z₀).symm
        rw [hint_eq]
      · let g' : ℂ → ℝ := fun w => g (w + z₀)
        have hg' : g' ∈ zeroSpace (V : Set ℂ) := (htrans_zs g').2 (by simpa [g', add_sub_cancel_right] using hg)
        have hE' : dirichletEnergyOn V g' ≤ 1 := by
          rw [hE_eq g' hg']; simpa [g', add_sub_cancel_right] using hE
        refine le_iSup₂_of_le g' hg' (le_iSup_of_le hE' ?_)
        have hint_eq : (∫ u, g u ∂volume.withDensity (fun u => ENNReal.ofReal (ρ (u - z₀)))) =
            ∫ x, g' x ∂volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
          rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
            integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          simpa [g', add_sub_cancel_right] using
            (integral_add_right_eq_self (fun u => (ENNReal.ofReal (ρ (u - z₀))).toReal • g u) z₀).symm
        rw [hint_eq]
    refine ⟨?_, ?_⟩
    · have h1 := hadm'.1
      unfold IsAdmissibleDual testMeasPos at h1 ⊢
      rwa [hdual_eq (fun x => max (φ x) 0) (fun x => le_max_right _ _)]
    · have h2 := hadm'.2
      unfold IsAdmissibleDual testMeasNeg at h2 ⊢
      rwa [hdual_eq (fun x => max (-φ x) 0) (fun x => le_max_right _ _)]
  exact ⟨⟨⟨0, h0V⟩, hV_adm⟩, hV_conn, h0V, hV_ne_top, hV_harm⟩

/-- Proper-domain single-exit conditional independence:
for `b.U ≠ ⊤`, `RaySample b p P z₀ θ h γ`, given `ExitPrescription` for `W` (`insideCompactly W O_z`),
`Ray.stop V W γ` and `h'` are conditionally independent given `restrictField O h'`! -/
theorem condIndep_single_proper {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {p : Seed} {P : Measure Ω} [IsProbabilityMeasure P]
    (hb : b.valid) (hconn : IsConnected (points b.U)) (htop : b.U ≠ ⊤) {z₀ : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {γ : Ω → Ray} (hSample : RaySample b p P z₀ θ h γ)
    {O W : Window} (hOU : O ≤ b.U) (hzO : z₀ ∈ points O)
    (hWO : insideCompactly W (around O z₀)) (hW_exit : exitWindow W (around b.U z₀))
    (hMax : Maximal p (around b.U z₀) (fun w => b.m (w + z₀) + θ * p.σ)
      (exhauster (around b.U z₀)) (maximal p (around b.U z₀) (fun w => b.m (w + z₀) + θ * p.σ)))
    (hExh : Exhausts (around b.U z₀) (exhauster (around b.U z₀)))
    (hPres : ∀ W', exitWindow W' (around b.U z₀) →
      ExitPrescription p (fun w => b.m (w + z₀) + θ * p.σ) W'
        (exitJoint p (fun w => b.m (w + z₀) + θ * p.σ) W' (around b.U z₀)) ∧
      ∀ O', exitWindow O' (around b.U z₀) → insideCompactly W' O' →
        HasLawOn (exitJoint p (fun w => b.m (w + z₀) + θ * p.σ) O' (around b.U z₀))
          (exitRestrict W')
          (exitJoint p (fun w => b.m (w + z₀) + θ * p.σ) W' (around b.U z₀))) :
    let h' := hh.1.mk h
    let L := fun T : Fld b.U => restrictField O T
    let Q := condDistrib h' (L ∘ h') P
    Given P (L ∘ h') h' Q ∧
    CondIndepGivenKernel P (fun x => Ray.stop (around b.U z₀) W (γ x)) h' L Q := by
  intro h' L Q
  have hbg : Greenian b.U ∧ b.U ≠ ⊤ ∧ Harmonic (points b.U) b.m ∧ b.gauge = .absolute :=
    hb.resolve_right fun h => htop h.1
  let c : ℝ := θ * p.σ
  let V : Window := around b.U z₀
  let mV : ℂ → ℝ := fun w => b.m (w + z₀) + c
  let O_z : Window := around O z₀
  have hpropV : properData V mV := properData_around hb hconn htop hSample.1 c
  have hOz_V : O_z ≤ V := by
    dsimp only [O_z, V, around]
    rw [if_neg htop]
    by_cases hOtop : O = ⊤
    · exact absurd (le_antisymm le_top (hOtop ▸ hOU)) htop
    · rw [if_neg hOtop]
      exact interior_mono fun w hw => hOU hw
  have hV_pts : points V = {w : ℂ | w + z₀ ∈ points b.U} := by
    dsimp only [V, around]; rw [if_neg htop]
    exact (b.U.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
  have hm1 : MapsTo (fun w : ℂ => w + z₀) (points V) (points b.U) := fun w hw => by
    rwa [hV_pts] at hw
  have hm2 : MapsTo (fun w : ℂ => w + (-z₀)) (points b.U) (points V) := fun u hu => by
    rw [hV_pts]; simpa using hu
  have hmove_m : Measurable (moveField (U := b.U) V z₀ c) := measurable_moveField z₀ c hm1
  have hinv_m : Measurable (moveField (U := V) b.U (-z₀) (-c)) := measurable_moveField (-z₀) (-c) hm2
  -- Step 1: Identify the joint law of `(Ray.stop V W (γ x), moveField V z₀ c (h' x))` as `J := exitJoint p mV W V`!
  have hJ_law : P.map (fun x => (Ray.stop V W (γ x), moveField V z₀ c (h' x))) = exitJoint p mV W V := by
    have hSam : HasLawOn P (fun x => (γ x, moveField V z₀ c (h x))) (maximal p V mV) := by
      simpa [RaySample, htop, c, V, mV] using hSample.2.2
    have hex_j : ∃ j : ℕ, insideCompactly W (exhauster V j) := by
      have hcov : closure (points W) ⊆ ⋃ j : ℕ, points (exhauster V j) := by
        rw [hExh.2]; exact hW_exit.2.2.2
      have hdir : Directed (· ⊆ ·) (fun j : ℕ => points (exhauster V j)) :=
        monotone_nat_of_le_succ (fun j => subset_closure.trans (hExh.1 j).2.2) |>.directed_le
      obtain ⟨j, hj⟩ := hW_exit.2.2.1.elim_directed_cover _ (fun j => (exhauster V j).isOpen) hcov hdir
      exact ⟨j, hW_exit.2.2.1, hj⟩
    set j₀ := sInf {j : ℕ | insideCompactly W (exhauster V j)}
    have hj₀ : insideCompactly W (exhauster V j₀) := Nat.sInf_mem hex_j
    have hMj₀ : HasLawOn (maximal p V mV) (fun y => (y.1 j₀, y.2)) (exitJoint p mV (exhauster V j₀) V) :=
      hMax.2.2 j₀
    have hRes := (hPres W hW_exit).2 (exhauster V j₀) (hExh.1 j₀).1 hj₀
    have hae : (fun x => (γ x, moveField V z₀ c (h x))) =ᵐ[P] fun x => (γ x, moveField V z₀ c (h' x)) := by
      filter_upwards [hh.1.ae_eq_mk] with x hx; simp [h', hx]
    have hmap1 : P.map (fun x => (γ x j₀, moveField V z₀ c (h' x))) = exitJoint p mV (exhauster V j₀) V := by
      rw [← hMj₀.2, ← hSam.2, Measure.map_congr hae,
        AEMeasurable.map_map_of_aemeasurable (((measurable_pi_apply j₀).comp measurable_fst).prodMk measurable_snd).aemeasurable
          (hSam.1.congr hae)]
      rfl
    change P.map (exitRestrict W ∘ fun x => (γ x j₀, moveField V z₀ c (h' x))) = exitJoint p mV W V
    rw [← AEMeasurable.map_map_of_aemeasurable (hmap1.symm ▸ hRes.1)
        ((((measurable_pi_apply j₀).comp measurable_fst).prodMk measurable_snd).comp_aemeasurable (hSam.1.congr hae)),
      hmap1, hRes.2]
  -- Step 2: Apply `proper_retained_reconstruct` on `J := exitJoint p mV W V`!
  let J := exitJoint p mV W V
  have hJ_pres : ExitPrescription p mV W J := (hPres W hW_exit).1
  obtain ⟨G⟩ := exists_exit_seam_setup hW_exit.2.2.1 ⟨0, subset_closure hW_exit.1⟩ hWO.2 hOz_V
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP₀
  let h_norm := GermSplit.gsRec h₀
  have hh_norm : IsNormalizedWPGFF h_norm P₀ := GermSplit.isNormalized_gsRec hh₀
  obtain ⟨Lw, hLw, Lp, hLp, hLwG, hLpG⟩ := exists_fixed_seam_kernels hh_norm.1 G hpropV.1.2 hpropV.2.2.2.2
  letI := hLw; letI := hLp
  have hRecon := proper_retained_reconstruct hh_norm hpropV hW_exit G Lw hLwG Lp hLpG hJ_pres
  -- Step 3: `hRecon` directly yields `CondIndepGivenKernel J Prod.fst Prod.snd (restrictDist G.A) (G.properGlue Lp)`!
  have hCI_J : CondIndepGivenKernel J Prod.fst Prod.snd (restrictDist G.A) (G.properGlue Lp) := by
    intro f g hf hg
    have hfg : Measurable (fun z : ExitPair V => f z.1 * g z.2) :=
      (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    let I_map : (PlaneRay × Fld G.A) × Fld V → ExitPair V := fun z => (z.1.1, z.2)
    have hI_m : Measurable I_map := measurable_fst.fst.prodMk measurable_snd
    have hA_m : Measurable (fun z : ExitPair V => (z.1, restrictDist G.A z.2)) :=
      measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
    conv_lhs => rw [hRecon]
    rw [lintegral_map hfg hI_m, Measure.lintegral_compProd (hfg.comp hI_m)]
    have hker : ∀ z : PlaneRay × Fld G.A,
        (∫⁻ T, f z.1 * g T ∂((G.properGlue Lp).comap Prod.snd measurable_snd) z) =
        f z.1 * ∫⁻ T, g T ∂G.properGlue Lp z.2 := fun z => by
      change (∫⁻ T, f z.1 * g T ∂G.properGlue Lp z.2) = _
      exact lintegral_const_mul (f z.1) hg
    simp_rw [Function.comp_apply, I_map, hker]
    rw [lintegral_map ((hf.comp measurable_fst).mul
      ((MeasureTheory.Measurable.lintegral_kernel_prod_right (hg.comp measurable_snd)).comp measurable_snd)) hA_m]
  -- Step 4: Pull back along `hJ_law` and `moveField` inverse to `P`, then coarsen from `G.A ≤ O_z` to `O` via `condIndep_of_factor`!
  let L₁ : Fld b.U → Fld G.A := fun T => restrictDist G.A (moveField V z₀ c T)
  have hL₁_m : Measurable L₁ := (measurable_restrictDist G.A).comp hmove_m
  let Q₁ : Kernel (Fld G.A) (Fld b.U) := (G.properGlue Lp).map (moveField b.U (-z₀) (-c))
  haveI : IsMarkovKernel Q₁ := Kernel.IsMarkovKernel.map _ hinv_m
  have hStop_m : AEMeasurable (fun x => Ray.stop V W (γ x)) P := by
    -- Follows from `hJ_law` / `RaySample`!
    have hSam : HasLawOn P (fun x => (γ x, moveField V z₀ c (h x))) (maximal p V mV) := by
      simpa [RaySample, htop, c, V, mV] using hSample.2.2
    have hex_j : ∃ j : ℕ, insideCompactly W (exhauster V j) := by
      have hcov : closure (points W) ⊆ ⋃ j : ℕ, points (exhauster V j) := by
        rw [hExh.2]; exact hW_exit.2.2.2
      have hdir : Directed (· ⊆ ·) (fun j : ℕ => points (exhauster V j)) :=
        monotone_nat_of_le_succ (fun j => subset_closure.trans (hExh.1 j).2.2) |>.directed_le
      obtain ⟨j, hj⟩ := hW_exit.2.2.1.elim_directed_cover _ (fun j => (exhauster V j).isOpen) hcov hdir
      exact ⟨j, hW_exit.2.2.1, hj⟩
    set j₀ := sInf {j : ℕ | insideCompactly W (exhauster V j)}
    have hj₀ : insideCompactly W (exhauster V j₀) := Nat.sInf_mem hex_j
    have hRes := (hPres W hW_exit).2 (exhauster V j₀) (hExh.1 j₀).1 hj₀
    have hae : (fun x => (γ x, moveField V z₀ c (h x))) =ᵐ[P] fun x => (γ x, moveField V z₀ c (h' x)) := by
      filter_upwards [hh.1.ae_eq_mk] with x hx; simp [h', hx]
    have hmap1 : P.map (fun x => (γ x j₀, moveField V z₀ c (h' x))) = exitJoint p mV (exhauster V j₀) V := by
      have hMj₀ := hMax.2.2 j₀
      rw [← hMj₀.2, ← hSam.2, Measure.map_congr hae,
        AEMeasurable.map_map_of_aemeasurable (((measurable_pi_apply j₀).comp measurable_fst).prodMk measurable_snd).aemeasurable
          (hSam.1.congr hae)]
      rfl
    exact measurable_fst.comp_aemeasurable ((hmap1.symm ▸ hRes.1).comp_aemeasurable
      ((((measurable_pi_apply j₀).comp measurable_fst).prodMk measurable_snd).comp_aemeasurable (hSam.1.congr hae)))
  have hCI₁ : CondIndepGivenKernel P (fun x => Ray.stop V W (γ x)) h' L₁ Q₁ := by
    intro f g hf hg
    have hmap_pair : AEMeasurable (fun x => (Ray.stop V W (γ x), moveField V z₀ c (h' x))) P :=
      hStop_m.prodMk (hmove_m.comp hh.1.measurable_mk).aemeasurable
    have hlhs : (∫⁻ x, f (Ray.stop V W (γ x)) * g (h' x) ∂P) =
        ∫⁻ z, f z.1 * g (moveField b.U (-z₀) (-c) z.2) ∂J := by
      rw [← hJ_law, lintegral_map' ((hf.comp measurable_fst).mul ((hg.comp hinv_m).comp measurable_snd)).aemeasurable hmap_pair]
      refine lintegral_congr fun x => ?_
      rw [moveField_inv z₀ c hm1 hm2 (h' x)]
    have hrhs : (∫⁻ x, f (Ray.stop V W (γ x)) * (∫⁻ T, g T ∂Q₁ (L₁ (h' x))) ∂P) =
        ∫⁻ z, f z.1 * (∫⁻ T, g (moveField b.U (-z₀) (-c) T) ∂G.properGlue Lp (restrictDist G.A z.2)) ∂J := by
      have hQ₁_eval : ∀ u : Fld G.A, (∫⁻ T, g T ∂Q₁ u) =
          ∫⁻ T, g (moveField b.U (-z₀) (-c) T) ∂G.properGlue Lp u := fun u => by
        dsimp only [Q₁]; rw [Kernel.map_apply _ hinv_m, lintegral_map hg hinv_m]
      simp_rw [hQ₁_eval]
      rw [← hJ_law, lintegral_map' ((hf.comp measurable_fst).mul
        ((MeasureTheory.Measurable.lintegral_kernel_prod_right ((hg.comp hinv_m).comp measurable_snd)).comp
          ((measurable_restrictDist G.A).comp measurable_snd))).aemeasurable hmap_pair]
    rw [hlhs, hrhs]
    exact hCI_J f (g ∘ moveField b.U (-z₀) (-c)) hf (hg.comp hinv_m)
  -- Check `Given P (L₁ ∘ h') h' Q₁` (directly from `hCI₁` with `f = 1`? No, from `hJ_pres` + `properGlue`!)
  -- And check `L₁ = π ∘ L` (`restrictDist G.A (moveField V z₀ c T) = moveField G.A z₀ c (restrictField O T)` via `pullAdd_rule`!)
  have hG₁ : Given P (L₁ ∘ h') h' Q₁ := by
    -- Extract `Given (gffLaw V mV) (restrictDist G.A) id (G.properGlue Lp)` directly from `proper_exterior_glue`
    -- (or `reverse_exit_certificates_with_proper`) and push forward along `moveField` inverse!
    have hJ_snd_law : P.map (moveField V z₀ c ∘ h') = gffLaw V mV := by
      have h1 : P.map (moveField V z₀ c ∘ h') = J.map Prod.snd := by
        rw [← hJ_law, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
          (hStop_m.prodMk (hmove_m.comp hh.1.measurable_mk).aemeasurable)]
        rfl
      rw [h1, hJ_pres.1.2.2]
    have hV_given : Given (gffLaw V mV) (restrictDist G.A) id (G.properGlue Lp) := by
      have hJc := exit_continuous hJ_pres
      let E (x : ExitPair V) : PlaneCode × Fld V := (encodePlane x.1, x.2)
      let D (x : PlaneCode × Fld V) : ExitPair V := (decodePlane x.1, x.2)
      have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
      have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
      let B := J.map E
      have hBD : B.map D = J := by
        have hDE : D ∘ E =ᵐ[J] id := hJc.mono fun x hx => Prod.ext (decodePlane_encode hx) rfl
        rw [Measure.map_map hD hE, Measure.map_congr hDE, Measure.map_id]
      haveI := hJ_pres.1.1
      haveI : IsProbabilityMeasure B := inferInstance
      have hGeom : ∀ᵐ e ∂J.map Prod.fst, e ∈ planeCont ∧ e.stoppedAt W := by
        rw [show J.map Prod.fst = B.map (Prod.fst ∘ D) by rw [← Measure.map_map measurable_fst hD, hBD]]
        exact ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hD).aemeasurable
          (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hJc))
          (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hJc.and (hJ_pres.2.1.mono fun x hx => hx.1))))
      have hτ : exitStop W J (fun e => e.exitTime W) := ⟨exit_time_recordStop hGeom, ae_of_all _ fun _ => le_rfl⟩
      obtain ⟨_, _, _, _, _, _, hCert⟩ := reverse_exit_certificates_with_proper hh_norm G hW_exit
        hpropV.1.2 ⟨0, hpropV.2.2.1⟩ hpropV.2.2.2.2 Lw hLwG Lp hLpG hJ_pres hτ
      obtain ⟨x, hx⟩ := hCert.exists
      exact hx.2.1
    refine ⟨(hL₁_m.comp hh.1.measurable_mk).aemeasurable, hh.1.measurable_mk.aemeasurable,
      (Kernel.measurable Q₁).aemeasurable, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
    have hpre_B : h' ⁻¹' B = (moveField V z₀ c ∘ h') ⁻¹' (moveField b.U (-z₀) (-c) ⁻¹' B) := by
      ext x; simp [moveField_inv z₀ c hm1 hm2]
    have hpre_A : (L₁ ∘ h') ⁻¹' A = (moveField V z₀ c ∘ h') ⁻¹' (restrictDist G.A ⁻¹' A) := rfl
    have hset : {x | L₁ (h' x) ∈ A ∧ h' x ∈ B} =
        (moveField V z₀ c ∘ h') ⁻¹' {T : Fld V | restrictDist G.A T ∈ A ∧ moveField b.U (-z₀) (-c) T ∈ B} := by
      ext x; simp [L₁, moveField_inv z₀ c hm1 hm2]
    rw [hset, ← Measure.map_apply (hmove_m.comp hh.1.measurable_mk)
      (((measurable_restrictDist G.A) hA).inter (hinv_m hB)), hJ_snd_law,
      hV_given.2.2.2.2 A (moveField b.U (-z₀) (-c) ⁻¹' B) hA (hinv_m hB)]
    have hQ₁_B : ∀ u : Fld G.A, Q₁ u B = G.properGlue Lp u (moveField b.U (-z₀) (-c) ⁻¹' B) := fun u => by
      dsimp only [Q₁]; rw [Kernel.map_apply _ hinv_m, Measure.map_apply hinv_m hB]
    simp_rw [hQ₁_B]
    rw [← hJ_snd_law, setLIntegral_map ((measurable_restrictDist G.A) hA)
      ((Kernel.measurable_coe (G.properGlue Lp) (hinv_m hB)).comp (measurable_restrictDist G.A))
      (hmove_m.comp hh.1.measurable_mk).aemeasurable]
    rfl
  -- Factor `L₁ T = π (restrictField O T)` via `moveField G.A z₀ c`!
  have hGA_O : MapsTo (fun w : ℂ => w + z₀) (points G.A) (points O) := fun w hw => by
    have hwOz : w ∈ points O_z := G.AO.2 (subset_closure hw)
    dsimp only [O_z, around] at hwOz
    by_cases hOtop : O = ⊤
    · rw [hOtop]; trivial
    · rw [if_neg hOtop] at hwOz
      exact interior_subset hwOz
  let π : Fld O → Fld G.A := moveField G.A z₀ c
  have hπ_m : Measurable π := measurable_moveField z₀ c hGA_O
  have hfac : ∀ T : Fld b.U, π (L T) = L₁ T := fun T => by
    -- Both equal `pullAdd G.A (· + z₀) (fun _ => c) T` via `pullAdd_rule`!
    obtain ⟨P₁, hP₁s, hP₁e, _, hP₁j⟩ := N4_6FieldCompose.pullAdd_rule
      (differentiableOn_id.add (differentiableOn_const z₀))
      (fun _ _ _ _ h => add_right_cancel h) hGA_O continuousOn_const
    obtain ⟨P₂, hP₂s, hP₂e, _, hP₂j⟩ := N4_6FieldCompose.pullAdd_rule
      (differentiableOn_id.add (differentiableOn_const z₀))
      (fun _ _ _ _ h => add_right_cancel h) hm1 continuousOn_const
    refine N25_2Pin.fld_ext fun φ => ?_
    dsimp only [π, L, L₁, moveField]
    rw [restrictDist_apply, hP₁e, hP₂e, N25_2.restrictField_eq hOU, restrictDist_apply]
    congr 1
    · congr 1
      ext u
      rw [coe_testIncl hOU]
      by_cases hu : u ∈ (fun w => w + z₀) '' points G.A
      · obtain ⟨w, hw, rfl⟩ := hu
        have h1 := hP₁j φ w hw
        have h2 := hP₂j (testIncl G.A V φ) w (G.A_U hw)
        have h3 := coe_testIncl G.A_U φ
        simp only [deriv_add_const, deriv_id'', norm_one, one_pow, mul_one] at h1 h2
        rw [h1, h2, congrFun h3 w]
      · have hnot1 : u ∉ tsupport (P₁ φ : ℂ → ℝ) := fun h => hu (hP₁s φ h)
        rw [image_eq_zero_of_notMem_tsupport hnot1]
        by_cases huV : u ∈ (fun w => w + z₀) '' points V
        · obtain ⟨w, hwV, rfl⟩ := huV
          have h2 := hP₂j (testIncl G.A V φ) w hwV
          simp only [deriv_add_const, deriv_id'', norm_one, one_pow, mul_one] at h2
          rw [h2, congrFun (coe_testIncl G.A_U φ) w]
          have hwnGA : w ∉ points G.A := fun hw => hu ⟨w, hw, rfl⟩
          exact (image_eq_zero_of_notMem_tsupport fun h => hwnGA (φ.tsupport_subset h)).symm
        · exact (image_eq_zero_of_notMem_tsupport fun h => huV (hP₂s _ h)).symm
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      rw [congrFun (coe_testIncl G.A_U φ) w]
  exact condIndep_of_factor hStop_m hh.1.measurable_mk hL₁_m (N25_2.measurable_restrictField hOU) hπ_m hfac hG₁ hCI₁

/-- Whole-plane single-exit conditional independence (100% unconditional from strict `n21_2`/`n21_3`/`N22_1`):
for `b.U = ⊤`, `b.gauge = .turns p.r`, `p.good`, `RaySample b p P z₀ θ h γ`,
writing `K_O T := -⌊(restrictField O T) (unitTest O) / p.r⌋` and
`γ'_i x := Ray.addIndex (γ x) (K_O (h' x))`, for every `W` with `exitWindow W ⊤` and
`insideCompactly W (around O z₀)`:
`Ray.stop ⊤ W (γ'_i x)` and `h' x` are conditionally independent given `(Gauge.turns p.r).localize O (h' x)`! -/
theorem condIndep_single_plane {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {p : Seed} {P : Measure Ω} [IsProbabilityMeasure P]
    (htop : b.U = ⊤) (hgauge : b.gauge = .turns p.r) (hp : p.good)
    {z₀ : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {γ : Ω → Ray} (hSample : RaySample b p P z₀ θ h γ)
    {O W : Window} (hzO : z₀ ∈ points O)
    (hWO : insideCompactly W (around O z₀)) (hW_exit : exitWindow W ⊤) :
    let h' := hh.1.mk h
    let L : Fld b.U → Fld O := fun T => b.gauge.localize O T
    let Q := condDistrib h' (L ∘ h') P
    let K_O : Fld b.U → ℤ := fun T => -⌊(restrictField O T) (unitTest O) / p.r⌋
    Given P (L ∘ h') h' Q ∧
    CondIndepGivenKernel P (fun x => Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x)))) h' L Q := by
  rcases b with ⟨U, m, g⟩
  dsimp only at htop hgauge ⊢
  subst htop; subst hgauge
  intro h' L Q K_O
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hO_ne : (points O).Nonempty := ⟨z₀, hzO⟩
  have hL_m : Measurable L := (N25_2Pin.measurable_pin_turns hO_ne hr).comp (N25_2.measurable_restrictField le_top)
  have hGQ : Given P (L ∘ h') h' Q := given_condDistrib (hL_m.comp hh.1.measurable_mk).aemeasurable hh.1.measurable_mk.aemeasurable
  have hh'law : P.map h' = (Gauge.turns p.r).planeLaw ⊤ := by
    rw [← Measure.map_congr hh.1.ae_eq_mk, hh.2]; rfl
  -- First handle `O = ⊤`: `L ∘ h' = h'` a.s., so `Q (L (h' x)) = dirac (h' x)` a.s. and CI is trivial!
  by_cases hOtop : O = ⊤
  · subst hOtop
    have hL_id : L ∘ h' =ᵐ[P] h' := by
      -- On `(Gauge.turns p.r).planeLaw ⊤`, `pin T = T` a.s.!
      have hpin_ae : ∀ᵐ T ∂((Gauge.turns p.r).planeLaw ⊤), (Gauge.turns p.r).localize ⊤ T = T := by
        unfold Gauge.planeLaw
        have hm : Measurable (fun y : WPField p.r => (Gauge.turns p.r).localize ⊤ y.rep) :=
          hL_m.comp (N25_2Pin.measurable_rep (V := ⊤) Set.univ_nonempty hr)
        have hset : MeasurableSet {T : PlaneField | (Gauge.turns p.r).localize ⊤ T = T} :=
          measurableSet_eq_fun hL_m measurable_id
        rw [ae_map_iff hm.aemeasurable hset]
        refine Eventually.of_forall fun y => ?_
        -- `localize ⊤ (localize ⊤ T) = localize ⊤ T`!
        have hres_id : ∀ T : PlaneField, restrictField ⊤ T = T := fun T =>
          N25_2Pin.fld_ext fun φ => by
            rw [N25_2.restrictField_eq le_top, restrictDist_apply]; congr 1; ext z; exact coe_testIncl le_rfl φ
        simp only [Gauge.localize, hres_id]
        rw [N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr, N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr]
        unfold N25_2Pin.canon
        rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest (V := ⊤) Set.univ_nonempty, mul_one,
          add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast]
        simp [N25_2Pin.shift_zero]
      exact ae_of_ae_map hh.1.measurable_mk.aemeasurable (hh'law.symm ▸ hpin_ae)
    refine ⟨hGQ, fun f g hf hg => ?_⟩
    -- Since `L ∘ h' =ᵐ[P] h'`, for `P`-a.e. `x`, `∫⁻ T, g T ∂Q (L (h' x)) = g (h' x)`!
    have hQg : (fun x => ∫⁻ T, g T ∂Q (L (h' x))) =ᵐ[P] fun x => g (h' x) := by
      let Φ : PlaneField → ℝ≥0∞ := fun u => ∫⁻ T, g T ∂Q u
      have hΦm : Measurable Φ := MeasureTheory.Measurable.lintegral_kernel_prod_right (hg.comp measurable_snd)
      haveI : IsProbabilityMeasure (P.map (L ∘ h')) := Measure.isProbabilityMeasure_map (hL_m.comp hh.1.measurable_mk).aemeasurable
      have hμ : ∀ᵐ u ∂(P.map (L ∘ h')), Φ u = g u := by
        refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hΦm hg fun A hA _ => ?_
        rw [setLIntegral_map hA hΦm (hL_m.comp hh.1.measurable_mk).aemeasurable,
          setLIntegral_map hA hg (hL_m.comp hh.1.measurable_mk).aemeasurable,
          ← setLIntegral_given_kernel hGQ hA hg]
        exact setLIntegral_congr_fun ((hL_m.comp hh.1.measurable_mk) hA) (hL_id.mono fun x hx _ => by rw [hx])
      filter_upwards [ae_of_ae_map (hL_m.comp hh.1.measurable_mk).aemeasurable hμ, hL_id] with x hx1 hx2
      change Φ (L (h' x)) = g (h' x)
      rw [hx1, hx2]
    exact lintegral_congr_ae (hQg.mono fun x hx => by rw [hx])
  · -- Non-top `O ≠ ⊤`:
    let c : ℝ := θ * p.σ
    -- 1. Build `φ_O : TestOn ⊤` (`w ↦ unitTest O (w + z₀)`), compact `K_seam = closure (points W) ∪ tsupport φ_O`,
    --    bounded `O'`, `U_aux := ball 0 (R + 1)`, and `G : ExitSeamSetup U_aux O' K_seam`.
    let φ₀ : TestOn O := N25_2Pin.unitTest O
    have hφ₀_mass : (∫ u, (φ₀ : ℂ → ℝ) u) = 1 := N25_2Pin.mass_unitTest hO_ne
    let φ_O : PlaneTest :=
      { toFun := fun w => φ₀ (w + z₀)
        contDiff' := φ₀.contDiff.comp (contDiff_id.add contDiff_const)
        hasCompactSupport' := by
          have hhomeo : Homeomorph ℂ ℂ := Homeomorph.addRight z₀
          have hts : tsupport (fun w => φ₀ (w + z₀)) = hhomeo ⁻¹' tsupport (φ₀ : ℂ → ℝ) :=
            tsupport_comp_eq_preimage (φ₀ : ℂ → ℝ) hhomeo.isHomeomorph
          rw [hasCompactSupport_def, hts]
          exact hhomeo.isClosedEmbedding.isCompact_preimage φ₀.hasCompactSupport.isCompact
        tsupport_subset' := fun _ _ => trivial }
    have hφ_O_mass : (∫ w, (φ_O : ℂ → ℝ) w) = 1 := by
      simpa [φ_O] using (integral_add_right_eq_self (fun u : ℂ => (φ₀ : ℂ → ℝ) u) z₀).trans hφ₀_mass
    have hφ_O_supp : tsupport (φ_O : ℂ → ℝ) ⊆ points (around O z₀) := by
      have hhomeo : Homeomorph ℂ ℂ := Homeomorph.addRight z₀
      have hts : tsupport (φ_O : ℂ → ℝ) = hhomeo ⁻¹' tsupport (φ₀ : ℂ → ℝ) :=
        tsupport_comp_eq_preimage (φ₀ : ℂ → ℝ) hhomeo.isHomeomorph
      rw [hts]
      intro w hw
      have hmem : w + z₀ ∈ points O := φ₀.tsupport_subset hw
      unfold around
      rw [if_neg hOtop]
      change w ∈ interior {v : ℂ | v + z₀ ∈ points O}
      rw [(O.isOpen.preimage (continuous_id.add continuous_const)).interior_eq]
      exact hmem
    let K_seam : Set ℂ := closure (points W) ∪ tsupport (φ_O : ℂ → ℝ)
    have hK_comp : IsCompact K_seam := hW_exit.2.2.1.union φ_O.hasCompactSupport.isCompact
    have hK_ne : K_seam.Nonempty := ⟨0, Or.inl (subset_closure hW_exit.1)⟩
    have hK_O : K_seam ⊆ points (around O z₀) := union_subset hWO.2 hφ_O_supp
    obtain ⟨R, hR_pos, hK_ball⟩ : ∃ R : ℝ, 0 < R ∧ K_seam ⊆ ball (0 : ℂ) R := by
      obtain ⟨r, hr⟩ := hK_comp.isBounded.subset_ball (0 : ℂ)
      exact ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
        hr.trans (ball_subset_ball (le_max_left _ _))⟩
    let O' : Window := around O z₀ ⊓ ⟨ball (0 : ℂ) R, isOpen_ball⟩
    let U_aux : Window := ⟨ball (0 : ℂ) (R + 1), isOpen_ball⟩
    have hK_O' : K_seam ⊆ points O' := fun w hw => ⟨hK_O hw, hK_ball hw⟩
    have hO'_U : O' ≤ U_aux := fun w hw => ball_subset_ball (by linarith) hw.2
    have hU_adm : ZBAdmissible U_aux :=
      zbAdmissible_of_disjoint_ball (c := ((R + 3 : ℝ) : ℂ)) (R := 1) zero_lt_one
        (Set.disjoint_left.2 fun w hw1 hw2 => by
          have h1 : ‖w‖ < R + 1 := by simpa [U_aux, mem_ball, dist_zero_right] using hw1
          have h2 : ‖w - ((R + 3 : ℝ) : ℂ)‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw2
          have h3 : ‖((R + 3 : ℝ) : ℂ)‖ - ‖w‖ ≤ ‖w - ((R + 3 : ℝ) : ℂ)‖ := by
            rw [norm_sub_rev]; exact norm_sub_norm_le _ _
          have h4 : ‖((R + 3 : ℝ) : ℂ)‖ = R + 3 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          linarith)
    have hU_ne : (points U_aux).Nonempty := ⟨0, by simp [U_aux, hR_pos]⟩
    obtain ⟨G⟩ := exists_exit_seam_setup hK_comp hK_ne hK_O' hO'_U
    have hφ_O_GA_supp : tsupport (φ_O : ℂ → ℝ) ⊆ points G.A := subset_union_right.trans G.KA
    let φ_O_GA : TestOn G.A := ⟨φ_O, φ_O.contDiff, φ_O.hasCompactSupport, hφ_O_GA_supp⟩
    have hφ_O_incl : testIncl G.A ⊤ φ_O_GA = φ_O := by ext w; exact coe_testIncl le_top φ_O_GA
    let S_FD : Set (Fld G.A) := {a : Fld G.A | a φ_O_GA ∈ Ico c (c + p.r)}
    have hS_FD_m : MeasurableSet S_FD := (measurable_distOn_apply φ_O_GA) measurableSet_Ico
    -- 2. Auxiliary normalized whole-plane GFF + fixed seam kernel `Lw` + `G.planeGlue Lw`.
    obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
    letI := hP₀
    let h_norm := GermSplit.gsRec h₀
    have hh_norm : IsNormalizedWPGFF h_norm P₀ := GermSplit.isNormalized_gsRec hh₀
    have hm0 : Harmonic (points U_aux) (fun _ => (0 : ℝ)) := fun _ _ => innerProductSpace_harmonicAt_const _ _
    obtain ⟨Lw, hLw, Lp, hLp, hLwG, hLpG⟩ := exists_fixed_seam_kernels hh_norm.1 G hU_adm hm0
    letI := hLw; letI := hLp
    -- Helper: from `fixed_seam_transport`, any conditioned exit field `W_m` with `Represents MW` & `hChar`
    -- has `Given W_m (restrictDist G.A) id (G.planeGlue Lw)` (and so does the baseline `W₀`)!
    have hPlaneGlue : ∀ {e : PlaneRay} {s : ℝ} (he : e.admissibleTo s) (hTK : e.trace s ⊆ K_seam)
        (hb : e.hasBanks p s) {W_m : Measure PlaneField} [IsProbabilityMeasure W_m] {MW : PlaneField}
        (hMW : Represents MW (e.outside s) (e.mean p s))
        (hChar : ∀ cj : CoordJ, W_m.map (fun g => g (comb ⊤ cj)) =
          gaussianReal (MW (comb ⊤ cj)) (greenCov (e.outside s) (comb ⊤ cj) (comb ⊤ cj)).toNNReal),
        Given ((P₀.prod volume).map (model 1 h_norm)) (restrictDist G.A) id (G.planeGlue Lw) ∧
        Given W_m (restrictDist G.A) id (G.planeGlue Lw) := by
      intro e s he hTK hb W_m _ MW hMW hChar
      have hClosed := isClosed_trace e s he.1.1 he.1.2.2.1
      let V_e : Window := ⟨e.outside s, hClosed.isOpen_compl⟩
      let D_e : Window := ⟨points U_aux \ e.trace s, U_aux.isOpen.sdiff hClosed⟩
      have hDU : D_e ≤ U_aux := sdiff_subset
      have hKU : e.trace s ⊆ points U_aux := hTK.trans (G.KA.trans G.A_U)
      have hV := trace_zbAdmissible_to he.1
      obtain ⟨ν, hν, hνG, hWEq⟩ := plane_gaussian_law_eq_of_comb (V := V_e) hV MW hChar
      letI := hν
      obtain ⟨MP, hMP, S_src, hS, _, hMean⟩ := exists_groundedMean p s hU_ne hU_adm hm0 hb hClosed hKU
        (G.ψ_for_trace hTK) hMW
      obtain ⟨Q_m, hQ_m, _, ⟨ξ, hξ, hξG, hQEq⟩, γ_m, hγ_m, hγG, hγEq⟩ :=
        exists_proper_killed_model hU_adm hDU MP
      letI := hQ_m; letI := hξ; letI := hγ_m
      have hTr := fixed_seam_transport hh_norm G hK_comp hK_ne hU_adm hU_ne hm0 Lw hLwG Lp hLpG
        p s he hTK hb (V := V_e) (D := D_e) rfl rfl hMW hMP S_src hS hDU hMean hνG hξG hγG
        (hQEq.symm.trans hγEq)
      exact ⟨hTr.1, hWEq.symm ▸ hTr.2.2.1⟩
    -- 3. Obtain `(Q_ent, F)` from `exists_absolute_law_with_lift` and prove `∀ᵐ y ∂Q_ent, (entranceJoin p y).1.aligned p (F y)`!
    obtain ⟨Q_ent, hQ_ent, F, hF_m, hJoin, hRed, hMarg_full, hFin_full, hCan_full, hGiven_full⟩ :=
      exists_absolute_law_with_lift p hp hh_norm.1
    letI := hQ_ent
    let S_cnt := ENNReal.ofReal p.r • (Q_ent.prod (Measure.count : Measure ℤ))
    let I_abs := absoluteSampler p F
    let J_full := ENNReal.ofReal p.r • (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs
    have hI_m : Measurable I_abs := measurable_absoluteSampler p hF_m
    have hQ_aligned : ∀ᵐ y ∂Q_ent, ((entranceJoin p y).1).aligned p (F y) := by
      -- Step 3a: From `ae_entrance_aligned hp` + `hJoin` + `hRed`, for `Q_ent`-a.e. `y`, `∃ j : ℤ, ((e y).addIndex j).aligned p (F y)`.
      have hex_j : ∀ᵐ y ∂Q_ent, ∃ j : ℤ, (((entranceJoin p y).1).addIndex j).aligned p (F y) := by
        have h1 : ∀ᵐ y ∂Q_ent, ∃ j : ℤ, (((entranceJoin p y).1).addIndex j).aligned p ((entranceJoin p y).2.rep) :=
          ae_of_ae_map (measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ ae_entrance_aligned hp)
        have hgen : ∀ᵐ y ∂Q_ent, ((entranceJoin p y).1).generated :=
          ae_of_ae_map (measurable_entranceJoin p).aemeasurable
            (hJoin.symm ▸ ((N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1))
        filter_upwards [h1, hRed, hgen] with y ⟨j, hj⟩ hry hgeny
        have hrep_eq : reduceField p.r (F y) = reduceField p.r ((entranceJoin p y).2.rep) := by
          rw [hry]
          change reduceField p.r y.2 = reduceField p.r (reduceField p.r y.2).rep
          exact (N25_2Pin.reduce_rep _).symm
        obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hrep_eq
        have hf := (N24_5Ray.atTip_of_generated hgeny 0).1
        refine ⟨j + m, ?_⟩
        rw [hm]
        exact aligned_add_int hf hj m
      -- Step 3b: Apply `hGiven_full` at `τ := fun _ => (0 : ℝ)` to show `selectedBankRead p n → 0` in probability under `K (H₀ x)`,
      -- hence `j = 0` for `Q_ent`-a.e. `y`!
      have hτ0 : RecordStop (J_full.map Prod.fst) PlaneRay.absolute (fun _ => (0 : ℝ)) := by
        refine ⟨aemeasurable_const, fun t => ?_⟩
        by_cases ht : (0 : ℝ) ≤ t
        · have : {e : PlaneRay | (0 : ℝ) ≤ t} = univ := by ext; simp [ht]
          rw [this]; exact ⟨univ, MeasurableSet.univ, EventuallyEq.rfl⟩
        · have : {e : PlaneRay | (0 : ℝ) ≤ t} = ∅ := by ext; simp [ht]
          rw [this]; exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
      obtain ⟨K₀, hK₀, M₀, hM₀_m, hGK₀, hChar₀, hRep₀⟩ := hGiven_full (fun _ => (0 : ℝ)) hτ0
      letI := hK₀
      -- Build a measurable indicator for `bad := {(r, H) | r.generated ∧ r.normalized ∧ ∃ j : ℤ, j ≠ 0 ∧ (r.addIndex j).aligned p H}`:
      -- actually use the measurable selector `J_sel` from `N29_2FieldIndex.exists_measurable_alignedIndex_on_generated hp`!
      obtain ⟨J_sel, hJ_sel_m, hJ_sel_eq⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
      -- Connected-component covariance equality: if `U₁ ≤ U₂` and `points U₂ \ points U₁` is open,
      -- then `zeroGFFTestCov U₂ φ φ = zeroGFFTestCov U₁ φ φ` for `tsupport φ ⊆ points U₁`!
      have hcov_clopen : ∀ {U₁ U₂ : Window}, U₁ ≤ U₂ → IsOpen (points U₂ \ points U₁) →
          ∀ (φ : TestOn U₁), zeroGFFTestCov U₂ (testIncl U₁ U₂ φ) (testIncl U₁ U₂ φ) = zeroGFFTestCov U₁ φ φ := by
        intro U₁ U₂ h12 hdiff φ
        have hdual : ∀ (ρ : ℂ → ℝ), (∀ z, 0 ≤ ρ z) → tsupport ρ ⊆ points U₁ →
            dualNormSq U₂ (zeroSpace (U₂ : Set ℂ)) (volume.withDensity (fun z => ENNReal.ofReal (ρ z))) =
            dualNormSq U₁ (zeroSpace (U₁ : Set ℂ)) (volume.withDensity (fun z => ENNReal.ofReal (ρ z))) := fun ρ hρ hρU₁ => by
          refine le_antisymm (iSup₂_le fun g hg => iSup_le fun hE => ?_)
            (iSup₂_le fun g hg => iSup_le fun hE => ?_)
          · -- Split `g` into `g₁ := (points U₁).indicator g ∈ zeroSpace U₁`!
            let g₁ : ℂ → ℝ := (points U₁).indicator g
            have hcl_open : IsClopen {z : U₂ | (z : ℂ) ∈ points U₁} := by
              constructor
              · rw [← isOpen_compl_iff]
                have heq : {z : U₂ | (z : ℂ) ∈ points U₁}ᶜ = Subtype.val ⁻¹' (points U₂ \ points U₁) := by
                  ext ⟨z, hz⟩; simp [hz]
                rw [heq]; exact hdiff.preimage continuous_subtype_val
              · exact U₁.isOpen.preimage continuous_subtype_val
            have hg₁_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁ := by
              intro z
              by_cases hz₁ : z ∈ points U₁
              · refine (hg.1 z).congr_of_eventuallyEq ?_
                filter_upwards [U₁.isOpen.mem_nhds hz₁] with w hw
                simp [g₁, hw]
              · by_cases hz₂ : z ∈ points U₂
                · refine contDiffAt_const.congr_of_eventuallyEq ?_
                  filter_upwards [hdiff.mem_nhds ⟨hz₂, hz₁⟩] with w hw
                  simp [g₁, hw.2]
                · refine contDiffAt_const.congr_of_eventuallyEq ?_
                  have hnot : z ∉ tsupport g := fun h => hz₂ (hg.2.2 h)
                  filter_upwards [isClosed_tsupport g |>.isOpen_compl.mem_nhds hnot] with w hw
                  have hg0 : g w = 0 := image_eq_zero_of_notMem_tsupport hw
                  by_cases hw₁ : w ∈ points U₁ <;> simp [g₁, hw₁, hg0]
            have hts₁ : tsupport g₁ ⊆ tsupport g ∩ points U₁ := by
              have hsub_sup : Function.support g₁ ⊆ tsupport g ∩ points U₁ := fun z hz => by
                by_cases hz₁ : z ∈ points U₁
                · exact ⟨subset_tsupport g (by simpa [g₁, hz₁] using hz), hz₁⟩
                · simp [g₁, hz₁] at hz
              have hclosed : IsClosed (tsupport g ∩ points U₁) := by
                have heq : tsupport g ∩ points U₁ = tsupport g \ (points U₂ \ points U₁) := by
                  ext z; constructor
                  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.2 h2⟩
                  · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨hg.2.2 h1, hnot⟩
                rw [heq]; exact (isClosed_tsupport g).sdiff hdiff
              exact closure_minimal hsub_sup hclosed
            have hg₁_mem : g₁ ∈ zeroSpace (U₁ : Set ℂ) :=
              ⟨hg₁_smooth, hg.2.1.isCompact.of_isClosed_subset isClosed_tsupport (hts₁.trans inter_subset_left),
                hts₁.trans inter_subset_right⟩
            have hE₁ : dirichletEnergyOn U₁ g₁ ≤ 1 := by
              refine le_trans ?_ hE
              rw [energy_eq_of_tsupport_subset hg₁_mem.2.2, energy_eq_of_tsupport_subset hg.2.2]
              unfold dirichletEnergyOn
              refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
                (Continuous.integrable_of_hasCompactSupport
                  ((hg.1.continuous_fderiv le_top).norm.pow 2)
                  (hg.2.1.fderiv ℝ |>.norm.pow 2)) (ae_of_all _ fun z => ?_)) (by positivity)
              by_cases hz₁ : z ∈ points U₁
              · have hfd : fderiv ℝ g₁ z = fderiv ℝ g z :=
                  Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (U₁.isOpen.mem_nhds hz₁) fun w hw => by simp [g₁, hw])
                rw [hfd]
              · by_cases hz₂ : z ∈ points U₂
                · have hfd : fderiv ℝ g₁ z = 0 := by
                    have h0 : fderiv ℝ g₁ z = fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z :=
                      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hdiff.mem_nhds ⟨hz₂, hz₁⟩) fun w hw => by simp [g₁, hw.2])
                    simpa using h0
                  rw [hfd]; positivity
                · have hnot : z ∉ tsupport g₁ := fun h => hz₁ (hg₁_mem.2.2 h)
                  have hfd : fderiv ℝ g₁ z = 0 := by
                    have h0 : fderiv ℝ g₁ z = fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z :=
                      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ((isClosed_tsupport g₁).isOpen_compl.mem_nhds hnot)
                        fun w hw => image_eq_zero_of_notMem_tsupport hw)
                    simpa using h0
                  rw [hfd]; positivity
            refine le_iSup₂_of_le g₁ hg₁_mem (le_iSup_of_le hE₁ ?_)
            have hint : (∫ z, g z ∂volume.withDensity (fun z => ENNReal.ofReal (ρ z))) =
                ∫ z, g₁ z ∂volume.withDensity (fun z => ENNReal.ofReal (ρ z)) := by
              rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
                integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
              refine integral_congr_ae (ae_of_all _ fun z => ?_)
              by_cases hz₁ : z ∈ points U₁
              · simp [g₁, hz₁]
              · have hρ0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz₁ (hρU₁ h)
                simp [hρ0]
            rw [hint]
          · refine le_iSup₂_of_le g ⟨hg.1, hg.2.1, hg.2.2.trans h12⟩ (le_iSup_of_le ?_ le_rfl)
            rwa [energy_eq_of_tsupport_subset (hg.2.2.trans h12), ← energy_eq_of_tsupport_subset hg.2.2]
        unfold zeroGFFTestCov dualCov
        have hpos_supp : tsupport (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) ⊆ points U₁ := by
          rw [coe_testIncl h12]
          exact (closure_minimal (fun z hz => subset_tsupport (φ : ℂ → ℝ) (fun h0 => hz (by simp [h0]))) isClosed_tsupport).trans φ.tsupport_subset
        have hneg_supp : tsupport (fun z => max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) ⊆ points U₁ := by
          rw [coe_testIncl h12]
          exact (closure_minimal (fun z hz => subset_tsupport (φ : ℂ → ℝ) (fun h0 => hz (by simp [h0]))) isClosed_tsupport).trans φ.tsupport_subset
        have heq_p := hdual (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) (fun _ => le_max_right _ _) hpos_supp
        have heq_n := hdual (fun z => max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) (fun _ => le_max_right _ _) hneg_supp
        have heq_a := hdual (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0 + max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0)
          (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _))
          ((tsupport_add _ _).trans (union_subset hpos_supp hneg_supp))
        simp only [testMeasPos, testMeasNeg, coe_testIncl h12] at heq_p heq_n heq_a ⊢
        rw [heq_p, heq_n]
        have hsum_meas : ∀ U_w : Window,
            dualNormSq U_w (zeroSpace (U_w : Set ℂ)) (testMeasPos φ + testMeasNeg φ) =
            dualNormSq U_w (zeroSpace (U_w : Set ℂ)) (volume.withDensity (fun z => ENNReal.ofReal (max (φ z) 0 + max (-φ z) 0))) := fun U_w => by
          congr 1; unfold testMeasPos testMeasNeg
          rw [← Measure.withDensity_add_left (by fun_prop)]
          congr 1; funext z; rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
        simp_rw [hsum_meas]
        rw [heq_a]
      -- Now use `hGK₀` on the `H₀`-measurable event `A_good := {h | h.2.U 0 = fracTurn (h.2.U 0)}`!
      -- For `Q_ent`-a.e. `y`, `e y = (entranceJoin p y).1` is generated, normalized, `X 0 ∈ Icc 0 fullTurn`,
      -- and under `K₀ (H₀ (e y, F y))`, `selectedBankRead p n (⟨e y, hgen⟩, g) → 0` in probability!
      -- Show `J_full {(r, H) | r.generated ∧ r.normalized ∧ ∃ j : ℤ, j ≠ 0 ∧ Tendsto (fun n => selectedBankRead p n (⟨r, hgen⟩, H)) atTop (𝓝 ((j : ℝ) * p.r))} = 0`!
      let e_of : EntranceSample → PlaneRay := fun y => (entranceJoin p y).1
      have he_m : Measurable e_of := measurable_fst.comp (measurable_entranceJoin p)
      have hQ_gen : ∀ᵐ y ∂Q_ent, (e_of y).generated ∧ (e_of y).normalized ∧ (e_of y).X 0 ∈ Icc 0 fullTurn := by
        have h1 : Q_ent.map e_of = p.rayLaw := by
          have := congrArg (Measure.map Prod.fst) hJoin
          rw [Measure.map_map measurable_fst (measurable_entranceJoin p)] at this
          exact this.trans (N24_5.isEntrance hp).2.1.1
        have h2 := ae_of_ae_map he_m.aemeasurable (h1.symm ▸ (N21_2.rayLaw_planeLaw p hp).2.1)
        filter_upwards [h2] with y ⟨hg, hX, hnorm⟩
        exact ⟨hg, hnorm, hX 0⟩
      -- Define a measurable `B_nz : Set (PlaneRay × PlaneField)` containing all `(r, H)` with `r.generated`, `r.normalized`,
      -- and `limUnder (selectedBankRead p n) ≠ 0` (via `J_sel` on the measurable generated set `G_gen`)!
      have hS_ac : Q_ent.map (fun y => (e_of y, F y)) ≪ J_full := by
        intro A hA
        have hpos_r : ENNReal.ofReal p.r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
        have h0 : ((Q_ent.prod (Measure.count : Measure ℤ)).map I_abs) A = 0 :=
          (mul_eq_zero.1 hA).resolve_left hpos_r
        have hle' : Q_ent.map (fun y => (e_of y, F y)) ≤ (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs :=
          Measure.le_iff.2 fun B hB => by
            rw [Measure.map_apply (he_m.prodMk hF_m) hB, Measure.map_apply hI_m hB]
            have hsub : (fun y => (e_of y, F y)) ⁻¹' B ×ˢ ({0} : Set ℤ) ⊆ I_abs ⁻¹' B := by
              rintro ⟨y, k⟩ ⟨hy, hk⟩; simp only [mem_singleton_iff] at hk; subst hk
              simpa [I_abs, absoluteSampler, liftRay, N25_2Pin.shift_zero, e_of] using hy
            calc Q_ent ((fun y => (e_of y, F y)) ⁻¹' B)
                = (Q_ent.prod (Measure.count : Measure ℤ)) (((fun y => (e_of y, F y)) ⁻¹' B) ×ˢ ({0} : Set ℤ)) := by
                    rw [Measure.prod_prod]; simp
              _ ≤ (Q_ent.prod (Measure.count : Measure ℤ)) (I_abs ⁻¹' B) := measure_mono hsub
        exact Measure.absolutelyContinuous_of_le hle' h0
      -- Work directly on `Q_ent`: pull `K₀`, `M₀`, `hGK₀`, `hChar₀`, `hRep₀` to `J_full`!
      -- Better: prove for `J_full`-a.e. `x` with `x.1.generated ∧ x.1.normalized ∧ x.1.X 0 ∈ Icc 0 fullTurn`,
      -- under `K₀ (H₀ x)`, `selectedBankRead p n (⟨x.1, _⟩, g) → 0` in probability!
      have hJ_char_all : ∀ᵐ x ∂J_full, ∀ cj : CoordJ,
          (K₀ (markedObservation (fun _ => (0 : ℝ)) x)).map (fun g => g (comb ⊤ cj)) =
            gaussianReal (M₀ (markedObservation (fun _ => (0 : ℝ)) x) (comb ⊤ cj))
              (greenCov (x.1.outside 0) (comb ⊤ cj) (comb ⊤ cj)).toNNReal :=
        ae_all_iff.2 fun cj => hChar₀ (comb ⊤ cj)
      -- Show that for `J_full`-a.e. `x` with `x.1.generated ∧ x.1.normalized ∧ x.1.X 0 ∈ Icc 0 fullTurn`,
      -- `K₀ (markedObservation (fun _ => 0) x) {g | ∃ j : ℤ, j ≠ 0 ∧ Tendsto (fun n => selectedBankRead p n (⟨x.1, hgen⟩, g)) atTop (𝓝 ((j : ℝ) * p.r))} = 0`!
      -- To make the event measurable on `PlaneField`, use `limUnder`: `|limUnder atTop (fun n => selectedBankRead p n (⟨x.1, hgen⟩, g))| ≥ p.r / 2`!
      have hK₀_zero : ∀ᵐ x ∂J_full,
          ∀ (hg : x.1.generated), x.1.normalized → x.1.X 0 ∈ Icc 0 fullTurn →
            K₀ (markedObservation (fun _ => (0 : ℝ)) x)
              {g : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨x.1, hg⟩, g))| ∧
                ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨x.1, hg⟩, g)) atTop (𝓝 L)} = 0 := by
        filter_upwards [hJ_char_all, hRep₀] with x hch ⟨_, hrep⟩ hg hnorm hX0
        let e := x.1
        let μ := K₀ (markedObservation (fun _ => (0 : ℝ)) x)
        let M := M₀ (markedObservation (fun _ => (0 : ℝ)) x)
        -- Step 1: Identify `μ` on ALL `PlaneTest` via `plane_gaussian_law_eq_of_comb`!
        have he0 : e.geometricTo 0 := hg 0
        have hClosed0 := isClosed_trace e 0 he0.1 he0.2.2.1
        let V₀ : Window := ⟨e.outside 0, hClosed0.isOpen_compl⟩
        have hV₀_adm : ZBAdmissible V₀ := trace_zbAdmissible_to he0
        obtain ⟨ν, hν, hνG, hμ_eq⟩ := plane_gaussian_law_eq_of_comb (V := V₀) hV₀_adm M hch
        letI := hν
        have hμ_eval : ∀ φ : PlaneTest, μ.map (fun g => g φ) =
            gaussianReal (M φ) (greenCov (e.outside 0) φ φ).toNNReal := fun φ => by
          rw [hμ_eq, Measure.map_map (measurable_distOn_apply φ) (measurable_add_fld M)]
          have heq : (fun g : PlaneField => g φ) ∘ (fun g => g + M) = (fun u : ℝ => u + M φ) ∘ (fun g => g φ) := rfl
          rw [heq, ← Measure.map_map (measurable_id.add_const _) (measurable_distOn_apply φ)]
          have hG := hνG.gaussian.hasGaussianLaw_eval φ
          have hLaw := hG.map_eq_gaussianReal
          have hm0' := hνG.centered φ
          have hCov := hνG.covariance_eq' φ φ
          have hvar := covariance_self hG.aemeasurable
          simp only [id_eq] at hLaw hm0' hCov hvar
          rw [hLaw, hm0', ← hvar, hCov, gaussianReal_map_add_const, zero_add]; rfl
        -- Step 2: Express `selectedBankRead p n (⟨e, hg⟩, g)` as `g (Φ n) + c_n`!
        let a_code := N29_2.code (N29_2.openingCodeIndex p.ρ (-e.U 0) (-e.V 0))
        let o := PlaneTurn.before (-e.U 0) (-e.V 0) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)
        have hw_leg : (CircleWord.reciprocal (-e.U 0) (-e.V 0) p.ρ).legal :=
          N29_2.legal_lifted_of_generated hg hp.2 0
        obtain ⟨hv, hu, hI_eq⟩ := N29_2.openingCodeIndex_spec hw_leg
        have hV_eq : e.V 0 = e.U 0 + e.X 0 := rfl
        have hv' : (PlaneTurn.before (-e.U 0) (-(e.U 0 + e.X 0)) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)).valid := by
          simpa [hV_eq] using hv
        have hu' : (PlaneTurn.before (-e.U 0) (-(e.U 0 + e.X 0)) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)).unforced := by
          simpa [hV_eq] using hu
        obtain ⟨ψ, _, hψ_pair, hψ_int, C_b, hC_b, hψ_var⟩ :=
          N28_3.exists_arbitrary_bank_disk_tests (p := p) (e.U 0) (e.X 0) (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code) hv'
        -- Push `ψ n` through `f := localCoord (e.inv 0) : punctured → e.exterior 0`!
        have hf_tip := (N24_5Ray.atTip_of_generated hg 0).1
        have hF_conf := N21_3.isConformalBijection_chart hf_tip
        have hExt_eq : e.exterior 0 = localCoord (e.inv 0) '' points punctured := by
          rw [PlaneTurn.points_punctured, ← N21_3.exterior_eq hf_tip]
        have hExt_open : IsOpen (e.exterior 0) :=
          hf_tip.1.1.2.1.1.preimage OnePoint.continuous_coe
        let ExtWin : Window := ⟨e.exterior 0, hExt_open⟩
        have hExt_le : ExtWin ≤ V₀ := fun z hz =>
          N21_3.exterior_subset_outside hz
        have hExt_diff_open : IsOpen (points V₀ \ points ExtWin) := by
          -- `e.exterior 0 = pt ⁻¹' connectedComponentIn (pt '' e.trace 0)ᶜ pole` is a union of connected components of `e.outside 0`!
          rw [isOpen_iff_mem_nhds]
          intro z ⟨hzV, hznE⟩
          -- `connectedComponentIn (points V₀) z` is open in `ℂ` and disjoint from `points ExtWin`!
          have hcc_open : IsOpen (connectedComponentIn (points V₀) z) := V₀.isOpen.connectedComponentIn
          refine Filter.mem_of_superset (hcc_open.mem_nhds (mem_connectedComponentIn hzV)) fun w hw => ⟨connectedComponentIn_subset _ _ hw, fun hwE => hznE ?_⟩
          -- Both `w` and `z` lie in the same connected component of `V₀ = (e.trace 0)ᶜ`, so `pt w` and `pt z` lie in the same
          -- connected component of `(pt '' e.trace 0)ᶜ`, hence `w ∈ e.exterior 0 → z ∈ e.exterior 0`!
          have hconn_pt : IsConnected (pt '' connectedComponentIn (points V₀) z) :=
            (isConnected_connectedComponentIn_iff.2 hzV).image pt OnePoint.continuous_coe.continuousOn
          have hsub_compl : pt '' connectedComponentIn (points V₀) z ⊆ (pt '' e.trace 0)ᶜ := by
            rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
            have : u = v := pt_injective huv
            exact connectedComponentIn_subset _ _ hu (this ▸ hv)
          have hsame : connectedComponentIn (pt '' e.trace 0)ᶜ (pt z) = connectedComponentIn (pt '' e.trace 0)ᶜ (pt w) :=
            connectedComponentIn_eq (hconn_pt.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hzV, rfl⟩ hsub_compl ⟨w, hw, rfl⟩)
          have hw_cc : pt w ∈ connectedComponentIn (pt '' e.trace 0)ᶜ pole := hwE
          have hpole_eq : connectedComponentIn (pt '' e.trace 0)ᶜ (pt w) = connectedComponentIn (pt '' e.trace 0)ᶜ pole :=
            connectedComponentIn_eq hw_cc
          change pt z ∈ connectedComponentIn (pt '' e.trace 0)ᶜ pole
          rw [← hpole_eq, ← hsame]
          exact mem_connectedComponentIn (hsub_compl ⟨z, mem_connectedComponentIn hzV, rfl⟩)
        have hbij_ext : SupercriticalConformalCovariance.ZBConformal.IsConformalBijection (localCoord (e.inv 0)) punctured ExtWin := by
          refine ⟨by rw [PlaneTurn.points_punctured]; exact hF_conf.1, ?_⟩
          refine ⟨fun w hw => hExt_eq ▸ ⟨w, hw, rfl⟩,
            by rw [PlaneTurn.points_punctured]; exact hF_conf.2.injOn,
            fun u hu => by rw [hExt_eq] at hu; exact hu⟩
        -- Pullback rule for `cutExteriorField p e 0`!
        have hd_chart : DifferentiableOn ℂ (localCoord (e.inv 0)) (points punctured) := by
          rw [PlaneTurn.points_punctured]; exact hF_conf.1
        have hi_chart : InjOn (localCoord (e.inv 0)) (points punctured) := by
          rw [PlaneTurn.points_punctured]; exact hF_conf.2.injOn
        have hm_chart : MapsTo (localCoord (e.inv 0)) (points punctured) (points (⊤ : Window)) := fun _ _ => trivial
        have hc_chart : ContinuousOn (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z)) (points punctured) :=
          ((PlaneTurn.continuousOn_chartTerm hf_tip p).comp hd_chart.continuousOn
            (fun w hw => hExt_eq ▸ ⟨w, hw, rfl⟩)).neg
        obtain ⟨P_ext, hP_supp, hP_eval, hP_int, hP_jac⟩ :=
          N4_6FieldCompose.pullAdd_rule hd_chart hi_chart hm_chart hc_chart
        -- Note `ψ n` is actually supported in `punctured` (since `o.f '' hCap (2*o.R) ⊆ punctured`)!
        -- Wait: `hψ_pair` uses `restrictField punctured K` where `K` is `DiskField`; we can read `cutExteriorField p e 0 g`
        -- directly via `pullAdd_rule` on `o.f`!
        obtain ⟨hd_o, hi_o, hm_o⟩ := PlaneTurn.opening_chart (-e.U 0) (-e.V 0) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)
          hv.2.1 hv.2.2.1
        have hc_o : ContinuousOn (o.correction p.q p.b) (points (hCap (2 * o.R))) :=
          (PlaneTurn.continuousOn_correction (-e.U 0) (-e.V 0) p.ρ _ _ _ hv.2.1 hv.2.2.1 p.q p.b).mono fun w hw =>
            mem_ball_zero_iff.2 (by linarith [(PlaneTurn.mem_of_points_hCap hw).2])
        obtain ⟨P_o, hPo_supp, hPo_eval, hPo_int, _⟩ := N4_6FieldCompose.pullAdd_rule hd_o hi_o hm_o hc_o
        -- For each `n`, let `φ_n := bankTest (hCap (2*o.R)) (bumpIn o.interval) n`, `ψ_p n := P_o (φ_n) : TestOn punctured`,
        -- and `Φ_n := P_ext (ψ_p n) : PlaneTest`!
        let φ_b (n : ℕ) : Test (hCap (2 * o.R)) := bankTest (hCap (2 * o.R)) (bumpIn o.interval) n
        let ψ_p (n : ℕ) : Test punctured := P_o (φ_b n)
        let Φ (n : ℕ) : PlaneTest := P_ext (ψ_p n)
        have hΦ_supp (n : ℕ) : tsupport (Φ n : ℂ → ℝ) ⊆ points ExtWin := by
          intro z hz; rw [hExt_eq]; exact hP_supp (ψ_p n) hz
        -- Compare `ψ_p n` with `ψ n : DiskTest`: they agree pointwise on `ℂ`!
        have hψ_p_eq (n : ℕ) : (ψ_p n : ℂ → ℝ) = (ψ n : ℂ → ℝ) := by
          -- Both satisfy `∫ m * ψ = ∫ m (o.f w) * φ_b n w` for all continuous `m`!
          -- Even simpler: evaluate `hψ_pair n` on `regular dWin m`!
          have h1 : ∀ (K : DiskField), K (testIncl punctured dWin (ψ_p n)) = K (ψ n) := fun K => by
            have hA := hψ_pair n K
            have hB := hPo_eval (restrictField punctured K) (φ_b n)
            rw [N25_2.restrictField_eq (interior_mono diff_subset), restrictDist_apply] at hB
            have hC : pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) (restrictField punctured K) (φ_b n) =
                pullAdd (hCap (2 * o.R)) (PlaneTurn.before (-e.U 0) (-(e.U 0 + e.X 0)) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)).f
                  ((PlaneTurn.before (-e.U 0) (-(e.U 0 + e.X 0)) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)).correction p.q p.b)
                  (restrictField punctured K) (bankTest (hCap (2 * o.R)) (bumpIn (PlaneTurn.before (-e.U 0) (-(e.U 0 + e.X 0)) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)).interval) n) := by
              simp [o, φ_b, hV_eq]
            rw [hC] at hB
            linarith
          have htest_eq : testIncl punctured dWin (ψ_p n) = ψ n := by
            by_contra hne
            have hdiff_ne : testIncl punctured dWin (ψ_p n) - ψ n ≠ 0 := sub_ne_zero.2 hne
            obtain ⟨z₀, hz₀⟩ : ∃ z₀, (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z₀ ≠ 0 := by
              by_contra hall; push_neg at hall; exact hdiff_ne (by ext z; exact hall z)
            have hK0 := h1 (regular dWin (fun z => (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z))
            have hsub0 : regular dWin (fun z => (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z)
                (testIncl punctured dWin (ψ_p n) - ψ n) = 0 := by
              rw [map_sub, hK0, sub_self]
            rw [N25_2.regular_apply ((testIncl punctured dWin (ψ_p n) - ψ n).continuous.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet)] at hsub0
            have hcont_sq : Continuous (fun z => (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z *
                (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z) := by fun_prop
            have hzero_all := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg _)
              (hcont_sq.integrable_of_hasCompactSupport ((testIncl punctured dWin (ψ_p n) - ψ n).hasCompactSupport.mul_right))).1 hsub0
            have hcz := hcont_sq.ae_eq_iff_eq volume |>.1 hzero_all
            have := congrFun hcz z₀
            exact hz₀ (mul_self_eq_zero.1 this)
          ext z
          rw [← coe_testIncl (interior_mono diff_subset : punctured ≤ dWin) (ψ_p n), htest_eq]
        -- Express `selectedBankRead p n (⟨e, hg⟩, g) = g (Φ n) + c_n`!
        let c_n (n : ℕ) : ℝ :=
          (∫ w, (-e.chartTerm p 0 (localCoord (e.inv 0) w)) * ψ_p n w) +
          (∫ w, o.correction p.q p.b w * φ_b n w) -
          (if o.x < 0 then -lam p.q else lam p.q)
        have hread_eq (n : ℕ) (g : PlaneField) :
            N29_2.selectedBankRead p n (⟨e, hg⟩, g) = g (Φ n) + c_n n := by
          unfold N29_2.selectedBankRead N29_2.fixedBankRead
          have h1 : pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) (cutExteriorField p e 0 g) (φ_b n) =
              cutExteriorField p e 0 g (ψ_p n) + ∫ w, o.correction p.q p.b w * φ_b n w :=
            hPo_eval (cutExteriorField p e 0 g) (φ_b n)
          have h2 : cutExteriorField p e 0 g (ψ_p n) =
              g (Φ n) + ∫ w, (-e.chartTerm p 0 (localCoord (e.inv 0) w)) * ψ_p n w :=
            hP_eval g (ψ_p n)
          have hI_match : bankTest (hCap (2 * N29_2.radius a_code))
              (bumpIn (unmarkedAnchorInterval (N29_2.radius a_code) (N29_2.anchor a_code))) n = φ_b n := by
            dsimp only [φ_b, o]; rw [hI_eq]; rfl
          change pullAdd (hCap (2 * N29_2.radius a_code)) o.f (o.correction p.q p.b) (cutExteriorField p e 0 g)
              (bankTest (hCap (2 * N29_2.radius a_code))
                (bumpIn (unmarkedAnchorInterval (N29_2.radius a_code) (N29_2.anchor a_code))) n) -
              (if N29_2.anchor a_code < 0 then -lam p.q else lam p.q) = _
          rw [hI_match, h1, h2]
          dsimp only [c_n, o]; ring
        -- Compute mean `μ_n = M (Φ n) + c_n n → 0` and variance `v_n = greenCov (e.outside 0) (Φ n) (Φ n) → 0`!
        have hmean_zero : Tendsto (fun n => M (Φ n) + c_n n) atTop (𝓝 0) := by
          have hM_eq (n : ℕ) : M (Φ n) + c_n n =
              ∫ w, (o.a.harmonic p.q p.C (o.f w) + o.correction p.q p.b w - o.word.heights p.q o.x) * φ_b n w := by
            have hrep_n : M (Φ n) = ∫ z, e.mean p 0 z * Φ n z :=
              hrep (Φ n) ((hΦ_supp n).trans hExt_le)
            have hext_eq : (∫ z, e.mean p 0 z * Φ n z) =
                ∫ w, e.mean p 0 (localCoord (e.inv 0) w) * ψ_p n w := hP_int (e.mean p 0) (ψ_p n)
            have hmean_on : ∀ w ∈ points punctured,
                e.mean p 0 (localCoord (e.inv 0) w) + (-e.chartTerm p 0 (localCoord (e.inv 0) w)) =
                o.a.harmonic p.q p.C w := fun w hw => by
              have hmem : localCoord (e.inv 0) w ∈ e.exterior 0 := hExt_eq ▸ ⟨w, hw, rfl⟩
              rw [PlaneRay.mean, if_pos hmem, PlaneRay.extMean]
              have hj : e.jCoord 0 (localCoord (e.inv 0) w) = w :=
                N21_3.jCoord_chart hf_tip (by simpa [PlaneTurn.points_punctured] using hw)
              rw [hj]; ring
            have hint_a : Integrable (fun w => e.mean p 0 (localCoord (e.inv 0) w) * ψ_p n w) := by
              have hcont_m : ContinuousOn (fun w => e.mean p 0 (localCoord (e.inv 0) w)) (points punctured) := by
                have h1 : ContinuousOn (fun w => o.a.harmonic p.q p.C w + e.chartTerm p 0 (localCoord (e.inv 0) w)) (points punctured) :=
                  ((N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn.mono (interior_mono diff_subset)).add
                    ((PlaneTurn.continuousOn_chartTerm hf_tip p).comp hd_chart.continuousOn fun w hw => hExt_eq ▸ ⟨w, hw, rfl⟩)
                refine h1.congr fun w hw => ?_
                have := hmean_on w hw; linarith
              exact N25_2.integrable_mul_test hcont_m (ψ_p n)
            have hint_b : Integrable (fun w => (-e.chartTerm p 0 (localCoord (e.inv 0) w)) * ψ_p n w) :=
              N25_2.integrable_mul_test hc_chart (ψ_p n)
            have hcomb1 : M (Φ n) + ∫ w, (-e.chartTerm p 0 (localCoord (e.inv 0) w)) * ψ_p n w =
                ∫ w, o.a.harmonic p.q p.C w * ψ_p n w := by
              rw [hrep_n, hext_eq, ← integral_add hint_a hint_b]
              refine integral_congr_ae (ae_of_all _ fun w => ?_)
              by_cases hw : w ∈ points punctured
              · rw [← add_mul, hmean_on w hw]
              · have h0 : ψ_p n w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw ((ψ_p n).tsupport_subset h)
                simp [h0]
            have hcomb2 : (∫ w, o.a.harmonic p.q p.C w * ψ_p n w) =
                ∫ w, o.a.harmonic p.q p.C (o.f w) * φ_b n w := hPo_int (o.a.harmonic p.q p.C) (φ_b n)
            have hht : o.word.heights p.q o.x = if o.x < 0 then -lam p.q else lam p.q :=
              N29_2.heights_at_unforced hu p.q
            have hmass1 : (∫ w, (φ_b n : ℂ → ℝ) w) = 1 := BankTest.mass_bankTest_eq_one hv n
            have hint1 : Integrable (fun w => o.a.harmonic p.q p.C (o.f w) * φ_b n w) :=
              N25_2.integrable_mul_test (((N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn.mono
                (interior_mono diff_subset)).comp hd_o.continuousOn hm_o) (φ_b n)
            have hint2 : Integrable (fun w => o.correction p.q p.b w * φ_b n w) :=
              N25_2.integrable_mul_test hc_o (φ_b n)
            have hint3 : Integrable (fun w => o.word.heights p.q o.x * φ_b n w) :=
              (φ_b n).continuous.integrable_of_hasCompactSupport (φ_b n).hasCompactSupport |>.const_mul _
            dsimp only [c_n]
            rw [← add_sub_assoc, ← add_assoc, hcomb1, hcomb2, ← hht,
              show o.word.heights p.q o.x = ∫ w, o.word.heights p.q o.x * φ_b n w by
                rw [integral_const_mul, hmass1, mul_one],
              ← integral_add hint1 hint2, ← integral_sub (hint1.add hint2) hint3]
            refine integral_congr_ae (ae_of_all _ fun w => ?_); ring
          simp_rw [hM_eq]
          simpa [o, φ_b, hV_eq] using
            N28_3.arbitrary_opening_bank_mean hp (e.U 0) (e.X 0) hX0 (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code) hv' hu'
        have hvar_zero : Tendsto (fun n => greenCov (e.outside 0) (Φ n) (Φ n)) atTop (𝓝 0) := by
          -- Show `Φ n` is the conformal pushforward of `ψ_p n`, so `greenCov (e.outside 0) (Φ n) (Φ n) = greenCov ExtWin (Φ n) (Φ n) = greenCov punctured (ψ_p n) (ψ_p n) = greenCov dWin (ψ n) (ψ n) ≤ C_b * (1/2)^n → 0`!
          have hΦ_cov (n : ℕ) : greenCov (e.outside 0) (Φ n) (Φ n) = greenCov (points dWin) (ψ n) (ψ n) := by
            let Φ_ext : TestOn ExtWin := ⟨Φ n, (Φ n).contDiff, (Φ n).hasCompactSupport, hΦ_supp n⟩
            have hΦ_push : Φ_ext = SupercriticalConformalCovariance.ZBConformal.confPushTest hbij_ext (ψ_p n) := by
              ext z
              by_cases hz : z ∈ points ExtWin
              · rw [hExt_eq] at hz
                obtain ⟨w, hw, rfl⟩ := hz
                have h1 := hP_jac (ψ_p n) w hw
                have h2 : SupercriticalConformalCovariance.ZBConformal.confPushTest hbij_ext (ψ_p n) (localCoord (e.inv 0) w) *
                    ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = ψ_p n w := by
                  change SupercriticalConformalCovariance.ZBConformal.confPullFun (Function.invFunOn (localCoord (e.inv 0)) (punctured : Set ℂ))
                    ExtWin (ψ_p n) (localCoord (e.inv 0) w) * ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = _
                  rw [SupercriticalConformalCovariance.ZBConformal.confPullFun_of_mem (hExt_eq ▸ ⟨w, hw, rfl⟩),
                    hbij_ext.2.injOn.leftInvOn_invFunOn hw]
                  have hinv := SupercriticalConformalCovariance.ZBConformal.inverse_deriv_mul hbij_ext hw
                  have hn := congrArg norm hinv
                  rw [norm_mul, norm_one] at hn
                  have he : ‖deriv (Function.invFunOn (localCoord (e.inv 0)) (punctured : Set ℂ)) (localCoord (e.inv 0) w)‖ ^ 2 *
                      ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = 1 := by rw [← mul_pow, hn, one_pow]
                  change ‖deriv (Function.invFunOn (localCoord (e.inv 0)) (punctured : Set ℂ)) (localCoord (e.inv 0) w)‖ ^ 2 *
                    ψ_p n w * ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = _
                  rw [mul_right_comm, he, one_mul]
                exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
                  (QuantumZipper.CA.deriv_ne_zero_of_injOn punctured.isOpen hd_chart hi_chart hw))) (h1.trans h2.symm)
              · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hΦ_supp n h)),
                  image_eq_zero_of_notMem_tsupport (fun h => hz ((SupercriticalConformalCovariance.ZBConformal.confPushTest hbij_ext (ψ_p n)).tsupport_subset h))]
            have h1 : greenCov (e.outside 0) (Φ n) (Φ n) = zeroGFFTestCov V₀ (testIncl ExtWin V₀ Φ_ext) (testIncl ExtWin V₀ Φ_ext) := by
              unfold greenCov; congr 1 <;> exact (coe_testIncl hExt_le Φ_ext).symm
            rw [h1, hcov_clopen hExt_le hExt_diff_open Φ_ext, hΦ_push,
              SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hbij_ext]
            -- Now `zeroGFFTestCov punctured (ψ_p n) (ψ_p n) = zeroGFFTestCov dWin (ψ n) (ψ n)` via `zeroGFFTestCov_sdiff_finset` on `{0}`!
            have hpunc_eq : (punctured : Set ℂ) = (dWin : Set ℂ) \ ({(0 : ℂ)} : Finset ℂ) := by
              rw [PlaneTurn.points_punctured]; ext z; simp [dWin, IGBlueprint.D]
            have h2 := zeroGFFTestCov_sdiff_finset (U := dWin) ({0} : Finset ℂ) (ψ n) (ψ n)
            unfold greenCov
            rw [← h2, hpunc_eq]
            congr 1 <;> exact hψ_p_eq n
          simp_rw [hΦ_cov]
          refine squeeze_zero' (Eventually.of_forall fun n => LQGMetric.zeroGFFTestCov_self_nonneg (N25_2.greenian_dWin.2) (ψ n))
            hψ_var ?_
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul C_b)
        -- Step 3: By Chebyshev on `gaussianReal (M (Φ n) + c_n n) (v_n)`, `μ {g | p.r / 3 ≤ |selectedBankRead p n|} → 0`!
        have hprob_zero : Tendsto (fun n => μ {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|}) atTop (𝓝 0) := by
          have hev_mean : ∀ᶠ n in atTop, |M (Φ n) + c_n n| ≤ p.r / 6 := by
            have := hmean_zero.abs
            rw [abs_zero] at this
            exact this.eventually (Iic_mem_nhds (by positivity))
          have hle : ∀ᶠ n in atTop,
              μ {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|} ≤
              ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2) := by
            filter_upwards [hev_mean] with n hmn
            have hsub : {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|} ⊆
                (fun g => g (Φ n)) ⁻¹' {u : ℝ | p.r / 6 ≤ |u - M (Φ n)|} := fun g hg' => by
              simp only [mem_preimage, mem_setOf_eq] at hg' ⊢
              rw [hread_eq n g] at hg'
              have htri : |g (Φ n) + c_n n| ≤ |g (Φ n) - M (Φ n)| + |M (Φ n) + c_n n| := by
                have heq : g (Φ n) + c_n n = (g (Φ n) - M (Φ n)) + (M (Φ n) + c_n n) := by ring
                rw [heq]; exact abs_add_le _ _
              linarith
            calc μ {g | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|}
                ≤ μ ((fun g => g (Φ n)) ⁻¹' {u : ℝ | p.r / 6 ≤ |u - M (Φ n)|}) := measure_mono hsub
              _ = (gaussianReal (M (Φ n)) (greenCov (e.outside 0) (Φ n) (Φ n)).toNNReal)
                    {u : ℝ | p.r / 6 ≤ |u - M (Φ n)|} := by
                  rw [← hμ_eval (Φ n), Measure.map_apply (measurable_distOn_apply _)
                    (measurableSet_le measurable_const ((measurable_id.sub_const _).abs))]
              _ ≤ ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2) := by
                  set v := (greenCov (e.outside 0) (Φ n) (Φ n)).toNNReal
                  have hnn : 0 ≤ greenCov (e.outside 0) (Φ n) (Φ n) :=
                    LQGMetric.zeroGFFTestCov_self_nonneg hV₀_adm (Φ n)
                  have hint : Integrable (fun u : ℝ => (u - M (Φ n)) ^ 2) (gaussianReal (M (Φ n)) v) :=
                    (memLp_id_gaussianReal 2).sub (memLp_const _) |>.integrable_sq
                  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint ((p.r / 6) ^ 2)
                  have hvar_eq : (∫ u, (u - M (Φ n)) ^ 2 ∂gaussianReal (M (Φ n)) v) = (v : ℝ) := by
                    have h1 := variance_id_gaussianReal (μ := M (Φ n)) (v := v)
                    rw [variance_eq_integral measurable_id.aemeasurable, integral_id_gaussianReal] at h1
                    exact h1
                  have hsub2 : {u : ℝ | p.r / 6 ≤ |u - M (Φ n)|} ⊆ {u : ℝ | (p.r / 6) ^ 2 ≤ (u - M (Φ n)) ^ 2} :=
                    fun u hu => by nlinarith [sq_abs (u - M (Φ n))]
                  calc gaussianReal (M (Φ n)) v {u | p.r / 6 ≤ |u - M (Φ n)|}
                      ≤ gaussianReal (M (Φ n)) v {u | (p.r / 6) ^ 2 ≤ (u - M (Φ n)) ^ 2} := measure_mono hsub2
                    _ = ENNReal.ofReal ((gaussianReal (M (Φ n)) v).real {u | (p.r / 6) ^ 2 ≤ (u - M (Φ n)) ^ 2}) :=
                        (ENNReal.ofReal_measureReal (measure_ne_top _ _)).symm
                    _ ≤ ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2) := by
                        refine ENNReal.ofReal_le_ofReal ?_
                        rw [le_div_iff₀ (by positivity), mul_comm, ← Real.coe_toNNReal _ hnn]
                        exact hmark.trans_eq hvar_eq
          have h0 : Tendsto (fun n => ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2)) atTop (𝓝 0) := by
            simpa using (ENNReal.continuous_ofReal.tendsto 0).comp (hvar_zero.div_const _)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
            (Eventually.of_forall fun _ => zero_le _) hle
        -- Step 4: Any `g` with `selectedBankRead → L` and `|L| ≥ p.r / 2` eventually has `|selectedBankRead| ≥ p.r / 3`!
        let Bad := {g : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e, hg⟩, g))| ∧
          ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e, hg⟩, g)) atTop (𝓝 L)}
        have hBad_sub : Bad ⊆ ⋃ N : ℕ, ⋂ n ≥ N, {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|} := by
          intro g ⟨hLge, L, hL⟩
          rw [hL.limUnder_eq] at hLge
          have hev : ∀ᶠ n in atTop, p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)| :=
            (hL.abs).eventually (Ici_mem_nhds (by linarith))
          obtain ⟨N, hN⟩ := eventually_atTop.1 hev
          exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩
        have hBad0 : ∀ N : ℕ, μ (⋂ n ≥ N, {g : PlaneField | p.r / 3 ≤ |N29_2.selectedBankRead p n (⟨e, hg⟩, g)|}) = 0 := fun N => by
          refine le_antisymm ?_ (zero_le _)
          refine ge_of_tendsto hprob_zero ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          exact measure_mono (biInter_subset_of_mem hn)
        exact measure_mono_null hBad_sub (measure_iUnion_null hBad0)
      -- Step 3c: Use `ν_ray := condDistrib (encodePlane ∘ e_of) (H₀ ∘ (e_of, F)) Q_ent` to average the
      -- measurable bad-event indicator over `c ~ ν_ray h`! Since `selectedBankRead p n` depends ONLY on
      -- `(decodePlane c).absolute 0 = h.2`, the average is `H₀`-a.e. constant across `c`, measurable on
      -- `MarkedHistory × PlaneField`, and integrates to `0` against `K₀ (H₀ x)`!
      let H₀ : PlaneRay × PlaneField → MarkedHistory := markedObservation (fun _ : PlaneRay => (0 : ℝ))
      have hH₀_m : AEMeasurable H₀ J_full := hGK₀.1
      have hQ_cont : ∀ᵐ y ∂Q_ent, e_of y ∈ N20_0.planeCont :=
        ae_of_all _ fun y => N20_0.decodePlane_cont (y.1 0).1
      have hH₀_Q_m : Measurable (fun y : EntranceSample => H₀ (e_of y, F y)) :=
        measurable_const.prodMk (measurable_absolute_cont he_m (fun y => N20_0.decodePlane_cont (y.1 0).1) measurable_const)
      -- Pick a measurable good set `G_code ⊆ PlaneCode` of full `Q_ent.map (encodePlane ∘ e_of)`-measure
      -- inside `{c | (decodePlane c).generated ∧ (decodePlane c).normalized ∧ (decodePlane c).X 0 ∈ Icc 0 fullTurn}`!
      have hCode_good : ∀ᵐ c ∂(Q_ent.map (fun y => encodePlane (e_of y))),
          (decodePlane c).generated ∧ (decodePlane c).normalized ∧ (decodePlane c).X 0 ∈ Icc 0 fullTurn := by
        have hm_enc : Measurable (fun y : EntranceSample => encodePlane (e_of y)) :=
          measurable_encodePlane.comp he_m
        have hae_Q : ∀ᵐ y ∂Q_ent, (decodePlane (encodePlane (e_of y))).generated ∧
            (decodePlane (encodePlane (e_of y))).normalized ∧
            (decodePlane (encodePlane (e_of y))).X 0 ∈ Icc 0 fullTurn := by
          filter_upwards [hQ_gen, hQ_cont] with y ⟨hg, hn, hX⟩ hc
          rwa [decodePlane_encode hc]
        -- Use `OnGood.exists_good` on `Q_ent`? Actually `PlaneCode` is StandardBorel, so `OnGood.exists_good`
        -- directly on `Q_ent.map (encodePlane ∘ e_of)` gives a measurable conull set `G_code ⊆ PlaneCode`!
        exact N22_1.ae_map_pred_standard hm_enc hae_Q
      obtain ⟨G_code, hG_code_m, hG_code_ae, hG_code_spec⟩ := OnGood.exists_good hCode_good
      -- Measurable bad-event indicator `Ind_bad : PlaneCode × PlaneField → ℝ≥0∞` using `N29_2.measurable_selectedBankRead`!
      let readCode (n : ℕ) (q : PlaneCode × PlaneField) : ℝ :=
        if h : q.1 ∈ G_code then N29_2.selectedBankRead p n (⟨decodePlane q.1, (hG_code_spec q.1 h).1⟩, q.2) else 0
      have hreadCode_m (n : ℕ) : Measurable (readCode n) := by
        let f_sub : G_code × PlaneField → ℝ := fun q =>
          N29_2.selectedBankRead p n (⟨decodePlane q.1.1, (hG_code_spec q.1.1 q.1.2).1⟩, q.2)
        have hf_sub_m : Measurable f_sub :=
          (N29_2.measurable_selectedBankRead p n).comp
            (((measurable_decodePlane.comp measurable_subtype_coe).subtype_mk.comp measurable_fst).prodMk measurable_snd)
        have hG_prod : MeasurableSet (G_code ×ˢ (univ : Set PlaneField)) := hG_code_m.prod MeasurableSet.univ
        have heq : readCode n = fun q => if h : q ∈ G_code ×ˢ (univ : Set PlaneField) then
            f_sub (⟨q.1, h.1⟩, q.2) else 0 := by
          funext ⟨c, g⟩; by_cases hc : c ∈ G_code <;> simp [readCode, f_sub, hc]
        rw [heq]
        have hcomp : Measurable (fun q : (G_code ×ˢ (univ : Set PlaneField) : Set (PlaneCode × PlaneField)) =>
            f_sub (⟨q.1.1, q.2.1⟩, q.1.2)) :=
          hf_sub_m.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe))
        exact hcomp.dite measurable_const hG_prod
      -- Use `B_lim` (Cauchy + `|limUnder| ≥ p.r / 2`), which is Borel and directly equals the set in `hK₀_zero`!
      let B_lim : Set (PlaneCode × PlaneField) :=
        {q : PlaneCode × PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => readCode n q)|} ∩
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N, {q : PlaneCode × PlaneField | |readCode m q - readCode n q| ≤ 1 / ((k : ℝ) + 1)}
      have hB_lim_m : MeasurableSet B_lim :=
        (measurableSet_le measurable_const
          (StronglyMeasurable.limUnder fun n => (hreadCode_m n).stronglyMeasurable).measurable.abs).inter
          (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
            MeasurableSet.biInter (countable_toSet _) fun m _ =>
              MeasurableSet.biInter (countable_toSet _) fun n _ =>
                measurableSet_le ((hreadCode_m m).sub (hreadCode_m n)).abs measurable_const)
      have hB_lim_iff : ∀ q : PlaneCode × PlaneField,
          q ∈ B_lim ↔ (p.r / 2 ≤ |limUnder atTop (fun n => readCode n q)| ∧
            ∃ L : ℝ, Tendsto (fun n => readCode n q) atTop (𝓝 L)) := fun q => by
        simp only [B_lim, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_iUnion]
        refine and_congr_right fun _ => ?_
        constructor
        · intro hcauchy
          have hc : CauchySeq (fun n => readCode n q) := by
            rw [Metric.cauchySeq_iff]
            intro ε hε
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
            obtain ⟨N, hN⟩ := hcauchy k
            exact ⟨N, fun m hm n hn => (by simpa [Real.dist_eq] using hN m hm n hn : dist (readCode m q) (readCode n q) ≤ 1 / ((k : ℝ) + 1)).trans_lt hk⟩
          exact cauchySeq_tendsto_of_complete hc
        · rintro ⟨L, hL⟩ k
          have hc := hL.cauchySeq
          rw [Metric.cauchySeq_iff] at hc
          obtain ⟨N, hN⟩ := hc (1 / ((k : ℝ) + 1)) (by positivity)
          exact ⟨N, fun m hm n hn => (by simpa [Real.dist_eq] using hN m hm n hn).le⟩
      -- Conditional distribution `ν_ray : Kernel MarkedHistory PlaneCode` of `encodePlane (e_of y)` given `H₀ (e_of y, F y)` under `Q_ent`!
      let ν_ray : Kernel MarkedHistory PlaneCode :=
        condDistrib (fun y : EntranceSample => encodePlane (e_of y)) (fun y => H₀ (e_of y, F y)) Q_ent
      have hG_ν : Given Q_ent (fun y => H₀ (e_of y, F y)) (fun y => encodePlane (e_of y)) ν_ray :=
        given_condDistrib hH₀_Q_m.aemeasurable (measurable_encodePlane.comp he_m).aemeasurable
      -- For `Q_ent`-a.e. `y`, for `(ν_ray (H₀ (e_of y, F y)))`-a.e. `c`: `c ∈ G_code` and `(decodePlane c).absolute 0 = (e_of y).absolute 0`!
      have hν_good' : ∀ᵐ y ∂Q_ent, ∀ᵐ c ∂ν_ray (H₀ (e_of y, F y)),
          c ∈ G_code ∧ (decodePlane c).absolute 0 = (e_of y).absolute 0 := by
        have habs_m : Measurable (fun c : PlaneCode => encodePlane ((decodePlane c).absolute 0)) :=
          measurable_encodePlane.comp (measurable_absolute_cont measurable_decodePlane (fun c => decodePlane_cont c) measurable_const)
        let GoodRel' : Set (MarkedHistory × PlaneCode) :=
          {p | p.2 ∈ G_code ∧ encodePlane ((decodePlane p.2).absolute 0) = encodePlane p.1.2}
        have hGoodRel'_m : MeasurableSet GoodRel' :=
          (hG_code_m.preimage measurable_snd).inter
            (measurableSet_eq_fun (habs_m.comp measurable_snd) (measurable_encodePlane.comp (measurable_snd.comp measurable_fst)))
        have hcomp : Q_ent.map (fun y => (H₀ (e_of y, F y), encodePlane (e_of y))) =
            (Q_ent.map (fun y => H₀ (e_of y, F y))) ⊗ₘ ν_ray :=
          (Measure.compProd_condDistrib hH₀_Q_m.aemeasurable (measurable_encodePlane.comp he_m).aemeasurable).symm
        have hae_rel' : ∀ᵐ p ∂((Q_ent.map (fun y => H₀ (e_of y, F y))) ⊗ₘ ν_ray), p ∈ GoodRel' := by
          rw [← hcomp, ae_map_iff (hH₀_Q_m.prodMk (measurable_encodePlane.comp he_m)).aemeasurable hGoodRel'_m]
          have hG_Q : ∀ᵐ y ∂Q_ent, encodePlane (e_of y) ∈ G_code :=
            ae_of_ae_map (measurable_encodePlane.comp he_m).aemeasurable hG_code_ae
          filter_upwards [hG_Q, hQ_cont] with y hGy hcy
          exact ⟨hGy, by rw [decodePlane_encode hcy]; rfl⟩
        filter_upwards [ae_of_ae_map hH₀_Q_m.aemeasurable (Measure.ae_ae_of_ae_compProd hae_rel'), hQ_cont] with y hy hcy
        have habs_cont : (e_of y).absolute 0 ∈ N20_0.planeCont :=
          ⟨⟨hcy.1.1.comp (continuous_const.min continuous_id), hcy.1.2.comp (continuous_const.min continuous_id)⟩,
            hcy.2.comp (continuous_const.min continuous_id)⟩
        filter_upwards [hy] with c ⟨hcG, hce⟩
        refine ⟨hcG, ?_⟩
        have hc_cont : (decodePlane c).absolute 0 ∈ N20_0.planeCont :=
          ⟨⟨(decodePlane_cont c).1.1.comp (continuous_const.min continuous_id),
            (decodePlane_cont c).1.2.comp (continuous_const.min continuous_id)⟩,
            (decodePlane_cont c).2.comp (continuous_const.min continuous_id)⟩
        have := congrArg decodePlane hce
        rwa [decodePlane_encode hc_cont, decodePlane_encode habs_cont] at this
      -- Define `Φ_bad : MarkedHistory × PlaneField → ℝ≥0∞` by averaging `B_lim.indicator 1` over `c ~ ν_ray h`!
      let Φ_bad : MarkedHistory × PlaneField → ℝ≥0∞ := fun p =>
        ∫⁻ c, B_lim.indicator (fun _ => (1 : ℝ≥0∞)) (c, p.2) ∂ν_ray p.1
      have hΦ_bad_m : Measurable Φ_bad := by
        let ker' : Kernel (MarkedHistory × PlaneField) PlaneCode := ν_ray.comap Prod.fst measurable_fst
        have harg_m : Measurable (fun q : (MarkedHistory × PlaneField) × PlaneCode =>
            B_lim.indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1.2)) :=
          (measurable_const.indicator hB_lim_m).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
        exact MeasureTheory.Measurable.lintegral_kernel_prod_right (κ := ker') harg_m
      -- Key invariance: whenever `r₁.generated`, `r₂.generated`, and `r₁.absolute 0 = r₂.absolute 0`,
      -- `selectedBankRead p n (⟨r₁, _⟩, g) = selectedBankRead p n (⟨r₂, _⟩, g)`!
      have hread_abs0 : ∀ {r₁ r₂ : PlaneRay} (hg₁ : r₁.generated) (hg₂ : r₂.generated)
          (habs : r₁.absolute 0 = r₂.absolute 0) (g : PlaneField) (n : ℕ),
          N29_2.selectedBankRead p n (⟨r₁, hg₁⟩, g) = N29_2.selectedBankRead p n (⟨r₂, hg₂⟩, g) := by
        intro r₁ r₂ hg₁ hg₂ habs g n
        have hU : r₁.U 0 = r₂.U 0 := by simpa [PlaneRay.absolute] using congrArg (fun r : PlaneRay => r.U 0) habs
        have hX : r₁.X 0 = r₂.X 0 := by simpa [PlaneRay.absolute] using congrArg (fun r : PlaneRay => r.X 0) habs
        have hV : r₁.V 0 = r₂.V 0 := by unfold PlaneRay.V; rw [hU, hX]
        have htr : r₁.trace 0 = r₂.trace 0 := by
          have := congrArg (fun r : PlaneRay => r.trace 0) habs
          simpa [trace_absolute] using this
        have hinv : r₁.inv 0 = r₂.inv 0 := by unfold PlaneRay.inv; rw [htr]
        have hdom : r₁.domain 0 = r₂.domain 0 := by unfold PlaneRay.domain; rw [htr]
        have hext : r₁.exterior 0 = r₂.exterior 0 := by unfold PlaneRay.exterior; rw [hdom]
        have hj : r₁.jCoord 0 = r₂.jCoord 0 := by unfold PlaneRay.jCoord PlaneRay.j; rw [hinv]
        have hch : r₁.chartTerm p 0 = r₂.chartTerm p 0 := by
          funext z; unfold PlaneRay.chartTerm PlaneRay.extLog; rw [hext, hj]
        unfold N29_2.selectedBankRead N29_2.fixedBankRead
        dsimp only
        have h1 : (-r₁.U 0) = (-r₂.U 0) := congrArg Neg.neg hU
        have h2 : (-r₁.V 0) = (-r₂.V 0) := congrArg Neg.neg hV
        simp only [h1, h2, hinv, hch]
      -- Hence for `Q_ent`-a.e. `y` and EVERY `g : PlaneField`:
      -- `Φ_bad (H₀ (e_of y, F y), g) = if (p.r / 2 ≤ |limUnder ...| ∧ ∃ L, Tendsto ...) then 1 else 0`!
      have hΦ_eval : ∀ᵐ y ∂Q_ent, ∀ (hg : (e_of y).generated) (g : PlaneField),
          Φ_bad (H₀ (e_of y, F y), g) =
          ({g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
            ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)}).indicator
            (fun _ => (1 : ℝ≥0∞)) g := by
        filter_upwards [hν_good'] with y hy hg g
        dsimp only [Φ_bad]
        have hae_c : (fun c => B_lim.indicator (fun _ => (1 : ℝ≥0∞)) (c, g)) =ᵐ[ν_ray (H₀ (e_of y, F y))]
            fun _ => ({g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
              ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)}).indicator
              (fun _ => (1 : ℝ≥0∞)) g := by
          filter_upwards [hy] with c ⟨hcG, hce⟩
          have hseq : (fun n => readCode n (c, g)) = fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g) :=
            funext fun n => by
              simp only [readCode, dif_pos hcG]
              exact hread_abs0 (hG_code_spec c hcG).1 hg hce g n
          have hiff : (c, g) ∈ B_lim ↔ (p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g))| ∧
              ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g)) atTop (𝓝 L)) := by
            rw [hB_lim_iff, hseq]
          by_cases h1 : (c, g) ∈ B_lim
          · simp [h1, hiff.1 h1]
          · simp [h1, fun h2 => h1 (hiff.2 h2)]
        rw [lintegral_congr_ae hae_c, lintegral_const, measure_univ, mul_one]
      -- Now restrict `J_full` to `A_supp := {h : MarkedHistory | ∫⁻ g, Φ_bad (h, g) ∂K₀ h = 0}`!
      let A_zero : Set MarkedHistory := {h : MarkedHistory | (∫⁻ g, Φ_bad (h, g) ∂K₀ h) = 0}
      have hA_zero_m : MeasurableSet A_zero :=
        (MeasureTheory.Measurable.lintegral_kernel_prod_right hΦ_bad_m) (measurableSet_singleton 0)
      -- Show `Q_ent`-a.e. `y` satisfies `H₀ (e_of y, F y) ∈ A_zero`!
      have hQ_in_A : ∀ᵐ y ∂Q_ent, H₀ (e_of y, F y) ∈ A_zero := by
        have hK₀_Q : ∀ᵐ y ∂Q_ent, ∀ (hg : (e_of y).generated), (e_of y).normalized → (e_of y).X 0 ∈ Icc 0 fullTurn →
            K₀ (H₀ (e_of y, F y))
              {g : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g))| ∧
                ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g)) atTop (𝓝 L)} = 0 :=
          ae_of_ae_map (he_m.prodMk hF_m).aemeasurable (hS_ac.ae_le hK₀_zero)
        filter_upwards [hQ_gen, hΦ_eval, hK₀_Q] with y ⟨hg, hnorm, hX0⟩ hΦy hK0y
        change (∫⁻ g, Φ_bad (H₀ (e_of y, F y), g) ∂K₀ (H₀ (e_of y, F y))) = 0
        have heq_fn : (fun g => Φ_bad (H₀ (e_of y, F y), g)) =
            ({g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
              ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)}).indicator
              (fun _ => (1 : ℝ≥0∞)) := funext fun g => hΦy hg g
        rw [heq_fn, lintegral_eq_zero_iff' (by
          rw [← heq_fn]; exact (hΦ_bad_m.comp (measurable_const.prodMk measurable_id)).aemeasurable)]
        -- Since `K₀ (H₀ (e_of y, F y))` assigns measure `0` to the indicator set, the indicator is `0` a.e.!
        have h0 := hK0y hg hnorm hX0
        filter_upwards [compl_mem_ae_iff.2 (by rwa [compl_compl])] with g hg'
        exact indicator_of_notMem hg' _
      -- By `Given J_full H₀ Prod.snd K₀` (`hGK₀`), `∫⁻ x in H₀ ⁻¹' A_zero, Φ_bad (H₀ x, x.2) ∂J_full = 0`!
      have hJ_int0 : (∫⁻ x in H₀ ⁻¹' A_zero, Φ_bad (H₀ x, x.2) ∂J_full) = 0 := by
        -- Prove `∫⁻ x in H₀ ⁻¹' A_zero, Φ_bad (H₀ x, x.2) ∂J_full = ∫⁻ x in H₀ ⁻¹' A_zero, (∫⁻ g, Φ_bad (H₀ x, g) ∂K₀ (H₀ x)) ∂J_full`
        -- via `J_full.map (H₀, Prod.snd) = (J_full.map H₀) ⊗ₘ K₀`!
        have hJ_H0_sf : SigmaFinite (J_full.map H₀) := by
          have hsum : (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs =
              Measure.sum fun k : ℤ => Q_ent.map (fun y => I_abs (y, k)) := by
            rw [show (Measure.count : Measure ℤ) = Measure.sum Measure.dirac from rfl,
              Measure.prod_sum_right, Measure.map_sum hI_m.aemeasurable]
            simp_rw [Measure.prod_dirac, Measure.map_map hI_m measurable_prodMk_right]; rfl
          have hH₀_map : J_full.map H₀ = ENNReal.ofReal p.r • Measure.sum fun k : ℤ =>
              (Q_ent.map (fun y => I_abs (y, k))).map H₀ := by
            rw [show J_full = ENNReal.ofReal p.r • Measure.sum fun k : ℤ => Q_ent.map (fun y => I_abs (y, k)) from by rw [← hsum],
              Measure.map_smul _ hGK₀.1, Measure.map_sum hGK₀.1]
          rw [hH₀_map]
          haveI : ∀ k : ℤ, IsFiniteMeasure ((Q_ent.map (fun y => I_abs (y, k))).map H₀) := fun k => by
            haveI : IsProbabilityMeasure (Q_ent.map (fun y => I_abs (y, k))) :=
              Measure.isProbabilityMeasure_map (hI_m.comp measurable_prodMk_right).aemeasurable
            exact Measure.isFiniteMeasure_map _ H₀
          haveI : SigmaFinite (Measure.sum fun k : ℤ => (Q_ent.map (fun y => I_abs (y, k))).map H₀) :=
            Measure.sigmaFinite_sum fun k => inferInstance
          rw [← ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top (r := p.r))]
          exact inferInstance
        have hcomp_J : J_full.map (fun x => (H₀ x, x.2)) = (J_full.map H₀) ⊗ₘ K₀ := by
          refine Measure.ext_prod fun A B hA hB => ?_
          rw [Measure.map_apply_of_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable) (hA.prod hB),
            Measure.compProd_apply_prod hA hB]
          have hpre : (fun x : PlaneRay × PlaneField => (H₀ x, x.2)) ⁻¹' (A ×ˢ B) = {x | H₀ x ∈ A ∧ x.2 ∈ B} := rfl
          rw [hpre, hGK₀.2.2.2.2 A B hA hB, setLIntegral_map hA (Kernel.measurable_coe K₀ hB) hGK₀.1]
        have h1 : (∫⁻ x in H₀ ⁻¹' A_zero, Φ_bad (H₀ x, x.2) ∂J_full) =
            ∫⁻ p, (A_zero ×ˢ (univ : Set PlaneField)).indicator Φ_bad p ∂(J_full.map (fun x => (H₀ x, x.2))) := by
          rw [lintegral_map' (hΦ_bad_m.indicator (hA_zero_m.prod MeasurableSet.univ)).aemeasurable
              (hGK₀.1.prodMk measurable_snd.aemeasurable),
            ← lintegral_indicator₀ (hGK₀.1.nullMeasurableSet_preimage hA_zero_m)]
          congr 1; funext x; by_cases hx : H₀ x ∈ A_zero <;> simp [hx]
        rw [h1, hcomp_J, Measure.lintegral_compProd (hΦ_bad_m.indicator (hA_zero_m.prod MeasurableSet.univ))]
        have hzero_integrand : ∀ h : MarkedHistory,
            (∫⁻ g, (A_zero ×ˢ (univ : Set PlaneField)).indicator Φ_bad (h, g) ∂K₀ h) = 0 := fun h => by
          by_cases hh' : h ∈ A_zero
          · simp only [indicator_of_mem (mk_mem_prod hh' (mem_univ _))]; exact hh'
          · simp only [indicator_of_notMem (fun hmem => hh' hmem.1), lintegral_zero]
        simp_rw [hzero_integrand, lintegral_zero]
      have hJ_ae0 : ∀ᵐ x ∂J_full, H₀ x ∈ A_zero → Φ_bad (H₀ x, x.2) = 0 := by
        have h0 := (lintegral_eq_zero_iff' (hΦ_bad_m.comp_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable)).restrict).1 hJ_int0
        exact (ae_restrict_iff'₀ (hGK₀.1.nullMeasurableSet_preimage hA_zero_m)).1 h0
      have hQ_Φ0 : ∀ᵐ y ∂Q_ent, H₀ (e_of y, F y) ∈ A_zero → Φ_bad (H₀ (e_of y, F y), F y) = 0 :=
        ae_of_ae_map (he_m.prodMk hF_m).aemeasurable (hS_ac.ae_le hJ_ae0)
      -- Combine with `hex_j` (`∃ j : ℤ, ((e_of y).addIndex j).aligned p (F y)`)!
      filter_upwards [hex_j, hQ_gen, hΦ_eval, hQ_in_A, hQ_Φ0] with y ⟨j, hj⟩ ⟨hg, _, _⟩ hΦy hAy hΦ0
      have hlim_j : Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, F y)) atTop (𝓝 ((j : ℝ) * p.r)) :=
        N29_2.selectedBankRead_limit_of_aligned hp (⟨e_of y, hg⟩, F y) j hj
      have hj0 : j = 0 := by
        by_contra hjne
        have hge : p.r / 2 ≤ |(j : ℝ) * p.r| := by
          have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hjne
          rw [abs_mul, abs_of_pos hr]
          nlinarith
        have h1 : Φ_bad (H₀ (e_of y, F y), F y) = 1 := by
          rw [hΦy hg (F y)]
          refine indicator_of_mem ⟨?_, (j : ℝ) * p.r, hlim_j⟩ _
          rwa [hlim_j.limUnder_eq]
        rw [hΦ0 hAy] at h1
        exact zero_ne_one h1
      subst hj0
      have hzero_add : (e_of y).addIndex 0 = e_of y := by cases e_of y; simp [PlaneRay.addIndex]
      rwa [hzero_add] at hj
    -- 4. Build `J_exit` from `(Q_ent, F)` using `absolute_exit_law_of_stop`, and apply `condIndep_of_given_same_restrict` on `S_FD`!
    let R_abs := Prod.fst ∘ I_abs
    let G_abs := Prod.snd ∘ I_abs
    have hR_m : Measurable R_abs := measurable_fst.comp hI_m
    have hG_m : Measurable G_abs := measurable_snd.comp hI_m
    have hJ_full_eq : S_cnt.map I_abs = J_full := Measure.map_smul _ hI_m.aemeasurable
    have hMarg_S : S_cnt.map G_abs = (P₀.prod volume).map (model 1 h_norm) := by
      rw [← Measure.map_map measurable_snd hI_m, hJ_full_eq, hMarg_full]
    haveI : SigmaFinite (S_cnt.map G_abs) := hMarg_S.symm ▸ sigmaFinite_unpinned_model hh_norm.1.measurable mass_entrancePlaneAnchor
    have hc_S : ∀ᵐ x ∂S_cnt, R_abs x ∈ N20_0.planeCont :=
      ae_of_all _ fun x => liftRay_cont (decodePlane_cont (x.1.1 0).1) _
    have hcan_S : ∀ᵐ x ∂S_cnt, ∀ t, (R_abs x).canonicalTo t :=
      ae_of_ae_map hI_m.aemeasurable (hJ_full_eq.symm ▸ hCan_full)
    have hGeom_S : ∀ᵐ x ∂S_cnt, Tendsto (R_abs x).η atBot (𝓝 0) ∧ ∃ t, (R_abs x).η t ∉ points W := by
      filter_upwards [hcan_S] with x hx
      have hGe : (R_abs x).generated := fun t => (hx t).1
      exact ⟨(hGe 0).1, generated_has_exit hGe hW_exit.1 (hW_exit.2.2.1.isBounded.subset subset_closure)⟩
    have hStopped_S : ∀ᵐ x ∂S_cnt, ((R_abs x).exitRay W).stoppedAt W ∧
        ((R_abs x).exitRay W).admissibleTo (((R_abs x).exitRay W).exitTime W) ∧
        (p.ρ = 0 → ((R_abs x).exitRay W).passiveTo (((R_abs x).exitRay W).exitTime W)) := by
      filter_upwards [hcan_S, hGeom_S, hc_S] with x hx hgx hcx
      obtain ⟨hT, hStop⟩ := exitRay_stopped_of_hit hW_exit.1 hcx.1.2 hgx.1 hgx.2
      refine ⟨hStop, ?_, ?_⟩
      · rw [hT]; exact admissibleTo_absolute ⟨(hx ((R_abs x).exitTime W)).1, (hx ((R_abs x).exitTime W)).2.1⟩ le_rfl
      · intro _; rw [hT]; exact passiveTo_absolute (hx ((R_abs x).exitTime W)).2 le_rfl
    letI : StandardBorelSpace (PlaneCode × DiskField) := StandardBorelSpace.prod
    letI : ∀ n : ℕ, MeasurableSpace (PlaneCode × DiskField) := fun _ => inferInstance
    letI : ∀ n : ℕ, StandardBorelSpace (PlaneCode × DiskField) := fun _ => inferInstance
    letI : StandardBorelSpace EntranceSequence :=
      @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => PlaneCode × DiskField) (fun _ => inferInstance) (fun _ => StandardBorelSpace.prod)
    letI : Nonempty EntranceSequence := ⟨fun _ => (default, 0)⟩
    letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
    letI : StandardBorelSpace (N21_2.EntranceSample × ℤ) := StandardBorelSpace.prod
    let J_exit := S_cnt.map (fun x => ((R_abs x).exitRay W, G_abs x))
    have hExit_law : AbsoluteExitLaw p W J_exit := by
      refine absolute_exit_law_of_stop hR_m hG_m p W hW_exit.1 hc_S hGeom_S hStopped_S ?_
      intro τ hτ
      have hRay : S_cnt.map R_abs = J_full.map Prod.fst := by
        rw [← hJ_full_eq, Measure.map_map measurable_fst hI_m]
      obtain ⟨K, hK, M, hM, hLaw, hChar, hRep⟩ := hGiven_full τ (hRay ▸ hτ)
      letI := hK
      have hLaw' : Given (S_cnt.map I_abs) (markedObservation τ) Prod.snd K := hJ_full_eq.symm ▸ hLaw
      have hPull := given_pull_ae hI_m K hLaw'
      have hpos : ENNReal.ofReal p.r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
      have hAc : (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs ≪ J_full := fun A hA =>
        (mul_eq_zero.1 hA).resolve_left hpos
      have hτ₀ := (recordStop_mono_ac (hAc.map measurable_fst) (hRay ▸ hτ)).1
      have hFin₀ := sigmaFinite_markedObservation p hF_m hτ₀
      have hObs : AEMeasurable (markedObservation τ) ((Q_ent.prod (Measure.count : Measure ℤ)).map I_abs) :=
        hLaw.1.mono_ac hAc
      have hFin' : SigmaFinite (J_full.map (markedObservation τ)) := by
        rw [Measure.map_smul _ hObs]
        letI := hFin₀
        rw [← ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top (r := p.r))]
        exact inferInstance
      refine ⟨?_, K, hK, M, hM, hPull, ?_, ?_⟩
      · change SigmaFinite (S_cnt.map (markedObservation τ ∘ I_abs))
        rw [← AEMeasurable.map_map_of_aemeasurable hLaw'.1 hI_m.aemeasurable, hJ_full_eq]
        exact hFin'
      · intro φ; exact ae_of_ae_map hI_m.aemeasurable (hJ_full_eq.symm ▸ hChar φ)
      · exact ae_of_ae_map hI_m.aemeasurable (hJ_full_eq.symm ▸ hRep)
    -- Apply `hExit_law` at `τ := fun e => e.exitTime W`!
    have hJ_cont : ∀ᵐ z ∂J_exit, z.1 ∈ N20_0.planeCont := by
      have hMap : AEMeasurable (fun x => ((R_abs x).exitRay W, G_abs x)) S_cnt :=
        (aemeasurable_exitRay hR_m hc_S W).prodMk hG_m.aemeasurable
      refine (ae_map_iff hMap (N20_0.measurableSet_planeCont.preimage measurable_fst)).2 ?_
      filter_upwards [hc_S] with x hcx
      exact ⟨⟨hcx.1.1.comp (continuous_const.min continuous_id), hcx.1.2.comp (continuous_const.min continuous_id)⟩,
        hcx.2.comp (continuous_const.min continuous_id)⟩
    have hτW : RecordStop (J_exit.map Prod.fst) PlaneRay.absolute (fun e => e.exitTime W) := by
      have hMap : AEMeasurable (fun x => ((R_abs x).exitRay W, G_abs x)) S_cnt :=
        (aemeasurable_exitRay hR_m hc_S W).prodMk hG_m.aemeasurable
      haveI := hExit_law.1
      have hGeom_fst : ∀ᵐ e ∂(J_exit.map Prod.fst), e ∈ N20_0.planeCont ∧ e.stoppedAt W := by
        -- Pull back from `J_exit` via `S_cnt` (Standard Borel!)
        have hcont_S : ∀ᵐ x ∂S_cnt, (R_abs x).exitRay W ∈ N20_0.planeCont := by
          filter_upwards [hc_S] with x hcx
          exact ⟨⟨hcx.1.1.comp (continuous_const.min continuous_id), hcx.1.2.comp (continuous_const.min continuous_id)⟩,
            hcx.2.comp (continuous_const.min continuous_id)⟩
        have hfst_eq : J_exit.map Prod.fst = S_cnt.map (fun x => (R_abs x).exitRay W) := by
          rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hMap]; rfl
        rw [hfst_eq]
        exact ae_map_continuous_ray_sigmaFinite (aemeasurable_exitRay hR_m hc_S W) hcont_S
          (hcont_S.and (hStopped_S.mono fun _ h => h.1))
      exact exit_time_recordStop hGeom_fst
    obtain ⟨_, K_ex, hK_ex, M_ex, hM_ex, hGK_ex, hChar_ex, hRep_ex⟩ :=
      hExit_law.2.2 (fun e => e.exitTime W) hτW (ae_of_all _ fun _ => le_rfl)
    letI := hK_ex
    have hKQ_ex : ∀ᵐ z ∂J_exit, Given (K_ex (markedObservation (fun e => e.exitTime W) z))
        (restrictDist G.A) id (G.planeGlue Lw) := by
      filter_upwards [hExit_law.2.1, ae_all_iff.2 fun cj => hChar_ex (comb ⊤ cj), hRep_ex] with z ⟨hstop, hadm, _⟩ hch ⟨hbanks, hrep⟩
      have hTK : z.1.trace (z.1.exitTime W) ⊆ K_seam :=
        (trace_subset_closure_of_stopped hstop).trans subset_union_left
      exact (hPlaneGlue hadm hTK hbanks hrep hch).2
    have hW₀_glue : Given ((P₀.prod volume).map (model 1 h_norm)) (restrictDist G.A) id (G.planeGlue Lw) := by
      -- Extract from any point of `hExit_law` (since `J_exit ≠ 0` because `S_cnt ≠ 0`!)
      have hne_J : J_exit ≠ 0 := by
        intro h0
        have hmap0 : J_exit.map Prod.snd = 0 := by rw [h0, Measure.map_zero]
        have hmarg : J_exit.map Prod.snd = (P₀.prod volume).map (model 1 h_norm) := by
          have hMap : AEMeasurable (fun x => ((R_abs x).exitRay W, G_abs x)) S_cnt :=
            (aemeasurable_exitRay hR_m hc_S W).prodMk hG_m.aemeasurable
          rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hMap]; exact hMarg_S
        have h1 := hmap0.symm.trans hmarg
        -- `(P₀.prod volume).map (model 1 h_norm) ≠ 0` since `volume (Icc 0 1) = 1 > 0`!
        have hne_prod : (P₀.prod volume) univ ≠ 0 := by
          rw [Measure.prod_univ]; simp
        exact hne_prod (by
          have := congrArg (fun μ : Measure PlaneField => μ univ) h1.symm
          rw [Measure.map_apply (measurable_model 1 hh_norm.1.measurable) MeasurableSet.univ] at this
          simpa using this)
      have hae_glue : ∀ᵐ z ∂J_exit, Given ((P₀.prod volume).map (model 1 h_norm)) (restrictDist G.A) id (G.planeGlue Lw) := by
        filter_upwards [hExit_law.2.1, ae_all_iff.2 fun cj => hChar_ex (comb ⊤ cj), hRep_ex] with z ⟨hstop, hadm, _⟩ hch ⟨hbanks, hrep⟩
        exact (hPlaneGlue hadm ((trace_subset_closure_of_stopped hstop).trans subset_union_left) hbanks hrep hch).1
      have : ∃ z, Given ((P₀.prod volume).map (model 1 h_norm)) (restrictDist G.A) id (G.planeGlue Lw) :=
        (Filter.nonempty_of_mem (mem_ae_iff.1 hae_glue) |> fun _ => by
          by_contra hnot; push_neg at hnot
          have h0 : J_exit univ = 0 := by
            rw [← measure_compl_eq_zero_iff_ae] at hae_glue
            exact measure_mono_null (fun z _ => hnot z) hae_glue
          exact hne_J (Measure.measure_univ_eq_zero.1 h0))
      exact this.choose_spec
    have hCI_FD := condIndep_of_given_same_restrict (measurable_restrictDist G.A) hGK_ex hKQ_ex hS_FD_m
    -- 5. Identify `J_exit.restrict {z | restrictDist G.A z.2 ∈ S_FD} = ENNReal.ofReal p.r • P.map (E_W, H_O ∘ h')`!
    let H_O : PlaneField → PlaneField := fun T => moveField ⊤ z₀ c (shift T ((K_O T : ℝ) * p.r))
    have hKO_m : Measurable K_O :=
      (((measurable_distOn_apply φ₀).comp (N25_2.measurable_restrictField le_top)).div_const p.r).floor.neg
    have hHO_m : Measurable H_O := by
      have hm1 : MapsTo (fun w : ℂ => w + z₀) (points (⊤ : Window)) (points (⊤ : Window)) := fun _ _ => trivial
      have hsh_m : Measurable (fun T : PlaneField => shift T ((K_O T : ℝ) * p.r)) :=
        measurable_distOn_iff.2 fun φ => by
          simp_rw [N25_2Pin.shift_apply]
          exact (measurable_distOn_apply φ).add
            ((((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hKO_m).mul_const p.r).mul_const _)
      exact (measurable_moveField z₀ c hm1).comp hsh_m
    -- Check `H_O T φ_O ∈ Ico c (c + p.r)` for EVERY `T : PlaneField`!
    have hHO_eval : ∀ T : PlaneField, H_O T φ_O = T (testIncl O ⊤ φ₀) + (K_O T : ℝ) * p.r + c := fun T => by
      dsimp only [H_O, moveField]
      obtain ⟨P_tr, hPs, hPe, _, hPj⟩ := N4_6FieldCompose.pullAdd_rule
        (differentiableOn_id.add (differentiableOn_const z₀))
        (fun _ _ _ _ h => add_right_cancel h) (fun _ _ => trivial) (continuousOn_const (c := c))
      rw [hPe _ φ_O]
      have hP_eq : P_tr φ_O = testIncl O ⊤ φ₀ := by
        ext u
        have h1 := hPj φ_O (u - z₀) trivial
        simp only [sub_add_cancel, deriv_add_const, deriv_id'', norm_one, one_pow, mul_one] at h1
        rw [h1, coe_testIncl le_top]
        simp [φ_O]
      rw [hP_eq, N25_2Pin.shift_apply]
      have hmass_incl : (∫ u, (testIncl O ⊤ φ₀ : ℂ → ℝ) u) = 1 := by
        rw [coe_testIncl le_top]; exact hφ₀_mass
      have hmass_c : (∫ w, c * (φ_O : ℂ → ℝ) w) = c := by
        rw [integral_const_mul, hφ_O_mass, mul_one]
      rw [hmass_incl, mul_one, hmass_c]
    have hHO_in_FD : ∀ T : PlaneField, H_O T φ_O ∈ Ico c (c + p.r) := fun T => by
      rw [hHO_eval T]
      have hres_eq : (restrictField O T) φ₀ = T (testIncl O ⊤ φ₀) := by
        rw [N25_2.restrictField_eq le_top, restrictDist_apply]
      dsimp only [K_O]
      rw [hres_eq]
      set x := T (testIncl O ⊤ φ₀)
      have h1 : (⌊x / p.r⌋ : ℝ) ≤ x / p.r := Int.floor_le (x / p.r)
      have h2 : x / p.r < (⌊x / p.r⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / p.r)
      have h3 : (⌊x / p.r⌋ : ℝ) * p.r ≤ x := (le_div_iff₀ hr).1 h1
      have h4 : x < ((⌊x / p.r⌋ : ℝ) + 1) * p.r := (div_lt_iff₀ hr).1 h2
      push_cast
      constructor <;> linarith
    -- Fundamental-domain section `Φ_FD : WPField p.r → PlaneField`: the UNIQUE representative in `S_FD`!
    let k_FD (T : PlaneField) : ℤ := -⌊(T φ_O - c) / p.r⌋
    have hk_FD_m : Measurable k_FD :=
      (((measurable_distOn_apply φ_O).sub_const c).div_const p.r).floor.neg
    let Φ_FD (q : WPField p.r) : PlaneField := shift q.rep ((k_FD q.rep : ℝ) * p.r)
    have hΦ_FD_m : Measurable Φ_FD := by
      have hrep_m : Measurable (fun q : WPField p.r => q.rep) := N25_2Pin.measurable_rep (V := ⊤) Set.univ_nonempty hr
      exact measurable_distOn_iff.2 fun φ => by
        simp_rw [Φ_FD, N25_2Pin.shift_apply]
        exact ((measurable_distOn_apply φ).comp hrep_m).add
          ((((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (hk_FD_m.comp hrep_m)).mul_const p.r).mul_const _)
    have hFD_unique : ∀ (T : PlaneField) (k : ℤ),
        shift T ((k : ℝ) * p.r) φ_O ∈ Ico c (c + p.r) ↔ k = k_FD T := fun T k => by
      rw [N25_2Pin.shift_apply, hφ_O_mass, mul_one]
      constructor
      · rintro ⟨hlo, hhi⟩
        have hfl : ⌊(T φ_O - c) / p.r⌋ = -k := by
          rw [Int.floor_eq_iff]; push_cast
          constructor
          · rw [le_div_iff₀ hr]; linarith
          · rw [div_lt_iff₀ hr]; linarith
        dsimp only [k_FD]; rw [hfl, neg_neg]
      · rintro rfl
        dsimp only [k_FD]; push_cast
        have h1 : (⌊(T φ_O - c) / p.r⌋ : ℝ) * p.r ≤ T φ_O - c := (le_div_iff₀ hr).1 (Int.floor_le _)
        have h2 : T φ_O - c < ((⌊(T φ_O - c) / p.r⌋ : ℝ) + 1) * p.r := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one _)
        constructor <;> linarith
    have hΦ_FD_of_mem : ∀ (T : PlaneField), T φ_O ∈ Ico c (c + p.r) → Φ_FD (reduceField p.r T) = T := fun T hT => by
      have hred : reduceField p.r (reduceField p.r T).rep = reduceField p.r T := N25_2Pin.reduce_rep _
      obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hred.symm
      -- `T = shift (reduceField p.r T).rep (m * p.r)` and `T φ_O ∈ Ico c (c + p.r)`, so `m = k_FD (reduceField p.r T).rep`!
      have hm_eq : m = k_FD (reduceField p.r T).rep := (hFD_unique _ m).1 (hm ▸ hT)
      dsimp only [Φ_FD]; rw [← hm_eq, ← hm]
    -- Show `J_exit.restrict {z | restrictDist G.A z.2 ∈ S_FD} = ENNReal.ofReal p.r • P.map (E_W, H_O ∘ h')`!
    -- Both sides equal `ENNReal.ofReal p.r • (entrance p).map Ψ_ent` where `Ψ_ent (e, q) = ((e.addIndex (J_sel (e, Φ_FD q))).exitRay W, Φ_FD q)`!
    obtain ⟨J_sel, hJ_sel_m, hJ_sel_eq⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
    have hent_gen : ∀ᵐ q ∂entrance p, q.1.generated ∧ q.1 ∈ N20_0.planeCont := by
      filter_upwards [(N24_5.isEntrance hp).2.2.1] with q hq
      have hgen : q.1.generated := fun t => (hq.2 t).1
      exact ⟨hgen, ⟨N24_5.continuous_U_of_generated hgen, N24_5.continuous_η_of_generated hgen⟩, hq.1.2⟩
    obtain ⟨G_ent, hG_ent_m, hG_ent_ae, hG_ent_spec⟩ := OnGood.exists_good hent_gen
    let Ψ_ent (q : PlanePair p) : PlaneRay × PlaneField :=
      if h : q ∈ G_ent then
        let j := J_sel (⟨q.1, (hG_ent_spec q h).1⟩, Φ_FD q.2)
        ((q.1.addIndex j).exitRay W, Φ_FD q.2)
      else (default, 0)
    have hΨ_ent_m : Measurable Ψ_ent := by
      let jSub : G_ent → ℤ := fun q => J_sel (⟨q.1.1, (hG_ent_spec q.1 q.2).1⟩, Φ_FD q.1.2)
      have hjSub_m : Measurable jSub :=
        hJ_sel_m.comp ((((measurable_fst.comp measurable_subtype_coe).subtype_mk)).prodMk (hΦ_FD_m.comp (measurable_snd.comp measurable_subtype_coe)))
      have hadd_m : Measurable (fun q : G_ent => q.1.1.addIndex (jSub q)) :=
        measurable_ray_addIndex_cont (measurable_fst.comp measurable_subtype_coe)
          (fun q => (hG_ent_spec q.1 q.2).2) hjSub_m
      have hex_m : Measurable (fun q : G_ent => (q.1.1.addIndex (jSub q)).exitRay W) :=
        (measurable_exitRay_version W).comp hadd_m |>.congr (funext fun q =>
          congrArg (fun r => r.exitRay W) (planeContinuous_eq_of_cont (liftRay_cont (hG_ent_spec q.1 q.2).2 _)))
      exact (hex_m.prodMk (hΦ_FD_m.comp (measurable_snd.comp measurable_subtype_coe))).dite measurable_const hG_ent_m
    -- Part 5a: `J_exit.restrict {z | restrictDist G.A z.2 ∈ S_FD} = ENNReal.ofReal p.r • (entrance p).map Ψ_ent`!
    have hJ_FD_eq : J_exit.restrict {z : PlaneRay × PlaneField | restrictDist G.A z.2 ∈ S_FD} =
        ENNReal.ofReal p.r • (entrance p).map Ψ_ent := by
      have hS_set : MeasurableSet {z : PlaneRay × PlaneField | restrictDist G.A z.2 ∈ S_FD} :=
        ((measurable_restrictDist G.A).comp measurable_snd) hS_FD_m
      have hMap_ex : AEMeasurable (fun x => ((R_abs x).exitRay W, G_abs x)) S_cnt :=
        (aemeasurable_exitRay hR_m hc_S W).prodMk hG_m.aemeasurable
      refine Measure.ext fun B hB => ?_
      rw [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable hMap_ex (hB.inter hS_set),
        Measure.smul_apply, Measure.map_apply hΨ_ent_m hB, ← hJoin, Measure.map_apply (measurable_entranceJoin p) (hΨ_ent_m hB)]
      -- Evaluate `S_cnt` on `preimage (B ∩ S_FD)`: for each `y`, ONLY `k = k_FD (F y)` hits `S_FD`!
      dsimp only [S_cnt]
      rw [Measure.smul_apply]
      congr 1
      have hpre_eq : (fun x : N21_2.EntranceSample × ℤ => ((R_abs x).exitRay W, G_abs x)) ⁻¹'
          (B ∩ {z | restrictDist G.A z.2 ∈ S_FD}) =
          {x : N21_2.EntranceSample × ℤ | x.2 = k_FD (F x.1) ∧
            (((entranceJoin p x.1).1.addIndex (k_FD (F x.1))).exitRay W, shift (F x.1) ((k_FD (F x.1) : ℝ) * p.r)) ∈ B} := by
        ext ⟨y, k⟩
        simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, S_FD, restrictDist_apply, hφ_O_incl,
          R_abs, G_abs, I_abs, absoluteSampler, Function.comp_apply]
        constructor
        · rintro ⟨h1, h2⟩
          have hk : k = k_FD (F y) := (hFD_unique (F y) k).1 h2
          subst hk; exact ⟨rfl, h1⟩
        · rintro ⟨rfl, h1⟩
          exact ⟨h1, (hFD_unique (F y) (k_FD (F y))).2 rfl⟩
      rw [hpre_eq, Measure.prod_apply (by
        rw [← hpre_eq]
        exact ((measurable_exitRay_version W).comp (measurable_fst.comp hI_m) |> fun hm => by
          -- Even simpler: `((R_abs x).exitRay W, G_abs x)` is actually `Measurable` because `R_abs x ∈ planeCont` for ALL `x`!
          have hR_all : ∀ x, R_abs x ∈ N20_0.planeCont := fun x => liftRay_cont (decodePlane_cont (x.1.1 0).1) _
          have hEx_m : Measurable (fun x => (R_abs x).exitRay W) :=
            ((measurable_exitRay_version W).comp hR_m).congr (funext fun x =>
              congrArg (fun r => r.exitRay W) (planeContinuous_eq_of_cont (hR_all x)))
          exact (hEx_m.prodMk hG_m) (hB.inter hS_set)))]
      have hsec (y : N21_2.EntranceSample) :
          (Measure.count : Measure ℤ) {k : ℤ | k = k_FD (F y) ∧
            (((entranceJoin p y).1.addIndex (k_FD (F y))).exitRay W, shift (F y) ((k_FD (F y) : ℝ) * p.r)) ∈ B} =
          ({y' | (((entranceJoin p y').1.addIndex (k_FD (F y'))).exitRay W,
              shift (F y') ((k_FD (F y') : ℝ) * p.r)) ∈ B}).indicator (fun _ => (1 : ℝ≥0∞)) y := by
        by_cases hyB : (((entranceJoin p y).1.addIndex (k_FD (F y))).exitRay W,
            shift (F y) ((k_FD (F y) : ℝ) * p.r)) ∈ B
        · simp only [hyB, and_true, indicator_of_mem]
          have : {k : ℤ | k = k_FD (F y)} = {k_FD (F y)} := rfl
          rw [this]; simp
        · simp only [hyB, and_false, setOf_false, measure_empty, indicator_of_notMem, not_false_eq_true]
      simp_rw [hsec]
      -- Show for `Q_ent`-a.e. `y`, `(((e y).addIndex (k_FD (F y))).exitRay W, shift (F y) (k_FD (F y) * p.r)) = Ψ_ent (entranceJoin p y)`!
      have hQ_match : ∀ᵐ y ∂Q_ent,
          (((entranceJoin p y).1.addIndex (k_FD (F y))).exitRay W, shift (F y) ((k_FD (F y) : ℝ) * p.r)) =
          Ψ_ent (entranceJoin p y) := by
        have hQ_G : ∀ᵐ y ∂Q_ent, entranceJoin p y ∈ G_ent :=
          ae_of_ae_map (measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ hG_ent_ae)
        filter_upwards [hQ_G, hQ_aligned, hRed] with y hyG hal hry
        have hsh_in : shift (F y) ((k_FD (F y) : ℝ) * p.r) φ_O ∈ Ico c (c + p.r) :=
          (hFD_unique (F y) (k_FD (F y))).2 rfl
        have hred_sh : reduceField p.r (shift (F y) ((k_FD (F y) : ℝ) * p.r)) = (entranceJoin p y).2 := by
          have : reduceField p.r (shift (F y) ((k_FD (F y) : ℝ) * p.r)) = reduceField p.r (F y) :=
            (Quot.sound ⟨k_FD (F y), rfl⟩).symm
          rw [this, hry]; rfl
        have hΦ_eq : Φ_FD (entranceJoin p y).2 = shift (F y) ((k_FD (F y) : ℝ) * p.r) := by
          rw [← hred_sh]; exact hΦ_FD_of_mem _ hsh_in
        have hf := (N24_5Ray.atTip_of_generated (hG_ent_spec _ hyG).1 0).1
        have hal0 : ((entranceJoin p y).1.addIndex 0).aligned p (F y) := by
          have h0 : (entranceJoin p y).1.addIndex 0 = (entranceJoin p y).1 := by
            cases (entranceJoin p y).1; simp [PlaneRay.addIndex]
          rwa [h0]
        have hal_k : ((entranceJoin p y).1.addIndex (k_FD (F y))).aligned p (Φ_FD (entranceJoin p y).2) := by
          rw [hΦ_eq]
          simpa using aligned_add_int hf hal0 (k_FD (F y))
        have hj_eq : J_sel (⟨(entranceJoin p y).1, (hG_ent_spec _ hyG).1⟩, Φ_FD (entranceJoin p y).2) = k_FD (F y) :=
          hJ_sel_eq _ (k_FD (F y)) hal_k
        dsimp only [Ψ_ent]
        rw [dif_pos hyG, hj_eq, hΦ_eq]
      have hAE_ind : ({y' | (((entranceJoin p y').1.addIndex (k_FD (F y'))).exitRay W,
            shift (F y') ((k_FD (F y') : ℝ) * p.r)) ∈ B}).indicator (fun _ => (1 : ℝ≥0∞)) =ᵐ[Q_ent]
          (entranceJoin p ⁻¹' (Ψ_ent ⁻¹' B)).indicator (fun _ => (1 : ℝ≥0∞)) := by
        filter_upwards [hQ_match] with y hy
        have hiff : (((entranceJoin p y).1.addIndex (k_FD (F y))).exitRay W, shift (F y) ((k_FD (F y) : ℝ) * p.r)) ∈ B ↔
            y ∈ entranceJoin p ⁻¹' (Ψ_ent ⁻¹' B) := by simp [hy]
        by_cases h1 : y ∈ entranceJoin p ⁻¹' (Ψ_ent ⁻¹' B)
        · simp [h1, hiff.2 h1]
        · simp [h1, fun h2 => h1 (hiff.1 h2)]
      rw [lintegral_congr_ae hAE_ind, lintegral_indicator_const ((measurable_entranceJoin p) (hΨ_ent_m hB)), one_mul]
    -- Part 5b: `P.map (fun x => (Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x))), H_O (h' x))) = (entrance p).map Ψ_ent`!
    have hP_ent_eq : P.map (fun x => (Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x))), H_O (h' x))) =
        (entrance p).map Ψ_ent := by
      have hSi := hSample
      simp only [RaySample, ↓reduceIte] at hSi
      obtain ⟨_, hγm, e_P, heP_law, halign_P⟩ := hSi
      let H_raw : Ω → PlaneField := fun x => moveField ⊤ z₀ c (h' x)
      have hraw_eq : (fun x => (e_P x, reduceField p.r (moveField ⊤ z₀ c (h x)))) =ᵐ[P]
          fun x => (e_P x, reduceField p.r (H_raw x)) := by
        filter_upwards [hh.1.ae_eq_mk] with x hx; simp [h', H_raw, hx]
      have heP_law' : HasLawOn P (fun x => (e_P x, reduceField p.r (H_raw x))) (entrance p) :=
        ⟨heP_law.1.congr hraw_eq, (Measure.map_congr hraw_eq.symm).trans heP_law.2⟩
      have hP_G : ∀ᵐ x ∂P, (e_P x, reduceField p.r (H_raw x)) ∈ G_ent :=
        ae_of_ae_map heP_law'.1 (heP_law'.2.symm ▸ hG_ent_ae)
      have hP_match : (fun x => (Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x))), H_O (h' x))) =ᵐ[P]
          Ψ_ent ∘ fun x => (e_P x, reduceField p.r (H_raw x)) := by
        filter_upwards [hP_G, halign_P, hh.1.ae_eq_mk] with x hxG ⟨i, hal, hγx⟩ hhx
        have hHO_shift : H_O (h' x) = shift (H_raw x) ((K_O (h' x) : ℝ) * p.r) := by
          -- `moveField ⊤ z₀ c (shift T a) = shift (moveField ⊤ z₀ c T) a`!
          dsimp only [H_O, H_raw, moveField]
          obtain ⟨P_tr, _, hPe, hPi, _⟩ := N4_6FieldCompose.pullAdd_rule
            (differentiableOn_id.add (differentiableOn_const z₀))
            (fun _ _ _ _ h => add_right_cancel h) (fun _ _ => trivial) (continuousOn_const (c := c))
          refine N25_2Pin.fld_ext fun φ => ?_
          rw [N25_2Pin.shift_apply, hPe, hPe, N25_2Pin.shift_apply]
          have hmass : (∫ u, (P_tr φ : ℂ → ℝ) u) = ∫ w, (φ : ℂ → ℝ) w := by
            simpa using hPi (fun _ => (1 : ℝ)) φ
          rw [hmass]; ring
        have hred_HO : reduceField p.r (H_O (h' x)) = reduceField p.r (H_raw x) := by
          rw [hHO_shift]; exact (Quot.sound ⟨K_O (h' x), rfl⟩).symm
        have hΦ_eq : Φ_FD (reduceField p.r (H_raw x)) = H_O (h' x) := by
          rw [← hred_HO]; exact hΦ_FD_of_mem _ (hHO_in_FD (h' x))
        have hf := (N24_5Ray.atTip_of_generated (hG_ent_spec _ hxG).1 0).1
        have hal' : ((e_P x).addIndex i).aligned p (H_raw x) := by rwa [← hhx]
        have hal_shift : ((e_P x).addIndex (i + K_O (h' x))).aligned p (Φ_FD (reduceField p.r (H_raw x))) := by
          rw [hΦ_eq, hHO_shift]; exact aligned_add_int hf hal' (K_O (h' x))
        have hj_eq : J_sel (⟨e_P x, (hG_ent_spec _ hxG).1⟩, Φ_FD (reduceField p.r (H_raw x))) = i + K_O (h' x) :=
          hJ_sel_eq _ (i + K_O (h' x)) hal_shift
        -- And `Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x))) = ((e_P x).addIndex (i + K_O (h' x))).exitRay W`!
        have hstop_eq : Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x))) =
            ((e_P x).addIndex (i + K_O (h' x))).exitRay W := by
          have hExhTop : Exhausts ⊤ (exhauster ⊤) :=
            Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) (by simp) isConnected_univ)
          have hex_j : ∃ j : ℕ, insideCompactly W (exhauster ⊤ j) := by
            have hcov : closure (points W) ⊆ ⋃ j : ℕ, points (exhauster ⊤ j) := by rw [hExhTop.2]; exact subset_univ _
            have hdir : Directed (· ⊆ ·) (fun j : ℕ => points (exhauster ⊤ j)) :=
              monotone_nat_of_le_succ (fun j => subset_closure.trans (hExhTop.1 j).2.2) |>.directed_le
            obtain ⟨j, hj⟩ := hW_exit.2.2.1.elim_directed_cover _ (fun j => (exhauster ⊤ j).isOpen) hcov hdir
            exact ⟨j, hW_exit.2.2.1, hj⟩
          set j₀ := sInf {j : ℕ | insideCompactly W (exhauster ⊤ j)}
          have hj₀ : insideCompactly W (exhauster ⊤ j₀) := Nat.sInf_mem hex_j
          change ((Ray.addIndex (γ x) (K_O (h' x))) j₀).exitRay W = _
          rw [hγx]
          change ((((e_P x).addIndex i).exitRay (exhauster ⊤ j₀)).addIndex (K_O (h' x))).exitRay W = _
          have hcomm : (((e_P x).addIndex i).exitRay (exhauster ⊤ j₀)).addIndex (K_O (h' x)) =
              ((e_P x).addIndex (i + K_O (h' x))).exitRay (exhauster ⊤ j₀) := by
            -- `addIndex` commutes with `exitRay` (since `η` is unchanged!) and `addIndex i` + `addIndex k = addIndex (i + k)`!
            have heta : ((e_P x).addIndex i).η = ((e_P x).addIndex (i + K_O (h' x))).η := rfl
            unfold PlaneRay.exitRay PlaneRay.absolute PlaneRay.addIndex
            congr 1; funext s; push_cast; ring
          rw [hcomm]
          have hcont_r := liftRay_cont (hG_ent_spec _ hxG).2 (i + K_O (h' x))
          have hlim_r : Tendsto ((e_P x).addIndex (i + K_O (h' x))).η atBot (𝓝 0) :=
            ((hG_ent_spec _ hxG).1 0).1
          have hhit_j₀ : ∃ t, ((e_P x).addIndex (i + K_O (h' x))).η t ∉ points (exhauster ⊤ j₀) :=
            generated_has_exit (hG_ent_spec _ hxG).1 (hExhTop.1 j₀).1.1 ((hExhTop.1 j₀).1.2.2.1.isBounded.subset subset_closure)
          obtain ⟨_, hst_j₀⟩ := exitRay_stopped_of_hit (hExhTop.1 j₀).1.1 hcont_r.1.2 hlim_r hhit_j₀
          exact exitRay_nested hW_exit.1 (hExhTop.1 j₀).1.1 (subset_closure.trans hj₀.2) subset_rfl hst_j₀ hcont_r.1.2 hlim_r
        dsimp only [Function.comp_apply, Ψ_ent]
        rw [dif_pos hxG, hj_eq, hΦ_eq, hstop_eq]
      rw [Measure.map_congr hP_match, ← AEMeasurable.map_map_of_aemeasurable hΨ_ent_m.aemeasurable heP_law'.1, heP_law'.2]
    -- 6. Combine `hCI_FD` + `hJ_FD_eq` + `hP_ent_eq`, pull back from `H_O ∘ h'` to `h'`, and coarsen via `condIndep_of_factor`!
    let E_W : Ω → PlaneRay := fun x => Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x)))
    have hEW_HO_m : AEMeasurable (fun x => (E_W x, H_O (h' x))) P := by
      have hSi := hSample
      simp only [RaySample, ↓reduceIte] at hSi
      obtain ⟨_, _, e_P, heP_law, halign_P⟩ := hSi
      -- From `hP_ent_eq`, `(E_W, H_O ∘ h') =ᵐ[P] Ψ_ent ∘ (e_P, reduceField p.r ∘ H_raw)`!
      let H_raw : Ω → PlaneField := fun x => moveField ⊤ z₀ c (h' x)
      have hraw_eq : (fun x => (e_P x, reduceField p.r (moveField ⊤ z₀ c (h x)))) =ᵐ[P]
          fun x => (e_P x, reduceField p.r (H_raw x)) := by
        filter_upwards [hh.1.ae_eq_mk] with x hx; simp [h', H_raw, hx]
      have heP_law' : HasLawOn P (fun x => (e_P x, reduceField p.r (H_raw x))) (entrance p) :=
        ⟨heP_law.1.congr hraw_eq, (Measure.map_congr hraw_eq.symm).trans heP_law.2⟩
      -- Note `hP_match` showed `(E_W, H_O ∘ h') =ᵐ[P] Ψ_ent ∘ (e_P, reduceField p.r ∘ H_raw)`:
      -- actually `Ray.stop ⊤ W` is measurable on `Ray`! Wait: `E_W` is measurable via `hP_ent_eq`!
      have hP_G : ∀ᵐ x ∂P, (e_P x, reduceField p.r (H_raw x)) ∈ G_ent :=
        ae_of_ae_map heP_law'.1 (heP_law'.2.symm ▸ hG_ent_ae)
      refine (hΨ_ent_m.comp_aemeasurable heP_law'.1).congr ?_
      filter_upwards [hP_G, halign_P, hh.1.ae_eq_mk] with x hxG ⟨i, hal, hγx⟩ hhx
      symm
      have hHO_shift : H_O (h' x) = shift (H_raw x) ((K_O (h' x) : ℝ) * p.r) := by
        dsimp only [H_O, H_raw, moveField]
        obtain ⟨P_tr, _, hPe, hPi, _⟩ := N4_6FieldCompose.pullAdd_rule
          (differentiableOn_id.add (differentiableOn_const z₀))
          (fun _ _ _ _ h => add_right_cancel h) (fun _ _ => trivial) (continuousOn_const (c := c))
        refine N25_2Pin.fld_ext fun φ => ?_
        rw [N25_2Pin.shift_apply, hPe, hPe, N25_2Pin.shift_apply]
        have hmass : (∫ u, (P_tr φ : ℂ → ℝ) u) = ∫ w, (φ : ℂ → ℝ) w := by simpa using hPi (fun _ => (1 : ℝ)) φ
        rw [hmass]; ring
      have hred_HO : reduceField p.r (H_O (h' x)) = reduceField p.r (H_raw x) := by
        rw [hHO_shift]; exact (Quot.sound ⟨K_O (h' x), rfl⟩).symm
      have hΦ_eq : Φ_FD (reduceField p.r (H_raw x)) = H_O (h' x) := by
        rw [← hred_HO]; exact hΦ_FD_of_mem _ (hHO_in_FD (h' x))
      have hf := (N24_5Ray.atTip_of_generated (hG_ent_spec _ hxG).1 0).1
      have hal' : ((e_P x).addIndex i).aligned p (H_raw x) := by rwa [← hhx]
      have hj_eq : J_sel (⟨e_P x, (hG_ent_spec _ hxG).1⟩, Φ_FD (reduceField p.r (H_raw x))) = i + K_O (h' x) :=
        hJ_sel_eq _ (i + K_O (h' x)) (by rw [hΦ_eq, hHO_shift]; exact aligned_add_int hf hal' (K_O (h' x)))
      have hstop_eq : E_W x = ((e_P x).addIndex (i + K_O (h' x))).exitRay W := by
        have hExhTop : Exhausts ⊤ (exhauster ⊤) :=
          Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) (by simp) isConnected_univ)
        have hex_j : ∃ j : ℕ, insideCompactly W (exhauster ⊤ j) := by
          have hcov : closure (points W) ⊆ ⋃ j : ℕ, points (exhauster ⊤ j) := by rw [hExhTop.2]; exact subset_univ _
          have hdir : Directed (· ⊆ ·) (fun j : ℕ => points (exhauster ⊤ j)) :=
            monotone_nat_of_le_succ (fun j => subset_closure.trans (hExhTop.1 j).2.2) |>.directed_le
          obtain ⟨j, hj⟩ := hW_exit.2.2.1.elim_directed_cover _ (fun j => (exhauster ⊤ j).isOpen) hcov hdir
          exact ⟨j, hW_exit.2.2.1, hj⟩
        set j₀ := sInf {j : ℕ | insideCompactly W (exhauster ⊤ j)}
        have hj₀ : insideCompactly W (exhauster ⊤ j₀) := Nat.sInf_mem hex_j
        change ((Ray.addIndex (γ x) (K_O (h' x))) j₀).exitRay W = _
        rw [hγx]
        have hcomm : (((e_P x).addIndex i).exitRay (exhauster ⊤ j₀)).addIndex (K_O (h' x)) =
            ((e_P x).addIndex (i + K_O (h' x))).exitRay (exhauster ⊤ j₀) := by
          unfold PlaneRay.exitRay PlaneRay.absolute PlaneRay.addIndex
          congr 1; funext s; push_cast; ring
        change ((((e_P x).addIndex i).exitRay (exhauster ⊤ j₀)).addIndex (K_O (h' x))).exitRay W = _
        rw [hcomm]
        have hcont_r := liftRay_cont (hG_ent_spec _ hxG).2 (i + K_O (h' x))
        have hlim_r : Tendsto ((e_P x).addIndex (i + K_O (h' x))).η atBot (𝓝 0) := ((hG_ent_spec _ hxG).1 0).1
        have hhit_j₀ : ∃ t, ((e_P x).addIndex (i + K_O (h' x))).η t ∉ points (exhauster ⊤ j₀) :=
          generated_has_exit (hG_ent_spec _ hxG).1 (hExhTop.1 j₀).1.1 ((hExhTop.1 j₀).1.2.2.1.isBounded.subset subset_closure)
        obtain ⟨_, hst_j₀⟩ := exitRay_stopped_of_hit (hExhTop.1 j₀).1.1 hcont_r.1.2 hlim_r hhit_j₀
        exact exitRay_nested hW_exit.1 (hExhTop.1 j₀).1.1 (subset_closure.trans hj₀.2) subset_rfl hst_j₀ hcont_r.1.2 hlim_r
      dsimp only [Function.comp_apply, Ψ_ent]
      rw [dif_pos hxG, hj_eq, hΦ_eq, hstop_eq]
    have hEW_m : AEMeasurable E_W P := measurable_fst.comp_aemeasurable hEW_HO_m
    -- From `hCI_FD` (on `markedObservation (exitTime W)` = `(e.exitTime W, e)` for `J_exit`-a.e. `z`!)
    -- get `CondIndepGivenKernel P E_W (H_O ∘ h') (restrictDist G.A) (G.planeGlue Lw)`!
    have hCI_HO : CondIndepGivenKernel P E_W (H_O ∘ h') (restrictDist G.A) (G.planeGlue Lw) := by
      intro f g hf hg
      have hpos_r : ENNReal.ofReal p.r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
      have hnt_r : ENNReal.ofReal p.r ≠ ∞ := ENNReal.ofReal_ne_top
      -- Note `f (z.1) = (f ∘ Prod.snd) (markedObservation (exitTime W) z)` for `J_exit`-a.e. `z`!
      have hobs_snd : ∀ᵐ z ∂J_exit, (markedObservation (fun e => e.exitTime W) z).2 = z.1 := by
        filter_upwards [hExit_law.2.1] with z ⟨hstop, _, _⟩
        change z.1.absolute (z.1.exitTime W) = z.1
        exact hstop.symm
      have hJ_eq_smul : J_exit.restrict {z : PlaneRay × PlaneField | restrictDist G.A z.2 ∈ S_FD} =
          ENNReal.ofReal p.r • P.map (fun x => (E_W x, H_O (h' x))) :=
        hJ_FD_eq.trans (by rw [hP_ent_eq])
      have hCI_app := hCI_FD (f ∘ Prod.snd) g (hf.comp measurable_snd) hg
      have hcongr1 : (fun z : PlaneRay × PlaneField => f (markedObservation (fun e => e.exitTime W) z).2 * g z.2) =ᵐ[J_exit.restrict {z | restrictDist G.A z.2 ∈ S_FD}]
          fun z => f z.1 * g z.2 :=
        ae_restrict_of_ae (hobs_snd.mono fun z hz => by rw [hz])
      have hcongr2 : (fun z : PlaneRay × PlaneField => f (markedObservation (fun e => e.exitTime W) z).2 * ∫⁻ T, g T ∂G.planeGlue Lw (restrictDist G.A z.2)) =ᵐ[J_exit.restrict {z | restrictDist G.A z.2 ∈ S_FD}]
          fun z => f z.1 * ∫⁻ T, g T ∂G.planeGlue Lw (restrictDist G.A z.2) :=
        ae_restrict_of_ae (hobs_snd.mono fun z hz => by rw [hz])
      rw [lintegral_congr_ae hcongr1, lintegral_congr_ae hcongr2, hJ_eq_smul,
        lintegral_smul_measure, lintegral_smul_measure,
        lintegral_map' ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aemeasurable hEW_HO_m,
        lintegral_map' ((hf.comp measurable_fst).mul
          ((MeasureTheory.Measurable.lintegral_kernel_prod_right (hg.comp measurable_snd)).comp
            ((measurable_restrictDist G.A).comp measurable_snd))).aemeasurable hEW_HO_m] at hCI_app
      exact (ENNReal.mul_right_inj hpos_r hnt_r).1 hCI_app
    -- Recover `h' x = back (H_O (h' x))` a.s. where `back T := (Gauge.turns p.r).pin (moveField ⊤ (-z₀) (-c) T)`!
    let back : PlaneField → PlaneField := fun T => (Gauge.turns p.r).pin (moveField ⊤ (-z₀) (-c) T)
    have hback_m : Measurable back :=
      (N25_2Pin.measurable_pin_turns (V := ⊤) Set.univ_nonempty hr).comp (measurable_moveField (-z₀) (-c) (fun _ _ => trivial))
    have hback_ae : ∀ᵐ x ∂P, back (H_O (h' x)) = h' x := by
      have hpin_h' : ∀ᵐ x ∂P, (Gauge.turns p.r).pin (h' x) = h' x := by
        have hpin_law : ∀ᵐ T ∂((Gauge.turns p.r).planeLaw ⊤), (Gauge.turns p.r).pin T = T := by
          unfold Gauge.planeLaw
          have hm : Measurable (fun y : WPField p.r => (Gauge.turns p.r).pin y.rep) :=
            (N25_2Pin.measurable_pin_turns (V := ⊤) Set.univ_nonempty hr).comp (N25_2Pin.measurable_rep (V := ⊤) Set.univ_nonempty hr)
          rw [ae_map_iff (N25_2Pin.measurable_rep (V := ⊤) Set.univ_nonempty hr).aemeasurable
            (measurableSet_eq_fun (N25_2Pin.measurable_pin_turns (V := ⊤) Set.univ_nonempty hr) measurable_id)]
          refine Eventually.of_forall fun y => ?_
          rw [N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr, N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr]
          unfold N25_2Pin.canon
          rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest (V := ⊤) Set.univ_nonempty, mul_one,
            add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast]
          simp [N25_2Pin.shift_zero]
        exact ae_of_ae_map hh.1.measurable_mk.aemeasurable (hh'law.symm ▸ hpin_law)
      filter_upwards [hpin_h'] with x hpx
      dsimp only [back, H_O]
      rw [moveField_inv z₀ c (fun _ _ => trivial) (fun _ _ => trivial)]
      rw [N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr]
      unfold N25_2Pin.canon
      rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest (V := ⊤) Set.univ_nonempty, mul_one,
        add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast, N25_2Pin.shift_shift]
      have hcancel : ((K_O (h' x) : ℝ) * p.r + (-((⌊h' x (N25_2Pin.unitTest ⊤) / p.r⌋ : ℤ) + K_O (h' x) : ℤ) : ℝ) * p.r) =
          (-(⌊h' x (N25_2Pin.unitTest ⊤) / p.r⌋ : ℤ) : ℝ) * p.r := by push_cast; ring
      rw [hcancel]
      simpa [N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr, N25_2Pin.canon] using hpx
    -- Push `hCI_HO` along `back` and factor `L₁ := restrictDist G.A ∘ H_O` through `L = (Gauge.turns p.r).localize O`!
    let L₁ : PlaneField → Fld G.A := fun T => restrictDist G.A (H_O T)
    have hL₁_m : Measurable L₁ := (measurable_restrictDist G.A).comp hHO_m
    let Q₁ : Kernel (Fld G.A) PlaneField := (G.planeGlue Lw).map back
    haveI : IsMarkovKernel Q₁ := Kernel.IsMarkovKernel.map _ hback_m
    have hCI₁ : CondIndepGivenKernel P E_W h' L₁ Q₁ := by
      intro f g hf hg
      have h1 : (fun x => f (E_W x) * g (h' x)) =ᵐ[P] fun x => f (E_W x) * (g ∘ back) (H_O (h' x)) :=
        hback_ae.mono fun x hx => by simp [hx]
      have h2 : ∀ u : Fld G.A, (∫⁻ T, g T ∂Q₁ u) = ∫⁻ T, (g ∘ back) T ∂G.planeGlue Lw u := fun u => by
        dsimp only [Q₁]; rw [Kernel.map_apply _ hback_m, lintegral_map hg hback_m]; rfl
      rw [lintegral_congr_ae h1]
      simp_rw [h2]
      exact hCI_HO f (g ∘ back) hf (hg.comp hback_m)
    -- `Given P (L₁ ∘ h') h' Q₁`: follows from `hW₀_glue` restricted to `S_FD` + `back`!
    have hG₁ : Given P (L₁ ∘ h') h' Q₁ := by
      have hHO_law : ENNReal.ofReal p.r • P.map (H_O ∘ h') =
          ((P₀.prod volume).map (model 1 h_norm)).restrict {T : PlaneField | restrictDist G.A T ∈ S_FD} := by
        have h1 := congrArg (Measure.map Prod.snd) hJ_FD_eq
        have h2 := congrArg (Measure.map Prod.snd) hP_ent_eq
        rw [Measure.map_smul _ measurable_snd.aemeasurable] at h1
        have hmap_res : (J_exit.restrict {z : PlaneRay × PlaneField | restrictDist G.A z.2 ∈ S_FD}).map Prod.snd =
            (J_exit.map Prod.snd).restrict {T : PlaneField | restrictDist G.A T ∈ S_FD} := by
          refine Measure.ext fun B hB => ?_
          rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
            Measure.restrict_apply hB, Measure.map_apply measurable_snd (hB.inter ((measurable_restrictDist G.A) hS_FD_m))]
          rfl
        have hJ_marg : J_exit.map Prod.snd = (P₀.prod volume).map (model 1 h_norm) := by
          have hMap : AEMeasurable (fun x => ((R_abs x).exitRay W, G_abs x)) S_cnt :=
            (aemeasurable_exitRay hR_m hc_S W).prodMk hG_m.aemeasurable
          rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hMap]; exact hMarg_S
        have hP_snd : (P.map (fun x => (E_W x, H_O (h' x)))).map Prod.snd = P.map (H_O ∘ h') := by
          rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hEW_HO_m]; rfl
        rw [hmap_res, hJ_marg] at h1
        rw [← h2, hP_snd] at h1
        exact h1.symm
      refine ⟨(hL₁_m.comp hh.1.measurable_mk).aemeasurable, hh.1.measurable_mk.aemeasurable,
        (Kernel.measurable Q₁).aemeasurable, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
      have hpos_r : ENNReal.ofReal p.r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
      have hnt_r : ENNReal.ofReal p.r ≠ ∞ := ENNReal.ofReal_ne_top
      have hset_ae : ({x : Ω | L₁ (h' x) ∈ A ∧ h' x ∈ B} : Set Ω) =ᵐ[P]
          (H_O ∘ h') ⁻¹' {T : PlaneField | restrictDist G.A T ∈ A ∧ back T ∈ B} := by
        filter_upwards [hback_ae] with x hx
        change (L₁ (h' x) ∈ A ∧ h' x ∈ B) = (restrictDist G.A (H_O (h' x)) ∈ A ∧ back (H_O (h' x)) ∈ B)
        rw [hx]; rfl
      refine (ENNReal.mul_right_inj hpos_r hnt_r).1 ?_
      rw [measure_congr hset_ae,
        ← Measure.map_apply (hHO_m.comp hh.1.measurable_mk) (((measurable_restrictDist G.A) hA).inter (hback_m hB)),
        show ENNReal.ofReal p.r * (P.map (H_O ∘ h')) {T | restrictDist G.A T ∈ A ∧ back T ∈ B} =
          (ENNReal.ofReal p.r • P.map (H_O ∘ h')) {T | restrictDist G.A T ∈ A ∧ back T ∈ B} from rfl,
        hHO_law, Measure.restrict_apply (((measurable_restrictDist G.A) hA).inter (hback_m hB))]
      have hcap : {T : PlaneField | restrictDist G.A T ∈ A ∧ back T ∈ B} ∩ {T | restrictDist G.A T ∈ S_FD} =
          {T : PlaneField | restrictDist G.A T ∈ A ∩ S_FD ∧ T ∈ back ⁻¹' B} := by
        ext T; simp [and_assoc, and_comm]
      rw [hcap, hW₀_glue.2.2.2.2 (A ∩ S_FD) (back ⁻¹' B) (hA.inter hS_FD_m) (hback_m hB)]
      have hQ₁_B : ∀ u : Fld G.A, Q₁ u B = G.planeGlue Lw u (back ⁻¹' B) := fun u => by
        dsimp only [Q₁]; rw [Kernel.map_apply _ hback_m, Measure.map_apply hback_m hB]
      simp_rw [hQ₁_B]
      rw [← Measure.restrict_apply_univ,
        show ((P₀.prod volume).map (model 1 h_norm)).restrict (restrictDist G.A ⁻¹' (A ∩ S_FD)) =
          (((P₀.prod volume).map (model 1 h_norm)).restrict {T | restrictDist G.A T ∈ S_FD}).restrict (restrictDist G.A ⁻¹' A) by
          rw [Measure.restrict_restrict ((measurable_restrictDist G.A) hA)]; congr 1; ext T; simp [and_comm],
        ← hHO_law, Measure.restrict_smul, lintegral_smul_measure,
        setLIntegral_map ((measurable_restrictDist G.A) hA)
          ((Kernel.measurable_coe (G.planeGlue Lw) (hback_m hB)).comp (measurable_restrictDist G.A))
          (hHO_m.comp hh.1.measurable_mk).aemeasurable]
      rfl
    -- Factor `L₁ T = π (L T)` where `π := moveField G.A z₀ c : Fld O → Fld G.A`!
    have hGA_O : MapsTo (fun w : ℂ => w + z₀) (points G.A) (points O) := fun w hw => by
      have hwO' : w ∈ points O' := G.AO.2 (subset_closure hw)
      have hwOz : w ∈ points (around O z₀) := hwO'.1
      unfold around at hwOz; rw [if_neg hOtop] at hwOz
      exact interior_subset hwOz
    let π : Fld O → Fld G.A := moveField G.A z₀ c
    have hπ_m : Measurable π := measurable_moveField z₀ c hGA_O
    have hfac : ∀ T : PlaneField, π (L T) = L₁ T := fun T => by
      -- Notice `L T = (Gauge.turns p.r).pin (restrictField O T) = shift (restrictField O T) (K_O T * p.r)`!
      have hL_eq : L T = restrictField O (shift T ((K_O T : ℝ) * p.r)) := by
        refine N25_2Pin.fld_ext fun φ => ?_
        dsimp only [L, Gauge.localize]
        rw [N25_2Pin.pin_turns hO_ne hr, N25_2Pin.canon, N25_2Pin.shift_apply,
          N25_2.restrictField_eq le_top, restrictDist_apply, N25_2Pin.shift_apply]
        have hmass : (∫ z, (testIncl O ⊤ φ : ℂ → ℝ) z) = ∫ z, (φ : ℂ → ℝ) z := by
          rw [coe_testIncl le_top]
        rw [hmass]
        rfl
      rw [hL_eq]
      obtain ⟨P₁, hP₁s, hP₁e, _, hP₁j⟩ := N4_6FieldCompose.pullAdd_rule
        (differentiableOn_id.add (differentiableOn_const z₀))
        (fun _ _ _ _ h => add_right_cancel h) hGA_O (continuousOn_const (c := c))
      obtain ⟨P₂, hP₂s, hP₂e, _, hP₂j⟩ := N4_6FieldCompose.pullAdd_rule
        (differentiableOn_id.add (differentiableOn_const z₀))
        (fun _ _ _ _ h => add_right_cancel h) (fun _ _ => trivial) (continuousOn_const (c := c))
      refine N25_2Pin.fld_ext fun φ => ?_
      dsimp only [π, L₁, H_O, moveField]
      rw [restrictDist_apply, hP₁e, hP₂e, N25_2.restrictField_eq le_top, restrictDist_apply]
      congr 1
      · congr 1
        ext u
        rw [coe_testIncl le_top]
        by_cases hu : u ∈ (fun w => w + z₀) '' points G.A
        · obtain ⟨w, hw, rfl⟩ := hu
          have h1 := hP₁j φ w hw
          have h2 := hP₂j (testIncl G.A ⊤ φ) w trivial
          simp only [deriv_add_const, deriv_id'', norm_one, one_pow, mul_one] at h1 h2
          rw [h1, h2, congrFun (coe_testIncl le_top φ) w]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hu (hP₁s φ h)]
          have h2 := hP₂j (testIncl G.A ⊤ φ) (u - z₀) trivial
          simp only [sub_add_cancel, deriv_add_const, deriv_id'', norm_one, one_pow, mul_one] at h2
          rw [h2, congrFun (coe_testIncl le_top φ) (u - z₀)]
          have hnotGA : u - z₀ ∉ points G.A := fun hw => hu ⟨u - z₀, hw, sub_add_cancel u z₀⟩
          exact (image_eq_zero_of_notMem_tsupport fun h => hnotGA (φ.tsupport_subset h)).symm
      · refine integral_congr_ae (ae_of_all _ fun w => ?_)
        rw [congrFun (coe_testIncl le_top φ) w]
    exact condIndep_of_factor hEW_m hh.1.measurable_mk hL₁_m hL_m hπ_m hfac hG₁ hCI₁

end IGBlueprint.Lib.N25_1
