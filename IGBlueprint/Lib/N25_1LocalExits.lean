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

open QuantumZipper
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
    refine Measurable.ennreal_induction (motive := fun f =>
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
        lintegral_const_mul'' (f := fun a : R_ty × F_amb => h a.2) c (hh.comp measurable_snd).aemeasurable,
        lintegral_const_mul'' (f := fun a : R_ty × F_amb => ∫⁻ T, h T ∂K (R a)) c ((Measurable.lintegral_kernel_prod_right'
          (hh.comp measurable_snd)).comp_aemeasurable hJK.1.restrict)]
      congr 1
      exact setLIntegral_given_kernel hJK hA hh
    · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
      have h1 : (fun x => (f₁ + f₂) (R x) * h x.2) =
          fun x => f₁ (R x) * h x.2 + f₂ (R x) * h x.2 := by
        funext x; simp [add_mul]
      have h2 : (fun x => (f₁ + f₂) (R x) * ∫⁻ T, h T ∂K (R x)) =
          fun x => f₁ (R x) * (∫⁻ T, h T ∂K (R x)) + f₂ (R x) * ∫⁻ T, h T ∂K (R x) := by
        funext x; simp [add_mul]
      rw [h1, h2, lintegral_add_left' (f := fun x => f₁ (R x) * h x.2)
          ((hf₁.comp_aemeasurable hJK.1).mul (hh.comp measurable_snd).aemeasurable),
        lintegral_add_left' (f := fun x => f₁ (R x) * ∫⁻ T, h T ∂K (R x))
          ((hf₁.comp_aemeasurable hJK.1).mul
            ((Measurable.lintegral_kernel_prod_right' (hh.comp measurable_snd)).comp_aemeasurable hJK.1)),
        ih₁, ih₂]
    · intro fn hfn hmono ih
      rw [show (∫⁻ x, (fun y => ⨆ n, fn n y) (R x) * h x.2 ∂J) = ∫⁻ x, ⨆ n, fn n (R x) * h x.2 ∂J from
            lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
          show (∫⁻ x, (fun y => ⨆ n, fn n y) (R x) * ∫⁻ T, h T ∂K (R x) ∂J) = ∫⁻ x, ⨆ n, fn n (R x) * ∫⁻ T, h T ∂K (R x) ∂J from
            lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
        lintegral_iSup' (f := fun n x => fn n (R x) * h x.2)
          (fun n => (hfn n |>.comp_aemeasurable hJK.1).mul (hh.comp measurable_snd).aemeasurable)
          (ae_of_all _ fun x m n hmn => mul_le_mul_of_nonneg_right (hmono hmn (R x)) zero_le),
        lintegral_iSup' (f := fun n x => fn n (R x) * ∫⁻ T, h T ∂K (R x))
          (fun n => (hfn n |>.comp_aemeasurable hJK.1).mul
            ((Measurable.lintegral_kernel_prod_right' (hh.comp measurable_snd)).comp_aemeasurable hJK.1))
          (ae_of_all _ fun x m n hmn => mul_le_mul_of_nonneg_right (hmono hmn (R x)) zero_le)]
      exact iSup_congr ih
  let g₁ : F_amb → ℝ≥0∞ := (L ⁻¹' S).indicator g
  let g₂ : F_amb → ℝ≥0∞ := (L ⁻¹' S).indicator (fun T => ∫⁻ T', g T' ∂Q (L T))
  have hg₁ : Measurable g₁ := hg.indicator hS_amb
  have hg₂ : Measurable g₂ :=
    ((Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)).comp hL).indicator hS_amb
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
    {pr : F₂ → F₁} (hpr : Measurable pr) (hfac : ∀ T, pr (L₂ T) = L₁ T)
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
    (Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)).comp hL₂
  rw [hCI₁ f g hf hg, hCI₁ f g' hf hg']
  let Φ₁ : F₁ → ℝ≥0∞ := fun u => ∫⁻ T, g T ∂Q₁ u
  let Φ₂ : F₁ → ℝ≥0∞ := fun u => ∫⁻ T, g' T ∂Q₁ u
  have hΦ₁ : Measurable Φ₁ := Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)
  have hΦ₂ : Measurable Φ₂ := Measurable.lintegral_kernel_prod_right' (hg'.comp measurable_snd)
  haveI : IsProbabilityMeasure (P.map (L₁ ∘ h)) := (Measure.isProbabilityMeasure_map_iff (hL₁.comp hh).aemeasurable).2 inferInstance
  have hΦ_ae : ∀ᵐ u ∂(P.map (L₁ ∘ h)), Φ₁ u = Φ₂ u := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hΦ₁ hΦ₂ fun A hA _ => ?_
    rw [setLIntegral_map hA hΦ₁ (hL₁.comp hh),
      setLIntegral_map hA hΦ₂ (hL₁.comp hh)]
    have hpre : (L₁ ∘ h) ⁻¹' A = (L₂ ∘ h) ⁻¹' (pr ⁻¹' A) := by
      ext x; simp [hfac]
    have h1 := setLIntegral_given_kernel hG₁ hA hg
    have h2 := setLIntegral_given_kernel hG₁ hA hg'
    have h3 := setLIntegral_given_kernel hG₂ (hpr hA) hg
    dsimp only [Function.comp_apply, Φ₁, Φ₂, g'] at h1 h2 h3 ⊢
    rw [← h1, ← h2, hpre, ← h3]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_ae_map (hL₁.comp hh).aemeasurable hΦ_ae] with x hx
  have hx' : Φ₁ (L₁ (h x)) = Φ₂ (L₁ (h x)) := hx
  change f (E x) * Φ₁ (L₁ (h x)) = f (E x) * Φ₂ (L₁ (h x))
  rw [hx']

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
    haveI : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure (P.map (L ∘ h)) := (Measure.isProbabilityMeasure_map_iff (hL.comp hh).aemeasurable).2 inferInstance
    -- For each `i`, get `φ i : F_loc → ℝ≥0∞` via `Measure.rnDeriv`!
    have hφ_ex : ∀ i : Fin n, ∃ φ : F_loc → ℝ≥0∞, Measurable φ ∧
        ∀ (B : Set F_amb), MeasurableSet B →
          (∫⁻ x in h ⁻¹' B, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i) ∂P) =
          ∫⁻ x in h ⁻¹' B, φ (L (h x)) ∂P := fun i => by
      let μ_i : Measure F_loc := (P.restrict ((fun x => E x i) ⁻¹' S i)).map (L ∘ h)
      have hμ_le : μ_i ≤ P.map (L ∘ h) :=
        Measure.map_mono Measure.restrict_le_self (hL.comp hh)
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
        rw [lintegral_indicator_const hB, one_mul]
      rw [show (∫⁻ x, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i) *
            (∫⁻ T, B.indicator (fun _ => (1 : ℝ≥0∞)) T ∂Q (L (h x))) ∂P) =
          ∫⁻ x, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i) * Q (L (h x)) B ∂P from
        lintegral_congr fun x => by rw [hQB]]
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
        refine (Measurable.ennreal_induction (motive := fun ψ =>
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
            lintegral_const_mul (f := fun a => Q (L (h a)) B) _ ((Kernel.measurable_coe Q hB).comp (hL.comp hh)),
            lintegral_const_mul (f := fun a => B.indicator (fun _ => (1 : ℝ≥0∞)) (h a)) _ ((measurable_const.indicator hB).comp hh)]
          congr 1
          have := setLIntegral_given_kernel hGQ hA (measurable_const.indicator hB : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))))
          simpa [lintegral_indicator_const hB] using this.symm
        · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
          rw [show (fun x => (f₁ + f₂) (L (h x)) * Q (L (h x)) B) =
                fun x => f₁ (L (h x)) * Q (L (h x)) B + f₂ (L (h x)) * Q (L (h x)) B from
                funext fun x => by simp [add_mul],
              show (fun x => (f₁ + f₂) (L (h x)) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x)) =
                fun x => f₁ (L (h x)) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x) +
                  f₂ (L (h x)) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x) from
                funext fun x => by simp [add_mul],
              lintegral_add_left (f := fun x => f₁ (L (h x)) * Q (L (h x)) B)
                ((hf₁.comp (hL.comp hh)).mul ((Kernel.measurable_coe Q hB).comp (hL.comp hh))),
              lintegral_add_left (f := fun x => f₁ (L (h x)) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x))
                ((hf₁.comp (hL.comp hh)).mul ((measurable_const.indicator hB).comp hh)),
              ih₁, ih₂]
        · intro fn hfn hmono ih
          rw [show (∫⁻ x, (fun y => ⨆ n, fn n y) (L (h x)) * Q (L (h x)) B ∂P) =
                ∫⁻ x, ⨆ k, fn k (L (h x)) * Q (L (h x)) B ∂P from
                lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
              show (∫⁻ x, (fun y => ⨆ n, fn n y) (L (h x)) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x) ∂P) =
                ∫⁻ x, ⨆ k, fn k (L (h x)) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x) ∂P from
                lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
              lintegral_iSup (f := fun k x => fn k (L (h x)) * Q (L (h x)) B)
                (fun k => ((hfn k).comp (hL.comp hh)).mul ((Kernel.measurable_coe Q hB).comp (hL.comp hh)))
                (fun k m hkm x => mul_le_mul_of_nonneg_right (hmono hkm _) zero_le),
              lintegral_iSup (f := fun k x => fn k (L (h x)) * B.indicator (fun _ => (1 : ℝ≥0∞)) (h x))
                (fun k => ((hfn k).comp (hL.comp hh)).mul ((measurable_const.indicator hB).comp hh))
                (fun k m hkm x => mul_le_mul_of_nonneg_right (hmono hkm _) zero_le)]
          exact iSup_congr ih
      change (∫⁻ x, φ (L (h x)) * Q (L (h x)) B ∂P) = ∫⁻ x in h ⁻¹' B, φ (L (h x)) ∂P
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
          { toFun := fun T => if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default)
            measurable' := Measurable.ite ((Measure.measurable_coe MeasurableSet.univ).comp hKm_m (measurableSet_singleton 1))
              hKm_m measurable_const }
        haveI : IsMarkovKernel K_ker := ⟨fun T => ⟨by
          change (if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default)) univ = 1
          split_ifs with h1
          · exact h1
          · simp⟩⟩
        have hKker_ae : K_h =ᵐ[P.map h] (fun T => (K_ker T : Measure (Fin n → Ray))) := by
          filter_upwards [hKm_ae, hKm_prob] with T h1 h2
          change K_h T = if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default)
          rw [if_pos h2.measure_univ, h1]
        have hprod_eq : P.map (fun x => (h x, γ x)) = (P.map h) ⊗ₘ K_ker := by
          have hpi_r : IsPiSystem {t : Set (F_amb × (Fin n → Ray)) | ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ t = A ×ˢ B} := by
            rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
            exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, prod_inter_prod⟩
          have hgen_r : (inferInstance : MeasurableSpace (F_amb × (Fin n → Ray))) =
              MeasurableSpace.generateFrom {t | ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ t = A ×ˢ B} := by
            refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨A, B, hA, hB, ht⟩ => ht ▸ hA.prod hB)
            exact (generateFrom_prod (α := F_amb) (β := Fin n → Ray)).symm ▸
              le_of_eq (congrArg MeasurableSpace.generateFrom (by ext t; simp [Set.mem_image2, eq_comm]))
          haveI : IsProbabilityMeasure (P.map (fun x => (h x, γ x))) :=
            (Measure.isProbabilityMeasure_map_iff (hh.aemeasurable.prodMk hγ)).2 inferInstance
          refine MeasureTheory.ext_of_generate_finite _ hgen_r hpi_r ?_ (by simp)
          rintro _ ⟨A, B, hA, hB, rfl⟩
          rw [Measure.map_apply_of_aemeasurable (hh.aemeasurable.prodMk hγ) (hA.prod hB),
            Measure.compProd_apply_prod hA hB]
          have hpre : (fun x => (h x, γ x)) ⁻¹' (A ×ˢ B) = {x | h x ∈ A ∧ γ x ∈ B} := rfl
          rw [hpre, hKh_given.2.2.2.2 A B hA hB]
          have h1 : (∫⁻ T in A, K_ker T B ∂P.map h) = ∫⁻ x in h ⁻¹' A, K_ker (h x) B ∂P :=
            setLIntegral_map hA (Kernel.measurable_coe K_ker hB) hh
          rw [h1]
          refine setLIntegral_congr_fun_ae (hh hA) ?_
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
      haveI : IsMarkovKernel K_ker := ⟨fun T => ⟨by
        change (if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default)) univ = 1
        split_ifs with h1
        · exact h1
        · simp⟩⟩
      have hKker_ae : K_h =ᵐ[P.map h] (fun T => (K_ker T : Measure (Fin n → Ray))) := by
        filter_upwards [hKm_ae, hKm_prob] with T h1 h2
        change K_h T = if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default)
        rw [if_pos h2.measure_univ, h1]
      have hF_m : Measurable (fun T : F_amb => K_ker T (Prod.mk T ⁻¹' C_i)) :=
        Kernel.measurable_kernel_prodMk_left hCi_m
      haveI : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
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
          rw [hind, lintegral_indicator_const₀ (hEi.mono_ac Measure.restrict_le_self.absolutelyContinuous), one_mul,
            Measure.restrict_apply₀ (hEi.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
          congr 1; ext x; simp [C_i, E, and_comm]
        rw [h2, hφ_eq i B hB]
        exact (setLIntegral_map hB ((hφ_m i).comp hL) hh).symm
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
      haveI : IsMarkovKernel K_ker := ⟨fun T => ⟨by
        change (if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default)) univ = 1
        split_ifs with h1
        · exact h1
        · simp⟩⟩
      have hKker_ae : K_h =ᵐ[P.map h] (fun T => (K_ker T : Measure (Fin n → Ray))) := by
        filter_upwards [hKm_ae, hKm_prob] with T h1 h2
        change K_h T = if K_m T univ = 1 then K_m T else Measure.dirac (fun _ => default)
        rw [if_pos h2.measure_univ, h1]
      have hprod_eq : P.map (fun x => (h x, γ x)) = (P.map h) ⊗ₘ K_ker := by
        have hpi_r : IsPiSystem {t : Set (F_amb × (Fin n → Ray)) | ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ t = A ×ˢ B} := by
          rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
          exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, prod_inter_prod⟩
        have hgen_r : (inferInstance : MeasurableSpace (F_amb × (Fin n → Ray))) =
            MeasurableSpace.generateFrom {t | ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ t = A ×ˢ B} := by
          refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨A, B, hA, hB, ht⟩ => ht ▸ hA.prod hB)
          exact (generateFrom_prod (α := F_amb) (β := Fin n → Ray)).symm ▸
            le_of_eq (congrArg MeasurableSpace.generateFrom (by ext t; simp [Set.mem_image2, eq_comm]))
        haveI : IsProbabilityMeasure (P.map (fun x => (h x, γ x))) :=
          (Measure.isProbabilityMeasure_map_iff (hh.aemeasurable.prodMk hγ)).2 inferInstance
        refine MeasureTheory.ext_of_generate_finite _ hgen_r hpi_r ?_ (by simp)
        rintro _ ⟨A, B, hA, hB, rfl⟩
        rw [Measure.map_apply_of_aemeasurable (hh.aemeasurable.prodMk hγ) (hA.prod hB),
          Measure.compProd_apply_prod hA hB]
        have hpre : (fun x => (h x, γ x)) ⁻¹' (A ×ˢ B) = {x | h x ∈ A ∧ γ x ∈ B} := rfl
        rw [hpre, hKh_given.2.2.2.2 A B hA hB]
        have h1 : (∫⁻ T in A, K_ker T B ∂P.map h) = ∫⁻ x in h ⁻¹' A, K_ker (h x) B ∂P :=
          setLIntegral_map hA (Kernel.measurable_coe K_ker hB) hh
        rw [h1]
        refine setLIntegral_congr_fun_ae (hh hA) ?_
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
      have hCall_m : MeasurableSet C_all := by
        have h1 : MeasurableSet (Prod.fst ⁻¹' B : Set (F_amb × (Fin n → Ray))) := measurable_fst hB
        have h2 : MeasurableSet (⋂ i : Fin n, (fun p : F_amb × (Fin n → Ray) => (p.1, p.2 i)) ⁻¹' ((Function.uncurry (Φ i)) ⁻¹' S i)) :=
          MeasurableSet.iInter fun i =>
            ((hΦ i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))) (hS i)
        convert h1.inter h2 using 1
        ext p; simp [C_all]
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
        have hset_nm : NullMeasurableSet {x | ∀ i : Fin n, E x i ∈ S i} P := by
          have h1 : NullMeasurableSet (⋂ i : Fin n, (fun x => E x i) ⁻¹' S i) P :=
            NullMeasurableSet.iInter fun i =>
              ((measurable_pi_apply i).comp_aemeasurable hEm).nullMeasurableSet_preimage (hS i)
          convert h1 using 1; ext x; simp
        rw [hprod_ind, lintegral_indicator_const₀ (hset_nm.mono_ac Measure.restrict_le_self.absolutelyContinuous), one_mul,
          Measure.restrict_apply₀ (hset_nm.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
        congr 1; ext x; simp [C_all, E, and_comm]
      rw [hlhs, hcomp_eq_all C_all hCall_m]
      have hrhs : (∫⁻ x in h ⁻¹' B, (∏ i : Fin n, φ i (L (h x))) ∂P) =
          ∫⁻ T, B.indicator (fun T => ∏ i : Fin n, φ i (L T)) T ∂(P.map h) := by
        rw [lintegral_indicator hB]
        exact (setLIntegral_map hB (Finset.measurable_prod _ fun i _ => (hφ_m i).comp hL) hh).symm
      rw [hrhs]
      refine lintegral_congr_ae ?_
      filter_upwards [hKh_ind, ae_all_iff.2 hK_eval] with T hT_ind hT_ev
      by_cases hTB : T ∈ B
      · simp only [indicator_of_mem hTB]
        have hsec : Prod.mk T ⁻¹' C_all = ⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun z : Fin n → Ray => z i) ⁻¹' {r | Φ i T r ∈ S i} := by
          ext z; simp [C_all, hTB]
        rw [hsec]
        have hind_eq := hT_ind Finset.univ (f := fun i => (fun z : Fin n → Ray => z i) ⁻¹' {r | Φ i T r ∈ S i})
          (fun i _ => ⟨{r | Φ i T r ∈ S i}, ((hΦ i).comp (measurable_const.prodMk measurable_id)) (hS i), rfl⟩)
        have hmeas_eq : K_h T (⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun z : Fin n → Ray => z i) ⁻¹' {r | Φ i T r ∈ S i}) =
            ∏ i : Fin n, K_h T ((fun z : Fin n → Ray => z i) ⁻¹' {r | Φ i T r ∈ S i}) := by
          simpa using hind_eq
        rw [hmeas_eq]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact hT_ev i
      · simp only [indicator_of_notMem hTB]
        have hsec : Prod.mk T ⁻¹' C_all = ∅ := by ext z; simp [C_all, hTB]
        rw [hsec, measure_empty]
    -- Lift `hrect_set` from indicators `1_B` to arbitrary measurable `g : F_amb → ℝ≥0∞`!
    have hrect_g : ∀ (u : F_amb → ℝ≥0∞), Measurable u →
        (∫⁻ x, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * u (h x) ∂P) =
        ∫⁻ x, (∏ i : Fin n, φ i (L (h x))) * u (h x) ∂P := fun u hu => by
      refine Measurable.ennreal_induction (motive := fun u =>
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
          lintegral_const_mul'' (f := fun x => ∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) c
            ((Finset.measurable_prod (s := Finset.univ)
              (f := fun (i : Fin n) (e : Fin n → X) => (S i).indicator (fun _ => (1 : ℝ≥0∞)) (e i))
              (fun i _ => (measurable_const.indicator (hS i)).comp (measurable_pi_apply i))).comp_aemeasurable hEm.restrict),
          lintegral_const_mul (f := fun a => ∏ i : Fin n, φ i (L (h a))) c
            (Finset.measurable_prod _ fun i _ => (hφ_m i).comp (hL.comp hh)),
          hrect_set B hB]
      · intro u₁ u₂ _ hu₁ hu₂ ih₁ ih₂
        rw [show (∫⁻ x, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * (u₁ + u₂) (h x) ∂P) =
              ∫⁻ x, ((∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * u₁ (h x) +
                (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * u₂ (h x)) ∂P from
              lintegral_congr fun x => by dsimp only [Pi.add_apply]; rw [mul_add],
            show (∫⁻ x, (∏ i : Fin n, φ i (L (h x))) * (u₁ + u₂) (h x) ∂P) =
              ∫⁻ x, ((∏ i : Fin n, φ i (L (h x))) * u₁ (h x) +
                (∏ i : Fin n, φ i (L (h x))) * u₂ (h x)) ∂P from
              lintegral_congr fun x => by dsimp only [Pi.add_apply]; rw [mul_add],
            lintegral_add_left' (f := fun x => (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * u₁ (h x))
              (((Finset.measurable_prod (s := Finset.univ)
                (f := fun (i : Fin n) (e : Fin n → X) => (S i).indicator (fun _ => (1 : ℝ≥0∞)) (e i))
                (fun i _ => (measurable_const.indicator (hS i)).comp (measurable_pi_apply i))).comp_aemeasurable hEm).mul
                (hu₁.comp hh).aemeasurable),
            lintegral_add_left (f := fun x => (∏ i : Fin n, φ i (L (h x))) * u₁ (h x))
              ((Finset.measurable_prod Finset.univ fun i _ => (hφ_m i).comp (hL.comp hh)).mul (hu₁.comp hh)),
            ih₁, ih₂]
      · intro un hun hmono ih
        rw [show (∫⁻ x, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * (fun y => ⨆ k, un k y) (h x) ∂P) =
              ∫⁻ x, ⨆ k, (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * un k (h x) ∂P from
              lintegral_congr fun x => by dsimp only; exact ENNReal.mul_iSup _ _,
            show (∫⁻ x, (∏ i : Fin n, φ i (L (h x))) * (fun y => ⨆ k, un k y) (h x) ∂P) =
              ∫⁻ x, ⨆ k, (∏ i : Fin n, φ i (L (h x))) * un k (h x) ∂P from
              lintegral_congr fun x => by dsimp only; exact ENNReal.mul_iSup _ _,
            lintegral_iSup' (f := fun k x => (∏ i : Fin n, (S i).indicator (fun _ => (1 : ℝ≥0∞)) (E x i)) * un k (h x))
              (fun k => ((Finset.measurable_prod (s := Finset.univ)
                (f := fun (i : Fin n) (e : Fin n → X) => (S i).indicator (fun _ => (1 : ℝ≥0∞)) (e i))
                (fun i _ => (measurable_const.indicator (hS i)).comp (measurable_pi_apply i))).comp_aemeasurable hEm).mul
                ((hun k).comp hh).aemeasurable)
                (ae_of_all _ fun x k m hkm => mul_le_mul_of_nonneg_left (hmono hkm _) zero_le),
            lintegral_iSup (f := fun k x => (∏ i : Fin n, φ i (L (h x))) * un k (h x))
              (fun k => (Finset.measurable_prod Finset.univ fun i _ => (hφ_m i).comp (hL.comp hh)).mul ((hun k).comp hh))
              (fun k m hkm x => mul_le_mul_of_nonneg_left (hmono hkm _) zero_le)]
        exact iSup_congr ih
    let g' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', g T' ∂Q (L T)
    have hg' : Measurable g' :=
      (Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)).comp hL
    rw [hrect_g g hg, hrect_g g' hg']
    -- Now `∫⁻ x, (∏ i, φ i (L (h x))) * g (h x) ∂P = ∫⁻ x, (∏ i, φ i (L (h x))) * (∫⁻ T', g T' ∂Q (L (h x))) ∂P` by `hGQ`!
    have hΦ_m : Measurable (fun u : F_loc => ∏ i : Fin n, φ i u) :=
      Finset.measurable_prod _ fun i _ => hφ_m i
    refine Measurable.ennreal_induction (motive := fun ψ =>
        (∫⁻ x, ψ (L (h x)) * g (h x) ∂P) = ∫⁻ x, ψ (L (h x)) * g' (h x) ∂P) ?_ ?_ ?_ hΦ_m
    · intro c A hA
      have h1 : (fun x => A.indicator (fun _ => c) (L (h x)) * g (h x)) =
          ((L ∘ h) ⁻¹' A).indicator (fun x => c * g (h x)) := by
        funext x; by_cases hx : L (h x) ∈ A <;> simp [hx]
      have h2 : (fun x => A.indicator (fun _ => c) (L (h x)) * g' (h x)) =
          ((L ∘ h) ⁻¹' A).indicator (fun x => c * g' (h x)) := by
        funext x; by_cases hx : L (h x) ∈ A <;> simp [hx]
      rw [h1, h2, lintegral_indicator ((hL.comp hh) hA), lintegral_indicator ((hL.comp hh) hA),
        lintegral_const_mul (f := fun a => g (h a)) c (hg.comp hh),
        lintegral_const_mul (f := fun a => g' (h a)) c (hg'.comp hh)]
      congr 1
      exact setLIntegral_given_kernel hGQ hA hg
    · intro u₁ u₂ _ hu₁ hu₂ ih₁ ih₂
      rw [show (fun x => (u₁ + u₂) (L (h x)) * g (h x)) =
            fun x => u₁ (L (h x)) * g (h x) + u₂ (L (h x)) * g (h x) from
            funext fun x => by simp [add_mul],
          show (fun x => (u₁ + u₂) (L (h x)) * g' (h x)) =
            fun x => u₁ (L (h x)) * g' (h x) + u₂ (L (h x)) * g' (h x) from
            funext fun x => by simp [add_mul],
          lintegral_add_left (f := fun x => u₁ (L (h x)) * g (h x)) ((hu₁.comp (hL.comp hh)).mul (hg.comp hh)),
          lintegral_add_left (f := fun x => u₁ (L (h x)) * g' (h x)) ((hu₁.comp (hL.comp hh)).mul (hg'.comp hh)),
          ih₁, ih₂]
    · intro un hun hmono ih
      rw [show (∫⁻ x, (fun y => ⨆ k, un k y) (L (h x)) * g (h x) ∂P) =
            ∫⁻ x, ⨆ k, un k (L (h x)) * g (h x) ∂P from
            lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
          show (∫⁻ x, (fun y => ⨆ k, un k y) (L (h x)) * g' (h x) ∂P) =
            ∫⁻ x, ⨆ k, un k (L (h x)) * g' (h x) ∂P from
            lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
          lintegral_iSup (f := fun k x => un k (L (h x)) * g (h x))
            (fun k => ((hun k).comp (hL.comp hh)).mul (hg.comp hh))
            (fun k m hkm x => mul_le_mul_of_nonneg_right (hmono hkm _) zero_le),
          lintegral_iSup (f := fun k x => un k (L (h x)) * g' (h x))
            (fun k => ((hun k).comp (hL.comp hh)).mul (hg'.comp hh))
            (fun k m hkm x => mul_le_mul_of_nonneg_right (hmono hkm _) zero_le)]
      exact iSup_congr ih
  -- Step 2: Lift from product indicators to all measurable `f : (Fin n → X) → ℝ≥0∞` via π-λ + `ennreal_induction`!
  intro f g hf hg
  let g' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', g T' ∂Q (L T)
  have hg' : Measurable g' :=
    (Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)).comp hL
  -- First prove for `f = s.indicator (fun _ => 1)` and bounded `g` (`≤ M : ℝ≥0∞`, `M ≠ ∞`) by π-λ,
  -- then lift `g` by monotone convergence `min g k`, and `f` by `ennreal_induction`!
  have hset_bdd : ∀ (s : Set (Fin n → X)), MeasurableSet s →
      ∀ (u : F_amb → ℝ≥0∞) (M : ℝ≥0∞), M ≠ ∞ → Measurable u → (∀ T, u T ≤ M) →
        (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) =
        ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * (∫⁻ T', u T' ∂Q (L (h x))) ∂P := by
    intro s hs u M hM hu hub
    let u' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', u T' ∂Q (L T)
    have hu' : Measurable u' :=
      (Measurable.lintegral_kernel_prod_right' (hu.comp measurable_snd)).comp hL
    have hu'b : ∀ T, u' T ≤ M := fun T => by
      calc u' T ≤ ∫⁻ _, M ∂Q (L T) := lintegral_mono hub
        _ = M := by rw [lintegral_const, measure_univ, mul_one]
    have hgen : (inferInstance : MeasurableSpace (Fin n → X)) =
        MeasurableSpace.generateFrom {t | ∃ S : Fin n → Set X, (∀ i, MeasurableSet (S i)) ∧ t = Set.univ.pi S} := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨S, hS, ht⟩ => ht ▸ MeasurableSet.univ_pi hS)
      change (⨆ i : Fin n, MeasurableSpace.comap (fun e : Fin n → X => e i) inferInstance) ≤ _
      refine iSup_le fun i s hs => by
        obtain ⟨A, hA, rfl⟩ := hs
        refine @MeasurableSpace.measurableSet_generateFrom _ {t : Set (Fin n → X) | ∃ S : Fin n → Set X, (∀ i, MeasurableSet (S i)) ∧ t = Set.univ.pi S} _ ?_
        refine ⟨fun j => if j = i then A else Set.univ,
          fun j => by dsimp only; split_ifs <;> [exact hA; exact MeasurableSet.univ], ?_⟩
        ext e; simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
        exact ⟨fun h j => by split_ifs with hj <;> [exact hj ▸ h; exact trivial],
          fun h => by simpa using h i⟩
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
        · rw [indicator_of_mem he, Finset.prod_eq_one]
          intro i _; exact indicator_of_mem (he i (mem_univ i)) _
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
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => M) fun x => ?_) ?_)
        · exact mul_le_of_le_one_left zero_le (by by_cases hx : E x ∈ t <;> simp [hx]) |>.trans (hub (h x))
        · rw [lintegral_const, measure_univ, mul_one]; exact lt_top_iff_ne_top.2 hM
      have hadd1 : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) +
          (∫⁻ x, tᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) = ∫⁻ x, u (h x) ∂P := by
        rw [← lintegral_add_left' (f := fun x => t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x))
          (((measurable_const.indicator ht).comp_aemeasurable hEm).mul (hu.comp hh).aemeasurable)]
        congr 1; funext x; by_cases hx : E x ∈ t <;> simp [hx]
      have hadd2 : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) +
          (∫⁻ x, tᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) = ∫⁻ x, u' (h x) ∂P := by
        rw [← lintegral_add_left' (f := fun x => t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x))
          (((measurable_const.indicator ht).comp_aemeasurable hEm).mul (hu'.comp hh).aemeasurable)]
        congr 1; funext x; by_cases hx : E x ∈ t <;> simp [hx]
      rw [← hadd1, ← hadd2, iht] at htot
      exact (ENNReal.add_right_inj (iht ▸ hfin)).1 htot
    · intro seq hdisj hseq ih
      have hind : (⋃ k, seq k).indicator (fun _ => (1 : ℝ≥0∞)) =
          fun e => ∑' k, (seq k).indicator (fun _ => (1 : ℝ≥0∞)) e := by
        funext e
        by_cases he : ∃ k, e ∈ seq k
        · obtain ⟨k, hk⟩ := he
          rw [indicator_of_mem (mem_iUnion.2 ⟨k, hk⟩), tsum_eq_single k]
          · simp [hk]
          · intro j hjk; exact indicator_of_notMem (Set.disjoint_left.1 (hdisj hjk.symm) hk) _
        · push_neg at he
          rw [indicator_of_notMem (fun hm => let ⟨k, hk⟩ := mem_iUnion.1 hm; he k hk),
            ENNReal.tsum_eq_zero.2 fun k => indicator_of_notMem (he k) _]
      rw [show (∫⁻ x, (⋃ k, seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) =
            ∫⁻ x, ∑' k, (seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P from
            lintegral_congr fun x => by rw [hind]; exact (ENNReal.tsum_mul_right).symm,
          show (∫⁻ x, (⋃ k, seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) =
            ∫⁻ x, ∑' k, (seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P from
            lintegral_congr fun x => by rw [hind]; exact (ENNReal.tsum_mul_right).symm]
      rw [lintegral_tsum (f := fun k x => (seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x))
            (fun k => (((measurable_const.indicator (hseq k)).comp_aemeasurable hEm).mul (hu.comp hh).aemeasurable)),
          lintegral_tsum (f := fun k x => (seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x))
            (fun k => (((measurable_const.indicator (hseq k)).comp_aemeasurable hEm).mul (hu'.comp hh).aemeasurable))]
      exact tsum_congr ih
  have hset : ∀ (s : Set (Fin n → X)), MeasurableSet s →
      (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x) ∂P) =
      ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x) ∂P := fun s hs => by
    let gn : ℕ → F_amb → ℝ≥0∞ := fun k T => min (g T) k
    have hgn_m : ∀ k, Measurable (gn k) := fun k => hg.min measurable_const
    have hgn_mono : Monotone gn := fun k m hkm T => min_le_min_left (g T) (Nat.cast_le.2 hkm)
    have hgn_sup' : ∀ T, (⨆ k : ℕ, gn k T) = g T := fun T => by
      by_cases ht : g T = ⊤
      · simp [gn, ht, ENNReal.iSup_natCast]
      · obtain ⟨k, hk⟩ := exists_nat_ge (g T).toReal
        have hle : g T ≤ (k : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hk
        exact le_antisymm (iSup_le fun _ => min_le_left _ _) (le_iSup_of_le k (by simp [gn, min_eq_left hle]))
    have hlhs : (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x) ∂P) =
        ⨆ k : ℕ, ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * gn k (h x) ∂P := by
      rw [← lintegral_iSup' (f := fun k x => s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * gn k (h x))
          (fun k => ((measurable_const.indicator hs).comp_aemeasurable hEm).mul ((hgn_m k).comp hh).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_of_nonneg_left (hgn_mono hkm (h x)) zero_le)]
      exact lintegral_congr fun x => by rw [← hgn_sup' (h x), ENNReal.mul_iSup]
    have hrhs : (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x) ∂P) =
        ⨆ k : ℕ, ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * (∫⁻ T', gn k T' ∂Q (L (h x))) ∂P := by
      have hsup_int : ∀ x, g' (h x) = ⨆ k : ℕ, ∫⁻ T', gn k T' ∂Q (L (h x)) := fun x => by
        dsimp only [g']; rw [← lintegral_iSup hgn_m hgn_mono]; congr 1; funext T'; exact (hgn_sup' T').symm
      rw [← lintegral_iSup' (f := fun k x => s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * ∫⁻ T', gn k T' ∂Q (L (h x)))
          (fun k => ((measurable_const.indicator hs).comp_aemeasurable hEm).mul
            ((Measurable.lintegral_kernel_prod_right' ((hgn_m k).comp measurable_snd)).comp (hL.comp hh)).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_of_nonneg_left (lintegral_mono fun T' => hgn_mono hkm T') zero_le)]
      congr 1; funext x; rw [← ENNReal.mul_iSup, ← hsup_int]
    rw [hlhs, hrhs]
    exact iSup_congr fun k => hset_bdd s hs (gn k) k (ENNReal.natCast_ne_top k) (hgn_m k) (fun T => min_le_right _ _)
  -- Finally lift `f` from indicators `1_s` to arbitrary measurable `f : (Fin n → X) → ℝ≥0∞`!
  refine Measurable.ennreal_induction (motive := fun f =>
      (∫⁻ x, f (E x) * g (h x) ∂P) = ∫⁻ x, f (E x) * g' (h x) ∂P) ?_ ?_ ?_ hf
  · intro c s hs
    have h1 : (fun x => s.indicator (fun _ => c) (E x) * g (h x)) =
        fun x => c * (s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x)) := by
      funext x; by_cases hx : E x ∈ s <;> simp [hx]
    have h2 : (fun x => s.indicator (fun _ => c) (E x) * g' (h x)) =
        fun x => c * (s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x)) := by
      funext x; by_cases hx : E x ∈ s <;> simp [hx]
    rw [h1, h2,
      lintegral_const_mul'' (f := fun x => s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x)) c
        (((measurable_const.indicator hs).comp_aemeasurable hEm).mul (hg.comp hh).aemeasurable),
      lintegral_const_mul'' (f := fun x => s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x)) c
        (((measurable_const.indicator hs).comp_aemeasurable hEm).mul (hg'.comp hh).aemeasurable),
      hset s hs]
  · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
    rw [show (fun x => (f₁ + f₂) (E x) * g (h x)) =
          fun x => f₁ (E x) * g (h x) + f₂ (E x) * g (h x) from
          funext fun x => by simp [add_mul],
        show (fun x => (f₁ + f₂) (E x) * g' (h x)) =
          fun x => f₁ (E x) * g' (h x) + f₂ (E x) * g' (h x) from
          funext fun x => by simp [add_mul],
        lintegral_add_left' (f := fun x => f₁ (E x) * g (h x)) ((hf₁.comp_aemeasurable hEm).mul (hg.comp hh).aemeasurable),
        lintegral_add_left' (f := fun x => f₁ (E x) * g' (h x)) ((hf₁.comp_aemeasurable hEm).mul (hg'.comp hh).aemeasurable),
        ih₁, ih₂]
  · intro fn hfn hmono ih
    rw [show (∫⁻ x, (fun y => ⨆ k, fn k y) (E x) * g (h x) ∂P) =
          ∫⁻ x, ⨆ k, fn k (E x) * g (h x) ∂P from
          lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
        show (∫⁻ x, (fun y => ⨆ k, fn k y) (E x) * g' (h x) ∂P) =
          ∫⁻ x, ⨆ k, fn k (E x) * g' (h x) ∂P from
          lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
        lintegral_iSup' (f := fun k x => fn k (E x) * g (h x))
          (fun k => ((hfn k).comp_aemeasurable hEm).mul (hg.comp hh).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_of_nonneg_right (hmono hkm _) zero_le),
        lintegral_iSup' (f := fun k x => fn k (E x) * g' (h x))
          (fun k => ((hfn k).comp_aemeasurable hEm).mul (hg'.comp hh).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_of_nonneg_right (hmono hkm _) zero_le)]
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
    (Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)).comp hL
  -- First prove for `f = s.indicator 1` and bounded `u ≤ M < ∞` by π-λ on measurable cylinders!
  have hset_bdd : ∀ (s : Set (ℕ → X)), MeasurableSet s →
      ∀ (u : F_amb → ℝ≥0∞) (M : ℝ≥0∞), M ≠ ∞ → Measurable u → (∀ T, u T ≤ M) →
        (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) =
        ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * (∫⁻ T', u T' ∂Q (L (h x))) ∂P := by
    intro s hs u M hM hu hub
    let u' : F_amb → ℝ≥0∞ := fun T => ∫⁻ T', u T' ∂Q (L T)
    have hu' : Measurable u' :=
      (Measurable.lintegral_kernel_prod_right' (hu.comp measurable_snd)).comp hL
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
        · simp only [Function.comp_apply, indicator_of_mem h1, indicator_of_mem (this.1 h1)]
        · simp only [Function.comp_apply, indicator_of_notMem h1, indicator_of_notMem (fun h2 => h1 (this.2 h2))]
      have hL := hPref k ((restrictI ⁻¹' S).indicator (fun _ => 1)) u
        (measurable_const.indicator (hres_m hS)) hu
      have hL' : (∫⁻ x, ((I.restrict ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) ∘ E) x * u (h x) ∂P) =
          ∫⁻ x, ((I.restrict ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) ∘ E) x * u' (h x) ∂P := by
        rw [heq]; exact hL
      exact hL'
    · intro t ht iht
      have htot : (∫⁻ x, u (h x) ∂P) = ∫⁻ x, u' (h x) ∂P := by
        simpa [u'] using setLIntegral_given_kernel hGQ MeasurableSet.univ hu
      have hfin : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) ≠ ∞ := by
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => M) fun x => ?_) ?_)
        · exact mul_le_of_le_one_left zero_le (by by_cases hx : E x ∈ t <;> simp [hx]) |>.trans (hub (h x))
        · rw [lintegral_const, measure_univ, mul_one]; exact lt_top_iff_ne_top.2 hM
      have hadd1 : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) +
          (∫⁻ x, tᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) = ∫⁻ x, u (h x) ∂P := by
        rw [← lintegral_add_left' (f := fun x => t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x))
          (((measurable_const.indicator ht).comp_aemeasurable hE).mul (hu.comp hh).aemeasurable)]
        congr 1; funext x; by_cases hx : E x ∈ t <;> simp [hx]
      have hadd2 : (∫⁻ x, t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) +
          (∫⁻ x, tᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) = ∫⁻ x, u' (h x) ∂P := by
        rw [← lintegral_add_left' (f := fun x => t.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x))
          (((measurable_const.indicator ht).comp_aemeasurable hE).mul (hu'.comp hh).aemeasurable)]
        congr 1; funext x; by_cases hx : E x ∈ t <;> simp [hx]
      rw [← hadd1, ← hadd2, iht] at htot
      exact (ENNReal.add_right_inj (iht ▸ hfin)).1 htot
    · intro seq hdisj hseq ih
      have hind : (⋃ k, seq k).indicator (fun _ => (1 : ℝ≥0∞)) =
          fun e => ∑' k, (seq k).indicator (fun _ => (1 : ℝ≥0∞)) e := by
        funext e
        by_cases he : ∃ k, e ∈ seq k
        · obtain ⟨k, hk⟩ := he
          rw [indicator_of_mem (mem_iUnion.2 ⟨k, hk⟩), tsum_eq_single k]
          · simp [hk]
          · intro j hjk; exact indicator_of_notMem (Set.disjoint_left.1 (hdisj hjk.symm) hk) _
        · push_neg at he
          rw [indicator_of_notMem (fun hm => let ⟨k, hk⟩ := mem_iUnion.1 hm; he k hk),
            ENNReal.tsum_eq_zero.2 fun k => indicator_of_notMem (he k) _]
      rw [show (∫⁻ x, (⋃ k, seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P) =
            ∫⁻ x, ∑' k, (seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x) ∂P from
            lintegral_congr fun x => by rw [hind]; exact (ENNReal.tsum_mul_right).symm,
          show (∫⁻ x, (⋃ k, seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P) =
            ∫⁻ x, ∑' k, (seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x) ∂P from
            lintegral_congr fun x => by rw [hind]; exact (ENNReal.tsum_mul_right).symm]
      rw [lintegral_tsum (f := fun k x => (seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u (h x))
            (fun k => (((measurable_const.indicator (hseq k)).comp_aemeasurable hE).mul (hu.comp hh).aemeasurable)),
          lintegral_tsum (f := fun k x => (seq k).indicator (fun _ => (1 : ℝ≥0∞)) (E x) * u' (h x))
            (fun k => (((measurable_const.indicator (hseq k)).comp_aemeasurable hE).mul (hu'.comp hh).aemeasurable))]
      exact tsum_congr ih
  have hset : ∀ (s : Set (ℕ → X)), MeasurableSet s →
      (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x) ∂P) =
      ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x) ∂P := fun s hs => by
    let gn : ℕ → F_amb → ℝ≥0∞ := fun k T => min (g T) k
    have hgn_m : ∀ k, Measurable (gn k) := fun k => hg.min measurable_const
    have hgn_mono : Monotone gn := fun k m hkm T => min_le_min_left (g T) (Nat.cast_le.2 hkm)
    have hgn_sup : ∀ T, (⨆ k : ℕ, gn k T) = g T := fun T => by
      by_cases ht : g T = ⊤
      · simp [gn, ht, ENNReal.iSup_natCast]
      · obtain ⟨k, hk⟩ := exists_nat_ge (g T).toReal
        have hle : g T ≤ (k : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hk
        exact le_antisymm (iSup_le fun _ => min_le_left _ _) (le_iSup_of_le k (by simp [gn, min_eq_left hle]))
    have hlhs : (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x) ∂P) =
        ⨆ k : ℕ, ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * gn k (h x) ∂P := by
      rw [← lintegral_iSup' (f := fun k x => s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * gn k (h x))
          (fun k => ((measurable_const.indicator hs).comp_aemeasurable hE).mul ((hgn_m k).comp hh).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_of_nonneg_left (hgn_mono hkm (h x)) zero_le)]
      exact lintegral_congr fun x => by rw [← hgn_sup (h x), ENNReal.mul_iSup]
    have hrhs : (∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x) ∂P) =
        ⨆ k : ℕ, ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * (∫⁻ T', gn k T' ∂Q (L (h x))) ∂P := by
      have hsup_int : ∀ x, g' (h x) = ⨆ k : ℕ, ∫⁻ T', gn k T' ∂Q (L (h x)) := fun x => by
        dsimp only [g']; rw [← lintegral_iSup hgn_m hgn_mono]; congr 1; funext T'; exact (hgn_sup T').symm
      rw [← lintegral_iSup' (f := fun k x => s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * ∫⁻ T', gn k T' ∂Q (L (h x)))
          (fun k => ((measurable_const.indicator hs).comp_aemeasurable hE).mul
            ((Measurable.lintegral_kernel_prod_right' ((hgn_m k).comp measurable_snd)).comp (hL.comp hh)).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_of_nonneg_left (lintegral_mono fun T' => hgn_mono hkm T') zero_le)]
      congr 1; funext x; rw [← ENNReal.mul_iSup, ← hsup_int]
    rw [hlhs, hrhs]
    exact iSup_congr fun k => hset_bdd s hs (gn k) k (ENNReal.natCast_ne_top k) (hgn_m k) (fun T => min_le_right _ _)
  refine Measurable.ennreal_induction (motive := fun f =>
      (∫⁻ x, f (E x) * g (h x) ∂P) = ∫⁻ x, f (E x) * g' (h x) ∂P) ?_ ?_ ?_ hf
  · intro c s hs
    have h1 : (fun x => s.indicator (fun _ => c) (E x) * g (h x)) =
        fun x => c * (s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x)) := by
      funext x; by_cases hx : E x ∈ s <;> simp [hx]
    have h2 : (fun x => s.indicator (fun _ => c) (E x) * g' (h x)) =
        fun x => c * (s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x)) := by
      funext x; by_cases hx : E x ∈ s <;> simp [hx]
    rw [h1, h2,
      lintegral_const_mul'' (f := fun x => s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g (h x)) c
        (((measurable_const.indicator hs).comp_aemeasurable hE).mul (hg.comp hh).aemeasurable),
      lintegral_const_mul'' (f := fun x => s.indicator (fun _ => (1 : ℝ≥0∞)) (E x) * g' (h x)) c
        (((measurable_const.indicator hs).comp_aemeasurable hE).mul (hg'.comp hh).aemeasurable),
      hset s hs]
  · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
    rw [show (fun x => (f₁ + f₂) (E x) * g (h x)) =
          fun x => f₁ (E x) * g (h x) + f₂ (E x) * g (h x) from
          funext fun x => by simp [add_mul],
        show (fun x => (f₁ + f₂) (E x) * g' (h x)) =
          fun x => f₁ (E x) * g' (h x) + f₂ (E x) * g' (h x) from
          funext fun x => by simp [add_mul],
        lintegral_add_left' (f := fun x => f₁ (E x) * g (h x)) ((hf₁.comp_aemeasurable hE).mul (hg.comp hh).aemeasurable),
        lintegral_add_left' (f := fun x => f₁ (E x) * g' (h x)) ((hf₁.comp_aemeasurable hE).mul (hg'.comp hh).aemeasurable),
        ih₁, ih₂]
  · intro fn hfn hmono ih
    rw [show (∫⁻ x, (fun y => ⨆ k, fn k y) (E x) * g (h x) ∂P) =
          ∫⁻ x, ⨆ k, fn k (E x) * g (h x) ∂P from
          lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
        show (∫⁻ x, (fun y => ⨆ k, fn k y) (E x) * g' (h x) ∂P) =
          ∫⁻ x, ⨆ k, fn k (E x) * g' (h x) ∂P from
          lintegral_congr fun x => by dsimp only; exact ENNReal.iSup_mul _ _,
        lintegral_iSup' (f := fun k x => fn k (E x) * g (h x))
          (fun k => ((hfn k).comp_aemeasurable hE).mul (hg.comp hh).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_of_nonneg_right (hmono hkm _) zero_le),
        lintegral_iSup' (f := fun k x => fn k (E x) * g' (h x))
          (fun k => ((hfn k).comp_aemeasurable hE).mul (hg'.comp hh).aemeasurable)
          (ae_of_all _ fun x k m hkm => mul_le_mul_of_nonneg_right (hmono hkm _) zero_le)]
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
  rw [show (fun w : ℂ => w + -z₀) = id + (fun _ => -z₀) from rfl,
    show (fun w : ℂ => w + z₀) = id + (fun _ => z₀) from rfl]
  rw [N4_6FieldCompose.pullAdd_comp
    (differentiableOn_id.add (differentiableOn_const z₀))
    (fun _ _ _ _ h => add_right_cancel h) hm1 continuousOn_const
    (differentiableOn_id.add (differentiableOn_const (-z₀)))
    (fun _ _ _ _ h => add_right_cancel h) hm2 continuousOn_const h]
  have hid : ((id + fun _ : ℂ => z₀) ∘ (id + fun _ : ℂ => -z₀)) = id := by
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
    · have hnot : z ∉ tsupport (P φ : ℂ → ℝ) := fun h => hz (by simpa using hPs φ h)
      have h1 : (P φ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport hnot
      have h2 : (φ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      exact h1.trans h2.symm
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
    change u ∈ points b.U ↔ u ∈ (univ : Set ℂ)
    exact ⟨fun _ => trivial, fun _ => by simpa using hmem⟩))
  have hV_harm : Harmonic (points V) (fun w => b.m (w + z₀) + c) := fun w hw => by
    have hwU : w + z₀ ∈ points b.U := by rwa [hV_pts] at hw
    have hh_at : InnerProductSpace.HarmonicAt b.m (w + z₀) := hbg.2.2.1 (w + z₀) hwU
    have hh_comp : InnerProductSpace.HarmonicAt (fun u => b.m (u + z₀)) w := by
      refine ⟨hh_at.1.comp w (contDiffAt_id.add contDiffAt_const), ?_⟩
      filter_upwards [(continuousAt_id.add continuousAt_const).tendsto.eventually hh_at.2] with u hu
      have h1 : fderiv ℝ (fun v => b.m (v + z₀)) = fun v => fderiv ℝ b.m (v + z₀) :=
        funext fun v => fderiv_comp_add_right (f := b.m) z₀
      have h2 : fderiv ℝ (fderiv ℝ (fun v => b.m (v + z₀))) u = fderiv ℝ (fderiv ℝ b.m) (u + z₀) := by
        rw [h1]; exact fderiv_comp_add_right (f := fderiv ℝ b.m) z₀
      have hb2 : bilinearIteratedFDerivTwo ℝ (fun v => b.m (v + z₀)) u = bilinearIteratedFDerivTwo ℝ b.m (u + z₀) := by
        simp [bilinearIteratedFDerivTwo, h2]
      change (TensorProduct.lift (bilinearIteratedFDerivTwo ℝ (fun v => b.m (v + z₀)) u))
        (InnerProductSpace.canonicalCovariantTensor ℂ) = 0
      rw [hb2]; exact hu
    refine ⟨hh_comp.1.add contDiffAt_const, ?_⟩
    filter_upwards [hh_comp.2] with u hu
    have h1 : fderiv ℝ (fun v => b.m (v + z₀) + c) = fderiv ℝ (fun v => b.m (v + z₀)) :=
      funext fun v => fderiv_add_const (f := fun w => b.m (w + z₀)) c
    have hb2 : bilinearIteratedFDerivTwo ℝ (fun v => b.m (v + z₀) + c) u =
        bilinearIteratedFDerivTwo ℝ (fun v => b.m (v + z₀)) u := by
      simp [bilinearIteratedFDerivTwo, h1]
    change (TensorProduct.lift (bilinearIteratedFDerivTwo ℝ (fun v => b.m (v + z₀) + c) u))
      (InnerProductSpace.canonicalCovariantTensor ℂ) = 0
    rw [hb2]; exact hu
  have hV_adm : ZBAdmissible V := by
    intro φ
    have htrans_zs : ∀ g : ℂ → ℝ, g ∈ QuantumZipper.zeroSpace (V : Set ℂ) ↔ (fun u => g (u - z₀)) ∈ QuantumZipper.zeroSpace (b.U : Set ℂ) := fun g => by
      have hts : tsupport (fun u => g (u - z₀)) = (fun w => w + z₀) '' tsupport g := by
        let hhomeo : ℂ ≃ₜ ℂ := Homeomorph.addRight z₀
        have hsymm_eq : ∀ u : ℂ, hhomeo.symm u = u - z₀ := fun u => by
          apply hhomeo.injective; simp [hhomeo, sub_add_cancel]
        have he : (fun u => g (u - z₀)) = g ∘ hhomeo.symm := funext fun u => by rw [Function.comp_apply, hsymm_eq]
        rw [he, tsupport_comp_eq_preimage g hhomeo.symm]
        ext u; constructor
        · intro h; refine ⟨u - z₀, ?_, sub_add_cancel u z₀⟩
          have : hhomeo.symm u ∈ tsupport g := h
          rwa [hsymm_eq] at this
        · rintro ⟨w, hw, rfl⟩
          change hhomeo.symm (w + z₀) ∈ tsupport g
          rwa [hsymm_eq, add_sub_cancel_right]
      constructor
      · rintro ⟨hs, hc, hsub⟩
        refine ⟨hs.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
        · rw [HasCompactSupport]; change IsCompact (tsupport _); rw [hts]
          exact hc.isCompact.image (continuous_id.add continuous_const)
        · rw [hts]; rintro _ ⟨w, hw, rfl⟩
          have hwV : w ∈ points V := hsub hw
          rwa [hV_pts] at hwV
      · rintro ⟨hs, hc, hsub⟩
        have hback : g = (fun u => g (u - z₀)) ∘ (fun w => w + z₀) := by funext w; simp
        refine ⟨by rw [hback]; exact hs.comp (contDiff_id.add contDiff_const), ?_, ?_⟩
        · have hts' : tsupport g = (fun u => u - z₀) '' tsupport (fun u => g (u - z₀)) := by
            rw [hts, ← image_comp]; simp [Function.comp_def]
          rw [HasCompactSupport]; change IsCompact (tsupport _); rw [hts']
          exact hc.isCompact.image (continuous_id.sub continuous_const)
        · intro w hw
          change w ∈ points V
          rw [hV_pts]
          exact hsub (hts ▸ ⟨w, hw, rfl⟩)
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
      unfold dirichletEnergyOn
      congr 1
      have hfd : ∀ u : ℂ, ‖fderiv ℝ (fun x => g (x - z₀)) u‖ ^ 2 = ‖fderiv ℝ g (u - z₀)‖ ^ 2 := fun u => by
        rw [fderiv_comp_sub]
      simp_rw [hfd]
      rw [← integral_indicator V.isOpen.measurableSet, ← integral_indicator b.U.isOpen.measurableSet]
      have hind : (b.U : Set ℂ).indicator (fun u => ‖fderiv ℝ g (u - z₀)‖ ^ 2) =
          fun u => (V : Set ℂ).indicator (fun x => ‖fderiv ℝ g x‖ ^ 2) (u - z₀) := by
        funext u
        have hmem : u ∈ (b.U : Set ℂ) ↔ u - z₀ ∈ (V : Set ℂ) := by
          change u ∈ points b.U ↔ u - z₀ ∈ points V; rw [hV_pts]; simp [sub_add_cancel]
        by_cases hu : u ∈ (b.U : Set ℂ)
        · simp [hu, hmem.1 hu]
        · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu (hmem.2 h))]
      rw [hind]
      exact (integral_sub_right_eq_self ((V : Set ℂ).indicator fun x => ‖fderiv ℝ g x‖ ^ 2) z₀).symm
    have hdual_eq : ∀ (ρ : ℂ → ℝ), Measurable ρ → (∀ x, 0 ≤ ρ x) →
        dualNormSq V (zeroSpace (V : Set ℂ)) (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
        dualNormSq b.U (zeroSpace (b.U : Set ℂ)) (volume.withDensity (fun u => ENNReal.ofReal (ρ (u - z₀)))) := fun ρ hρm hρ => by
      unfold dualNormSq
      refine le_antisymm (iSup₂_le fun g ⟨hg, hEpos⟩ => ?_) (iSup₂_le fun g ⟨hg, hEpos⟩ => ?_)
      · let g' : ℂ → ℝ := fun u => g (u - z₀)
        have hg' : g' ∈ zeroSpace (b.U : Set ℂ) := (htrans_zs g).1 hg
        have hEeq := hE_eq g hg
        have hEpos' : 0 < dirichletEnergyOn b.U g' := by rwa [← hEeq]
        refine le_iSup₂_of_le g' ⟨hg', hEpos'⟩ ?_
        have hint_eq : (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (ρ x))) =
            ∫ u, g' u ∂volume.withDensity (fun u => ENNReal.ofReal (ρ (u - z₀))) := by
          rw [integral_withDensity_eq_integral_toReal_smul (μ := volume) hρm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
            integral_withDensity_eq_integral_toReal_smul (μ := volume) (by exact (hρm.comp (measurable_id.sub_const z₀)).ennreal_ofReal : Measurable (fun u => ENNReal.ofReal (ρ (u - z₀)))) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          exact (integral_sub_right_eq_self (μ := volume) (f := fun x => (ENNReal.ofReal (ρ x)).toReal • g x) z₀).symm
        rw [hint_eq, hEeq]
      · let g' : ℂ → ℝ := fun w => g (w + z₀)
        have hg' : g' ∈ zeroSpace (V : Set ℂ) := (htrans_zs g').2 (by simpa [g', add_sub_cancel_right] using hg)
        have hEeq : dirichletEnergyOn V g' = dirichletEnergyOn b.U g := by
          rw [hE_eq g' hg']; simp [g', add_sub_cancel_right]
        have hEpos' : 0 < dirichletEnergyOn V g' := by rwa [hEeq]
        refine le_iSup₂_of_le g' ⟨hg', hEpos'⟩ ?_
        have hint_eq : (∫ u, g u ∂volume.withDensity (fun u => ENNReal.ofReal (ρ (u - z₀)))) =
            ∫ x, g' x ∂volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
          rw [integral_withDensity_eq_integral_toReal_smul (μ := volume) (by exact (hρm.comp (measurable_id.sub_const z₀)).ennreal_ofReal : Measurable (fun u => ENNReal.ofReal (ρ (u - z₀)))) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
            integral_withDensity_eq_integral_toReal_smul (μ := volume) hρm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          simpa [g', add_sub_cancel_right] using
            (integral_add_right_eq_self (μ := volume) (f := fun u => (ENNReal.ofReal (ρ (u - z₀))).toReal • g u) z₀).symm
        rw [hint_eq, hEeq]
    have htr_adm : ∀ (ρ : ℂ → ℝ), Measurable ρ → (∀ x, 0 ≤ ρ x) →
        IsAdmissibleDual (b.U : Set ℂ) (zeroSpace (b.U : Set ℂ)) (volume.withDensity (fun u => ENNReal.ofReal (ρ (u - z₀)))) →
        IsAdmissibleDual (V : Set ℂ) (zeroSpace (V : Set ℂ)) (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) := by
      intro ρ hρm hρnn hA
      have hfin := hA.1
      obtain ⟨K, hKc, hKU, hK0⟩ := hA.2.1
      have hdn := hA.2.2
      have hfm : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) := by
        constructor
        have h := hfin.measure_univ_lt_top
        have heq : (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) univ =
            (volume.withDensity (fun u => ENNReal.ofReal (ρ (u - z₀)))) univ := by
          simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          exact (lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (ρ x)) z₀).symm
        rwa [heq]
      refine ⟨hfm, ⟨(fun u => u - z₀) '' K, hKc.image (continuous_id.sub continuous_const), ?_, ?_⟩, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        have hucl : u ∈ closure (points b.U) := hKU hu
        have heq : closure (points V) = (fun u => u - z₀) '' closure (points b.U) := by
          have hpts : points V = (fun u => u - z₀) '' points b.U := by
            rw [hV_pts]; ext w; simp only [mem_setOf_eq, mem_image]
            exact ⟨fun hw => ⟨w + z₀, hw, by ring⟩, fun ⟨v, hv, hwv⟩ => by simpa [← hwv] using hv⟩
          rw [hpts]
          exact (Homeomorph.subRight z₀).image_closure (points b.U) |>.symm
        change u - z₀ ∈ closure (points V)
        rw [heq]; exact ⟨u, hucl, rfl⟩
      · have hcmpl_m : MeasurableSet (((fun u : ℂ => u - z₀) '' K)ᶜ) :=
          (hKc.image (continuous_id.sub continuous_const)).isClosed.measurableSet.compl
        rw [withDensity_apply _ hcmpl_m]
        have hpre : ((fun u => u - z₀) '' K)ᶜ = (fun u => u - z₀) '' Kᶜ := by
          ext w; simp only [mem_compl_iff, mem_image]
          constructor
          · intro h; exact ⟨w + z₀, fun hk => h ⟨w + z₀, hk, by ring⟩, by ring⟩
          · rintro ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
            exact hu ((sub_left_inj.1 huv) ▸ hv)
        have hset : (∫⁻ x in ((fun u => u - z₀) '' K)ᶜ, ENNReal.ofReal (ρ x)) =
            ∫⁻ u in Kᶜ, ENNReal.ofReal (ρ (u - z₀)) := by
          have hm_c1 : MeasurableSet (((fun u : ℂ => u - z₀) '' K)ᶜ) :=
            (hKc.image (show Continuous (fun u : ℂ => u - z₀) from continuous_id.sub continuous_const)).isClosed.measurableSet.compl
          rw [← lintegral_indicator hm_c1, ← lintegral_indicator hKc.isClosed.measurableSet.compl]
          have htr := (MeasureTheory.lintegral_sub_right_eq_self (μ := volume)
            (fun x : ℂ => ((fun u : ℂ => u - z₀) '' K)ᶜ.indicator (fun y => ENNReal.ofReal (ρ y)) x) z₀).symm
          refine htr.trans (lintegral_congr fun u => ?_)
          have hm : u - z₀ ∈ ((fun u => u - z₀) '' K)ᶜ ↔ u ∈ Kᶜ := by
            rw [hpre]; constructor
            · rintro ⟨v, hv, huv⟩; exact (sub_left_inj.1 huv) ▸ hv
            · intro hu; exact ⟨u, hu, rfl⟩
          by_cases hu : u ∈ Kᶜ
          · rw [indicator_of_mem (hm.2 hu), indicator_of_mem hu]
          · rw [indicator_of_notMem (fun h => hu (hm.1 h)), indicator_of_notMem hu]

        rw [hset, ← withDensity_apply _ hKc.isClosed.measurableSet.compl]
        exact hK0
      · rwa [hdual_eq ρ hρm hρnn]
    have hpos_eq : (testMeasPos (φ : ℂ → ℝ)) = volume.withDensity (fun x => ENNReal.ofReal (max (φ x) 0)) := by
      unfold testMeasPos; congr 1; funext x; by_cases hx : 0 ≤ φ x <;> simp [hx, ENNReal.ofReal_of_nonpos]
    have hneg_eq : (testMeasNeg (φ : ℂ → ℝ)) = volume.withDensity (fun x => ENNReal.ofReal (max (-φ x) 0)) := by
      unfold testMeasNeg; congr 1; funext x; by_cases hx : 0 ≤ -φ x <;> simp [hx, ENNReal.ofReal_of_nonpos]
    have hpos'_eq : (testMeasPos (φ' : ℂ → ℝ)) = volume.withDensity (fun u => ENNReal.ofReal (max (φ (u - z₀)) 0)) := by
      unfold testMeasPos; congr 1; funext u; by_cases hx : 0 ≤ φ (u - z₀) <;> simp [φ', hx, ENNReal.ofReal_of_nonpos]
    have hneg'_eq : (testMeasNeg (φ' : ℂ → ℝ)) = volume.withDensity (fun u => ENNReal.ofReal (max (-φ (u - z₀)) 0)) := by
      unfold testMeasNeg; congr 1; funext u; by_cases hx : 0 ≤ -φ (u - z₀) <;> simp [φ', hx, ENNReal.ofReal_of_nonpos]
    refine ⟨?_, ?_⟩
    · rw [hpos_eq]; exact htr_adm (fun x => max (φ x) 0) (by fun_prop) (fun _ => le_max_right _ _) (hpos'_eq ▸ hadm'.1)
    · rw [hneg_eq]; exact htr_adm (fun x => max (-φ x) 0) (by fun_prop) (fun _ => le_max_right _ _) (hneg'_eq ▸ hadm'.2)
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
      have hproj : Measurable (fun y : (ℕ → PlaneRay) × Fld V => (y.1 j₀, y.2)) :=
        ((measurable_pi_apply j₀).comp measurable_fst).prodMk measurable_snd
      have hc := AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable (hSam.1.congr hae)
      rw [← hMj₀.2, ← hSam.2, Measure.map_congr hae]
      exact hc.symm
    change P.map (exitRestrict W ∘ fun x => (γ x j₀, moveField V z₀ c (h' x))) = exitJoint p mV W V
    have hpair_m : AEMeasurable (fun x => (γ x j₀, moveField V z₀ c (h' x))) P :=
      (((measurable_pi_apply j₀).comp measurable_fst).prodMk measurable_snd).comp_aemeasurable (hSam.1.congr hae)
    rw [← AEMeasurable.map_map_of_aemeasurable (hmap1.symm ▸ hRes.1) hpair_m, hmap1, hRes.2]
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
    have hfg' : Measurable (fun z : (PlaneRay × Fld G.A) × Fld V => f z.1.1 * g z.2) :=
      (hf.comp measurable_fst.fst).mul (hg.comp measurable_snd)
    let I_map : (PlaneRay × Fld G.A) × Fld V → ExitPair V := fun z => (z.1.1, z.2)
    have hI_m : Measurable I_map := measurable_fst.fst.prodMk measurable_snd
    have hA_m : Measurable (fun z : ExitPair V => (z.1, restrictDist G.A z.2)) :=
      measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
    haveI : IsProbabilityMeasure J := hJ_pres.1.1
    haveI : IsProbabilityMeasure (J.map (fun z : ExitPair V => (z.1, restrictDist G.A z.2))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)).aemeasurable).2 inferInstance
    let κ_p : Kernel (PlaneRay × Fld G.A) (Fld V) := (G.properGlue Lp).comap Prod.snd measurable_snd
    conv_lhs => rw [hRecon]
    rw [lintegral_map (f := fun x : ExitPair V => f x.1 * g x.2)
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) hI_m,
      Measure.lintegral_compProd (κ := κ_p) hfg']
    have hker : ∀ z : PlaneRay × Fld G.A,
        (∫⁻ T, f z.1 * g T ∂κ_p z) = f z.1 * ∫⁻ T, g T ∂G.properGlue Lp z.2 := fun z => by
      have : κ_p z = G.properGlue Lp z.2 := Kernel.comap_apply _ _ _
      rw [this]; exact lintegral_const_mul (f z.1) hg
    have hrew : (∫⁻ a, f (I_map a).1 * g (I_map a).2 ∂J.map (fun z => (z.1, restrictDist G.A z.2)) ⊗ₘ κ_p) =
        ∫⁻ z, f z.1 * (∫⁻ T, g T ∂G.properGlue Lp z.2) ∂J.map (fun z => (z.1, restrictDist G.A z.2)) := by
      rw [Measure.lintegral_compProd (κ := κ_p) hfg']
      refine lintegral_congr fun z => hker z
    rw [← Measure.lintegral_compProd (κ := κ_p) hfg', hrew]
    rw [lintegral_map (f := fun z : PlaneRay × Fld G.A => f z.1 * ∫⁻ T, g T ∂G.properGlue Lp z.2)
      ((hf.comp measurable_fst).mul
        ((Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)).comp measurable_snd)) hA_m]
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
      have hproj : Measurable (fun y : (ℕ → PlaneRay) × Fld V => (y.1 j₀, y.2)) :=
        ((measurable_pi_apply j₀).comp measurable_fst).prodMk measurable_snd
      have hc := AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable (hSam.1.congr hae)
      rw [← hMj₀.2, ← hSam.2, Measure.map_congr hae]
      exact hc.symm
    exact measurable_fst.comp_aemeasurable ((hmap1.symm ▸ hRes.1).comp_aemeasurable
      ((((measurable_pi_apply j₀).comp measurable_fst).prodMk measurable_snd).comp_aemeasurable (hSam.1.congr hae)))
  have hCI₁ : CondIndepGivenKernel P (fun x => Ray.stop V W (γ x)) h' L₁ Q₁ := by
    intro f g hf hg
    have hmap_pair : AEMeasurable (fun x => (Ray.stop V W (γ x), moveField V z₀ c (h' x))) P :=
      hStop_m.prodMk (hmove_m.comp hh.1.measurable_mk).aemeasurable
    have hJ_law' : P.map (fun x => (Ray.stop V W (γ x), moveField V z₀ c (h' x))) = J := hJ_law
    have hlhs : (∫⁻ x, f (Ray.stop V W (γ x)) * g (h' x) ∂P) =
        ∫⁻ z, f z.1 * g (moveField b.U (-z₀) (-c) z.2) ∂J := by
      rw [← hJ_law', lintegral_map' (f := fun z : ExitPair V => f z.1 * g (moveField b.U (-z₀) (-c) z.2))
        ((hf.comp measurable_fst).mul ((hg.comp hinv_m).comp measurable_snd)).aemeasurable hmap_pair]
      refine lintegral_congr fun x => ?_
      rw [moveField_inv z₀ c hm1 hm2 (h' x)]
    have hrhs : (∫⁻ x, f (Ray.stop V W (γ x)) * (∫⁻ T, g T ∂Q₁ (L₁ (h' x))) ∂P) =
        ∫⁻ z, f z.1 * (∫⁻ T, g (moveField b.U (-z₀) (-c) T) ∂G.properGlue Lp (restrictDist G.A z.2)) ∂J := by
      have hQ₁_eval : ∀ u : Fld G.A, (∫⁻ T, g T ∂Q₁ u) =
          ∫⁻ T, g (moveField b.U (-z₀) (-c) T) ∂G.properGlue Lp u := fun u => by
        dsimp only [Q₁]; rw [Kernel.map_apply _ hinv_m, lintegral_map hg hinv_m]
      simp_rw [hQ₁_eval]
      rw [← hJ_law', lintegral_map'
        (f := fun z : ExitPair V => f z.1 * ∫⁻ T, g (moveField b.U (-z₀) (-c) T) ∂G.properGlue Lp (restrictDist G.A z.2))
        ((hf.comp measurable_fst).mul
          ((Measurable.lintegral_kernel_prod_right' ((hg.comp hinv_m).comp measurable_snd)).comp
            ((measurable_restrictDist G.A).comp measurable_snd))).aemeasurable hmap_pair]
    rw [hlhs, hrhs]
    exact hCI_J f (g ∘ moveField b.U (-z₀) (-c)) hf (hg.comp hinv_m)
  -- Check `Given P (L₁ ∘ h') h' Q₁` (directly from `hCI₁` with `f = 1`? No, from `hJ_pres` + `properGlue`!)
  -- And check `L₁ = π ∘ L` (`restrictDist G.A (moveField V z₀ c T) = moveField G.A z₀ c (restrictField O T)` via `pullAdd_rule`!)
  have hG₁ : Given P (L₁ ∘ h') h' Q₁ := by
    -- Extract `Given (gffLaw V mV) (restrictDist G.A) id (G.properGlue Lp)` directly from `proper_exterior_glue`
    -- (or `reverse_exit_certificates_with_proper`) and push forward along `moveField` inverse!
    have hJ_snd_law : P.map (moveField V z₀ c ∘ h') = J.map Prod.snd := by
      have hc := AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hStop_m.prodMk (hmove_m.comp hh.1.measurable_mk).aemeasurable)
      exact hc.symm.trans (congrArg (Measure.map Prod.snd) hJ_law)
    have hJ_snd_eq_gff : J.map Prod.snd = gffLaw V mV := by
      haveI := hJ_pres.1.1
      have hloc_mV : LocallyIntegrableOn mV (points V) := hpropV.2.2.2.2.continuousOn.locallyIntegrableOn V.isOpen.measurableSet
      have hsub_m : Measurable (fun T : Fld V => T - regular V mV) :=
        measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).sub_const _
      have hadd_m : Measurable (fun T : Fld V => T + regular V mV) := measurable_add_fld (regular V mV)
      have h0_law : (J.map Prod.snd).map (fun T : Fld V => T - regular V mV) = gffLaw V (fun _ => 0) := by
        have h1 : J.map (fun ω : ExitPair V => ω.2 - regular V mV) = gffLaw V (fun _ => 0) :=
          N25_2.map_eq_gffLaw_zero hpropV.1.2 ⟨hsub_m.comp measurable_snd, by
            have h2 := hJ_pres.1.2.2
            convert h2 using 1; funext φ ω
            change ω.2 φ - regular V mV φ = ω.2 φ - ∫ z, mV z * φ z
            rw [N25_2.regular_apply hloc_mV]⟩
        rw [Measure.map_map hsub_m measurable_snd]; exact h1
      have hg_law : (gffLaw V mV).map (fun T : Fld V => T - regular V mV) = gffLaw V (fun _ => 0) :=
        N25_2.map_eq_gffLaw_zero hpropV.1.2 ⟨hsub_m, by
          have h1 := (N25_2.gff_gffLaw hpropV.1.2 hloc_mV).2.2
          convert h1 using 1; funext φ T
          change T φ - regular V mV φ = T φ - ∫ z, mV z * φ z
          rw [N25_2.regular_apply hloc_mV]⟩
      have heq_sub : (J.map Prod.snd).map (fun T : Fld V => T - regular V mV) =
          (gffLaw V mV).map (fun T : Fld V => T - regular V mV) := h0_law.trans hg_law.symm
      calc J.map Prod.snd
          = ((J.map Prod.snd).map (fun T : Fld V => T - regular V mV)).map (fun T => T + regular V mV) := by
              rw [Measure.map_map hadd_m hsub_m]; simp [Function.comp_def]
        _ = ((gffLaw V mV).map (fun T : Fld V => T - regular V mV)).map (fun T => T + regular V mV) := by rw [heq_sub]
        _ = gffLaw V mV := by rw [Measure.map_map hadd_m hsub_m]; simp [Function.comp_def]
    have hV_given : Given (J.map Prod.snd) (restrictDist G.A) id (G.properGlue Lp) := by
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
      exact hJ_snd_eq_gff.symm ▸ hx.2.1
    refine ⟨(hL₁_m.comp hh.1.measurable_mk).aemeasurable, hh.1.measurable_mk.aemeasurable,
      (Kernel.measurable Q₁).aemeasurable, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
    have hset : {ω | (L₁ ∘ h') ω ∈ A ∧ h' ω ∈ B} =
        (moveField V z₀ c ∘ h') ⁻¹' (restrictDist G.A ⁻¹' A ∩ moveField b.U (-z₀) (-c) ⁻¹' B) := by
      ext x; simp [L₁, moveField_inv z₀ c hm1 hm2]
    rw [hset, ← Measure.map_apply (hmove_m.comp hh.1.measurable_mk)
      (((measurable_restrictDist G.A) hA).inter (hinv_m hB)), hJ_snd_law,
      show (J.map Prod.snd) (restrictDist G.A ⁻¹' A ∩ moveField b.U (-z₀) (-c) ⁻¹' B) = _ from
        hV_given.2.2.2.2 A (moveField b.U (-z₀) (-c) ⁻¹' B) hA (hinv_m hB)]
    have hQ₁_B : ∀ u : Fld G.A, Q₁ u B = G.properGlue Lp u (moveField b.U (-z₀) (-c) ⁻¹' B) := fun u => by
      dsimp only [Q₁]; rw [Kernel.map_apply _ hinv_m, Measure.map_apply hinv_m hB]
    simp_rw [hQ₁_B]
    rw [← hJ_snd_law]
    exact setLIntegral_map ((measurable_restrictDist G.A) hA)
      ((Kernel.measurable_coe (G.properGlue Lp) (hinv_m hB)).comp (measurable_restrictDist G.A))
      (hmove_m.comp hh.1.measurable_mk)
  -- Factor `L₁ T = pr (restrictField O T)` via `moveField G.A z₀ c`!
  have hGA_O : MapsTo (fun w : ℂ => w + z₀) (points G.A) (points O) := fun w hw => by
    have hwOz : w ∈ points O_z := G.AO.2 (subset_closure hw)
    dsimp only [O_z, around] at hwOz
    by_cases hOtop : O = ⊤
    · rw [hOtop]; trivial
    · rw [if_neg hOtop] at hwOz
      exact interior_subset (s := {v : ℂ | v + z₀ ∈ points O}) hwOz
  let pr : Fld O → Fld G.A := moveField G.A z₀ c
  have hpr_m : Measurable pr := measurable_moveField z₀ c hGA_O
  have hfac : ∀ T : Fld b.U, pr (L T) = L₁ T := fun T => by
    -- Both equal `pullAdd G.A (· + z₀) (fun _ => c) T` via `pullAdd_rule`!
    obtain ⟨P₁, hP₁s, hP₁e, _, hP₁j⟩ := N4_6FieldCompose.pullAdd_rule
      (differentiableOn_id.add (differentiableOn_const z₀))
      (fun _ _ _ _ h => add_right_cancel h) hGA_O continuousOn_const
    obtain ⟨P₂, hP₂s, hP₂e, _, hP₂j⟩ := N4_6FieldCompose.pullAdd_rule
      (differentiableOn_id.add (differentiableOn_const z₀))
      (fun _ _ _ _ h => add_right_cancel h) hm1 continuousOn_const
    refine N25_2Pin.fld_ext fun φ => ?_
    dsimp only [pr, L, L₁, moveField]
    rw [restrictDist_apply,
      show (pullAdd G.A (fun w => w + z₀) (fun _ => c) (restrictField O T)) φ =
        (restrictField O T) (P₁ φ) + ∫ z, c * φ z from hP₁e _ _,
      show (pullAdd V (fun w => w + z₀) (fun _ => c) T) (testIncl G.A V φ) =
        T (P₂ (testIncl G.A V φ)) + ∫ z, c * (testIncl G.A V φ) z from hP₂e _ _,
      N25_2.restrictField_eq hOU, restrictDist_apply]
    congr 1
    · congr 1
      ext u
      rw [coe_testIncl hOU]
      by_cases hu : u ∈ (fun w => w + z₀) '' points G.A
      · obtain ⟨w, hw, rfl⟩ := hu
        have h1 := hP₁j φ w hw
        have h2 := hP₂j (testIncl G.A V φ) w (G.A_U hw)
        have h3 := coe_testIncl G.A_U φ
        rw [show deriv (id + fun _ : ℂ => z₀) w = 1 from by simp [Pi.add_def]] at h1 h2
        simp only [Pi.add_apply, id_eq, norm_one, one_pow, mul_one] at h1 h2
        rw [h1, h2, congrFun h3 w]
      · have hnot1 : u ∉ tsupport (P₁ φ : ℂ → ℝ) := fun h => hu (hP₁s φ h)
        rw [image_eq_zero_of_notMem_tsupport hnot1]
        by_cases huV : u ∈ (fun w => w + z₀) '' points V
        · obtain ⟨w, hwV, rfl⟩ := huV
          have h2 := hP₂j (testIncl G.A V φ) w hwV
          rw [show deriv (id + fun _ : ℂ => z₀) w = 1 from by simp [Pi.add_def]] at h2
          simp only [Pi.add_apply, id_eq, norm_one, one_pow, mul_one] at h2
          rw [h2, congrFun (coe_testIncl G.A_U φ) w]
          have hwnGA : w ∉ points G.A := fun hw => hu ⟨w, hw, rfl⟩
          exact (image_eq_zero_of_notMem_tsupport fun h => hwnGA (φ.tsupport_subset h)).symm
        · exact (image_eq_zero_of_notMem_tsupport fun h => huV (hP₂s _ h)).symm
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only
      rw [congrFun (coe_testIncl G.A_U φ) w]
  exact condIndep_of_factor hStop_m hh.1.measurable_mk hL₁_m (N25_2.measurable_restrictField hOU) hpr_m hfac hG₁ hCI₁

set_option maxHeartbeats 4000000 in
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
  let h' := hh.1.mk h
  let L : Fld ⊤ → Fld O := fun T => (Gauge.turns p.r).localize O T
  let Q := condDistrib h' (L ∘ h') P
  let K_O : Fld ⊤ → ℤ := fun T => -⌊(restrictField O T) (unitTest O) / p.r⌋
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hO_ne : (points O).Nonempty := ⟨z₀, hzO⟩
  have hL_m : Measurable L := (N25_2Pin.measurable_pin_turns hO_ne hr).comp (N25_2.measurable_restrictField le_top)
  have hGQ : Given P (L ∘ h') h' Q := given_condDistrib (hL_m.comp hh.1.measurable_mk).aemeasurable hh.1.measurable_mk.aemeasurable
  have hh'law : P.map h' = (Gauge.turns p.r).planeLaw ⊤ := by
    rw [← Measure.map_congr hh.1.ae_eq_mk, hh.2]; simp [Background.law]
  -- First handle `O = ⊤`: `L ∘ h' = h'` a.s., so `Q (L (h' x)) = dirac (h' x)` a.s. and CI is trivial!
  by_cases hOtop : O = ⊤
  · subst hOtop
    have hL_id : L ∘ h' =ᵐ[P] h' := by
      -- On `(Gauge.turns p.r).planeLaw ⊤`, `pin T = T` a.s.!
      have hpin_ae : ∀ᵐ T ∂((Gauge.turns p.r).planeLaw ⊤), (Gauge.turns p.r).localize ⊤ T = T := by
        unfold Gauge.planeLaw
        have hm : Measurable (fun y : WPField p.r => (Gauge.turns p.r).localize ⊤ y.rep) :=
          hL_m.comp (N21_2.measurable_rep hr)
        have hset : MeasurableSet {T : PlaneField | (Gauge.turns p.r).localize ⊤ T = T} :=
          measurableSet_eq_fun hL_m measurable_id
        rw [ae_map_iff hm.aemeasurable hset]
        refine Eventually.of_forall fun y => ?_
        -- `localize ⊤ (localize ⊤ T) = localize ⊤ T`!
        have hres_id : ∀ T : PlaneField, restrictField ⊤ T = T := fun T =>
          N25_2Pin.fld_ext fun φ => by
            rw [N25_2.restrictField_eq le_top, restrictDist_apply]; congr 1; ext z; exact congrFun (coe_testIncl le_rfl φ) z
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
      have hΦm : Measurable Φ := Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)
      haveI : IsProbabilityMeasure (P.map (L ∘ h')) := (Measure.isProbabilityMeasure_map_iff (hL_m.comp hh.1.measurable_mk).aemeasurable).2 inferInstance
      have hμ : ∀ᵐ u ∂(P.map (L ∘ h')), Φ u = g u := by
        refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hΦm hg fun A hA _ => ?_
        rw [setLIntegral_map hA hΦm (hL_m.comp hh.1.measurable_mk),
          setLIntegral_map hA hg (hL_m.comp hh.1.measurable_mk)]
        have h1 := setLIntegral_given_kernel hGQ hA hg
        dsimp only [Function.comp_apply, Φ] at h1 ⊢
        rw [← h1]
        exact setLIntegral_congr_fun_ae ((hL_m.comp hh.1.measurable_mk) hA) (hL_id.mono fun x hx _ => congrArg g hx.symm)
      filter_upwards [ae_of_ae_map (hL_m.comp hh.1.measurable_mk).aemeasurable hμ, hL_id] with x hx1 hx2
      change Φ (L (h' x)) = g (h' x)
      have h1 : Φ (L (h' x)) = g (L (h' x)) := hx1
      have h2 : L (h' x) = h' x := hx2
      exact h1.trans (congrArg g h2)
    refine lintegral_congr_ae ?_
    filter_upwards [hQg] with x hx
    exact congrArg (fun u => f (Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x)))) * u) hx.symm
  · -- Non-top `O ≠ ⊤`:
    let c : ℝ := θ * p.σ
    -- 1. Build `φ_O : TestOn ⊤` (`w ↦ unitTest O (w + z₀)`), compact `K_seam = closure (points W) ∪ tsupport φ_O`,
    --    bounded `O'`, `U_aux := ball 0 (R + 1)`, and `G : ExitSeamSetup U_aux O' K_seam`.
    let φ₀ : TestOn O := unitTest O
    have hφ₀_mass : (∫ u, (φ₀ : ℂ → ℝ) u) = 1 := N25_2Pin.mass_unitTest hO_ne
    let φ_O : PlaneTest :=
      { toFun := fun w => φ₀ (w + z₀)
        contDiff' := φ₀.contDiff.comp (contDiff_id.add contDiff_const)
        hasCompactSupport' := by
          let hhomeo : ℂ ≃ₜ ℂ := Homeomorph.addRight z₀
          have hts : tsupport (fun w => φ₀ (w + z₀)) = hhomeo ⁻¹' tsupport (φ₀ : ℂ → ℝ) :=
            tsupport_comp_eq_preimage (φ₀ : ℂ → ℝ) hhomeo
          rw [HasCompactSupport]; change IsCompact (tsupport fun w => φ₀ (w + z₀)); rw [hts]
          exact hhomeo.isClosedEmbedding.isCompact_preimage φ₀.hasCompactSupport.isCompact
        tsupport_subset' := fun _ _ => trivial }
    have hφ_O_mass : (∫ w, (φ_O : ℂ → ℝ) w) = 1 :=
      (integral_add_right_eq_self (fun u : ℂ => (φ₀ : ℂ → ℝ) u) z₀).trans hφ₀_mass
    have hφ_O_supp : tsupport (φ_O : ℂ → ℝ) ⊆ points (around O z₀) := by
      let hhomeo : ℂ ≃ₜ ℂ := Homeomorph.addRight z₀
      have hts : tsupport (φ_O : ℂ → ℝ) = hhomeo ⁻¹' tsupport (φ₀ : ℂ → ℝ) :=
        tsupport_comp_eq_preimage (φ₀ : ℂ → ℝ) hhomeo
      rw [hts]
      intro w hw
      have hmem : w + z₀ ∈ points O := φ₀.tsupport_subset hw
      unfold around
      rw [if_neg hOtop]
      have hopen_pre : IsOpen {v : ℂ | v + z₀ ∈ points O} :=
        O.isOpen.preimage (show Continuous (fun v : ℂ => v + z₀) from continuous_id.add continuous_const)
      change w ∈ interior {v : ℂ | v + z₀ ∈ points O}
      rw [hopen_pre.interior_eq]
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
          have h1 : ‖w‖ < R + 1 := by
            change w ∈ ball (0 : ℂ) (R + 1) at hw1
            simpa [mem_ball, dist_zero_right] using hw1
          have h2 : ‖w - ((R + 3 : ℝ) : ℂ)‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw2
          have h3 : ‖((R + 3 : ℝ) : ℂ)‖ - ‖w‖ ≤ ‖w - ((R + 3 : ℝ) : ℂ)‖ := by
            rw [norm_sub_rev]; exact norm_sub_norm_le _ _
          have h4 : ‖((R + 3 : ℝ) : ℂ)‖ = R + 3 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          linarith)
    have hU_ne : (points U_aux).Nonempty := ⟨0, by change (0 : ℂ) ∈ ball (0 : ℂ) (R + 1); simp; linarith⟩
    obtain ⟨G⟩ := exists_exit_seam_setup hK_comp hK_ne hK_O' hO'_U
    have hφ_O_GA_supp : tsupport (φ_O : ℂ → ℝ) ⊆ points G.A := subset_union_right.trans G.KA
    let φ_O_GA : TestOn G.A := ⟨φ_O, φ_O.contDiff, φ_O.hasCompactSupport, hφ_O_GA_supp⟩
    have hφ_O_incl : testIncl G.A ⊤ φ_O_GA = φ_O := by ext w; exact congrFun (coe_testIncl le_top φ_O_GA) w
    let S_FD : Set (Fld G.A) := {a : Fld G.A | a φ_O_GA ∈ Ico c (c + p.r)}
    have hS_FD_m : MeasurableSet S_FD := (measurable_distOn_apply φ_O_GA) measurableSet_Ico
    -- 2. Auxiliary normalized whole-plane GFF + fixed seam kernel `Lw` + `G.planeGlue Lw`.
    obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
    letI := hP₀
    let h_norm := GermSplit.gsRec h₀
    have hh_norm : IsNormalizedWPGFF h_norm P₀ := GermSplit.isNormalized_gsRec hh₀
    have hm0 : Harmonic (points U_aux) (fun _ => (0 : ℝ)) := fun _ _ => InnerProductSpace.harmonicAt_const 0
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
      have hClosed := N21_3.isClosed_trace e s he.1.1 he.1.2.2.1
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
          exact (N25_2Pin.rep_spec (V := ⊤) Set.univ_nonempty hr (reduceField p.r y.2)).1.symm
        obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hrep_eq.symm
        have hf := (N24_5Ray.atTip_of_generated hgeny 0).1
        refine ⟨j + m, ?_⟩
        have hadd := aligned_add_int hf hj m
        change (((entranceJoin p y).1).addIndex (j + m)).aligned p (F y)
        have hmeq : F y = shift (ModField.rep (entranceJoin p y).2) ((m : ℝ) * p.r) := hm
        rwa [hmeq]
      -- Step 3b: Apply `hGiven_full` at `τ := fun _ => (0 : ℝ)` to show `selectedBankRead p n → 0` in probability under `K (H₀ x)`,
      -- hence `j = 0` for `Q_ent`-a.e. `y`!
      have hτ0 : RecordStop (J_full.map Prod.fst) PlaneRay.absolute (fun _ => (0 : ℝ)) := by
        refine ⟨aemeasurable_const, fun t => ?_⟩
        by_cases ht : (0 : ℝ) ≤ t
        · have : {e : PlaneRay | (0 : ℝ) ≤ t} = univ := by ext; simp [ht]
          rw [this]; exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => Iff.rfl⟩
        · have : {e : PlaneRay | (0 : ℝ) ≤ t} = ∅ := by ext; simp [ht]
          rw [this]; exact ⟨∅, @MeasurableSet.empty _ (observed fun ω : PlaneRay => ω.absolute t), ae_of_all _ fun _ => Iff.rfl⟩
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
        have hdual : ∀ (ρ : ℂ → ℝ), Measurable ρ → (∀ z, 0 ≤ ρ z) → tsupport ρ ⊆ points U₁ →
            dualNormSq U₂ (zeroSpace (U₂ : Set ℂ)) (volume.withDensity (fun z => ENNReal.ofReal (ρ z))) =
            dualNormSq U₁ (zeroSpace (U₁ : Set ℂ)) (volume.withDensity (fun z => ENNReal.ofReal (ρ z))) := fun ρ hρm hρ hρU₁ => by
          refine le_antisymm (iSup₂_le fun g ⟨hg, hEpos⟩ => ?_)
            (iSup₂_le fun g ⟨hg, hEpos⟩ => ?_)
          · -- Split `g` into `g₁ := (points U₁).indicator g ∈ zeroSpace U₁`!
            let g₁ : ℂ → ℝ := (points U₁).indicator g
            have _ := hdiff
            have hg₁_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁ :=
              contDiff_iff_contDiffAt.2 fun z => by
              by_cases hz₁ : z ∈ points U₁
              · refine (hg.1.contDiffAt (x := z)).congr_of_eventuallyEq ?_
                filter_upwards [U₁.isOpen.mem_nhds hz₁] with w hw
                exact indicator_of_mem hw g
              · by_cases hz₂ : z ∈ points U₂
                · refine (contDiffAt_const (c := (0 : ℝ)) :
                    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : ℂ => (0 : ℝ)) z).congr_of_eventuallyEq ?_
                  filter_upwards [hdiff.mem_nhds ⟨hz₂, hz₁⟩] with w hw
                  exact indicator_of_notMem hw.2 g
                · refine (contDiffAt_const (c := (0 : ℝ)) :
                    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : ℂ => (0 : ℝ)) z).congr_of_eventuallyEq ?_
                  have hnot : z ∉ tsupport g := fun h => hz₂ (hg.2.2 h)
                  filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with w hw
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
                  · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨hg.2.2 h1, fun h => hnot ⟨h1, h⟩⟩
                rw [heq]; exact (isClosed_tsupport g).sdiff hdiff
              exact closure_minimal hsub_sup hclosed
            have hg₁_mem : g₁ ∈ zeroSpace (U₁ : Set ℂ) :=
              ⟨hg₁_smooth, hg.2.1.isCompact.of_isClosed_subset (isClosed_tsupport g₁) (hts₁.trans inter_subset_left),
                hts₁.trans inter_subset_right⟩
            have hE₁ : dirichletEnergyOn U₁ g₁ ≤ dirichletEnergyOn U₂ g := by
              unfold dirichletEnergyOn
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← integral_indicator U₁.isOpen.measurableSet, ← integral_indicator U₂.isOpen.measurableSet]
              refine integral_mono_of_nonneg (ae_of_all _ fun z => by by_cases hz : z ∈ (U₁ : Set ℂ) <;> simp [hz, sq_nonneg])
                ((Continuous.integrable_of_hasCompactSupport
                  ((hg.1.continuous_fderiv (by simp)).norm.pow 2)
                  ((hg.2.1.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num : ((0 : ℝ) ^ 2) = 0))).indicator U₂.isOpen.measurableSet)
                (ae_of_all _ fun z => ?_)
              by_cases hz₁ : z ∈ points U₁
              · have hz₂ : z ∈ points U₂ := h12 hz₁
                have hfd : fderiv ℝ g₁ z = fderiv ℝ g z :=
                  Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (U₁.isOpen.mem_nhds hz₁) fun w hw => indicator_of_mem hw g)
                simp [show z ∈ (U₁ : Set ℂ) from hz₁, show z ∈ (U₂ : Set ℂ) from hz₂, hfd]
              · simp only [indicator_of_notMem (show z ∉ (U₁ : Set ℂ) from hz₁)]
                by_cases hz₂ : z ∈ (U₂ : Set ℂ)
                · simp only [indicator_of_mem hz₂]; exact sq_nonneg _
                · simp only [indicator_of_notMem hz₂]; exact le_rfl
            have hint : (∫ z, g z ∂volume.withDensity (fun z => ENNReal.ofReal (ρ z))) =
                ∫ z, g₁ z ∂volume.withDensity (fun z => ENNReal.ofReal (ρ z)) := by
              rw [integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
                integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
              refine integral_congr_ae (ae_of_all _ fun z => ?_)
              by_cases hz₁ : z ∈ points U₁
              · simp [g₁, hz₁]
              · have hρ0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz₁ (hρU₁ h)
                simp [hρ0, indicator_of_notMem hz₁]
            rw [hint]
            by_cases hpos₁ : 0 < dirichletEnergyOn U₁ g₁
            · refine le_iSup₂_of_le g₁ ⟨hg₁_mem, hpos₁⟩ ?_
              exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hpos₁ hE₁)
            · have hE0 : dirichletEnergyOn U₁ g₁ = 0 :=
                le_antisymm (not_lt.1 hpos₁) (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
              have hgrad0 : ∀ z ∈ (U₁ : Set ℂ), fderiv ℝ g₁ z = 0 := by
                have hci : Continuous (fun z : ℂ => ‖fderiv ℝ g₁ z‖ ^ 2) := (hg₁_smooth.continuous_fderiv (by simp)).norm.pow 2
                have hint0 : (∫ z in (U₁ : Set ℂ), ‖fderiv ℝ g₁ z‖ ^ 2) = 0 := by
                  unfold dirichletEnergyOn at hE0
                  have hposc : (0 : ℝ) < (2 * π)⁻¹ := by positivity
                  nlinarith
                have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
                  (hci.integrable_of_hasCompactSupport ((hg₁_mem.2.1.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))).integrableOn).1 hint0
                have hzero_open : EqOn (fun z => ‖fderiv ℝ g₁ z‖ ^ 2) 0 (U₁ : Set ℂ) := by
                  intro z hz
                  by_contra hne
                  have hpos_val : 0 < ‖fderiv ℝ g₁ z‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
                  have hopen : IsOpen ((U₁ : Set ℂ) ∩ {w | 0 < ‖fderiv ℝ g₁ w‖ ^ 2}) :=
                    U₁.isOpen.inter (isOpen_lt continuous_const hci)
                  have hvol_pos : 0 < volume ((U₁ : Set ℂ) ∩ {w | 0 < ‖fderiv ℝ g₁ w‖ ^ 2}) :=
                    hopen.measure_pos volume ⟨z, hz, hpos_val⟩
                  have hnull : volume ((U₁ : Set ℂ) ∩ {w | 0 < ‖fderiv ℝ g₁ w‖ ^ 2}) = 0 := by
                    have hae' : volume {w : ℂ | ¬ (w ∈ (U₁ : Set ℂ) → ‖fderiv ℝ g₁ w‖ ^ 2 = 0)} = 0 :=
                      ae_iff.1 ((ae_restrict_iff' U₁.isOpen.measurableSet).1 hae0)
                    refine measure_mono_null (s := (U₁ : Set ℂ) ∩ {w | 0 < ‖fderiv ℝ g₁ w‖ ^ 2})
                      (t := {w : ℂ | ¬ (w ∈ (U₁ : Set ℂ) → ‖fderiv ℝ g₁ w‖ ^ 2 = 0)}) ?_ hae'
                    intro w hw h
                    exact (ne_of_gt (show 0 < ‖fderiv ℝ g₁ w‖ ^ 2 from hw.2)) (h hw.1)
                  exact hvol_pos.ne' hnull
                intro z hz; exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hzero_open hz))
              have hgrad0_all : ∀ z, fderiv ℝ g₁ z = 0 := fun z => by
                by_cases hz₁ : z ∈ points U₁
                · exact hgrad0 z hz₁
                · have hnot : z ∉ tsupport g₁ := fun h => hz₁ (hg₁_mem.2.2 h)
                  have h0 : fderiv ℝ g₁ z = fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z :=
                    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ((isClosed_tsupport g₁).isOpen_compl.mem_nhds hnot)
                      fun w hw => image_eq_zero_of_notMem_tsupport hw)
                  simpa using h0
              have hg₁0 : g₁ = 0 := by
                obtain ⟨z₀, hz₀⟩ : ∃ z₀, ∀ z, g₁ z = g₁ z₀ := ⟨0, fun z => is_const_of_fderiv_eq_zero (hg₁_smooth.differentiable (by simp)) hgrad0_all z 0⟩
                have hc0 : g₁ z₀ = 0 := by
                  obtain ⟨R, hR⟩ := hg₁_mem.2.1.isCompact.isBounded.subset_ball (0 : ℂ)
                  have hnot : ((max R 0 + 1 : ℝ) : ℂ) ∉ tsupport g₁ := fun hm => by
                    have hlt : ‖((max R 0 + 1 : ℝ) : ℂ)‖ < R := by simpa [mem_ball, dist_zero_right] using hR hm
                    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R 0])] at hlt
                    linarith [le_max_left R 0]
                  rw [← hz₀ ((max R 0 + 1 : ℝ) : ℂ)]; exact image_eq_zero_of_notMem_tsupport hnot
                funext z; rw [hz₀ z, hc0]; rfl
              simp [hg₁0]
          · have hEeq : dirichletEnergyOn U₂ g = dirichletEnergyOn U₁ g := by
              unfold dirichletEnergyOn; congr 1
              rw [← integral_indicator U₂.isOpen.measurableSet, ← integral_indicator U₁.isOpen.measurableSet]
              refine integral_congr_ae (ae_of_all _ fun z => ?_)
              by_cases hz₁ : z ∈ (U₁ : Set ℂ)
              · simp [hz₁, show z ∈ (U₂ : Set ℂ) from h12 hz₁]
              · have hnot : z ∉ tsupport g := fun h => hz₁ (hg.2.2 h)
                have hfd : fderiv ℝ g z = 0 := by
                  have h0 : fderiv ℝ g z = fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z :=
                    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hnot)
                      fun w hw => image_eq_zero_of_notMem_tsupport hw)
                  simpa using h0
                by_cases hz₂ : z ∈ (U₂ : Set ℂ) <;> simp [hz₁, hz₂, hfd]
            refine le_iSup₂_of_le g ⟨⟨hg.1, hg.2.1, hg.2.2.trans h12⟩, hEeq.symm ▸ hEpos⟩ ?_
            rw [hEeq]
        unfold zeroGFFTestCov dualCov
        have hpos_supp : tsupport (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) ⊆ points U₁ := by
          rw [coe_testIncl h12]
          exact (closure_minimal (fun z hz => subset_tsupport (φ : ℂ → ℝ) (fun h0 => by simp [h0] at hz)) (isClosed_tsupport _)).trans φ.tsupport_subset
        have hneg_supp : tsupport (fun z => max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) ⊆ points U₁ := by
          rw [coe_testIncl h12]
          exact (closure_minimal (fun z hz => subset_tsupport (φ : ℂ → ℝ) (fun h0 => by simp [h0] at hz)) (isClosed_tsupport _)).trans φ.tsupport_subset
        have heq_p := hdual (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) (by fun_prop) (fun _ => le_max_right _ _) hpos_supp
        have heq_n := hdual (fun z => max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0) (by fun_prop) (fun _ => le_max_right _ _) hneg_supp
        have heq_a := hdual (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0 + max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0)
          (by fun_prop) (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _))
          ((tsupport_add _ _).trans (union_subset hpos_supp hneg_supp))
        have heq_2p := hdual (fun z => max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0 + max ((testIncl U₁ U₂ φ : ℂ → ℝ) z) 0)
          (by fun_prop) (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _))
          ((tsupport_add _ _).trans (union_subset hpos_supp hpos_supp))
        have heq_2n := hdual (fun z => max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0 + max (-(testIncl U₁ U₂ φ : ℂ → ℝ) z) 0)
          (by fun_prop) (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _))
          ((tsupport_add _ _).trans (union_subset hneg_supp hneg_supp))
        have htm_p : ∀ ψ : ℂ → ℝ, testMeasPos ψ = volume.withDensity (fun z => ENNReal.ofReal (max (ψ z) 0)) := fun ψ => by
          unfold testMeasPos; congr 1; funext z; by_cases hz : 0 ≤ ψ z <;> simp [hz, ENNReal.ofReal_of_nonpos]
        have htm_n : ∀ ψ : ℂ → ℝ, testMeasNeg ψ = volume.withDensity (fun z => ENNReal.ofReal (max (-ψ z) 0)) := fun ψ => by
          unfold testMeasNeg; congr 1; funext z; by_cases hz : 0 ≤ -ψ z <;> simp [hz, ENNReal.ofReal_of_nonpos]
        simp only [coe_testIncl h12, htm_p, htm_n] at heq_p heq_n heq_a heq_2p heq_2n ⊢
        have hadd_d : ∀ f g : ℂ → ℝ, Measurable f → (∀ z, 0 ≤ f z) → (∀ z, 0 ≤ g z) →
            volume.withDensity (fun z => ENNReal.ofReal (f z)) +
            volume.withDensity (fun z => ENNReal.ofReal (g z)) =
            volume.withDensity (fun z => ENNReal.ofReal (f z + g z)) := fun f g hf hf0 hg0 => by
          rw [← withDensity_add_left hf.ennreal_ofReal]
          congr 1; funext z; exact (ENNReal.ofReal_add (hf0 z) (hg0 z)).symm
        have hpos_m : Measurable (fun z => max (φ z) 0) := by fun_prop
        have hneg_m : Measurable (fun z => max (-φ z) 0) := by fun_prop
        simp only [hadd_d (fun z => max (φ z) 0) (fun z => max (-φ z) 0) hpos_m (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
            hadd_d (fun z => max (-φ z) 0) (fun z => max (φ z) 0) hneg_m (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
            hadd_d (fun z => max (φ z) 0) (fun z => max (φ z) 0) hpos_m (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
            hadd_d (fun z => max (-φ z) 0) (fun z => max (-φ z) 0) hneg_m (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
            add_comm (max (-φ _) 0) (max (φ _) 0),
            heq_p, heq_n, heq_a, heq_2p, heq_2n]
      -- Now use `hGK₀` on the `H₀`-measurable event `A_good := {h | h.2.U 0 = fracTurn (h.2.U 0)}`!
      -- For `Q_ent`-a.e. `y`, `e y = (entranceJoin p y).1` is generated, normalized, `X 0 ∈ Icc 0 fullTurn`,
      -- and under `K₀ (H₀ (e y, F y))`, `selectedBankRead p n (⟨e y, hgen⟩, g) → 0` in probability!
      -- Show `J_full {(r, H) | r.generated ∧ r.normalized ∧ ∃ j : ℤ, j ≠ 0 ∧ Tendsto (fun n => selectedBankRead p n (⟨r, hgen⟩, H)) atTop (𝓝 ((j : ℝ) * p.r))} = 0`!
      let e_of : N21_2.EntranceSample → PlaneRay := fun y => (entranceJoin p y).1
      have he_m : Measurable e_of := measurable_fst.comp (measurable_entranceJoin p)
      have hQ_gen : ∀ᵐ y ∂Q_ent, (e_of y).generated ∧ (e_of y).normalized ∧ (e_of y).X 0 ∈ Icc 0 fullTurn := by
        have h1 : Q_ent.map e_of = p.rayLaw := by
          have := congrArg (Measure.map Prod.fst) hJoin
          rw [Measure.map_map measurable_fst (measurable_entranceJoin p)] at this
          exact this.trans (N24_5.isEntrance hp).1.1
        have h2 := ae_of_ae_map he_m.aemeasurable (h1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1)
        filter_upwards [h2] with y ⟨hg, _, hnorm⟩
        exact ⟨hg, hnorm, ((hg 0).2.2.2 0 le_rfl).1⟩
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
            have hsub : ((fun y => (e_of y, F y)) ⁻¹' B) ×ˢ ({0} : Set ℤ) ⊆ I_abs ⁻¹' B := by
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
        have hClosed0 := N21_3.isClosed_trace e 0 he0.1 he0.2.2.1
        let V₀ : Window := ⟨e.outside 0, hClosed0.isOpen_compl⟩
        have hV₀_adm : ZBAdmissible V₀ := trace_zbAdmissible_to he0
        obtain ⟨ν, hν, hνG, hμ_eq⟩ := plane_gaussian_law_eq_of_comb (V := V₀) hV₀_adm M hch
        letI := hν
        have hμ_eval : ∀ φ : PlaneTest, μ.map (fun g => g φ) =
            gaussianReal (M φ) (greenCov (e.outside 0) φ φ).toNNReal := fun φ => by
          change (K₀ (markedObservation (fun _ => (0 : ℝ)) x)).map (fun g => g φ) = _
          rw [hμ_eq, Measure.map_map (measurable_distOn_apply φ) (measurable_add_fld M)]
          have heq : (fun g : PlaneField => g φ) ∘ (fun g => g + M) = (fun u : ℝ => u + M φ) ∘ (fun g => g φ) := rfl
          have hG := hνG.gaussian.hasGaussianLaw_eval φ
          have hLaw := hG.map_eq_gaussianReal
          have hm0' := hνG.centered φ
          have hCov := hνG.covariance_eq' φ φ
          have hvar := covariance_self hG.aemeasurable
          simp only [id_eq] at hLaw hm0' hCov hvar
          have hmap_comp : Measure.map ((fun u : ℝ => u + M φ) ∘ fun g : PlaneField => g φ) ν =
              Measure.map (fun u : ℝ => u + M φ) (Measure.map (fun g : PlaneField => g φ) ν) :=
            (Measure.map_map (measurable_id.add_const _) (measurable_distOn_apply φ)).symm
          rw [heq, hmap_comp, hLaw, hm0', ← hvar, hCov, gaussianReal_map_add_const, zero_add]; rfl
        -- Step 2: Express `selectedBankRead p n (⟨e, hg⟩, g)` as `g (Φ n) + c_n`!
        let a_code := N29_2.code (N29_2.openingCodeIndex p.ρ (-e.U 0) (-e.V 0))
        let o := PlaneTurn.before (-e.U 0) (-e.V 0) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)
        have hw_leg : (CircleWord.reciprocal (-e.U 0) (-e.V 0) p.ρ).legal :=
          N29_2.legal_lifted_of_generated hg hp.2 0
        obtain ⟨hv, hu, hI_eq⟩ := N29_2.openingCodeIndex_spec hw_leg
        have hV_eq : e.V 0 = e.U 0 + e.X 0 := rfl
        have hv' : (PlaneTurn.before (-e.U 0) (-(e.U 0 + e.X 0)) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)).valid := by
          dsimp only [a_code]; simpa [hV_eq] using hv
        have hu' : (PlaneTurn.before (-e.U 0) (-(e.U 0 + e.X 0)) p.ρ (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code)).unforced := by
          dsimp only [a_code]; simpa [hV_eq] using hu
        obtain ⟨ψ, hψ_pair, hψ_int, C_b, hC_b, hψ_var⟩ :=
          N28_3.exists_arbitrary_bank_disk_tests (p := p) (e.U 0) (e.X 0) (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code) hv'
        -- Push `ψ n` through `f := localCoord (e.inv 0) : punctured → e.exterior 0`!
        have hf_tip := (N24_5Ray.atTip_of_generated hg 0).1
        have hF_conf := N21_3.isConformalBijection_chart hf_tip
        have hExt_eq : e.exterior 0 = localCoord (e.inv 0) '' points punctured := by
          rw [PlaneTurn.points_punctured, ← N21_3.exterior_eq hf_tip]; rfl
        have hExt_open : IsOpen (e.exterior 0) :=
          hf_tip.1.1.2.1.1.preimage OnePoint.continuous_coe
        let ExtWin : Window := ⟨e.exterior 0, hExt_open⟩
        have hExt_le : ExtWin ≤ V₀ := fun z hz =>
          N21_3.exterior_subset_outside hf_tip hz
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
            have : u = v := OnePoint.coe_injective huv.symm
            exact connectedComponentIn_subset _ _ hu (this ▸ hv)
          have hsame : connectedComponentIn (pt '' e.trace 0)ᶜ (pt z) = connectedComponentIn (pt '' e.trace 0)ᶜ (pt w) :=
            connectedComponentIn_eq (hconn_pt.isPreconnected.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hzV, rfl⟩ hsub_compl ⟨w, hw, rfl⟩)
          have hw_cc : pt w ∈ connectedComponentIn (pt '' e.trace 0)ᶜ pole := hwE
          have hpole_eq : connectedComponentIn (pt '' e.trace 0)ᶜ pole = connectedComponentIn (pt '' e.trace 0)ᶜ (pt w) :=
            connectedComponentIn_eq hw_cc
          change pt z ∈ connectedComponentIn (pt '' e.trace 0)ᶜ pole
          rw [hpole_eq, ← hsame]
          exact mem_connectedComponentIn (hsub_compl ⟨z, mem_connectedComponentIn hzV, rfl⟩)
        have hbij_ext : SupercriticalConformalCovariance.IsConformalBijection (localCoord (e.inv 0)) punctured ExtWin := by
          refine ⟨by change DifferentiableOn ℂ (localCoord (e.inv 0)) (points punctured); rw [PlaneTurn.points_punctured]; exact hF_conf.1, ?_⟩
          refine ⟨fun w hw => by change localCoord (e.inv 0) w ∈ points ExtWin; rw [show points ExtWin = e.exterior 0 from rfl, hExt_eq]; exact ⟨w, hw, rfl⟩,
            by change InjOn (localCoord (e.inv 0)) (points punctured); rw [PlaneTurn.points_punctured]; exact hF_conf.2.injOn,
            fun u hu => by change u ∈ e.exterior 0 at hu; rw [hExt_eq] at hu; exact hu⟩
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
          (PlaneTurn.continuousOn_correction (-e.U 0) (-e.V 0) p.ρ _ _ _ hv.2.1 hv.2.2.1 p.q p.b).mono fun w hw => by
            have hlt : ‖w‖ < 2 * o.R := (PlaneTurn.mem_of_points_hCap hw).2
            exact mem_ball_zero_iff.2 (by
              have hR : 0 < o.R := hv.2.1
              have : 2 * o.R < 2 * o.R + o.R := by linarith
              exact hlt.trans_le (by dsimp only [o] at hR ⊢; linarith))
        obtain ⟨P_o, hPo_supp, hPo_eval, hPo_int, _⟩ := N4_6FieldCompose.pullAdd_rule hd_o hi_o hm_o hc_o
        -- For each `n`, let `φ_n := bankTest (hCap (2*o.R)) (bumpIn o.interval) n`, `ψ_p n := P_o (φ_n) : TestOn punctured`,
        -- and `Φ_n := P_ext (ψ_p n) : PlaneTest`!
        let φ_b (n : ℕ) : Test (hCap (2 * o.R)) := bankTest (hCap (2 * o.R)) (bumpIn o.interval) n
        let ψ_p (n : ℕ) : Test punctured := P_o (φ_b n)
        let Φ (n : ℕ) : PlaneTest := P_ext (ψ_p n)
        have hΦ_supp (n : ℕ) : tsupport (Φ n : ℂ → ℝ) ⊆ points ExtWin := by
          intro z hz; change z ∈ e.exterior 0; rw [hExt_eq]; exact hP_supp (ψ_p n) hz
        -- Compare `ψ_p n` with `ψ n : DiskTest`: they agree pointwise on `ℂ`!
        have hψ_p_eq (n : ℕ) : (ψ_p n : ℂ → ℝ) = (ψ n : ℂ → ℝ) := by
          -- Both satisfy `∫ m * ψ = ∫ m (o.f w) * φ_b n w` for all continuous `m`!
          -- Even simpler: evaluate `hψ_pair n` on `regular dWin m`!
          have h1 : ∀ (K : DiskField), K (testIncl punctured dWin (ψ_p n)) = K (ψ n) := fun K => by
            have hA := hψ_pair n K
            have hB := hPo_eval (restrictField punctured K) (φ_b n)
            rw [N25_2.restrictField_eq (show punctured ≤ dWin from interior_mono diff_subset), restrictDist_apply] at hB
            have hB' : pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) (restrictField punctured K) (φ_b n) =
                K (testIncl punctured dWin (ψ_p n)) + ∫ z, o.correction p.q p.b z * φ_b n z := by
              simpa [ψ_p, N25_2.restrictField_eq (show punctured ≤ dWin from interior_mono diff_subset), restrictDist_apply] using hB
            have hA' : K (ψ n) + ∫ z, o.correction p.q p.b z * φ_b n z =
                pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) (restrictField punctured K) (φ_b n) := by
              simpa [o, φ_b, hV_eq] using hA.symm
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
            have hreg := N25_2.regular_apply (W := dWin) (f := (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ))
              ((testIncl punctured dWin (ψ_p n) - ψ n).continuous.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet)
              (testIncl punctured dWin (ψ_p n) - ψ n)
            rw [show (regular dWin fun z => (⇑((testIncl punctured dWin) (ψ_p n)) - ⇑(ψ n)) z) =
              regular dWin (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) from rfl, hreg] at hsub0
            have hcont_sq : Continuous (fun z => (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z *
                (testIncl punctured dWin (ψ_p n) - ψ n : ℂ → ℝ) z) := by fun_prop
            have hzero_all := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg _)
              (hcont_sq.integrable_of_hasCompactSupport ((testIncl punctured dWin (ψ_p n) - ψ n).hasCompactSupport.mul_right))).1 hsub0
            have hcz := (hcont_sq.ae_eq_iff_eq volume continuous_const).1 hzero_all
            have := congrFun hcz z₀
            exact hz₀ (mul_self_eq_zero.1 this)
          ext z
          rw [← congrFun (coe_testIncl (show punctured ≤ dWin from interior_mono diff_subset) (ψ_p n)) z, htest_eq]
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
              (bumpIn (N29_2.unmarkedAnchorInterval (N29_2.radius a_code) (N29_2.anchor a_code))) n = φ_b n := by
            dsimp only [φ_b, o]; rw [hI_eq]
          change pullAdd (hCap (2 * N29_2.radius a_code)) o.f (o.correction p.q p.b) (cutExteriorField p e 0 g)
              (bankTest (hCap (2 * N29_2.radius a_code))
                (bumpIn (N29_2.unmarkedAnchorInterval (N29_2.radius a_code) (N29_2.anchor a_code))) n) -
              (if N29_2.anchor a_code < 0 then -lam p.q else lam p.q) = _
          rw [hI_match, h1, h2]
          dsimp only [c_n, o]; ring
        -- Compute mean `μ_n = M (Φ n) + c_n n → 0` and variance `v_n = greenCov (e.outside 0) (Φ n) (Φ n) → 0`!
        have hmean_zero : Tendsto (fun n => M (Φ n) + c_n n) atTop (𝓝 0) := by
          have hM_eq_ev : ∀ᶠ n in atTop, M (Φ n) + c_n n =
              ∫ w, (o.a.harmonic p.q p.C (o.f w) + o.correction p.q p.b w - o.word.heights p.q o.x) * φ_b n w := by
            filter_upwards [BankTest.eventually_mass_bankTest hv] with n hmass1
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
              rw [hj]
              have heq_h : (e.lifted p.ρ 0).harmonic p.q p.C w = o.a.harmonic p.q p.C w := by
                have hw_eq : o.a = e.lifted p.ρ 0 := by
                  simp [o, PlaneTurn.before, PlaneRay.lifted, hV_eq, CircleWord.reciprocal]
                rw [hw_eq]
              linarith
            have hint_a : Integrable (fun w => e.mean p 0 (localCoord (e.inv 0) w) * ψ_p n w) := by
              have hcont_m : ContinuousOn (fun w => e.mean p 0 (localCoord (e.inv 0) w)) (points punctured) := by
                have h1 : ContinuousOn (fun w => o.a.harmonic p.q p.C w + e.chartTerm p 0 (localCoord (e.inv 0) w)) (points punctured) :=
                  ((N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn.mono (fun w hw => (by
                    have : w ∈ points dWin := interior_mono diff_subset hw
                    simpa [dWin, IGBlueprint.D, win, points, isOpen_ball.interior_eq, mem_ball_zero_iff] using this : w ∈ ball 0 1))).add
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
              · dsimp only; rw [← add_mul, hmean_on w hw]
              · have h0 : ψ_p n w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw ((ψ_p n).tsupport_subset h)
                simp [h0]
            have hcomb2 : (∫ w, o.a.harmonic p.q p.C w * ψ_p n w) =
                ∫ w, o.a.harmonic p.q p.C (o.f w) * φ_b n w := hPo_int (o.a.harmonic p.q p.C) (φ_b n)
            have hht : o.word.heights p.q o.x = if o.x < 0 then -lam p.q else lam p.q :=
              N29_2.heights_at_unforced hu p.q
            
            have hint1 : Integrable (fun w => o.a.harmonic p.q p.C (o.f w) * φ_b n w) :=
              N25_2.integrable_mul_test (((N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn.mono
                (fun w hw => (by
                  have : w ∈ points dWin := interior_mono diff_subset hw
                  simpa [dWin, IGBlueprint.D, win, points, isOpen_ball.interior_eq, mem_ball_zero_iff] using this : w ∈ ball 0 1))).comp hd_o.continuousOn hm_o) (φ_b n)
            have hint2 : Integrable (fun w => o.correction p.q p.b w * φ_b n w) :=
              N25_2.integrable_mul_test hc_o (φ_b n)
            have hint3 : Integrable (fun w => o.word.heights p.q o.x * φ_b n w) :=
              (φ_b n).continuous.integrable_of_hasCompactSupport (φ_b n).hasCompactSupport |>.const_mul _
            dsimp only [c_n]
            have hht_int : o.word.heights p.q o.x = ∫ w, o.word.heights p.q o.x * φ_b n w := by
              rw [integral_const_mul, show (∫ w, φ_b n w) = 1 by unfold mass at hmass1; exact hmass1, mul_one]
            rw [← add_sub_assoc, ← add_assoc, hcomb1, hcomb2, ← hht, ← integral_add hint1 hint2]
            conv_lhs => rw [hht_int]
            rw [← integral_sub (f := fun w => o.a.harmonic p.q p.C (o.f w) * φ_b n w + o.correction p.q p.b w * φ_b n w)
              (hint1.add hint2) hint3]
            refine integral_congr_ae (ae_of_all _ fun w => ?_); ring
          have hlim : Tendsto (fun n => ∫ w, (o.a.harmonic p.q p.C (o.f w) + o.correction p.q p.b w - o.word.heights p.q o.x) * φ_b n w) atTop (𝓝 0) := by
            simpa [o, φ_b, hV_eq] using
              N28_3.arbitrary_opening_bank_mean hp (e.U 0) (e.X 0) hX0 (N29_2.target a_code) (N29_2.radius a_code) (N29_2.anchor a_code) hv' hu'
          exact hlim.congr' (hM_eq_ev.mono fun _ h => h.symm)
        have hvar_zero : Tendsto (fun n => greenCov (e.outside 0) (Φ n) (Φ n)) atTop (𝓝 0) := by
          -- Show `Φ n` is the conformal pushforward of `ψ_p n`, so `greenCov (e.outside 0) (Φ n) (Φ n) = greenCov ExtWin (Φ n) (Φ n) = greenCov punctured (ψ_p n) (ψ_p n) = greenCov dWin (ψ n) (ψ n) ≤ C_b * (1/2)^n → 0`!
          have hΦ_cov (n : ℕ) : greenCov (e.outside 0) (Φ n) (Φ n) = greenCov (points dWin) (ψ n) (ψ n) := by
            let Φ_ext : TestOn ExtWin := ⟨Φ n, (Φ n).contDiff, (Φ n).hasCompactSupport, hΦ_supp n⟩
            have hΦ_push : Φ_ext = SupercriticalConformalCovariance.confPushTest hbij_ext (ψ_p n) := by
              ext z
              by_cases hz : z ∈ points ExtWin
              · change z ∈ e.exterior 0 at hz; rw [hExt_eq] at hz
                obtain ⟨w, hw, rfl⟩ := hz
                have h1 := hP_jac (ψ_p n) w hw
                have h2 : SupercriticalConformalCovariance.confPushTest hbij_ext (ψ_p n) (localCoord (e.inv 0) w) *
                    ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = ψ_p n w := by
                  change SmallGammaGeodesics.CC.confPullFun (Function.invFunOn (localCoord (e.inv 0)) (punctured : Set ℂ))
                    ExtWin (ψ_p n) (localCoord (e.inv 0) w) * ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = _
                  rw [SmallGammaGeodesics.CC.confPullFun_of_mem (by change localCoord (e.inv 0) w ∈ e.exterior 0; rw [hExt_eq]; exact ⟨w, hw, rfl⟩),
                    hbij_ext.2.injOn.leftInvOn_invFunOn hw]
                  have hinv := SmallGammaGeodesics.CC.deriv_leftInv_mul punctured.isOpen hbij_ext.1
                    hbij_ext.2.injOn hbij_ext.2.injOn.leftInvOn_invFunOn hw
                  have hn := congrArg norm hinv
                  rw [norm_mul, norm_one] at hn
                  have he : ‖deriv (Function.invFunOn (localCoord (e.inv 0)) (punctured : Set ℂ)) (localCoord (e.inv 0) w)‖ ^ 2 *
                      ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = 1 := by rw [← mul_pow, hn, one_pow]
                  change ‖deriv (Function.invFunOn (localCoord (e.inv 0)) (punctured : Set ℂ)) (localCoord (e.inv 0) w)‖ ^ 2 *
                    ψ_p n w * ‖deriv (localCoord (e.inv 0)) w‖ ^ 2 = _
                  rw [mul_right_comm, he, one_mul]
                exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
                  (QuantumZipper.CA.deriv_ne_zero_of_injOn punctured.isOpen hd_chart hi_chart hw))) (h1.trans h2.symm)
              · change (Φ n : ℂ → ℝ) z = (SupercriticalConformalCovariance.confPushTest hbij_ext (ψ_p n) : ℂ → ℝ) z
                rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hΦ_supp n h)),
                  image_eq_zero_of_notMem_tsupport (fun h => hz ((SupercriticalConformalCovariance.confPushTest hbij_ext (ψ_p n)).tsupport_subset h))]
            have h1 : greenCov (e.outside 0) (Φ n) (Φ n) = zeroGFFTestCov V₀ (testIncl ExtWin V₀ Φ_ext) (testIncl ExtWin V₀ Φ_ext) := by
              unfold greenCov; congr 1 <;> exact (coe_testIncl hExt_le Φ_ext).symm
            rw [h1, hcov_clopen hExt_le hExt_diff_open Φ_ext, hΦ_push,
              SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hbij_ext]
            -- Now `zeroGFFTestCov punctured (ψ_p n) (ψ_p n) = zeroGFFTestCov dWin (ψ n) (ψ n)` via `zeroGFFTestCov_sdiff_finset` on `{0}`!
            have hpunc_eq : (punctured : Set ℂ) = (dWin : Set ℂ) \ ({(0 : ℂ)} : Finset ℂ) := by
              change points punctured = _; rw [PlaneTurn.points_punctured]; ext z
              simp [N21_3.puncDisc, dWin, IGBlueprint.D, win, points, isOpen_ball.interior_eq, mem_ball_zero_iff]
            have h2 := zeroGFFTestCov_sdiff_finset dWin.isOpen ({0} : Finset ℂ)
              (ψ n).continuous (ψ n).hasCompactSupport (ψ n).continuous (ψ n).hasCompactSupport
            unfold greenCov
            change zeroGFFTestCov (punctured : Set ℂ) (ψ_p n : ℂ → ℝ) (ψ_p n : ℂ → ℝ) =
              zeroGFFTestCov (dWin : Set ℂ) (ψ n : ℂ → ℝ) (ψ n : ℂ → ℝ)
            rw [← h2, hpunc_eq]
            congr 1 <;> exact hψ_p_eq n
          simp_rw [hΦ_cov]
          refine squeeze_zero' (Eventually.of_forall fun n => LQGMetric.zeroGFFTestCov_self_nonneg (N21_1Pair.diskWin_admissible) (ψ n))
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
                  rw [← hμ_eval (Φ n)]
                  exact (Measure.map_apply (measurable_distOn_apply (Φ n))
                    (measurableSet_le measurable_const ((measurable_id.sub_const _).abs))).symm
              _ ≤ ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2) := by
                  set v := (greenCov (e.outside 0) (Φ n) (Φ n)).toNNReal
                  let Φ_V₀ : TestOn V₀ := ⟨Φ n, (Φ n).contDiff, (Φ n).hasCompactSupport, (hΦ_supp n).trans hExt_le⟩
                  have hnn : 0 ≤ greenCov (e.outside 0) (Φ n) (Φ n) := by
                    have := LQGMetric.zeroGFFTestCov_self_nonneg hV₀_adm Φ_V₀
                    exact this
                  have hint : Integrable (fun u : ℝ => (u - M (Φ n)) ^ 2) (gaussianReal (M (Φ n)) v) :=
                    (memLp_id_gaussianReal 2).sub (memLp_const _) |>.integrable_sq
                  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint ((p.r / 6) ^ 2)
                  have hvar_eq : (∫ u, (u - M (Φ n)) ^ 2 ∂gaussianReal (M (Φ n)) v) = (v : ℝ) := by
                    have h1 := variance_id_gaussianReal (μ := M (Φ n)) (v := v)
                    rw [variance_eq_integral measurable_id.aemeasurable] at h1
                    simp only [id_eq, integral_id_gaussianReal] at h1
                    exact h1
                  have hsub2 : {u : ℝ | p.r / 6 ≤ |u - M (Φ n)|} ⊆ {u : ℝ | (p.r / 6) ^ 2 ≤ (u - M (Φ n)) ^ 2} :=
                    fun u hu => by
                      have := pow_le_pow_left₀ (by positivity : 0 ≤ p.r / 6) hu 2
                      simpa [sq_abs] using this
                  calc gaussianReal (M (Φ n)) v {u | p.r / 6 ≤ |u - M (Φ n)|}
                      ≤ gaussianReal (M (Φ n)) v {u | (p.r / 6) ^ 2 ≤ (u - M (Φ n)) ^ 2} := measure_mono hsub2
                    _ = ENNReal.ofReal ((gaussianReal (M (Φ n)) v).real {u | (p.r / 6) ^ 2 ≤ (u - M (Φ n)) ^ 2}) := by
                        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
                    _ ≤ ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2) := by
                        refine ENNReal.ofReal_le_ofReal ?_
                        rw [le_div_iff₀ (by positivity), mul_comm, ← Real.coe_toNNReal _ hnn]
                        exact hmark.trans_eq hvar_eq
          have h0 : Tendsto (fun n => ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n => ENNReal.ofReal (greenCov (e.outside 0) (Φ n) (Φ n) / (p.r / 6) ^ 2)) atTop (𝓝 (ENNReal.ofReal 0)) :=
              (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa [zero_div] using hvar_zero.div_const ((p.r / 6) ^ 2))
            simpa using h1
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
            (Eventually.of_forall fun _ => zero_le) hle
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
          refine le_antisymm ?_ zero_le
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
        ae_of_all _ fun y => decodePlane_cont (y.1 0).1
      have hH₀_Q_m : Measurable (fun y : N21_2.EntranceSample => H₀ (e_of y, F y)) :=
        measurable_const.prodMk (measurable_absolute_cont he_m (fun y => decodePlane_cont (y.1 0).1) measurable_const)
      -- Pick a measurable good set `G_code ⊆ PlaneCode` of full `Q_ent.map (encodePlane ∘ e_of)`-measure
      -- inside `{c | (decodePlane c).generated ∧ (decodePlane c).normalized ∧ (decodePlane c).X 0 ∈ Icc 0 fullTurn}`!
      have hCode_good : ∀ᵐ c ∂(Q_ent.map (fun y => encodePlane (e_of y))),
          (decodePlane c).generated ∧ (decodePlane c).normalized ∧ (decodePlane c).X 0 ∈ Icc 0 fullTurn := by
        have hm_enc : Measurable (fun y : N21_2.EntranceSample => encodePlane (e_of y)) :=
          measurable_encodePlane.comp he_m
        have hae_Q : ∀ᵐ y ∂Q_ent, (decodePlane (encodePlane (e_of y))).generated ∧
            (decodePlane (encodePlane (e_of y))).normalized ∧
            (decodePlane (encodePlane (e_of y))).X 0 ∈ Icc 0 fullTurn := by
          filter_upwards [hQ_gen, hQ_cont] with y ⟨hg, hn, hX⟩ hc
          rw [decodePlane_encode hc]; exact ⟨hg, hn, hX⟩
        exact N21_2.ae_map_pred_standard hm_enc hae_Q
      obtain ⟨G_code, hG_code_m, hG_code_ae, hG_code_spec⟩ := OnGood.exists_good hCode_good
      -- Measurable bad-event indicator `Ind_bad : PlaneCode × PlaneField → ℝ≥0∞` using `N29_2.measurable_selectedBankRead`!
      let readCode (n : ℕ) (q : PlaneCode × PlaneField) : ℝ :=
        if h : q.1 ∈ G_code then N29_2.selectedBankRead p n (⟨decodePlane q.1, (hG_code_spec q.1 h).1⟩, q.2) else 0
      have hreadCode_m (n : ℕ) : Measurable (readCode n) := by
        let f_sub : G_code × PlaneField → ℝ := fun q =>
          N29_2.selectedBankRead p n (⟨decodePlane q.1.1, (hG_code_spec q.1.1 q.1.2).1⟩, q.2)
        have hf_sub_m : Measurable f_sub :=
          (N29_2.measurable_selectedBankRead p n).comp
            (((measurable_decodePlane.comp measurable_subtype_coe).comp measurable_fst).subtype_mk.prodMk measurable_snd)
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
            MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
              MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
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
          exact ⟨N, fun m hm n hn => le_of_lt (by simpa [Real.dist_eq] using hN m hm n hn)⟩
      -- Conditional distribution `ν_ray : Kernel MarkedHistory PlaneCode` of `encodePlane (e_of y)` given `H₀ (e_of y, F y)` under `Q_ent`!
      let ν_ray : Kernel MarkedHistory PlaneCode :=
        condDistrib (encodePlane ∘ e_of) (fun y => H₀ (e_of y, F y)) Q_ent
      have hG_ν : Given Q_ent (fun y => H₀ (e_of y, F y)) (encodePlane ∘ e_of) ν_ray :=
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
          (ProbabilityTheory.compProd_map_condDistrib hH₀_Q_m.aemeasurable (measurable_encodePlane.comp he_m).aemeasurable).symm
        have hae_rel' : ∀ᵐ p ∂((Q_ent.map (fun y => H₀ (e_of y, F y))) ⊗ₘ ν_ray), p ∈ GoodRel' := by
          have hm_pair : Measurable (fun y : N21_2.EntranceSample => (H₀ (e_of y, F y), encodePlane (e_of y))) :=
            hH₀_Q_m.prodMk (measurable_encodePlane.comp he_m)
          change ∀ᵐ p ∂((Q_ent.map (fun y => H₀ (e_of y, F y))) ⊗ₘ ν_ray), p ∈ GoodRel'
          rw [show (Q_ent.map (fun y => H₀ (e_of y, F y))) ⊗ₘ ν_ray = Q_ent.map (fun y => (H₀ (e_of y, F y), encodePlane (e_of y))) from hcomp.symm]
          refine (ae_map_iff hm_pair.aemeasurable hGoodRel'_m).2 ?_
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
        have hdec : decodePlane (encodePlane ((decodePlane c).absolute 0)) =
            decodePlane (encodePlane ((e_of y).absolute 0)) := congrArg decodePlane hce
        rwa [decodePlane_encode hc_cont, decodePlane_encode habs_cont] at hdec
      -- Define `Φ_bad : MarkedHistory × PlaneField → ℝ≥0∞` by averaging `B_lim.indicator 1` over `c ~ ν_ray h`!
      let Φ_bad : MarkedHistory × PlaneField → ℝ≥0∞ := fun p =>
        ∫⁻ c, B_lim.indicator (fun _ => (1 : ℝ≥0∞)) (c, p.2) ∂ν_ray p.1
      have hΦ_bad_m : Measurable Φ_bad := by
        let ker' : Kernel (MarkedHistory × PlaneField) PlaneCode := ν_ray.comap Prod.fst measurable_fst
        have harg_m : Measurable (fun q : (MarkedHistory × PlaneField) × PlaneCode =>
            B_lim.indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1.2)) :=
          (measurable_const.indicator hB_lim_m).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
        exact Measurable.lintegral_kernel_prod_right' (κ := ker') harg_m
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
        dsimp only [N29_2.selectedBankRead, N29_2.fixedBankRead]
        have heq_cut : cutExteriorField p r₁ 0 g = cutExteriorField p r₂ 0 g := by
          unfold cutExteriorField; rw [hinv, hch]
        let evalB (w v : ℝ) (T : Fld punctured) : ℝ :=
          let a := N29_2.code (N29_2.openingCodeIndex p.ρ w v)
          let o := PlaneTurn.before w v p.ρ (N29_2.target a) (N29_2.radius a) (N29_2.anchor a)
          pullAdd (hCap (2 * N29_2.radius a)) o.f (o.correction p.q p.b) T
            (bankTest (hCap (2 * N29_2.radius a)) (bumpIn (N29_2.unmarkedAnchorInterval (N29_2.radius a) (N29_2.anchor a))) n)
            - (if N29_2.anchor a < 0 then -lam p.q else lam p.q)
        have hstep : evalB (-r₁.U 0) (-r₁.V 0) (cutExteriorField p r₁ 0 g) =
            evalB (-r₂.U 0) (-r₂.V 0) (cutExteriorField p r₂ 0 g) := by
          rw [congrArg Neg.neg hU, congrArg Neg.neg hV, heq_cut]
        exact hstep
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
          · have h2 : g ∈ {g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
                ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)} := hiff.1 h1
            rw [indicator_of_mem h1, indicator_of_mem h2]
          · have h2 : g ∉ {g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
                ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)} := fun hm => h1 (hiff.2 hm)
            rw [indicator_of_notMem h1, indicator_of_notMem h2]
        rw [lintegral_congr_ae hae_c, lintegral_const, measure_univ, mul_one]
      -- Now restrict `J_full` to `A_supp := {h : MarkedHistory | ∫⁻ g, Φ_bad (h, g) ∂K₀ h = 0}`!
      let A_zero : Set MarkedHistory := {h : MarkedHistory | (∫⁻ g, Φ_bad (h, g) ∂K₀ h) = 0}
      have hA_zero_m : MeasurableSet A_zero :=
        (Measurable.lintegral_kernel_prod_right' hΦ_bad_m) (measurableSet_singleton 0)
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
        filter_upwards [compl_mem_ae_iff.2 h0] with g hg'
        exact indicator_of_notMem hg' _
      -- By `Given J_full H₀ Prod.snd K₀` (`hGK₀`), `∫⁻ x in H₀ ⁻¹' A_zero, Φ_bad (H₀ x, x.2) ∂J_full = 0`!
      have hJ_int0 : (∫⁻ x in H₀ ⁻¹' A_zero, Φ_bad (H₀ x, x.2) ∂J_full) = 0 := by
        have hJ_sf : SigmaFinite (J_full.map H₀) := by
          have hpos_r : ENNReal.ofReal p.r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
          have hAc0 : (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs ≪ J_full := fun A hA =>
            (mul_eq_zero.1 hA).resolve_left hpos_r
          have hτ0_0 := (recordStop_mono_ac (hAc0.map measurable_fst) hτ0).1
          have hFin₀ := sigmaFinite_markedObservation p hF_m hτ0_0
          have hObs : AEMeasurable H₀ ((Q_ent.prod (Measure.count : Measure ℤ)).map I_abs) :=
            hGK₀.1.mono_ac hAc0
          rw [show J_full = ENNReal.ofReal p.r • (Q_ent.prod (Measure.count : Measure ℤ)).map I_abs from rfl,
            Measure.map_smul _ hObs]
          let ν := ((Q_ent.prod (Measure.count : Measure ℤ)).map I_abs).map H₀
          haveI := hFin₀
          let s := ν.toFiniteSpanningSetsIn
          exact ⟨⟨⟨s.set, fun _ => Set.mem_univ _,
            fun n => by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (s.finite n),
            s.spanning⟩⟩⟩
        have hcomp_eq : ∀ (C : Set (MarkedHistory × PlaneField)), MeasurableSet C →
            J_full {x | (H₀ x, x.2) ∈ C} = ∫⁻ h, K₀ h (Prod.mk h ⁻¹' C) ∂(J_full.map H₀) := fun C hC => by
          let μ := J_full.map H₀
          letI : SigmaFinite μ := hJ_sf
          let s := μ.toFiniteSpanningSetsIn
          have hd_span : ∀ n : ℕ, J_full {x | (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C} =
              ∫⁻ h in disjointed s.set n, K₀ h (Prod.mk h ⁻¹' C) ∂μ := fun n => by
            let t := disjointed s.set n
            have ht_m : MeasurableSet t := MeasurableSet.disjointed (fun k => show MeasurableSet (s.set k) from s.set_mem k) n
            have ht_f : μ t < ∞ := (measure_mono (disjointed_subset s.set n)).trans_lt (s.finite n)
            let ν₁ : Measure (MarkedHistory × PlaneField) := (J_full.restrict (H₀ ⁻¹' t)).map (fun x => (H₀ x, x.2))
            let ν₂ : Measure (MarkedHistory × PlaneField) := (μ.restrict t) ⊗ₘ K₀
            haveI : IsFiniteMeasure (μ.restrict t) := ⟨by rw [Measure.restrict_apply_univ]; exact ht_f⟩
            haveI : IsFiniteMeasure ν₁ := ⟨by
              rw [Measure.map_apply_of_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable).restrict MeasurableSet.univ,
                preimage_univ, Measure.restrict_apply_univ, ← Measure.map_apply_of_aemeasurable hGK₀.1 ht_m]
              exact ht_f⟩
            have hν_eq : ν₁ = ν₂ := Measure.ext_prod fun {A B} hA hB => by
              rw [Measure.map_apply_of_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable).restrict (hA.prod hB),
                Measure.restrict_apply₀ (((hGK₀.1.prodMk measurable_snd.aemeasurable).nullMeasurableSet_preimage (hA.prod hB)).mono_ac Measure.restrict_le_self.absolutelyContinuous),
                Measure.compProd_apply_prod hA hB, Measure.restrict_restrict hA]
              have hpre : (fun x : PlaneRay × PlaneField => (H₀ x, x.2)) ⁻¹' (A ×ˢ B) ∩ H₀ ⁻¹' t =
                  {x | H₀ x ∈ A ∩ t ∧ x.2 ∈ B} := by ext x; simp [and_assoc, and_comm]
              rw [hpre, hGK₀.2.2.2.2 (A ∩ t) B (hA.inter ht_m) hB]
              symm; dsimp only [μ]
              rw [← lintegral_indicator (hA.inter ht_m) (fun h => K₀ h B),
                lintegral_map' ((Kernel.measurable_coe K₀ hB).indicator (hA.inter ht_m)).aemeasurable hGK₀.1,
                ← lintegral_indicator₀ (hGK₀.1.nullMeasurableSet_preimage (hA.inter ht_m))]
              refine lintegral_congr fun ω => ?_
              by_cases hω : H₀ ω ∈ A ∩ t
              · rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ H₀ ⁻¹' (A ∩ t) from hω)]
              · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ H₀ ⁻¹' (A ∩ t) from hω)]
            have h1 := congrArg (fun m : Measure _ => m C) hν_eq
            rw [Measure.map_apply_of_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable).restrict hC,
              Measure.restrict_apply₀ (((hGK₀.1.prodMk measurable_snd.aemeasurable).nullMeasurableSet_preimage hC).mono_ac Measure.restrict_le_self.absolutelyContinuous),
              Measure.compProd_apply hC] at h1
            convert h1 using 2; ext x; dsimp only [H₀, t]; simp [and_comm]
          have hdisj_l : Pairwise (Function.onFun Disjoint fun n : ℕ => {x : PlaneRay × PlaneField | (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C}) :=
            fun m n hmn => Set.disjoint_left.2 fun x (hx1 : (H₀ x, x.2) ∈ (disjointed s.set m ×ˢ univ) ∩ C)
              (hx2 : (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C) =>
              Set.disjoint_left.1 (disjoint_disjointed s.set hmn) hx1.1.1 hx2.1.1
          have hun_l : (⋃ n : ℕ, {x : PlaneRay × PlaneField | (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C}) =
              {x | (H₀ x, x.2) ∈ C} := by
            ext x; simp only [mem_iUnion, mem_setOf_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
            refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
            have hm : H₀ x ∈ ⋃ n, disjointed s.set n := by rw [iUnion_disjointed, s.spanning]; trivial
            obtain ⟨n, hn⟩ := mem_iUnion.1 hm; exact ⟨n, hn, h⟩
          have hnm_l : ∀ n : ℕ, NullMeasurableSet {x : PlaneRay × PlaneField | (H₀ x, x.2) ∈ (disjointed s.set n ×ˢ univ) ∩ C} J_full :=
            fun n => (hGK₀.1.prodMk measurable_snd.aemeasurable).nullMeasurableSet_preimage
              (((MeasurableSet.disjointed (fun k => show MeasurableSet (s.set k) from s.set_mem k) n).prod MeasurableSet.univ).inter hC)
          rw [← hun_l, measure_iUnion₀ (fun m n hmn => (hdisj_l hmn).aedisjoint) hnm_l]
          simp_rw [hd_span]
          rw [← lintegral_iUnion (fun n => MeasurableSet.disjointed (fun k => show MeasurableSet (s.set k) from s.set_mem k) n) (disjoint_disjointed s.set),
            iUnion_disjointed, s.spanning, Measure.restrict_univ]
        have hdis_all : ∀ (ψ : MarkedHistory × PlaneField → ℝ≥0∞), Measurable ψ →
            (∫⁻ x, ψ (H₀ x, x.2) ∂J_full) = ∫⁻ h, (∫⁻ g, ψ (h, g) ∂K₀ h) ∂(J_full.map H₀) := fun ψ hψ => by
          refine Measurable.ennreal_induction (motive := fun ψ =>
              (∫⁻ x, ψ (H₀ x, x.2) ∂J_full) = ∫⁻ h, (∫⁻ g, ψ (h, g) ∂K₀ h) ∂(J_full.map H₀)) ?_ ?_ ?_ hψ
          · intro c C hC
            have h1 : (fun x : PlaneRay × PlaneField => C.indicator (fun _ => c) (H₀ x, x.2)) =
                {x | (H₀ x, x.2) ∈ C}.indicator (fun _ => c) := by funext x; by_cases hx : (H₀ x, x.2) ∈ C <;> simp [hx]
            have h2 : ∀ h : MarkedHistory, (∫⁻ g, C.indicator (fun _ => c) (h, g) ∂K₀ h) = c * K₀ h (Prod.mk h ⁻¹' C) := fun h => by
              have : (fun g => C.indicator (fun _ => c) (h, g)) = (Prod.mk h ⁻¹' C).indicator (fun _ => c) := by
                funext g; by_cases hg : (h, g) ∈ C <;> simp [hg]
              rw [this, lintegral_indicator_const (measurable_prodMk_left hC)]
            rw [h1, show (∫⁻ x, {x | (H₀ x, x.2) ∈ C}.indicator (fun _ => c) x ∂J_full) = c * J_full {x | (H₀ x, x.2) ∈ C} from
              lintegral_indicator_const₀ ((hGK₀.1.prodMk measurable_snd.aemeasurable).nullMeasurableSet_preimage hC) c]
            simp_rw [h2]
            rw [lintegral_const_mul c (Kernel.measurable_kernel_prodMk_left hC), hcomp_eq C hC]
          · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
            rw [show (∫⁻ x, (f₁ + f₂) (H₀ x, x.2) ∂J_full) = ∫⁻ x, f₁ (H₀ x, x.2) + f₂ (H₀ x, x.2) ∂J_full from rfl,
              lintegral_add_left' (f := fun x => f₁ (H₀ x, x.2)) (hf₁.comp_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable)), ih₁, ih₂,
              ← lintegral_add_left (Measurable.lintegral_kernel_prod_right' hf₁)]
            refine lintegral_congr fun h => (lintegral_add_left (hf₁.comp measurable_prodMk_left) _).symm
          · intro fn hfn hmono ih
            rw [show (∫⁻ x, (fun q => ⨆ n, fn n q) (H₀ x, x.2) ∂J_full) = ∫⁻ x, ⨆ n, fn n (H₀ x, x.2) ∂J_full from rfl,
              lintegral_iSup' (f := fun n x => fn n (H₀ x, x.2))
                (fun n => (hfn n).comp_aemeasurable (hGK₀.1.prodMk measurable_snd.aemeasurable))
                (ae_of_all _ fun _ _ _ hmn => hmono hmn _)]
            have hih : (⨆ n, ∫⁻ x, fn n (H₀ x, x.2) ∂J_full) = ⨆ n, ∫⁻ h, (∫⁻ g, fn n (h, g) ∂K₀ h) ∂(J_full.map H₀) :=
              iSup_congr ih
            rw [hih, ← lintegral_iSup (fun n => Measurable.lintegral_kernel_prod_right' (hfn n))
              (fun _ _ hmn h => lintegral_mono fun g => hmono hmn (h, g))]
            refine lintegral_congr fun h => (lintegral_iSup (fun n => (hfn n).comp measurable_prodMk_left)
              (fun _ _ hmn g => hmono hmn (h, g))).symm
        rw [← lintegral_indicator₀ (hGK₀.1.nullMeasurableSet_preimage hA_zero_m)]
        have heq_f : (H₀ ⁻¹' A_zero).indicator (fun x : PlaneRay × PlaneField => Φ_bad (H₀ x, x.2)) =
            fun x => ((A_zero ×ˢ (univ : Set PlaneField)).indicator Φ_bad) (H₀ x, x.2) := by
          funext x; by_cases hx : H₀ x ∈ A_zero
          · exact (indicator_of_mem (show x ∈ H₀ ⁻¹' A_zero from hx) _).trans
              (indicator_of_mem (show (H₀ x, x.2) ∈ A_zero ×ˢ univ from ⟨hx, trivial⟩) _).symm
          · exact (indicator_of_notMem (show x ∉ H₀ ⁻¹' A_zero from hx) _).trans
              (indicator_of_notMem (show (H₀ x, x.2) ∉ A_zero ×ˢ univ from fun hm => hx hm.1) _).symm
        rw [heq_f, hdis_all _ (hΦ_bad_m.indicator (hA_zero_m.prod MeasurableSet.univ))]
        have hzero_integrand : ∀ h : MarkedHistory,
            (∫⁻ g, (A_zero ×ˢ (univ : Set PlaneField)).indicator Φ_bad (h, g) ∂K₀ h) = 0 := fun h => by
          by_cases hh' : h ∈ A_zero
          · simp only [indicator_of_mem (mk_mem_prod hh' (mem_univ _))]; exact hh'
          · simp only [indicator_of_notMem (fun (hmem : (h, _) ∈ A_zero ×ˢ (univ : Set PlaneField)) => hh' hmem.1), lintegral_zero]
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
          exact indicator_of_mem (show F y ∈ {g' : PlaneField | p.r / 2 ≤ |limUnder atTop (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g'))| ∧
            ∃ L : ℝ, Tendsto (fun n => N29_2.selectedBankRead p n (⟨e_of y, hg⟩, g')) atTop (𝓝 L)} from
            ⟨by rwa [hlim_j.limUnder_eq], (j : ℝ) * p.r, hlim_j⟩) _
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
    have hcan_S : ∀ᵐ x ∂S_cnt, ∀ t, (R_abs x).canonicalTo t := by
      have hCan' : ∀ᵐ z ∂(S_cnt.map I_abs), ∀ t, z.1.canonicalTo t := by rwa [hJ_full_eq]
      exact ae_of_ae_map hI_m.aemeasurable hCan'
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
        let ν := ((Q_ent.prod (Measure.count : Measure ℤ)).map I_abs).map (markedObservation τ)
        haveI := hFin₀
        let s := ν.toFiniteSpanningSetsIn
        exact ⟨⟨⟨s.set, fun _ => Set.mem_univ _,
          fun n => by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (s.finite n),
          s.spanning⟩⟩⟩
      refine ⟨?_, K, hK, M, hM, hPull, ?_, ?_⟩
      · change SigmaFinite (S_cnt.map (markedObservation τ ∘ I_abs))
        rw [← AEMeasurable.map_map_of_aemeasurable hLaw'.1 hI_m.aemeasurable, hJ_full_eq]
        exact hFin'
      · intro φ
        have hCh' : ∀ᵐ x ∂(S_cnt.map I_abs), (K (markedObservation τ x)).map (fun g => g φ) =
            gaussianReal (M (markedObservation τ x) φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal := by
          rw [hJ_full_eq]; exact hChar φ
        exact ae_of_ae_map hI_m.aemeasurable hCh'
      · have hRp' : ∀ᵐ x ∂(S_cnt.map I_abs), x.1.hasBanks p (τ x.1) ∧
            Represents (M (markedObservation τ x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
          rw [hJ_full_eq]; exact hRep
        exact ae_of_ae_map hI_m.aemeasurable hRp'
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
        haveI : SigmaFinite S_cnt := by
          let ν := Q_ent.prod (Measure.count : Measure ℤ)
          let s := ν.toFiniteSpanningSetsIn
          exact ⟨⟨⟨s.set, fun _ => Set.mem_univ _,
            fun n => by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (s.finite n),
            s.spanning⟩⟩⟩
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
        (stopped_trace_subset_closure hW_exit.1 hstop hadm le_rfl).trans subset_union_left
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
        have hne_prod : (P₀.prod (volume : Measure ℝ)) univ ≠ 0 := by
          rw [← univ_prod_univ, Measure.prod_prod, Real.volume_univ, measure_univ]; simp
        exact hne_prod (by
          have := congrArg (fun μ : Measure PlaneField => μ univ) h1.symm
          rw [Measure.map_apply (measurable_model 1 hh_norm.1.measurable) MeasurableSet.univ] at this
          simpa using this)
      have hae_glue : ∀ᵐ z ∂J_exit, Given ((P₀.prod volume).map (model 1 h_norm)) (restrictDist G.A) id (G.planeGlue Lw) := by
        filter_upwards [hExit_law.2.1, ae_all_iff.2 fun cj => hChar_ex (comb ⊤ cj), hRep_ex] with z ⟨hstop, hadm, _⟩ hch ⟨hbanks, hrep⟩
        exact (hPlaneGlue hadm ((stopped_trace_subset_closure hW_exit.1 hstop hadm le_rfl).trans subset_union_left) hbanks hrep hch).1
      have hex : ∃ z : PlaneRay × PlaneField, Given ((P₀.prod volume).map (model 1 h_norm)) (restrictDist G.A) id (G.planeGlue Lw) := by
        by_contra hnot; push_neg at hnot
        have h0 : J_exit univ = 0 :=
          measure_mono_null (fun z _ => hnot z) (mem_ae_iff.1 hae_glue)
        exact hne_J (Measure.measure_univ_eq_zero.1 h0)
      exact hex.choose_spec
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
      obtain ⟨P_tr, hPs, hPe, _, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := ⊤)
        (differentiableOn_id.add (differentiableOn_const z₀))
        (fun _ _ _ _ h => add_right_cancel h) (fun _ _ => trivial) (continuousOn_const (c := c))
      rw [show (pullAdd ⊤ (fun w => w + z₀) (fun _ => c) (shift T ((K_O T : ℝ) * p.r))) φ_O =
        (shift T ((K_O T : ℝ) * p.r)) (P_tr φ_O) + ∫ z, c * φ_O z from hPe _ φ_O]
      have hP_eq : P_tr φ_O = testIncl O ⊤ φ₀ := by
        ext u
        have h1 := hPj φ_O (u - z₀) (trivial : u - z₀ ∈ points (⊤ : Window))
        rw [show deriv (id + fun _ : ℂ => z₀) (u - z₀) = 1 from by simp [Pi.add_def]] at h1
        simp only [Pi.add_apply, id_eq, sub_add_cancel, norm_one, one_pow, mul_one] at h1
        rw [h1, coe_testIncl le_top]
        change φ₀ (u - z₀ + z₀) = φ₀ u
        rw [sub_add_cancel]
      rw [hP_eq, N25_2Pin.shift_apply]
      have hmass_incl : mass (testIncl O ⊤ φ₀) = 1 := by
        unfold mass; rw [coe_testIncl le_top]; exact hφ₀_mass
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
      have hrep_m : Measurable (fun q : WPField p.r => q.rep) := N21_2.measurable_rep hr
      exact measurable_distOn_iff.2 fun φ => by
        simp_rw [Φ_FD, N25_2Pin.shift_apply]
        exact ((measurable_distOn_apply φ).comp hrep_m).add
          ((((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (hk_FD_m.comp hrep_m)).mul_const p.r).mul_const _)
    have hFD_unique : ∀ (T : PlaneField) (k : ℤ),
        shift T ((k : ℝ) * p.r) φ_O ∈ Ico c (c + p.r) ↔ k = k_FD T := fun T k => by
      rw [N25_2Pin.shift_apply, show mass φ_O = 1 from hφ_O_mass, mul_one]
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
      have hred : reduceField p.r (reduceField p.r T).rep = reduceField p.r T :=
        (N25_2Pin.rep_spec (V := ⊤) Set.univ_nonempty hr (reduceField p.r T)).1
      obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hred
      have hm_eq : m = k_FD (reduceField p.r T).rep := (hFD_unique _ m).1 (hm ▸ hT)
      dsimp only [Φ_FD]; rw [← hm_eq, ← hm]
    -- Show `J_exit.restrict {z | restrictDist G.A z.2 ∈ S_FD} = ENNReal.ofReal p.r • P.map (E_W, H_O ∘ h')`!
    -- Both sides equal `ENNReal.ofReal p.r • (entrance p).map Ψ_ent` where `Ψ_ent (e, q) = ((e.addIndex (J_sel (e, Φ_FD q))).exitRay W, Φ_FD q)`!
    obtain ⟨J_sel, hJ_sel_m, hJ_sel_eq⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
    have hent_gen : ∀ᵐ q ∂entrance p, q.1.generated ∧ q.1 ∈ N20_0.planeCont := by
      have hX_ent : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
        ae_of_ae_map measurable_fst.aemeasurable
          (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono fun _ h => h.2.1)
      filter_upwards [(N24_5.isEntrance hp).2.2.1, hX_ent] with q hq hXq
      have hgen : q.1.generated := fun t => (hq.2 t).1
      exact ⟨hgen, ⟨N24_5.continuous_U_of_generated hgen, N24_5.continuous_η_of_generated hgen⟩, hXq⟩
    obtain ⟨G_ent, hG_ent_m, hG_ent_ae, hG_ent_spec⟩ := OnGood.exists_good hent_gen
    let Ψ_ent (q : PlanePair p) : PlaneRay × PlaneField :=
      if h : q ∈ G_ent then
        let j := J_sel (⟨q.1, (hG_ent_spec q h).1⟩, Φ_FD q.2)
        ((q.1.addIndex j).exitRay W, Φ_FD q.2)
      else (default, 0)
    have hΨ_ent_m : Measurable Ψ_ent := by
      let jSub : G_ent → ℤ := fun q => J_sel (⟨q.1.1, (hG_ent_spec q.1 q.2).1⟩, Φ_FD q.1.2)
      have hjSub_m : Measurable jSub :=
        hJ_sel_m.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
          (hΦ_FD_m.comp (measurable_snd.comp measurable_subtype_coe)))
      have hadd_m : Measurable (fun q : G_ent => q.1.1.addIndex (jSub q)) := by
        have heq_l : (fun q : G_ent => q.1.1.addIndex (jSub q)) = fun q : G_ent => liftRay q.1.1 (jSub q) := rfl
        rw [heq_l]
        exact measurable_liftRay (measurable_fst.comp measurable_subtype_coe) (fun q => (hG_ent_spec q.1 q.2).2) hjSub_m
      have hex_m : Measurable (fun q : G_ent => (q.1.1.addIndex (jSub q)).exitRay W) := by
        have h1 : Measurable (fun q : G_ent => (planeContinuous (q.1.1.addIndex (jSub q))).exitRay W) :=
          (measurable_exitRay_version W).comp hadd_m
        have hcont_add : ∀ q : G_ent, q.1.1.addIndex (jSub q) ∈ N20_0.planeCont := fun q =>
          liftRay_cont (hG_ent_spec q.1 q.2).2 _
        have heq : (fun q : G_ent => (q.1.1.addIndex (jSub q)).exitRay W) =
            fun q : G_ent => (planeContinuous (q.1.1.addIndex (jSub q))).exitRay W :=
          funext fun q => congrArg (fun r : PlaneRay => r.exitRay W) (by unfold N20_0.planeContinuous; rw [if_pos (hcont_add q)] : N20_0.planeContinuous (q.1.1.addIndex (jSub q)) = q.1.1.addIndex (jSub q)).symm
        exact heq ▸ h1
      exact (hex_m.prodMk (hΦ_FD_m.comp (measurable_snd.comp measurable_subtype_coe))).dite measurable_const hG_ent_m
    -- Part 5a: `J_exit.restrict {z | restrictDist G.A z.2 ∈ S_FD} = ENNReal.ofReal p.r • (entrance p).map Ψ_ent`!
    have hJ_FD_eq : J_exit.restrict {z : PlaneRay × PlaneField | restrictDist G.A z.2 ∈ S_FD} =
        ENNReal.ofReal p.r • (entrance p).map Ψ_ent := by
      have hS_set : MeasurableSet {z : PlaneRay × PlaneField | restrictDist G.A z.2 ∈ S_FD} :=
        ((measurable_restrictDist G.A).comp measurable_snd) hS_FD_m
      have hMap_ex : AEMeasurable (fun x => ((R_abs x).exitRay W, G_abs x)) S_cnt :=
        (aemeasurable_exitRay hR_m hc_S W).prodMk hG_m.aemeasurable
      refine Measure.ext fun B hB => ?_
      rw [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable hMap_ex (hB.inter hS_set)]
      have hRHS_eq : (ENNReal.ofReal p.r • Measure.map Ψ_ent (entrance p)) B =
          ENNReal.ofReal p.r * Q_ent (entranceJoin p ⁻¹' (Ψ_ent ⁻¹' B)) := by
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hΨ_ent_m hB, ← hJoin,
          Measure.map_apply (measurable_entranceJoin p) (hΨ_ent_m hB)]
      rw [hRHS_eq, Measure.smul_apply, smul_eq_mul]
      -- Evaluate `S_cnt` on `preimage (B ∩ S_FD)`: for each `y`, ONLY `k = k_FD (F y)` hits `S_FD`!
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
          have hEx_m : Measurable (fun x => (R_abs x).exitRay W) := by
            have heq_f : (fun x => (R_abs x).exitRay W) = (fun e => (N20_0.planeContinuous e).exitRay W) ∘ R_abs :=
              funext fun x => congrArg (fun r => r.exitRay W) (by unfold N20_0.planeContinuous; rw [if_pos (hR_all x)] : N20_0.planeContinuous (R_abs x) = R_abs x).symm
            rw [heq_f]; exact (measurable_exitRay_version W).comp hR_m
          exact (hEx_m.prodMk hG_m) (hB.inter hS_set)))]
      have hsec (y : N21_2.EntranceSample) :
          (Measure.count : Measure ℤ) {k : ℤ | k = k_FD (F y) ∧
            (((entranceJoin p y).1.addIndex (k_FD (F y))).exitRay W, shift (F y) ((k_FD (F y) : ℝ) * p.r)) ∈ B} =
          ({y' | (((entranceJoin p y').1.addIndex (k_FD (F y'))).exitRay W,
              shift (F y') ((k_FD (F y') : ℝ) * p.r)) ∈ B}).indicator (fun _ => (1 : ℝ≥0∞)) y := by
        by_cases hyB : (((entranceJoin p y).1.addIndex (k_FD (F y))).exitRay W,
            shift (F y) ((k_FD (F y) : ℝ) * p.r)) ∈ B
        · rw [indicator_of_mem (show y ∈ {y' | (((entranceJoin p y').1.addIndex (k_FD (F y'))).exitRay W,
              shift (F y') ((k_FD (F y') : ℝ) * p.r)) ∈ B} from hyB)]
          have hset : {k : ℤ | k = k_FD (F y) ∧ (((entranceJoin p y).1.addIndex (k_FD (F y))).exitRay W,
              shift (F y) ((k_FD (F y) : ℝ) * p.r)) ∈ B} = {k_FD (F y)} := by ext k; simp [hyB]
          rw [hset]; simp
        · rw [indicator_of_notMem (show y ∉ {y' | (((entranceJoin p y').1.addIndex (k_FD (F y'))).exitRay W,
              shift (F y') ((k_FD (F y') : ℝ) * p.r)) ∈ B} from hyB)]
          have hset : {k : ℤ | k = k_FD (F y) ∧ (((entranceJoin p y).1.addIndex (k_FD (F y))).exitRay W,
              shift (F y) ((k_FD (F y) : ℝ) * p.r)) ∈ B} = ∅ := by ext k; simp [hyB]
          rw [hset]; simp
      change ∫⁻ y, (Measure.count : Measure ℤ) {k : ℤ | k = k_FD (F y) ∧
          (((entranceJoin p y).1.addIndex (k_FD (F y))).exitRay W, shift (F y) ((k_FD (F y) : ℝ) * p.r)) ∈ B} ∂Q_ent = _
      rw [lintegral_congr hsec]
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
        · rw [indicator_of_mem (show y ∈ {y' | (((entranceJoin p y').1.addIndex (k_FD (F y'))).exitRay W,
              shift (F y') ((k_FD (F y') : ℝ) * p.r)) ∈ B} from hiff.2 h1), indicator_of_mem h1]
        · rw [indicator_of_notMem (show y ∉ {y' | (((entranceJoin p y').1.addIndex (k_FD (F y'))).exitRay W,
              shift (F y') ((k_FD (F y') : ℝ) * p.r)) ∈ B} from fun h2 => h1 (hiff.1 h2)), indicator_of_notMem h1]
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
          obtain ⟨P_tr, _, hPe, hPi, _⟩ := N4_6FieldCompose.pullAdd_rule (U := ⊤)
            (differentiableOn_id.add (differentiableOn_const z₀))
            (fun _ _ _ _ h => add_right_cancel h) (fun _ _ => trivial) (continuousOn_const (c := c))
          refine N25_2Pin.fld_ext fun φ => ?_
          rw [N25_2Pin.shift_apply, show (pullAdd ⊤ (fun w => w + z₀) (fun _ => c) (shift (h' x) ((K_O (h' x) : ℝ) * p.r))) φ =
            (shift (h' x) ((K_O (h' x) : ℝ) * p.r)) (P_tr φ) + ∫ z, c * φ z from hPe _ φ,
            show (pullAdd ⊤ (fun w => w + z₀) (fun _ => c) (h' x)) φ = (h' x) (P_tr φ) + ∫ z, c * φ z from hPe _ φ,
            N25_2Pin.shift_apply]
          have hmass : mass (P_tr φ) = mass φ := by
            unfold mass; simpa using hPi (fun _ => (1 : ℝ)) φ
          rw [hmass]; ring
        have hred_HO : reduceField p.r (H_O (h' x)) = reduceField p.r (H_raw x) := by
          rw [hHO_shift]; exact (Quot.sound ⟨K_O (h' x), rfl⟩).symm
        have hΦ_eq : Φ_FD (reduceField p.r (H_raw x)) = H_O (h' x) := by
          rw [← hred_HO]; exact hΦ_FD_of_mem _ (hHO_in_FD (h' x))
        have hf := (N24_5Ray.atTip_of_generated (hG_ent_spec _ hxG).1 0).1
        have hal' : ((e_P x).addIndex i).aligned p (H_raw x) := by simpa [H_raw, hhx] using hal
        have hal_shift : ((e_P x).addIndex (i + K_O (h' x))).aligned p (Φ_FD (reduceField p.r (H_raw x))) := by
          rw [hΦ_eq, hHO_shift]; exact aligned_add_int hf hal' (K_O (h' x))
        have hj_eq : J_sel (⟨e_P x, (hG_ent_spec _ hxG).1⟩, Φ_FD (reduceField p.r (H_raw x))) = i + K_O (h' x) :=
          hJ_sel_eq _ (i + K_O (h' x)) hal_shift
        -- And `Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x))) = ((e_P x).addIndex (i + K_O (h' x))).exitRay W`!
        have hstop_eq : Ray.stop ⊤ W (Ray.addIndex (γ x) (K_O (h' x))) =
            ((e_P x).addIndex (i + K_O (h' x))).exitRay W := by
          have hExhTop : Exhausts ⊤ (exhauster ⊤) :=
            Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) isConnected_univ (Set.mem_univ 0))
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
            have het : ((e_P x).addIndex i).exitTime (exhauster ⊤ j₀) = ((e_P x).addIndex (i + K_O (h' x))).exitTime (exhauster ⊤ j₀) := rfl
            cases h_e : e_P x with | mk U X η =>
            simp only [PlaneRay.exitRay, PlaneRay.absolute, PlaneRay.addIndex, h_e] at het ⊢
            rw [het]; congr 1; funext s; dsimp only [Function.comp_apply]; push_cast; ring
          rw [hcomm]
          have hcont_r := liftRay_cont (hG_ent_spec _ hxG).2 (i + K_O (h' x))
          have hlim_r : Tendsto ((e_P x).addIndex (i + K_O (h' x))).η atBot (𝓝 0) :=
            ((hG_ent_spec _ hxG).1 0).1
          have hhit_j₀ : ∃ t, ((e_P x).addIndex (i + K_O (h' x))).η t ∉ points (exhauster ⊤ j₀) := by
            have := generated_has_exit (hG_ent_spec _ hxG).1 (hExhTop.1 j₀).1.1 ((hExhTop.1 j₀).1.2.2.1.isBounded.subset subset_closure)
            exact this
          obtain ⟨hTj₀, hst_j₀⟩ := exitRay_stopped_of_hit (hExhTop.1 j₀).1.1 hcont_r.1.2 hlim_r hhit_j₀
          have hW_sub : points W ⊆ points (exhauster ⊤ j₀) := subset_closure.trans hj₀.2
          have hle_j₀ : ((e_P x).addIndex (i + K_O (h' x))).exitTime W ≤ ((e_P x).addIndex (i + K_O (h' x))).exitTime (exhauster ⊤ j₀) := by
            have hbdd : BddBelow {s | ((e_P x).addIndex (i + K_O (h' x))).η s ∉ points W} := by
              obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 (hlim_r.eventually (W.isOpen.mem_nhds hW_exit.1))
              exact ⟨a, fun s hs => by by_contra hlt; push_neg at hlt; exact hs (ha s hlt.le)⟩
            exact le_csInf hhit_j₀ fun s hs => csInf_le hbdd (fun h => hs (hW_sub h))
          have hhitW : ∃ t, ((e_P x).addIndex (i + K_O (h' x))).η t ∉ points W := by
            obtain ⟨t, ht⟩ := hhit_j₀; exact ⟨t, fun h => ht (hW_sub h)⟩
          obtain ⟨hTW, hstW⟩ := exitRay_stopped_of_hit hW_exit.1 hcont_r.1.2 hlim_r hhitW
          have hT_eq : (((e_P x).addIndex (i + K_O (h' x))).exitRay (exhauster ⊤ j₀)).exitTime W =
              ((e_P x).addIndex (i + K_O (h' x))).exitTime W :=
            exitTime_absolute_of_first hle_j₀
              (by have h := hstW.1; rw [hTW] at h; dsimp only [PlaneRay.exitRay, PlaneRay.absolute, Function.comp_apply] at h; rwa [min_self] at h)
              (fun u hu => by
                have h := hstW.2.1 u (by rwa [hTW])
                dsimp only [PlaneRay.exitRay, PlaneRay.absolute, Function.comp_apply] at h
                have hm : min ((liftRay (e_P x) (i + K_O (h' x))).exitTime W) u = u := min_eq_right hu.le
                rwa [hm] at h)
          change (((e_P x).addIndex (i + K_O (h' x))).exitRay (exhauster ⊤ j₀)).absolute
              ((((e_P x).addIndex (i + K_O (h' x))).exitRay (exhauster ⊤ j₀)).exitTime W) = _
          rw [hT_eq, PlaneRay.exitRay, PlaneRay.exitRay, absolute_absolute, min_eq_right hle_j₀]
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
        obtain ⟨P_tr, _, hPe, hPi, _⟩ := N4_6FieldCompose.pullAdd_rule (U := ⊤)
          (differentiableOn_id.add (differentiableOn_const z₀))
          (fun _ _ _ _ h => add_right_cancel h) (fun _ _ => trivial) (continuousOn_const (c := c))
        refine N25_2Pin.fld_ext fun φ => ?_
        rw [N25_2Pin.shift_apply, show (pullAdd ⊤ (fun w => w + z₀) (fun _ => c) (shift (h' x) ((K_O (h' x) : ℝ) * p.r))) φ =
          (shift (h' x) ((K_O (h' x) : ℝ) * p.r)) (P_tr φ) + ∫ z, c * φ z from hPe _ φ,
          show (pullAdd ⊤ (fun w => w + z₀) (fun _ => c) (h' x)) φ = (h' x) (P_tr φ) + ∫ z, c * φ z from hPe _ φ,
          N25_2Pin.shift_apply]
        have hmass : mass (P_tr φ) = mass φ := by unfold mass; simpa using hPi (fun _ => (1 : ℝ)) φ
        rw [hmass]; ring
      have hred_HO : reduceField p.r (H_O (h' x)) = reduceField p.r (H_raw x) := by
        rw [hHO_shift]; exact (Quot.sound ⟨K_O (h' x), rfl⟩).symm
      have hΦ_eq : Φ_FD (reduceField p.r (H_raw x)) = H_O (h' x) := by
        rw [← hred_HO]; exact hΦ_FD_of_mem _ (hHO_in_FD (h' x))
      have hf := (N24_5Ray.atTip_of_generated (hG_ent_spec _ hxG).1 0).1
      have hal' : ((e_P x).addIndex i).aligned p (H_raw x) := by simpa [H_raw, hhx] using hal
      have hj_eq : J_sel (⟨e_P x, (hG_ent_spec _ hxG).1⟩, Φ_FD (reduceField p.r (H_raw x))) = i + K_O (h' x) :=
        hJ_sel_eq _ (i + K_O (h' x)) (by rw [hΦ_eq, hHO_shift]; exact aligned_add_int hf hal' (K_O (h' x)))
      have hstop_eq : E_W x = ((e_P x).addIndex (i + K_O (h' x))).exitRay W := by
        have hExhTop : Exhausts ⊤ (exhauster ⊤) :=
          Classical.epsilon_spec (N22_1.exists_exhausts (U := ⊤) isConnected_univ (Set.mem_univ 0))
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
          have het : ((e_P x).addIndex i).exitTime (exhauster ⊤ j₀) = ((e_P x).addIndex (i + K_O (h' x))).exitTime (exhauster ⊤ j₀) := rfl
          cases h_e : e_P x with | mk U X η =>
          simp only [PlaneRay.exitRay, PlaneRay.absolute, PlaneRay.addIndex, h_e] at het ⊢
          rw [het]; congr 1; funext s; dsimp only [Function.comp_apply]; push_cast; ring
        change ((((e_P x).addIndex i).exitRay (exhauster ⊤ j₀)).addIndex (K_O (h' x))).exitRay W = _
        rw [hcomm]
        have hcont_r := liftRay_cont (hG_ent_spec _ hxG).2 (i + K_O (h' x))
        have hlim_r : Tendsto ((e_P x).addIndex (i + K_O (h' x))).η atBot (𝓝 0) := ((hG_ent_spec _ hxG).1 0).1
        have hhit_j₀ : ∃ t, ((e_P x).addIndex (i + K_O (h' x))).η t ∉ points (exhauster ⊤ j₀) := by
          have := generated_has_exit (hG_ent_spec _ hxG).1 (hExhTop.1 j₀).1.1 ((hExhTop.1 j₀).1.2.2.1.isBounded.subset subset_closure)
          exact this
        obtain ⟨hTj₀, hst_j₀⟩ := exitRay_stopped_of_hit (hExhTop.1 j₀).1.1 hcont_r.1.2 hlim_r hhit_j₀
        have hW_sub : points W ⊆ points (exhauster ⊤ j₀) := subset_closure.trans hj₀.2
        have hle_j₀ : ((e_P x).addIndex (i + K_O (h' x))).exitTime W ≤ ((e_P x).addIndex (i + K_O (h' x))).exitTime (exhauster ⊤ j₀) := by
          have hbdd : BddBelow {s | ((e_P x).addIndex (i + K_O (h' x))).η s ∉ points W} := by
            obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 (hlim_r.eventually (W.isOpen.mem_nhds hW_exit.1))
            exact ⟨a, fun s hs => by by_contra hlt; push_neg at hlt; exact hs (ha s hlt.le)⟩
          exact le_csInf hhit_j₀ fun s hs => csInf_le hbdd (fun h => hs (hW_sub h))
        have hhitW : ∃ t, ((e_P x).addIndex (i + K_O (h' x))).η t ∉ points W := by
          obtain ⟨t, ht⟩ := hhit_j₀; exact ⟨t, fun h => ht (hW_sub h)⟩
        obtain ⟨hTW, hstW⟩ := exitRay_stopped_of_hit hW_exit.1 hcont_r.1.2 hlim_r hhitW
        have hT_eq : (((e_P x).addIndex (i + K_O (h' x))).exitRay (exhauster ⊤ j₀)).exitTime W =
            ((e_P x).addIndex (i + K_O (h' x))).exitTime W :=
          exitTime_absolute_of_first hle_j₀
            (by have h := hstW.1; rw [hTW] at h; dsimp only [PlaneRay.exitRay, PlaneRay.absolute, Function.comp_apply] at h; rwa [min_self] at h)
            (fun u hu => by
              have h := hstW.2.1 u (by rwa [hTW])
              dsimp only [PlaneRay.exitRay, PlaneRay.absolute, Function.comp_apply] at h
              have hm : min ((liftRay (e_P x) (i + K_O (h' x))).exitTime W) u = u := min_eq_right hu.le
              rwa [hm] at h)
        change (((e_P x).addIndex (i + K_O (h' x))).exitRay (exhauster ⊤ j₀)).absolute
            ((((e_P x).addIndex (i + K_O (h' x))).exitRay (exhauster ⊤ j₀)).exitTime W) = _
        rw [hT_eq, PlaneRay.exitRay, PlaneRay.exitRay, absolute_absolute, min_eq_right hle_j₀]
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
        exact hstop.2.2
      have hJ_eq_smul : J_exit.restrict {z : PlaneRay × PlaneField | restrictDist G.A z.2 ∈ S_FD} =
          ENNReal.ofReal p.r • P.map (fun x => (E_W x, H_O (h' x))) :=
        hJ_FD_eq.trans (by rw [hP_ent_eq])
      have hCI_app := hCI_FD (f ∘ Prod.snd) g (hf.comp measurable_snd) hg
      have hcongr1 : (fun z : PlaneRay × PlaneField => (f ∘ Prod.snd) (markedObservation (fun e => e.exitTime W) z) * g z.2) =ᵐ[J_exit.restrict {z | restrictDist G.A z.2 ∈ S_FD}]
          fun z => f z.1 * g z.2 :=
        ae_restrict_of_ae (hobs_snd.mono fun z hz => congrArg (fun u => f u * g z.2) hz)
      have hcongr2 : (fun z : PlaneRay × PlaneField => (f ∘ Prod.snd) (markedObservation (fun e => e.exitTime W) z) * ∫⁻ T, g T ∂G.planeGlue Lw (restrictDist G.A z.2)) =ᵐ[J_exit.restrict {z | restrictDist G.A z.2 ∈ S_FD}]
          fun z => f z.1 * ∫⁻ T, g T ∂G.planeGlue Lw (restrictDist G.A z.2) :=
        ae_restrict_of_ae (hobs_snd.mono fun z hz => congrArg (fun u => f u * ∫⁻ T, g T ∂G.planeGlue Lw (restrictDist G.A z.2)) hz)
      rw [lintegral_congr_ae hcongr1, lintegral_congr_ae hcongr2, hJ_eq_smul,
        lintegral_smul_measure, lintegral_smul_measure,
        lintegral_map' (f := fun a : PlaneRay × PlaneField => f a.1 * g a.2)
          ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aemeasurable hEW_HO_m,
        lintegral_map' (f := fun a : PlaneRay × PlaneField => f a.1 * ∫⁻ T, g T ∂G.planeGlue Lw (restrictDist G.A a.2))
          ((hf.comp measurable_fst).mul
            ((Measurable.lintegral_kernel_prod_right' (hg.comp measurable_snd)).comp
              ((measurable_restrictDist G.A).comp measurable_snd))).aemeasurable hEW_HO_m] at hCI_app
      exact (ENNReal.mul_right_inj hpos_r hnt_r).1 hCI_app
    -- Recover `h' x = back (H_O (h' x))` a.s. where `back T := (Gauge.turns p.r).pin (moveField ⊤ (-z₀) (-c) T)`!
    let back : PlaneField → PlaneField := fun T => (Gauge.turns p.r).pin (moveField ⊤ (-z₀) (-c) T)
    have hback_m : Measurable back :=
      (N25_2Pin.measurable_pin_turns (V := ⊤) Set.univ_nonempty hr).comp (measurable_moveField (-z₀) (-c) (fun _ _ => trivial))
    have hback_ae : ∀ᵐ x ∂P, back (H_O (h' x)) = h' x := by
      have hpin_h' : ∀ᵐ x ∂P, (Gauge.turns p.r).pin (h' x) = h' x := by
        have hpin_law : ∀ᵐ T ∂((Gauge.turns p.r).planeLaw ⊤), (Gauge.turns p.r).pin T = T := by
          have hm : Measurable (fun y : WPField p.r => (Gauge.turns p.r).localize ⊤ y.rep) :=
            (N25_2Pin.measurable_pin_turns (V := ⊤) Set.univ_nonempty hr).comp
              ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr))
          have hset_p : MeasurableSet {T : PlaneField | (Gauge.turns p.r).pin T = T} :=
            measurableSet_eq_fun (N25_2Pin.measurable_pin_turns (V := ⊤) Set.univ_nonempty hr) measurable_id
          exact (ae_map_iff hm.aemeasurable hset_p).2 <| Eventually.of_forall fun y => by
            have hres_id : restrictField ⊤ y.rep = y.rep :=
              N25_2Pin.fld_ext fun φ => by rw [N25_2.restrictField_eq le_top, restrictDist_apply]; congr 1; ext z; exact congrFun (coe_testIncl le_rfl φ) z
            change (Gauge.turns p.r).pin ((Gauge.turns p.r).pin (restrictField ⊤ y.rep)) = (Gauge.turns p.r).pin (restrictField ⊤ y.rep)
            rw [hres_id, N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr, N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr]
            unfold N25_2Pin.canon
            rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest (V := ⊤) Set.univ_nonempty, mul_one,
              add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast]
            simp [N25_2Pin.shift_zero]
        exact ae_of_ae_map hh.1.measurable_mk.aemeasurable (hh'law.symm ▸ hpin_law)
      filter_upwards [hpin_h'] with x hpx
      dsimp only [back, H_O]
      rw [moveField_inv (U := ⊤) (V := ⊤) z₀ c (fun _ _ => trivial) (fun _ _ => trivial)]
      rw [N25_2Pin.pin_turns (V := ⊤) Set.univ_nonempty hr]
      unfold N25_2Pin.canon
      rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest (V := ⊤) Set.univ_nonempty, mul_one,
        add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast, N25_2Pin.shift_shift]
      have hcancel : ((K_O (h' x) : ℝ) * p.r + ((-(⌊h' x (unitTest ⊤) / p.r⌋ + K_O (h' x)) : ℤ) : ℝ) * p.r) =
          ((-(⌊h' x (unitTest ⊤) / p.r⌋) : ℤ) : ℝ) * p.r := by push_cast; ring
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
            Measure.restrict_apply hB]
          have hm_rhs := (Measure.map_apply (μ := J_exit) (measurable_snd (α := PlaneRay))
            (hB.inter ((measurable_restrictDist G.A) hS_FD_m))).symm
          exact (congrArg J_exit (by ext z; simp [mem_preimage, mem_inter_iff])).trans hm_rhs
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
        rw [hx]
      refine (ENNReal.mul_right_inj hpos_r hnt_r).1 ?_
      have hmap_eq : P ((H_O ∘ h') ⁻¹' {T : PlaneField | restrictDist G.A T ∈ A ∧ back T ∈ B}) =
          (P.map (H_O ∘ h')) {T : PlaneField | restrictDist G.A T ∈ A ∧ back T ∈ B} :=
        (Measure.map_apply (μ := P) (hHO_m.comp hh.1.measurable_mk) (((measurable_restrictDist G.A) hA).inter (hback_m hB))).symm
      have hAB_m : MeasurableSet {T : PlaneField | restrictDist G.A T ∈ A ∧ back T ∈ B} :=
        ((measurable_restrictDist G.A) hA).inter (hback_m hB)
      dsimp only [Function.comp_apply]
      rw [measure_congr hset_ae, hmap_eq,
        show ENNReal.ofReal p.r * (P.map (H_O ∘ h')) {T | restrictDist G.A T ∈ A ∧ back T ∈ B} =
          (ENNReal.ofReal p.r • P.map (H_O ∘ h')) {T | restrictDist G.A T ∈ A ∧ back T ∈ B} from rfl,
        hHO_law, Measure.restrict_apply hAB_m]
      have hcap : {T : PlaneField | restrictDist G.A T ∈ A ∧ back T ∈ B} ∩ {T | restrictDist G.A T ∈ S_FD} =
          {T : PlaneField | restrictDist G.A T ∈ A ∩ S_FD ∧ T ∈ back ⁻¹' B} := by
        ext T
        exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
      have hglue := hW₀_glue.2.2.2.2 (A ∩ S_FD) (back ⁻¹' B) (hA.inter hS_FD_m) (hback_m hB)
      rw [hcap]
      refine hglue.trans ?_
      have hQ₁_B : ∀ u : Fld G.A, Q₁ u B = G.planeGlue Lw u (back ⁻¹' B) := fun u => by
        dsimp only [Q₁]; rw [Kernel.map_apply _ hback_m, Measure.map_apply hback_m hB]
      simp_rw [hQ₁_B]
      have hres_eq : ((P₀.prod (volume : Measure ℝ)).map (model 1 h_norm)).restrict (restrictDist G.A ⁻¹' (A ∩ S_FD)) =
          (((P₀.prod (volume : Measure ℝ)).map (model 1 h_norm)).restrict {T | restrictDist G.A T ∈ S_FD}).restrict (restrictDist G.A ⁻¹' A) := by
        have hset : (restrictDist G.A ⁻¹' (A ∩ S_FD) : Set PlaneField) =
            (restrictDist G.A ⁻¹' A) ∩ {T : PlaneField | restrictDist G.A T ∈ S_FD} := rfl
        rw [hset, Measure.restrict_restrict ((measurable_restrictDist G.A) hA)]
      have hmapL : ∫⁻ T in restrictDist G.A ⁻¹' A,
            (G.planeGlue Lw) (restrictDist G.A T) (back ⁻¹' B) ∂(P.map (H_O ∘ h')) =
          ∫⁻ ω in (H_O ∘ h') ⁻¹' (restrictDist G.A ⁻¹' A),
            (G.planeGlue Lw) (restrictDist G.A ((H_O ∘ h') ω)) (back ⁻¹' B) ∂P :=
        setLIntegral_map (f := fun T : PlaneField => (G.planeGlue Lw) (restrictDist G.A T) (back ⁻¹' B))
          ((measurable_restrictDist G.A) hA)
          ((Kernel.measurable_coe (G.planeGlue Lw) (hback_m hB)).comp (measurable_restrictDist G.A))
          (hHO_m.comp hh.1.measurable_mk)
      rw [hres_eq, ← hHO_law, Measure.restrict_smul, lintegral_smul_measure, hmapL]
      rfl
    -- Factor `L₁ T = π (L T)` where `π := moveField G.A z₀ c : Fld O → Fld G.A`!
    have hGA_O : MapsTo (fun w : ℂ => w + z₀) (points G.A) (points O) := fun w hw => by
      have hwO' : w ∈ points O' := G.AO.2 (subset_closure hw)
      have hwOz : w ∈ points (around O z₀) := hwO'.1
      unfold around at hwOz; rw [if_neg hOtop] at hwOz
      exact interior_subset (s := {v : ℂ | v + z₀ ∈ points O}) hwOz
    let pr : Fld O → Fld G.A := moveField G.A z₀ c
    have hpr_m : Measurable pr := measurable_moveField z₀ c hGA_O
    have hfac : ∀ T : PlaneField, pr (L T) = L₁ T := fun T => by
      -- Notice `L T = (Gauge.turns p.r).pin (restrictField O T) = shift (restrictField O T) (K_O T * p.r)`!
      have hL_eq : L T = restrictField O (shift T ((K_O T : ℝ) * p.r)) := by
        refine N25_2Pin.fld_ext fun φ => ?_
        have hres_φ : (restrictField O T) φ = T (testIncl O ⊤ φ) := by
          rw [N25_2.restrictField_eq le_top, restrictDist_apply]
        have hres_sh : (restrictField O (shift T ((K_O T : ℝ) * p.r))) φ = (shift T ((K_O T : ℝ) * p.r)) (testIncl O ⊤ φ) := by
          rw [N25_2.restrictField_eq le_top, restrictDist_apply]
        have hmass : mass (testIncl O ⊤ φ) = mass φ := by
          unfold mass; rw [coe_testIncl le_top]
        change ((Gauge.turns p.r).pin (restrictField O T)) φ = (restrictField O (shift T ((K_O T : ℝ) * p.r))) φ
        rw [N25_2Pin.pin_turns hO_ne hr, N25_2Pin.canon, N25_2Pin.shift_apply, hres_φ, hres_sh, N25_2Pin.shift_apply, hmass]
      rw [hL_eq]
      obtain ⟨P₁, hP₁s, hP₁e, _, hP₁j⟩ := N4_6FieldCompose.pullAdd_rule
        (differentiableOn_id.add (differentiableOn_const z₀))
        (fun _ _ _ _ h => add_right_cancel h) hGA_O (continuousOn_const (c := c))
      obtain ⟨P₂, hP₂s, hP₂e, _, hP₂j⟩ := N4_6FieldCompose.pullAdd_rule (U := ⊤)
        (differentiableOn_id.add (differentiableOn_const z₀))
        (fun _ _ _ _ h => add_right_cancel h) (fun _ _ => trivial) (continuousOn_const (c := c))
      refine N25_2Pin.fld_ext fun φ => ?_
      dsimp only [pr, L₁, H_O, moveField]
      rw [restrictDist_apply,
        show (pullAdd G.A (fun w => w + z₀) (fun _ => c) (restrictField O (shift T ((K_O T : ℝ) * p.r)))) φ =
          (restrictField O (shift T ((K_O T : ℝ) * p.r))) (P₁ φ) + ∫ z, c * φ z from hP₁e _ φ,
        show (pullAdd ⊤ (fun w => w + z₀) (fun _ => c) (shift T ((K_O T : ℝ) * p.r))) (testIncl G.A ⊤ φ) =
          (shift T ((K_O T : ℝ) * p.r)) (P₂ (testIncl G.A ⊤ φ)) + ∫ z, c * (testIncl G.A ⊤ φ) z from hP₂e _ _,
        N25_2.restrictField_eq le_top, restrictDist_apply]
      congr 1
      · congr 1
        ext u
        rw [coe_testIncl le_top]
        by_cases hu : u ∈ (fun w => w + z₀) '' points G.A
        · obtain ⟨w, hw, rfl⟩ := hu
          have h1 := hP₁j φ w hw
          have h2 := hP₂j (testIncl G.A ⊤ φ) w trivial
          rw [show deriv (id + fun _ : ℂ => z₀) w = 1 from by simp [Pi.add_def]] at h1 h2
          simp only [Pi.add_apply, id_eq, norm_one, one_pow, mul_one] at h1 h2
          rw [h1, h2, congrFun (coe_testIncl le_top φ) w]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hu (hP₁s φ h)]
          have h2 := hP₂j (testIncl G.A ⊤ φ) (u - z₀) trivial
          rw [show deriv (id + fun _ : ℂ => z₀) (u - z₀) = 1 from by simp [Pi.add_def]] at h2
          simp only [Pi.add_apply, id_eq, sub_add_cancel, norm_one, one_pow, mul_one] at h2
          rw [h2, congrFun (coe_testIncl le_top φ) (u - z₀)]
          have hnotGA : u - z₀ ∉ points G.A := fun hw => hu ⟨u - z₀, hw, sub_add_cancel u z₀⟩
          exact (image_eq_zero_of_notMem_tsupport fun h => hnotGA (φ.tsupport_subset h)).symm
      · refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [congrFun (coe_testIncl le_top φ) w]
    exact condIndep_of_factor hEW_m hh.1.measurable_mk hL₁_m hL_m hpr_m hfac hG₁ hCI₁

end IGBlueprint.Lib.N25_1
