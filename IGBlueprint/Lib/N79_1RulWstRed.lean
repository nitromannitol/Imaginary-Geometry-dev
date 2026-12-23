import IGBlueprint.Lib.N79_1RulWstCut
import Mathlib.Probability.ConditionalProbability

/-!
# Step 1b of 79.1, `StopRun`: fewer observed times and a conditioned measure

`Past.cut`: if one keeps at each index only a part `B' i` of `B i` which is known at the time `τ i`, and conditions on an event `A` which contains all
`B' i`, then `Past` stays true up to each end `c'` before which the kept times are dense.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWst

open IGBlueprint N79_1RulWll
open IGBlueprint.Lib.N44_2Fin (Fm Prj)
open IGBlueprint.Lib.N29_8Fin (bR)

section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B B' : ℕ → Set Ω}

/-- The information at the time `τ i` when only `B' i` is kept. -/
@[instance_reducible] def cutG (𝒢 : ℕ → MeasurableSpace Ω) (B' : ℕ → Set Ω) (h1 : ∀ i, MeasurableSet[𝒢 i] (B' i)) (i : ℕ) : MeasurableSpace Ω where
  MeasurableSet' S := MeasurableSet S ∧ MeasurableSet[𝒢 i] (S ∩ B' i)
  measurableSet_empty := ⟨MeasurableSet.empty, by rw [empty_inter]; exact @MeasurableSet.empty _ (𝒢 i)⟩
  measurableSet_compl S hS := ⟨hS.1.compl, by
    have : Sᶜ ∩ B' i = B' i \ (S ∩ B' i) := by ext ω; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]; exact @MeasurableSet.diff _ (𝒢 i) _ _ (h1 i) hS.2⟩
  measurableSet_iUnion S hS := ⟨MeasurableSet.iUnion fun n => (hS n).1, by
    rw [iUnion_inter]; exact @MeasurableSet.iUnion _ _ (𝒢 i) _ _ fun n => (hS n).2⟩

theorem le_cutG (h1 : ∀ i, MeasurableSet[𝒢 i] (B' i)) (hle : ∀ i, 𝒢 i ≤ mΩ) (i : ℕ) : 𝒢 i ≤ cutG 𝒢 B' h1 i := fun S hS =>
  ⟨hle i S hS, @MeasurableSet.inter _ (𝒢 i) _ _ hS (h1 i)⟩

theorem cutG_le (h1 : ∀ i, MeasurableSet[𝒢 i] (B' i)) (i : ℕ) : cutG 𝒢 B' h1 i ≤ mΩ := fun _ hS => hS.1

/-- Integrals under the conditioned measure. -/
theorem int_cond {A S : Set Ω} (hS : MeasurableSet S) (hSA : S ⊆ A) (g : Ω → ℂ) :
    ∫ ω in S, g ω ∂P[|A] = ((P A)⁻¹).toReal • ∫ ω in S, g ω ∂P := by
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict hS, inter_eq_left.2 hSA]

/-- **The conditional expectation on a kept event** does not change. -/
theorem condExp_cut [IsProbabilityMeasure P] {A : Set Ω} (hle : ∀ i, 𝒢 i ≤ mΩ) (h1 : ∀ i, MeasurableSet[𝒢 i] (B' i))
    (h3 : ∀ i, B' i ⊆ A) [IsProbabilityMeasure P[|A]] {g : Ω → ℂ} (hg : AEStronglyMeasurable g P) (hb : ∀ ω, ‖g ω‖ ≤ 1) (i : ℕ) :
    ∀ᵐ ω ∂P[|A], ω ∈ B' i → condExp (cutG 𝒢 B' h1 i) P[|A] g ω = condExp (𝒢 i) P g ω := by
  have hac : P[|A] ≪ P := cond_absolutelyContinuous
  have hgi : Integrable g P := Integrable.of_bound hg 1 (ae_of_all _ hb)
  have hgi' : Integrable g P[|A] := Integrable.of_bound (hg.mono_ac hac) 1 (ae_of_all _ hb)
  have hBm : MeasurableSet (B' i) := hle i _ (h1 i)
  have hB' : MeasurableSet[cutG 𝒢 B' h1 i] (B' i) := le_cutG h1 hle i _ (h1 i)
  have hEm : StronglyMeasurable[𝒢 i] (condExp (𝒢 i) P g) := stronglyMeasurable_condExp
  have hEi : Integrable (condExp (𝒢 i) P g) P := integrable_condExp
  have hEi' : Integrable (condExp (𝒢 i) P g) P[|A] := by
    unfold ProbabilityTheory.cond
    refine (hEi.restrict).smul_measure ?_
    refine ENNReal.inv_ne_top.2 fun h0 => ?_
    have h4 : P[|A] univ = 1 := measure_univ
    rw [cond_eq_zero_of_meas_eq_zero h0] at h4
    simp at h4
  have key : (B' i).indicator (condExp (𝒢 i) P g) =ᵐ[P[|A]] condExp (cutG 𝒢 B' h1 i) P[|A] ((B' i).indicator g) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (cutG_le h1 i) (hgi'.indicator hBm) (fun S _ _ => (hEi'.indicator hBm).integrableOn)
      (fun S hS _ => ?_) ((hEm.mono (le_cutG h1 hle i)).indicator hB').aestronglyMeasurable
    rw [setIntegral_indicator hBm, setIntegral_indicator hBm, int_cond (hS.1.inter hBm) (inter_subset_right.trans (h3 i)),
      int_cond (hS.1.inter hBm) (inter_subset_right.trans (h3 i)), setIntegral_condExp (hle i) hgi hS.2]
  filter_upwards [key, condExp_indicator (m := cutG 𝒢 B' h1 i) hgi' hB'] with ω e1 e2 hω
  rw [e2, indicator_of_mem hω, indicator_of_mem hω] at e1
  exact e1.symm

variable {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {c c' : Ω → ℝ≥0∞} {q : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ}

omit mΩ in
theorem ind_ind {E : Type*} [Zero E] {S T : Set Ω} (h : S ⊆ T) (g : Ω → E) : S.indicator g = S.indicator (T.indicator g) := by
  rw [indicator_indicator, inter_eq_left.2 h]

theorem meas_cut {E : Type} [Zero E] [MeasurableSpace E] {g : Ω → E} (h1 : ∀ i, MeasurableSet[𝒢 i] (B' i)) (h2 : ∀ i, B' i ⊆ B i)
    (hle : ∀ i, 𝒢 i ≤ mΩ) (i : ℕ) (hg : Measurable[𝒢 i] ((B i).indicator g)) : Measurable[cutG 𝒢 B' h1 i] ((B' i).indicator g) := by
  rw [ind_ind (h2 i)]
  have h3 : Measurable[𝒢 i] ((B' i).indicator ((B i).indicator g)) := by
    let _ := 𝒢 i
    exact hg.indicator (h1 i)
  exact h3.mono (le_cutG h1 hle i) le_rfl

/-- **`Past` for fewer times, under a conditioned measure.** -/
theorem Past.cut [IsProbabilityMeasure P] (h : Past P 𝒢 B τ X c q w f W) (hf : AEMeasurable f P) {A : Set Ω} [IsProbabilityMeasure P[|A]]
    (h1 : ∀ i, MeasurableSet[𝒢 i] (B' i)) (h2 : ∀ i, B' i ⊆ B i) (h3 : ∀ i, B' i ⊆ A)
    (he : ∀ᵐ ω ∂P[|A], ∀ i, ω ∈ B' i → (τ i ω : ℝ≥0∞) < c' ω)
    (hd : ∀ᵐ ω ∂P[|A], ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ c' ω → ∃ i, ω ∈ B' i ∧ s < τ i ω ∧ τ i ω < t) :
    Past P[|A] (cutG 𝒢 B' h1) B' τ X c' q w f W := by
  have hac : P[|A] ≪ P := cond_absolutelyContinuous
  have hl := le_cutG h1 h.le
  have hi := fun i => fun {E : Type} [Zero E] [MeasurableSpace E] {g : Ω → E} => meas_cut (E := E) (g := g) h1 h2 h.le i
  have hcis : ∀ φ : HTest, AEStronglyMeasurable (fun ω => cis (f ω φ)) P := fun φ => by
    have h4 : AEMeasurable (fun ω => f ω φ) P := (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hf
    have h5 : Continuous cis := by unfold cis; fun_prop
    exact (h5.measurable.comp_aemeasurable h4).aestronglyMeasurable
  have hnorm : ∀ x : ℝ, ‖cis x‖ ≤ 1 := fun x => by
    unfold cis
    exact (Complex.norm_exp_ofReal_mul_I x).le
  refine ⟨cutG_le h1, fun i S hS h0 => ⟨hS, ?_⟩, fun i => hl i _ (h1 i), fun i => hi i (h.time i), fun i t => hi i (h.path i t), ?_,
    (h.inj.filter_mono hac.ae_le).mono fun ω h4 i j hi hj => h4 i j (h2 i hi) (h2 j hj), he, hd, fun i => hi i (h.drive i),
    (h.mem.filter_mono hac.ae_le).mono fun ω h4 i hi => h4 i (h2 i hi), ?_, ?_⟩
  · refine h.null i _ (hS.inter (h.le i _ (h1 i))) ?_
    have hA0 : (P A)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P A)
    unfold ProbabilityTheory.cond at h0
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hA0, Measure.restrict_apply hS] at h0
    exact measure_mono_null (inter_subset_inter_right S (h3 i)) h0
  · intro i j S hS
    have e : S ∩ B' i ∩ (B' j ∩ {ω | τ i ω < τ j ω}) = (S ∩ B' i ∩ B i ∩ (B j ∩ {ω | τ i ω < τ j ω})) ∩ B' j := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨a1, a2⟩, a3, a4⟩; exact ⟨⟨⟨⟨a1, a2⟩, h2 i a2⟩, h2 j a3, a4⟩, a3⟩
      · rintro ⟨⟨⟨⟨a1, a2⟩, -⟩, -, a4⟩, a3⟩; exact ⟨⟨a1, a2⟩, a3, a4⟩
    rw [e]
    exact hl j _ (@MeasurableSet.inter _ (𝒢 j) _ _ (h.nest i j _ hS.2) (h1 j))
  · intro i φ
    filter_upwards [(h.law i φ).filter_mono hac.ae_le, condExp_cut h.le h1 h3 (hcis φ) (fun ω => hnorm _) i] with ω e1 e2 hω hs
    rw [e2 hω]; exact e1 (h2 i hω) hs
  · intro i V hV g Ξ D hD hs
    have hDB : D ∩ B' i = D := inter_eq_left.2 fun ω hω => (hs ω hω).1
    have hD' : MeasurableSet[𝒢 i] D := hDB ▸ hD.2
    have hDA : D ⊆ A := fun ω hω => h3 i (hs ω hω).1
    rw [int_cond hD.1 hDA, int_cond hD.1 hDA, h.proj i V hV g Ξ D hD' fun ω hω => ⟨h2 i (hs ω hω).1, (hs ω hω).2⟩]
    simp only [Complex.real_smul]; ring

end

end IGBlueprint.Lib.N79_1RulWst
