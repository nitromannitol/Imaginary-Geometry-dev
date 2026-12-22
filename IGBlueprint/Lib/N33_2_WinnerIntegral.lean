import IGBlueprint.Lib.N33_2_Winner
import IGBlueprint.Lib.N4_1Proj

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 05: the character integral vanishes on each winner atom. -/

namespace IGBlueprint.Lib.N33_2

theorem measurable_character {Ω : Type} [mΩ : MeasurableSpace Ω] {U : Window} {h : Ω → Fld U}
    (hh : Measurable h) (m : ℂ → ℝ) {n : ℕ} (v : Fin n → Test U) (u : Fin n → ℝ) :
    Measurable fun x => cis (∑ i, u i * coefficients v m (h x) i) := by
  have h1 : Measurable fun x => ∑ i, u i * coefficients v m (h x) i :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp
      ((N4_1.measurable_coefficients v m).comp hh)).const_mul _
  have h2 : Continuous fun t : ℝ => cis t := by
    unfold cis
    fun_prop
  exact h2.measurable.comp h1

theorem norm_cis_eq (t : ℝ) : ‖cis t‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I t

theorem integrable_character {Ω : Type} [mΩ : MeasurableSpace Ω] {U : Window} {h : Ω → Fld U}
    (hh : Measurable h) (m : ℂ → ℝ) {n : ℕ} (v : Fin n → Test U) (u : Fin n → ℝ)
    (Q : Measure Ω) [IsFiniteMeasure Q] :
    Integrable (fun x => cis (∑ i, u i * coefficients v m (h x) i)) Q :=
  Integrable.of_bound (measurable_character hh m v u).aestronglyMeasurable 1
    (.of_forall fun _ => (norm_cis_eq _).le)

theorem isCompact_supports {U : Window} {n : ℕ} (v : Fin n → Test U) :
    IsCompact (⋃ i, tsupport (v i : ℂ → ℝ)) :=
  isCompact_iUnion fun i => (v i).hasCompactSupport

/-- A winner event intersected with a remainder event is a.e. a measurable set of the
winner's raw record and the remainder. -/
theorem winner_version {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (N j : ℕ) (hj : j < N) (D : Set Ω)
    (hd : MeasurableSet[hs.measurableSpace] D) (K : Set ℂ) (hK : IsCompact K) :
    ∃ M : Set Ω, MeasurableSet M ∧
      (∀ Q : Measure Ω, Q ≪ P → Known Q (observed (e.raw (e.cursor j))) M) ∧
      ∀ᵐ x ∂P, (x ∈ D ∧ (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧ K ⊆ points (e.atTime (e.cursor j) x)) ↔
        x ∈ M := by
  obtain ⟨B, ⟨B₀, hB₀, hBB⟩, hae⟩ :=
    Winner U P e he F hf S hs hl N j hj D hd K hK
  have hraw : AEMeasurable (e.raw (e.cursor j)) P := he.1.2.2.2.1 j
  have hmk : ∀ᵐ x ∂P, x ∈ B ↔ x ∈ hraw.mk _ ⁻¹' B₀ := by
    refine hraw.ae_eq_mk.mono fun x hx => ?_
    rw [← hBB, mem_preimage, mem_preimage, hx]
  refine ⟨hraw.mk _ ⁻¹' B₀, hB₀.preimage hraw.measurable_mk, fun Q hQ => ?_,
    (hae.and hmk).mono fun x hx => hx.1.trans hx.2⟩
  refine ⟨B, ⟨B₀, hB₀, hBB⟩, hQ.ae_le (hmk.mono fun x hx => hx.symm)⟩

theorem WinnerIntegral {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (m : ℂ → ℝ) (h : Ω → Fld U)
    (hh : GFF P h m) (ht : e.tested P h m) (n : ℕ) (v : Fin n → Test U)
    (hv : OrthonormalTests v) (u : Fin n → ℝ) (D : Set Ω)
    (hd : MeasurableSet[hs.measurableSpace] D)
    (A : Set (Fld U)) (ha : MeasurableSet A)
    (N j : ℕ) (hj : j < N) :
    let Y := fun x => cis (∑ i, u i * coefficients v m (h x) i)
    let c := charGaussian 0 (∑ i, (u i)^2)
    ∫ x in {x | x ∈ D ∧ remainder v m (h x) ∈ A ∧ (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧
        (∀ i, tsupport (v i) ⊆ points (e.atTime (e.cursor j) x))}, Y x - c ∂P = 0 := by
  intro Y c
  have hhm : Measurable h := hh.2.1
  obtain ⟨M, hM, hMk, hMae⟩ := winner_version U P e he F hf S hs hl N j hj D hd _
    (isCompact_supports v)
  set E : Set Ω := {x | x ∈ D ∧ remainder v m (h x) ∈ A ∧ (S x < e.cursor j x ∧
    e.cursor j x < e.T x ∧ (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
    (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧
    (∀ i, tsupport (v i) ⊆ points (e.atTime (e.cursor j) x))} with hE
  set E' : Set Ω := M ∩ (remainder v m ∘ h) ⁻¹' A with hE'
  have hRm : Measurable (remainder v m ∘ h) := (N4_1.measurable_remainder v m).comp hhm
  have hE'm : MeasurableSet E' := hM.inter (ha.preimage hRm)
  have hEE : ∀ᵐ x ∂P, x ∈ E ↔ x ∈ E' := by
    refine hMae.mono fun x hx => ?_
    rw [hE, hE']
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, Function.comp_apply]
    rw [← hx, iUnion_subset_iff]
    tauto
  have hsub : ∀ x ∈ E, e.cursor j x < e.T x := fun x hx => hx.2.2.1.2.1
  set Q := P.restrict {x | e.cursor j x < e.T x} with hQ
  have hQP : Q ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hPQ : P.restrict E = Q.restrict E' := by
    rw [hQ, Measure.restrict_restrict hE'm]
    refine Measure.restrict_congr_set (eventuallyEq_set.2 (hEE.mono fun x hx => ?_))
    exact ⟨fun h1 => ⟨hx.1 h1, hsub x h1⟩, fun h1 => hx.2 h1.1⟩
  set G := readSigma Q (e.raw (e.cursor j)) with hG
  have hGle : G ≤ mΩ := MeasurableSpace.generateFrom_le fun _ hA => hA.1
  set J := G ⊔ observed (remainder v m ∘ h) with hJ
  have hJle : J ≤ mΩ := sup_le hGle hRm.comap_le
  letI : MeasurableSpace Ω := mΩ
  have hMG : MeasurableSet[G] M :=
    MeasurableSpace.measurableSet_generateFrom ⟨hM, hMk Q hQP⟩
  have hE'J : MeasurableSet[J] E' := by
    refine MeasurableSet.inter ((le_sup_left : G ≤ J) _ hMG) ?_
    exact (le_sup_right : observed (remainder v m ∘ h) ≤ J) _ ⟨A, ha, rfl⟩
  have hPT := ht j n v hv u
  have hYi : Integrable Y Q := integrable_character hhm m v u Q
  have hce : ∀ᵐ x ∂Q, x ∈ E' → (Q[Y|J]) x = c := by
    filter_upwards [hPT, ae_restrict_of_ae hEE] with x h1 h2 hx
    exact h1 (h2.2 hx).2.2.2
  have h1 : ∫ x in E', Y x ∂Q = ∫ x in E', c ∂Q := by
    rw [← setIntegral_condExp hJle hYi hE'J]
    exact setIntegral_congr_ae hE'm hce
  rw [hPQ, integral_sub hYi.integrableOn (integrable_const c).integrableOn, h1, sub_self]

end IGBlueprint.Lib.N33_2
