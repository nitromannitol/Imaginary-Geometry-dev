import IGBlueprint.Lib.N7_4FinBA
import IGBlueprint.Lib.StrongMarkovJoint

/-!
# Node 7.4: integrals of functions of coupled variables

`coup`: if two functions of coupled variables satisfy `f ≤ f' + δ₂` off a set of mass `δ₁`, their
integrals satisfy the same inequality up to `δ₂ + δ₁`. The functions need not be measurable. `stage_coup`:
the case of the stages read off two coupled chords.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_1Fin (rdr rdr_spec)

section Coup

variable {α S Ω : Type} [MeasurableSpace α] [MeasurableSpace S] [MeasurableSpace Ω]

/-- A measurable function below a function of `q` has the smaller integral. -/
theorem core_le [StandardBorelSpace Ω] [StandardBorelSpace S] {J : Measure Ω} [IsProbabilityMeasure J]
    {q : Ω → S} (hq : Measurable q) {g : Ω → ℝ≥0∞} (hg : Measurable g) {f' : S → ℝ≥0∞}
    (h : ∀ᵐ ω ∂J, g ω ≤ f' (q ω)) : ∫⁻ ω, g ω ∂J ≤ ∫⁻ y, f' y ∂J.map q := by
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure J
  have hP : IsProbabilityMeasure (J.map q) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  set κ : Kernel S Ω := condDistrib id q J with hκ
  have e1 : (J.map q) ⊗ₘ κ = J.map fun ω => (q ω, ω) :=
    compProd_map_condDistrib hq.aemeasurable measurable_id.aemeasurable
  have hqi : Measurable fun ω => (q ω, ω) := hq.prodMk measurable_id
  set N := toMeasurable J {ω | ¬ g ω ≤ f' (q ω)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : J N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  set D : Set (S × Ω) := {z | q z.2 = z.1 ∧ z.2 ∉ N} with hD
  have hDm : MeasurableSet D :=
    (measurableSet_eq_fun (hq.comp measurable_snd) measurable_fst).inter (measurable_snd hNm.compl)
  have h1 : ∀ᵐ z ∂(J.map q) ⊗ₘ κ, z ∈ D := by
    rw [e1]
    refine (ae_map_iff hqi.aemeasurable (p := fun z => z ∈ D) hDm).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
    exact ⟨rfl, hω⟩
  have h2 : ∀ᵐ y ∂J.map q, ∀ᵐ ω ∂κ y, (y, ω) ∈ D := Measure.ae_ae_of_ae_compProd h1
  have e2 : ∫⁻ ω, g ω ∂J = ∫⁻ y, ∫⁻ ω, g ω ∂κ y ∂J.map q := by
    have hg2 : Measurable fun z : S × Ω => g z.2 := hg.comp measurable_snd
    rw [← Measure.lintegral_compProd hg2, e1, lintegral_map hg2 hqi]
  rw [e2]
  refine lintegral_mono_ae ?_
  filter_upwards [h2] with y hy
  calc ∫⁻ ω, g ω ∂κ y ≤ ∫⁻ _, f' y ∂κ y := by
        refine lintegral_mono_ae ?_
        filter_upwards [hy] with ω hω
        obtain ⟨h3, h4⟩ := hω
        have h5 : g ω ≤ f' (q ω) := by
          by_contra hc
          exact h4 (subset_toMeasurable _ _ hc)
        rwa [show q ω = y from h3] at h5
    _ = f' y := by rw [lintegral_const, measure_univ, mul_one]

/-- **Functions of coupled variables.** -/
theorem coup [StandardBorelSpace Ω] [StandardBorelSpace S] {J : Measure Ω} [IsProbabilityMeasure J]
    {p : Ω → α} {q : Ω → S} (hp : Measurable p) (hq : Measurable q) {f : α → ℝ≥0∞} {f' : S → ℝ≥0∞}
    (hf : ∀ x, f x ≤ 1) {B : Set Ω} {δ₁ δ₂ : ℝ≥0∞} (hB : J B ≤ δ₁)
    (h : ∀ᵐ ω ∂J, ω ∉ B → f (p ω) ≤ f' (q ω) + δ₂) :
    ∫⁻ x, f x ∂J.map p ≤ ∫⁻ y, f' y ∂J.map q + (δ₂ + δ₁) := by
  obtain ⟨g₀, hg₀, hg₀f, e⟩ := exists_measurable_le_lintegral_eq (J.map p) f
  rw [e, lintegral_map hg₀ hp]
  set N := toMeasurable J B with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  set I : Ω → ℝ≥0∞ := N.indicator fun _ => 1 with hI
  have hIm : Measurable I := measurable_const.indicator hNm
  set g : Ω → ℝ≥0∞ := fun ω => g₀ (p ω) - (δ₂ + I ω) with hg
  have hgm : Measurable g := (hg₀.comp hp).sub (measurable_const.add hIm)
  have h1 : ∫⁻ ω, g ω ∂J ≤ ∫⁻ y, f' y ∂J.map q := by
    refine core_le hq hgm ?_
    filter_upwards [h] with ω hω
    show g₀ (p ω) - (δ₂ + I ω) ≤ _
    rw [tsub_le_iff_right]
    by_cases hωB : ω ∈ N
    · have : I ω = 1 := indicator_of_mem hωB _
      rw [this]
      exact ((hg₀f _).trans (hf _)).trans (le_add_left le_add_self)
    · refine ((hg₀f _).trans (hω fun hc => hωB (subset_toMeasurable _ _ hc))).trans ?_
      exact add_le_add le_rfl le_self_add
  calc ∫⁻ ω, g₀ (p ω) ∂J ≤ ∫⁻ ω, (g ω + (δ₂ + I ω)) ∂J :=
        lintegral_mono fun ω => le_tsub_add
    _ = ∫⁻ ω, g ω ∂J + (δ₂ + J B) := by
        rw [lintegral_add_left hgm, lintegral_add_left measurable_const, lintegral_const, measure_univ,
          mul_one, hI, lintegral_indicator hNm, setLIntegral_const, one_mul, hN, measure_toMeasurable]
    _ ≤ _ := by gcongr

end Coup

variable {k : ℝ} {v v' : Word}

/-- **Functions of the stages of two coupled chords.** -/
theorem stage_coup (hk : ordinary k) (hv : v.ready) (hv' : v'.ready) {J : Measure (Curve × Curve)}
    (hJ1 : J.map Prod.fst = chordal k v) (hJ2 : J.map Prod.snd = chordal k v') {F F' : Stage → ℝ≥0∞}
    (hF : ∀ a, F a ≤ 1) {B : Set (Curve × Curve)} {δ₁ δ₂ : ℝ≥0∞} (hB : J B ≤ δ₁)
    (h : ∀ᵐ p ∂J, p ∉ B → F (rdr k v p.1) ≤ F' (rdr k v' p.2) + δ₂) :
    ∫⁻ a, F a ∂stageLaw k v ≤ ∫⁻ a, F' a ∂stageLaw k v' + (δ₂ + δ₁) := by
  have := N2_3.standardBorelSpace_stageCode
  have : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  have hJ : IsProbabilityMeasure J := by
    refine ⟨?_⟩
    have e := congrArg (fun m : Measure Curve => m univ) hJ1
    beta_reduce at e
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, measure_univ, preimage_univ] at e
  obtain ⟨hR, hl, -, -⟩ := rdr_spec hk hv
  obtain ⟨hR', hl', -, -⟩ := rdr_spec hk hv'
  have hdc := StrongMarkov.ae_decode_stage hk.1 hv'.1
  have hp : Measurable fun p : Curve × Curve => rdr k v p.1 := hR.comp measurable_fst
  have hr' : Measurable fun p : Curve × Curve => rdr k v' p.2 := hR'.comp measurable_snd
  have hq : Measurable fun p : Curve × Curve => N2_3.code (rdr k v' p.2) := N2_3.measurable_code.comp hr'
  have e1 : J.map (fun p : Curve × Curve => rdr k v p.1) = stageLaw k v := by
    rw [← hl, ← hJ1, Measure.map_map hR measurable_fst]; rfl
  have e2 : J.map (fun p : Curve × Curve => rdr k v' p.2) = stageLaw k v' := by
    rw [← hl', ← hJ2, Measure.map_map hR' measurable_snd]; rfl
  have e3 : J.map (fun p : Curve × Curve => N2_3.code (rdr k v' p.2)) = (stageLaw k v').map N2_3.code := by
    rw [← e2, Measure.map_map N2_3.measurable_code hr']; rfl
  have h1 : ∀ᵐ p ∂J, N2_3.decode (N2_3.code (rdr k v' p.2)) = rdr k v' p.2 :=
    ae_of_ae_map (f := fun p : Curve × Curve => rdr k v' p.2) hr'.aemeasurable (by rw [e2]; exact hdc)
  have h2 := coup (J := J) hp hq (f := F) (f' := fun c => F' (N2_3.decode c)) hF hB (by
    filter_upwards [h, h1] with p h h1 hpB
    rw [h1]; exact h hpB)
  rw [e1, e3] at h2
  refine h2.trans (add_le_add ?_ le_rfl)
  refine (lintegral_map_le _ N2_3.measurable_code.aemeasurable).trans (le_of_eq (lintegral_congr_ae ?_))
  filter_upwards [hdc] with a ha
  rw [ha]

end IGBlueprint.Lib.N7_4Fin
