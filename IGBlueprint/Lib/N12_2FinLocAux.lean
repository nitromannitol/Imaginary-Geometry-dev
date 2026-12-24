import IGBlueprint.Lib.N12_2FinMix
import IGBlueprint.Lib.N12_2FinAsm

/-!
# Node 12.2: small tools for the localization

`real_close`, `dens_close`: events and densities which are close. `glue_mat`, `glue_fine`: glued paths. `meas_keep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- Two events which agree off a small set. -/
theorem real_close {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U V N : Set Ω} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ᵐ X ∂P, X ∉ N → (X ∈ U ↔ X ∈ V)) (hN : P N ≤ ENNReal.ofReal δ) : |P.real U - P.real V| ≤ δ := by
  have key : ∀ {U V : Set Ω}, (∀ᵐ X ∂P, X ∉ N → (X ∈ U ↔ X ∈ V)) → P.real U ≤ P.real V + δ := by
    intro U V h
    have h1 : P U ≤ P V + ENNReal.ofReal δ := by
      refine (measure_mono_ae ?_).trans ((measure_union_le V N).trans (add_le_add le_rfl hN))
      filter_upwards [h] with X hX hU
      by_cases hN : X ∈ N
      · exact Or.inr hN
      · exact Or.inl ((hX hN).1 hU)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at h2
  rw [abs_le]
  constructor
  · linarith [key (h.mono fun X hX hN => (hX hN).symm)]
  · linarith [key h]

/-- Two densities whose laws are close in variation are close in mean. -/
theorem dens_close {Z : Type} [MeasurableSpace Z] {q : Measure Z} {W r : Z → ℝ≥0∞} (mW : Measurable W) (mr : Measurable r)
    (hW : IsFiniteMeasure (q.withDensity W)) (hr : IsFiniteMeasure (q.withDensity r)) {δ : ℝ}
    (h : ∀ B, MeasurableSet B → |(q.withDensity r).real B - (q.withDensity W).real B| ≤ δ) :
    ∫⁻ z, ENNReal.ofReal |(W z).toReal - (r z).toReal| ∂q ≤ ENNReal.ofReal (2 * δ) := by
  have fin : ∀ {f : Z → ℝ≥0∞}, IsFiniteMeasure (q.withDensity f) → ∫⁻ z, f z ∂q ≠ ⊤ := fun {f} hf => by
    have := measure_ne_top (q.withDensity f) univ
    rwa [withDensity_apply _ .univ, setLIntegral_univ] at this
  have i1 := integrable_toReal_of_lintegral_ne_top mW.aemeasurable (fin hW)
  have i2 := integrable_toReal_of_lintegral_ne_top mr.aemeasurable (fin hr)
  have e : ∀ {f : Z → ℝ≥0∞}, Measurable f → IsFiniteMeasure (q.withDensity f) → ∀ B, MeasurableSet B →
      (q.withDensity f).real B = ∫ z in B, (f z).toReal ∂q := fun {f} mf hf B hB => by
    rw [integral_toReal mf.aemeasurable (ae_restrict_of_ae (ae_lt_top mf (fin hf))), measureReal_def, withDensity_apply _ hB]
  set B : Set Z := {z | (r z).toReal ≤ (W z).toReal} with hB
  have mB : MeasurableSet B := measurableSet_le mr.ennreal_toReal mW.ennreal_toReal
  have hi : Integrable (fun z => |(W z).toReal - (r z).toReal|) q := (i1.sub i2).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_add_compl mB hi]
  have a1 : ∫ z in B, |(W z).toReal - (r z).toReal| ∂q = (q.withDensity W).real B - (q.withDensity r).real B := by
    rw [e mW hW B mB, e mr hr B mB, ← integral_sub i1.integrableOn i2.integrableOn]
    exact setIntegral_congr_fun mB fun z hz => abs_of_nonneg (sub_nonneg.2 hz)
  have a2 : ∫ z in Bᶜ, |(W z).toReal - (r z).toReal| ∂q = (q.withDensity r).real Bᶜ - (q.withDensity W).real Bᶜ := by
    rw [e mW hW _ mB.compl, e mr hr _ mB.compl, ← integral_sub i2.integrableOn i1.integrableOn]
    refine setIntegral_congr_fun mB.compl fun z hz => ?_
    show |(W z).toReal - (r z).toReal| = (r z).toReal - (W z).toReal
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.2 (le_of_lt (not_le.1 hz)))
  rw [a1, a2]
  have h1 := abs_le.1 (h B mB)
  have h2 := abs_le.1 (h _ mB.compl)
  linarith

theorem meas_keep {A : Scheme} (n : ℕ) : Measurable (keep (A := A) n) := by
  have h := meas_ste n
  have r := N12_1Fin.measurable_rev
  have ho : Measurable (steO n) :=
    ((h.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      (h.comp (r.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))))).prodMk
    (((h.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      (h.comp (r.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))).prodMk (h.comp measurable_snd))
  exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (ho.comp (measurable_snd.comp measurable_snd))

theorem mat_refl (H : ℝ) (c : Curve) : N12_1Fin.Mat H c c := ⟨OrderIso.refl _, fun _ => Or.inl rfl⟩

theorem matO_refl (H : ℝ) (z : Output) : MatO H z z :=
  ⟨⟨⟨mat_refl H _, mat_refl H _⟩, mat_refl H _, mat_refl H _⟩, mat_refl H _⟩

theorem mat_mono {H H' : ℝ} (h0 : 0 < H) (h : H ≤ H') {c d : Curve} (hm : N12_1Fin.Mat H c d) : N12_1Fin.Mat H' c d := by
  obtain ⟨e, he⟩ := hm
  exact ⟨e, fun t => (he t).imp id fun h1 => ⟨N12_1Fin.band_mono h0 h h1.1, N12_1Fin.band_mono h0 h h1.2⟩⟩

theorem matO_mono {H H' : ℝ} (h0 : 0 < H) (h : H ≤ H') {z t : Output} (hm : MatO H z t) : MatO H' z t :=
  ⟨⟨⟨mat_mono h0 h hm.1.1.1, mat_mono h0 h hm.1.1.2⟩, mat_mono h0 h hm.1.2.1, mat_mono h0 h hm.1.2.2⟩, mat_mono h0 h hm.2⟩

/-- Paths with the same past, near outputs and near futures are near. -/
theorem glue_mat {φ : StripRow → Walks} {H : ℝ} {M : ℕ} {y : Pst} {z t : Output} {f g : ℕ → Output} (h1 : MatO H z t)
    (h2 : ∀ i ≤ M, MatO H (f i) (g i)) : MatT M H (glue φ (y, z) f) (glue φ (y, t) g) := by
  intro j hj
  match j with
  | Int.ofNat 0 => exact ⟨h1.1, mat_refl H _⟩
  | Int.ofNat 1 => exact ⟨(h2 0 (Nat.zero_le _)).1, h1.2⟩
  | Int.ofNat (i + 2) =>
    have h3 : ((i + 2 : ℕ) : ℤ) ≤ M := (le_abs_self _).trans hj
    have h4 : i + 2 ≤ M := by exact_mod_cast h3
    exact ⟨(h2 (i + 1) (by omega)).1, (h2 i (by omega)).2⟩
  | Int.negSucc i => exact ⟨(matO_refl H (φ (y.2 i), (y.2 i).1)).1, mat_refl H _⟩

theorem glue_fine {φ : StripRow → Walks} {y : Pst} {z t : Output} {f g : ℕ → Output} (hz : FineO z) (ht : FineO t)
    (h : Fine (glue φ (y, z) f)) (hg : ∀ i, FineO (g i)) : Fine (glue φ (y, t) g) := by
  intro j
  match j with
  | Int.ofNat 0 => exact ⟨ht.1, (h 0).2⟩
  | Int.ofNat 1 => exact ⟨(hg 0).1, ht.2⟩
  | Int.ofNat (i + 2) => exact ⟨(hg (i + 1)).1, (hg i).2⟩
  | Int.negSucc i => exact h (Int.negSucc i)

theorem fine_fut {φ : StripRow → Walks} {a : Pst × Output} {f : ℕ → Output} (h : Fine (glue φ a f)) (i : ℕ) : FineO (f i) :=
  ⟨by cases i with
    | zero => exact (h 1).1
    | succ i => exact (h (Int.ofNat (i + 2))).1, (h (Int.ofNat (i + 2))).2⟩

theorem fine_now {φ : StripRow → Walks} {a : Pst × Output} {f : ℕ → Output} (h : Fine (glue φ a f)) : FineO a.2 := ⟨(h 0).1, (h 1).2⟩

end IGBlueprint.Lib.N12_2Fin
