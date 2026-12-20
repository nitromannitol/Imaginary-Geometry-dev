import IGBlueprint.Lib.N29_2HeightOrder

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open N29_1

/-- A real-valued finite observable under an invariant probability law cannot drift down
by a uniform positive amount at every step. Bounded arctangents avoid moment assumptions. -/
theorem no_negative_drift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {A : Ω → ℝ} (hA : Measurable A)
    {d : ℝ} (hd : 0 < d) : ¬ (∀ᵐ ω ∂μ, A (T ω) ≤ A ω - d) := by
  intro h
  let g := fun ω => Real.arctan (A ω)
  have hg : Measurable g := Real.continuous_arctan.measurable.comp hA
  have hgi : Integrable g μ := (integrable_const (Real.pi / 2)).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.arctan_mem_Ioo (A ω)).1.le, (Real.arctan_lt_pi_div_two _).le⟩)
  have hcomp : Integrable (g ∘ T) μ := hT.integrable_comp_of_integrable hgi
  have hlt : ∀ᵐ ω ∂μ, g (T ω) < g ω := h.mono fun ω hω =>
    Real.arctan_strictMono (hω.trans_lt (sub_lt_self _ hd))
  have he : ∫ ω, (g ∘ T) ω ∂μ = ∫ ω, g ω ∂μ := by
    change (∫ ω, g (T ω) ∂μ) = _
    rw [← integral_map hT.measurable.aemeasurable hg.aestronglyMeasurable, hT.map_eq]
  have heq := (integral_eq_iff_of_ae_le hcomp hgi (hlt.mono fun _ h => h.le)).1 he
  obtain ⟨ω, hω, heω⟩ := (hlt.and heq).exists
  exact hω.ne heω

/-- The lower probe height detects an impossible downward order of a stationary line family
with a positive shift of the real height class. The offset relation is the canonical-section
identity, and no integrability of the line's height is required. -/
theorem no_downward_order_of_height_class_shift {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (f g : Ω → ℝ → ℂ)
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (u : Ω → ℝ) (hu : Measurable u) (k : Ω → ℤ)
    (hoffset : ∀ᵐ ω ∂μ, u (T ω) = u ω + d - (k ω : ℝ))
    (hf : ∀ᵐ ω ∂μ, ProperLine (f ω)) (hg : ∀ᵐ ω ∂μ, ProperLine (g ω))
    (htrans : ∀ᵐ ω ∂μ, range (g ω) =
      (fun z => z + (((k ω : ℝ) * c : ℝ) : ℂ) * Complex.I) '' range (f (T ω))) :
    ¬ (∀ᵐ ω ∂μ, Above (g ω) (f ω)) := by
  obtain ⟨M, hM, hheight⟩ := exists_measurable_lowerHeight hc f hfm
  let A := fun ω => (M ω : ℝ) - u ω
  have hA : Measurable A := ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hM).sub hu
  intro hbad
  apply no_negative_drift hT hA hd
  have hfT : ∀ᵐ ω ∂μ, ProperLine (f (T ω)) :=
    ae_of_ae_map hT.measurable.aemeasurable (p := fun ω => ProperLine (f ω)) (by rwa [hT.map_eq])
  filter_upwards [hf, hg, hfT, htrans, hoffset, hbad] with ω hfω hgω hfT htr ho hbadω
  have hh := lowerHeight_le hc hgω hfω hbadω
  rw [lowerHeight_translate hc hfT hgω (k ω) htr, ← hheight _ hfT, ← hheight _ hfω] at hh
  have hh' : (M (T ω) : ℝ) + (k ω : ℝ) ≤ M ω := by exact_mod_cast hh
  change (M (T ω) : ℝ) - u (T ω) ≤ (M ω : ℝ) - u ω - d
  linarith

/-- An upward order beyond the next deck is impossible when the positive shift is less than
one period. The same stationary observable would then drift upward by at least `1-d`. -/
theorem no_order_above_next_deck_of_height_class_shift {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {c d : ℝ} (hc : 0 < c) (hd : d < 1) (f g F : Ω → ℝ → ℂ)
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (u : Ω → ℝ) (hu : Measurable u) (k : Ω → ℤ)
    (hoffset : ∀ᵐ ω ∂μ, u (T ω) = u ω + d - (k ω : ℝ))
    (hf : ∀ᵐ ω ∂μ, ProperLine (f ω)) (hg : ∀ᵐ ω ∂μ, ProperLine (g ω))
    (hF : ∀ᵐ ω ∂μ, ProperLine (F ω))
    (htrans : ∀ᵐ ω ∂μ, range (g ω) =
      (fun z => z + (((k ω : ℝ) * c : ℝ) : ℂ) * Complex.I) '' range (f (T ω)))
    (hnext : ∀ᵐ ω ∂μ, range (F ω) = (fun z => z + (c : ℂ) * Complex.I) '' range (f ω)) :
    ¬ (∀ᵐ ω ∂μ, Above (F ω) (g ω)) := by
  obtain ⟨M, hM, hheight⟩ := exists_measurable_lowerHeight hc f hfm
  let A := fun ω => u ω - (M ω : ℝ)
  have hA : Measurable A := hu.sub ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hM)
  have hfT : ∀ᵐ ω ∂μ, ProperLine (f (T ω)) :=
    ae_of_ae_map hT.measurable.aemeasurable (p := fun ω => ProperLine (f ω)) (by rwa [hT.map_eq])
  intro hbad
  apply no_negative_drift hT hA (sub_pos.2 hd)
  filter_upwards [hf, hg, hF, hfT, htrans, hnext, hoffset, hbad] with ω hfω hgω hFω hfTω htr hn ho hbadω
  have hh := lowerHeight_le hc hFω hgω hbadω
  have hFn : lowerHeight c (F ω) = lowerHeight c (f ω) + 1 :=
    lowerHeight_translate hc hfω hFω 1 (by simpa only [Int.cast_one, one_mul] using hn)
  rw [hFn, lowerHeight_translate hc hfTω hgω (k ω) htr, ← hheight _ hfTω, ← hheight _ hfω] at hh
  have hh' : (M ω : ℝ) + 1 ≤ (M (T ω) : ℝ) + (k ω : ℝ) := by exact_mod_cast hh
  change u (T ω) - (M (T ω) : ℝ) ≤ u ω - (M ω : ℝ) - (1-d)
  linarith

end IGBlueprint.Lib.N29_2
