import IGBlueprint.Lib.PrintedP5A4Factor
import IGBlueprint.Lib.PrintedP5A4Help

/-!
# IG IV, Theorem 1.7: three facts on measurability

* `exists_measurable_subset_image`: if a measurable map on a standard Borel space takes its values in a set on a set
  of full measure, then a measurable set of full measure for the image law lies in the image.
* `exists_version`: a variable with values in a standard Borel space, all of whose events are known from a sigma
  algebra, has a version which is measurable for this sigma algebra.
* `fld_eq_of_cis`: a field is determined by the unit numbers of the small multiples of countably many tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real
open IGBlueprint IGBlueprint.Lib LQGMetric

namespace IGBlueprint.PrintedP5.PrintedP5A4Borel

/-- The case of a continuous map. -/
private theorem compact_image {Ω Y : Type} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] {y : Ω → Y} (hc : Continuous y) {E : Set Ω} (hE : MeasurableSet E)
    (h0 : μ Eᶜ = 0) : ∃ B : Set Y, MeasurableSet B ∧ B ⊆ y '' E ∧ μ.map y Bᶜ = 0 := by
  have hex : ∀ n : ℕ, ∃ K, K ⊆ E ∧ IsCompact K ∧ μ E < μ K + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n =>
    hE.exists_isCompact_lt_add (measure_ne_top _ _) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  choose K hKE hKc hK using hex
  have hB : MeasurableSet (⋃ n, y '' K n) := MeasurableSet.iUnion fun n => ((hKc n).image hc).measurableSet
  refine ⟨⋃ n, y '' K n, hB, iUnion_subset fun n => image_mono (hKE n), ?_⟩
  rw [Measure.map_apply hc.measurable hB.compl]
  have hle : ∀ n : ℕ, μ (y ⁻¹' (⋃ n, y '' K n)ᶜ) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n => by
    have h1 : y ⁻¹' (⋃ n, y '' K n)ᶜ ⊆ (E \ K n) ∪ Eᶜ := fun x hx => by
      by_cases hxE : x ∈ E
      · exact Or.inl ⟨hxE, fun hxK => hx (mem_iUnion.2 ⟨n, x, hxK, rfl⟩)⟩
      · exact Or.inr hxE
    have h2 : μ (E \ K n) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [measure_sdiff (hKE n) (hKc n).measurableSet.nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_le_iff_left.2 (hK n).le
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [h0, add_zero]
    exact h2
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

/-- **A measurable set of full measure inside an image.** -/
theorem exists_measurable_subset_image {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ] {y : Ω → Y} (hy : Measurable y)
    {E : Set Ω} (hE : ∀ᵐ h ∂μ, h ∈ E) :
    ∃ B : Set Y, MeasurableSet B ∧ B ⊆ y '' E ∧ ∀ᵐ v ∂μ.map y, v ∈ B := by
  set E' : Set Ω := (toMeasurable μ Eᶜ)ᶜ with hE'
  have hE'm : MeasurableSet E' := (measurableSet_toMeasurable _ _).compl
  have hE'E : E' ⊆ E := fun h hh => by_contra fun h1 => hh (subset_toMeasurable _ _ h1)
  have h0 : μ E'ᶜ = 0 := by
    rw [hE', compl_compl, measure_toMeasurable]
    exact ae_iff.1 hE
  obtain ⟨tΩ, hbΩ, hpΩ⟩ := StandardBorelSpace.polish (α := Ω)
  obtain ⟨tY, hbY, hpY⟩ := StandardBorelSpace.polish (α := Y)
  have hm : (inferInstance : MeasurableSpace Ω) = @borel Ω tΩ := hbΩ.measurable_eq
  obtain ⟨t', hle, hc, hP⟩ := hy.exists_continuous
  have hbor : @BorelSpace Ω t' _ := @BorelSpace.mk Ω t' _
    (hm.trans (MeasureTheory.borel_eq_borel_of_le hP hpΩ hle).symm)
  obtain ⟨B, hB, hBE, hB0⟩ := @compact_image Ω Y t' hP _ hbor tY _ _ hbY μ _ y hc E' hE'm h0
  exact ⟨B, hB, hBE.trans (image_mono hE'E), ae_iff.2 hB0⟩

/-- **A version of a known variable.** -/
theorem exists_version {Ω β : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {P : Measure Ω} {X : Ω → β}
    (h : ∀ B : Set β, MeasurableSet B → Known P G (X ⁻¹' B)) :
    ∃ X' : Ω → β, Measurable[G] X' ∧ X =ᵐ[P] X' := by
  have hk : ∀ B : Set β, MeasurableSet B → Known P (MeasurableSpace.comap (id : Ω → Ω) G) (X ⁻¹' B) := by
    intro B hB
    rw [MeasurableSpace.comap_id]
    exact h B hB
  exact @exists_factor Ω Ω β mΩ G _ _ _ P id X hk

/-- A real number is determined by the unit numbers of its small multiples. -/
theorem eq_of_cis_scaled {a b : ℝ} (h : ∀ n : ℕ, cis (1 / ((n : ℝ) + 1) * a) = cis (1 / ((n : ℝ) + 1) * b)) :
    a = b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max |a| |b|)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ∀ c : ℝ, |c| < n → (cis (1 / ((n : ℝ) + 1) * c)).arg = 1 / ((n : ℝ) + 1) * c := by
    intro c hc
    have h1 : |1 / ((n : ℝ) + 1) * c| < 1 := by
      rw [abs_mul, abs_of_pos (one_div_pos.2 hn1), one_div_mul_eq_div, div_lt_one hn1]
      linarith
    have h2 := abs_lt.1 h1
    have h3 := Real.pi_gt_three
    unfold cis
    rw [Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have e := congrArg Complex.arg (h n)
  rw [key a ((le_max_left _ _).trans_lt hn), key b ((le_max_right _ _).trans_lt hn)] at e
  exact mul_left_cancel₀ (one_div_pos.2 hn1).ne' e

/-- **A field from the unit numbers of countably many tests.** -/
theorem fld_eq_of_cis {V : Window} {S T : Fld V}
    (h : ∀ (j : ℕ × ℕ) (n : ℕ), cis (S ((1 / ((n : ℝ) + 1)) • distGen V j)) = cis (T ((1 / ((n : ℝ) + 1)) • distGen V j))) :
    S = T := by
  refine injective_distOn_pairings V (funext fun j => ?_)
  refine eq_of_cis_scaled fun n => ?_
  have e := h j n
  rwa [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e

end IGBlueprint.PrintedP5.PrintedP5A4Borel
