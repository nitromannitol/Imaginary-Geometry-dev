import MoT.S05M6D
import MoT.Anc6Def
import MoT.S05M6A

/-!
# 5.M6, part E: the conditional law of the field

`exists_condLaw`: a regular conditional law, with a random parameter put into the test function.
`free_of_family`: a law with the characters of the free field on a countable family is the law of the free
field plus the mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M6

open MoT.S03F1 MoT.Anc6

variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Regular conditional law** `κ ω` of `h` given `𝒟`: bounded functions of `(ω, y)`, known from `𝒟` in `ω`,
are integrated with `ω` frozen. -/
theorem exists_condLaw {Y : Type} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (hm : 𝒟 ≤ mΩ)
    [IsProbabilityMeasure P] {h : Ω → Y} (hh : AEMeasurable h P) :
    ∃ κ : Ω → Measure Y, (∀ ω, IsProbabilityMeasure (κ ω)) ∧
      ∀ Φ : Ω × Y → ℂ, Measurable[(star 𝒟 P).prod mY] Φ → (∀ q, ‖Φ q‖ ≤ 1) →
        P[fun ω => Φ (ω, h ω) | 𝒟] =ᵐ[P] fun ω => ∫ y, Φ (ω, y) ∂κ ω := by
  let κ : @Kernel Ω Y 𝒟 mY := @condDistrib Ω Ω Y _ _ _ mΩ 𝒟 h id P _
  have hκ : @IsMarkovKernel Ω Y 𝒟 mY κ := by unfold κ; infer_instance
  refine ⟨fun ω => κ ω, fun ω => hκ.isProbabilityMeasure ω, fun Φ hΦ hb => ?_⟩
  obtain ⟨g, hg, hgΦ⟩ := prod_version hΦ
  have he : (fun ω => Φ (ω, h ω)) =ᵐ[P] fun ω => g (ω, h ω) := hgΦ.mono fun ω hω => hω (h ω)
  have hgm : AEMeasurable (fun ω => g (ω, h ω)) P := by
    have h1 : Measurable g := hg.mono (sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl) le_rfl
    exact h1.comp_aemeasurable (aemeasurable_id.prodMk hh)
  have hi : Integrable (fun ω => g (ω, h ω)) P := by
    refine Integrable.of_bound hgm.aestronglyMeasurable 1 ?_
    filter_upwards [he] with ω hω
    rw [← hω]; exact hb _
  have h2 := @condExp_prod_ae_eq_integral_condDistrib Ω Ω Y ℂ _ _ _ _ mΩ P _ id h 𝒟 g _ _
    (measurable_id'' hm) hh hg.stronglyMeasurable hi
  rw [MeasurableSpace.comap_id] at h2
  refine (condExp_congr_ae he).trans (h2.trans ?_)
  filter_upwards [hgΦ] with ω hω
  exact integral_congr_ae (Eventually.of_forall fun y => (hω y).symm)

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  rw [cis_eq, cis_eq, cis_eq, ← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_mul_charGaussian (a b v : ℝ) : cis a * charGaussian b v = charGaussian (a + b) v := by
  rw [cis_eq, charGaussian, charGaussian, ← Complex.exp_add]; congr 1; push_cast; ring

section
variable {U : Window} {K : ℂ → ℂ → ℝ} {m : ℂ → ℝ}

/-- The characters of a law which is free plus a mean. -/
theorem free_iff {ν : Measure (Fld U)} [IsProbabilityMeasure ν] (hm : LocallyIntegrableOn m (points U))
    (h : ∀ φ : Test U, ∫ z, φ z = 0 → ∫ y, cis (y φ) ∂ν = charGaussian (∫ z, m z * φ z) (pair K φ φ)) :
    IsFree U K ν (fun y => y - regular U m) := by
  refine ⟨inferInstance, (Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_).aemeasurable, fun φ hφ => ?_⟩
  · exact (LQGMetric.measurable_distOn_apply φ).sub_const (regular U m φ)
  · have e : ∀ y : Fld U, cis ((y - regular U m) φ) = cis (-∫ z, m z * φ z) * cis (y φ) := fun y => by
      rw [← cis_add, ← S03F4.regular_eval hm]
      congr 1
      show y φ - regular U m φ = _
      ring
    simp only [e]
    rw [integral_const_mul, h φ hφ, cis_mul_charGaussian, neg_add_cancel]

end

/-- **The conditional law of the field given `𝒟`** on the event `E`. -/
theorem exists_freeLaw {E : Set Ω} {U : Window} {K : ℂ → ℂ → ℝ} {M : Ω → ℂ → ℝ} {h : Ω → Fld U}
    (hh : FreeGivenOn 𝒟 P E U K M h) (hK : Ker U K)
    (hM : ∀ᵐ ω ∂P, ω ∈ E → LocallyIntegrableOn (M ω) (points U)) :
    ∃ κ : Ω → Measure (Fld U), (∀ ω, IsProbabilityMeasure (κ ω)) ∧
      (∀ᵐ ω ∂P, ω ∈ E → ∀ φ : Test U, ∫ z, φ z = 0 →
        ∫ y, cis (y φ) ∂κ ω = charGaussian (∫ z, M ω z * φ z) (pair K φ φ)) ∧
      ∀ Φ : Ω × Fld U → ℂ, Measurable[(star 𝒟 P).prod inferInstance] Φ → (∀ q, ‖Φ q‖ ≤ 1) →
        ∀ᵐ ω ∂P, ω ∈ E → (P[E.indicator fun ω => Φ (ω, h ω) | 𝒟]) ω = ∫ y, Φ (ω, y) ∂κ ω := by
  have hP := hh.prob
  have hE : MeasurableSet E := hh.le _ hh.event
  have hh' : AEMeasurable (E.indicator h) P := (aemeasurable_indicator_iff hE).2 hh.meas
  obtain ⟨κ, hκ, h1⟩ := exists_condLaw hh.le hh'
  have h2 : ∀ Φ : Ω × Fld U → ℂ, Measurable[(star 𝒟 P).prod inferInstance] Φ → (∀ q, ‖Φ q‖ ≤ 1) →
      ∀ᵐ ω ∂P, ω ∈ E → (P[E.indicator fun ω => Φ (ω, h ω) | 𝒟]) ω = ∫ y, Φ (ω, y) ∂κ ω := by
    intro Φ hΦ hb
    have e : (E.indicator fun ω => Φ (ω, h ω)) = E.indicator fun ω => Φ (ω, E.indicator h ω) :=
      indicator_congr fun ω hω => by rw [indicator_of_mem hω]
    have hm : AEMeasurable (fun ω => Φ (ω, E.indicator h ω)) P := by
      obtain ⟨g, hg, hgΦ⟩ := prod_version hΦ
      have h1 : Measurable g := hg.mono (sup_le_sup (MeasurableSpace.comap_mono hh.le) le_rfl) le_rfl
      exact (h1.comp_aemeasurable (aemeasurable_id.prodMk hh')).congr (hgΦ.mono fun ω hω => (hω _).symm)
    have hi : Integrable (fun ω => Φ (ω, E.indicator h ω)) P :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => hb _)
    rw [e]
    filter_upwards [condExp_indicator hi hh.event, h1 Φ hΦ hb] with ω a1 a2 hω
    rw [a1, indicator_of_mem hω, a2]
  refine ⟨κ, hκ, ?_, h2⟩
  obtain ⟨e, he0, he⟩ := exists_family U
  have h3 : ∀ i, ∀ᵐ ω ∂P, ω ∈ E →
      ∫ y, cis (y (e i)) ∂κ ω = charGaussian (∫ z, M ω z * e i z) (pair K (e i) (e i)) := fun i => by
    filter_upwards [hh.char (e i) (he0 i), h2 (fun q => cis (q.2 (e i)))
      (continuous_cis.measurable.comp ((LQGMetric.measurable_distOn_apply (e i)).comp
        (@measurable_snd _ _ (star 𝒟 P) _))) fun q => (norm_cis _).le] with ω a1 a2 hω
    rw [← a2 hω, a1 hω]
  filter_upwards [ae_all_iff.2 h3, hM] with ω a1 a2 hω
  have := hκ ω
  exact he _ _ (continuous_char (κ ω)) (fun n => continuous_charGaussian.comp
    ((continuous_mean (a2 hω) n).prodMk (continuous_pair hK n))) fun i => a1 i hω

end MoT.S05M6
