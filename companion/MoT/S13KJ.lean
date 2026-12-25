import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N80_4FinChn
import MoT.S13KG
import MoT.S13W

/-!
# 13.K, part J: the field of a sector in the chart with left length one

`Rep γ T x ω g`: the left sector at the ray `x` is the surface of `g`, and `g` is good. If almost surely such a `g` exists, then `unitField γ T x`,
the field `g` in its chart with left length one, is a random variable, and its law is `unitWedge γ x` as soon as the sector has the law `wedge γ x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13K

open MoT.Anc MoT.S05M4

variable {γ T x W : ℝ}

/-- The law of the unit chart is read off the law of the surface. -/
theorem unit_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Chain (Bead γ)} {X : Ω → HField}
    {μ : Measure (Chain (Bead γ))} (hS : HasLawOn P S μ) (hX : ∀ᵐ ω ∂P, ∃ g, Gd γ g ∧ S ω = plainBeads γ (RawChain.single g) ∧ X ω = gauged γ g) :
    AEMeasurable X P ∧ ∀ E : Set HField, MeasurableSet E → ∃ C, MeasurableSet C ∧
      (∀ h, Gd γ h → (plainBeads γ (RawChain.single h) ∈ C ↔ gauged γ h ∈ E)) ∧ P (X ⁻¹' E) = μ C := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have key : ∀ E : Set HField, MeasurableSet E → ∃ C, MeasurableSet C ∧
      (∀ h, Gd γ h → (plainBeads γ (RawChain.single h) ∈ C ↔ gauged γ h ∈ E)) ∧ S ⁻¹' C =ᵐ[P] X ⁻¹' E := by
    intro E hE
    obtain ⟨C, hC, h1⟩ := unit_event γ hE
    refine ⟨C, hC, h1, ?_⟩
    filter_upwards [hX] with ω ⟨g, hg, e1, e2⟩
    refine propext ?_
    show S ω ∈ C ↔ X ω ∈ E
    rw [e1, e2]
    exact h1 g hg
  constructor
  · refine NullMeasurable.aemeasurable fun E hE => ?_
    obtain ⟨C, hC, -, h2⟩ := key E hE
    exact (hS.1.nullMeasurableSet_preimage hC).congr h2
  · intro E hE
    obtain ⟨C, hC, h1, h2⟩ := key E hE
    refine ⟨C, hC, h1, ?_⟩
    rw [← measure_congr h2, ← hS.2, Measure.map_apply_of_aemeasurable hS.1 hC]

theorem unit_eq {h : HField} (H : Gd γ h) : unitChart γ (.len .left) h = gauged γ h := by
  obtain ⟨x, hx⟩ := H.root
  rw [unitChart_eq hx, gauged_eq hx]

/-- If the surface is a thick wedge, the field in the unit chart is the unit wedge. -/
theorem unit_law_wedge (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Chain (Bead γ)} {X : Ω → HField}
    (hS : HasLawOn P S (wedge γ W)) (hX : ∀ᵐ ω ∂P, ∃ g, Gd γ g ∧ S ω = plainBeads γ (RawChain.single g) ∧ X ω = gauged γ g) :
    P.map X = unitWedge γ W (.len .left) := by
  obtain ⟨h1, h2⟩ := unit_law hS hX
  have hu := (S13W.wedge_continuity hγ).1 W hW
  ext E hE
  obtain ⟨C, hC, h3, h4⟩ := h2 E hE
  have hm : Measurable (plainBeads γ ∘ (RawChain.single : HField → _)) := (measurable_plainBeads γ).comp RawChain.measurable_single
  rw [Measure.map_apply_of_aemeasurable h1 hE, h4, unitWedge, Measure.map_apply_of_aemeasurable hu hE, wedge, rawWedge, ite_eq_left hW,
    Measure.map_map (measurable_plainBeads γ) RawChain.measurable_single, Measure.map_apply hm hC]
  refine measure_congr ?_
  filter_upwards [ae_gd hγ hW] with h hh
  refine propext ?_
  show plainBeads γ (RawChain.single h) ∈ C ↔ unitChart γ (.len .left) h ∈ E
  rw [unit_eq hh]
  exact h3 h hh

/-- A thick wedge from its unit chart. -/
theorem wedge_of_unit (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) :
    (unitWedge γ W (.len .left)).map (fun h => plainBeads γ (RawChain.single h)) = wedge γ W := by
  have hu := (S13W.wedge_continuity hγ).1 W hW
  have hm : Measurable fun h : HField => plainBeads γ (RawChain.single h) := (measurable_plainBeads γ).comp RawChain.measurable_single
  rw [unitWedge, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hu, wedge, rawWedge, ite_eq_left hW,
    Measure.map_map (measurable_plainBeads γ) RawChain.measurable_single]
  refine Measure.map_congr ?_
  filter_upwards [ae_gd hγ hW] with h hh
  show plainBeads γ (RawChain.single (unitChart γ (.len .left) h)) = plainBeads γ (RawChain.single h)
  rw [unit_eq hh]
  exact plainBeads_dil γ (place'_pos γ h) h

/-! ## The limit of the laws -/

/-- **Convergence of the fields on tests gives the law of the limit**, by the continuity of the unit wedge in the weight. -/
theorem limit_law (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → HField} {X₀ : Ω → HField}
    {w : ℕ → ℝ} (hw : ∀ n, γ ^ 2 / 2 ≤ w n) (hw₀ : Tendsto w atTop (𝓝 (γ ^ 2 / 2))) (hX : ∀ n, AEMeasurable (X n) P) (hX₀ : AEMeasurable X₀ P)
    (hl : ∀ n, P.map (X n) = unitWedge γ (w n) (.len .left)) (hc : ∀ φ : HTest, ∀ᵐ ω ∂P, Tendsto (fun n => X n ω φ) atTop (𝓝 (X₀ ω φ))) :
    P.map X₀ = unitWedge γ (γ ^ 2 / 2) (.len .left) := by
  have hu := (S13W.wedge_continuity hγ).1 _ le_rfl
  have : IsProbabilityMeasure (P.map X₀) := (Measure.isProbabilityMeasure_map_iff hX₀).2 inferInstance
  have : IsProbabilityMeasure (unitWedge γ (γ ^ 2 / 2) (.len .left)) := (Measure.isProbabilityMeasure_map_iff hu).2 inferInstance
  have ev : ∀ φ : HTest, Measurable fun h : HField => h φ := fun φ => S03F1.measurable_eval φ
  have key : ∀ (φ : HTest) (f : BoundedContinuousFunction (Fin 1 → ℝ) ℝ),
      ∫ h, f (fun _ => h φ) ∂P.map X₀ = ∫ h, f (fun _ => h φ) ∂unitWedge γ (γ ^ 2 / 2) (.len .left) := by
    intro φ f
    have hm : Measurable fun h : HField => f (fun _ => h φ) := f.continuous.measurable.comp (measurable_pi_iff.2 fun _ => ev φ)
    have h1 : Tendsto (fun n => ∫ h, f (fun _ => h φ) ∂P.map (X n)) atTop (𝓝 (∫ h, f (fun _ => h φ) ∂unitWedge γ (γ ^ 2 / 2) (.len .left))) := by
      simp only [hl]
      exact ((S13W.wedge_continuity hγ).2 1 (fun _ => φ) f).comp (tendsto_nhdsWithin_iff.2 ⟨hw₀, Eventually.of_forall hw⟩)
    have h2 : Tendsto (fun n => ∫ h, f (fun _ => h φ) ∂P.map (X n)) atTop (𝓝 (∫ h, f (fun _ => h φ) ∂P.map X₀)) := by
      rw [integral_map hX₀ hm.aestronglyMeasurable]
      have e : ∀ n, ∫ h, f (fun _ => h φ) ∂P.map (X n) = ∫ ω, f (fun _ => X n ω φ) ∂P := fun n => integral_map (hX n) hm.aestronglyMeasurable
      simp only [e]
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => (hm.comp_aemeasurable (hX n)).aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm _) ?_
      filter_upwards [hc φ] with ω hω
      exact (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun _ => hω)
    exact tendsto_nhds_unique h2 h1
  let fc : BoundedContinuousFunction (Fin 1 → ℝ) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun v => Real.cos (v 0))
    (Real.continuous_cos.comp (continuous_apply 0)) 1 fun v => Real.abs_cos_le_one _
  let fs : BoundedContinuousFunction (Fin 1 → ℝ) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun v => Real.sin (v 0))
    (Real.continuous_sin.comp (continuous_apply 0)) 1 fun v => Real.abs_sin_le_one _
  have hint : ∀ (μ : Measure HField) [IsProbabilityMeasure μ] (φ : HTest), ∫ h, cis (h φ) ∂μ =
      ((∫ h, fc (fun _ => h φ) ∂μ : ℝ) : ℂ) + ((∫ h, fs (fun _ => h φ) ∂μ : ℝ) : ℂ) * Complex.I := by
    intro μ _ φ
    have i1 : Integrable (fun h : HField => fc (fun _ => h φ)) μ :=
      Integrable.of_bound (fc.continuous.measurable.comp (measurable_pi_iff.2 fun _ => ev φ)).aestronglyMeasurable ‖fc‖
        (Eventually.of_forall fun h => fc.norm_coe_le_norm _)
    have i2 : Integrable (fun h : HField => fs (fun _ => h φ)) μ :=
      Integrable.of_bound (fs.continuous.measurable.comp (measurable_pi_iff.2 fun _ => ev φ)).aestronglyMeasurable ‖fs‖
        (Eventually.of_forall fun h => fs.norm_coe_le_norm _)
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add i1.ofReal (i2.ofReal.mul_const _)]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    show cis (h φ) = ((Real.cos (h φ) : ℝ) : ℂ) + ((Real.sin (h φ) : ℝ) : ℂ) * Complex.I
    rw [cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  refine S03F1.fld_law_ext fun φ => ?_
  rw [hint, hint, key φ fc, key φ fs]

end MoT.S13K
