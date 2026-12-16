import IGBlueprint.Lib.N5_2S
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Pockets

/-!
# Node 5.2: chordal facts on the translated boundary lines

The pocket steps of IG.tex 1988-2054 read the boundary line `A` from `u` after the translation by
`−u`, as in `StrictBase` and `JoinsInside`. Here every almost sure property of the chordal law of a
legal word is moved to that translated curve (`ae_chordal_flow`, `ae_chordal_boundary`). The proof
uses the stage transfer `ae_flow_stage`: a stage of infinite lifetime has path `completedTrace a.η ⊤`
(`path_eq_completedTrace`), and translating a completed trace translates its parametrization
(`map_translate_completedTrace`, from `map_ofFun`). With 4.5 clause 3 this gives the pockets of `A`
(`ae_pockets_boundary`, step 2 of the plan).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint

/-- Mapping `ofFun F` by a continuous map of the sphere maps its parametrization. -/
theorem map_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {g : SphereMap}
    (hg : Continuous g) : (Curve.ofFun F).map g = Curve.ofFun (g ∘ F) := by
  have hR : ∀ u : unitInterval, rawOf F u = F u := N1_2.ofFun_spec hF
  have e1 : Curve.ofFun F = Curve.ofRaw (rawOf F) := rfl
  rw [e1, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hg.continuousOn, ← ofFun_raw]
  refine ofFun_congr fun u hu => ?_
  beta_reduce
  rw [projIcc_of_mem _ hu]
  exact congrArg g (hR ⟨u, hu⟩)

theorem continuous_translate (a : ℂ) : Continuous (translate a) :=
  (Homeomorph.addRight a).onePointCongr.continuous

/-- A stage of infinite lifetime has the completed trace of its trace as path. -/
theorem path_eq_completedTrace {a : Stage} (hl : a.life = ⊤) : a.path = completedTrace a.η ⊤ := by
  show Curve.ofFun a.fromTime = Curve.ofFun (ctFun a.η ⊤)
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [Stage.fromTime, ctFun, if_pos hu]
    rw [min_eq_right le_top, ENNReal.toNNReal_coe]
  · simp [Stage.fromTime, Stage.endPoint, ctFun, hu, hl]

/-- Translating a completed trace of infinite lifetime translates its parametrization. -/
theorem map_translate_completedTrace {η : ℝ≥0 → ℂ} (hr : Regular η ⊤) (x : ℝ) :
    (completedTrace η ⊤).map (translate (-x)) = completedTrace (fun t => η t - x) ⊤ := by
  rw [completedTrace_eq, map_ofFun (continuousOn_ctFun hr) (continuous_translate _)]
  show Curve.ofFun _ = Curve.ofFun (ctFun (fun t => η t - x) ⊤)
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [Function.comp_apply, ctFun, if_pos hu, translate, atInfinity, pt,
      OnePoint.map_some]
    rw [← sub_eq_add_neg]
  · simp [ctFun, hu, translate, atInfinity, pole]

/-- **Chordal facts on a legal flow line.** Every almost sure property of the chordal law of a
legal word holds for the completed flow line translated to the origin, whose lifetime is `⊤`. -/
theorem ae_chordal_flow {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} (hleg : (b.word k x θ).legal) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) {p : Curve → Prop}
    (hp : ∀ᵐ c ∂chordal k (b.word k x θ), p c) :
    ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ p ((completedTrace (η ω) (ζ ω)).map (translate (-x))) := by
  have hp' : ∀ᵐ a ∂stageLaw k (b.word k x θ), p a.path :=
    ae_of_ae_map (PathMeasurable.aemeasurable_path hk hleg.1) hp
  filter_upwards [ae_flow_stage hk hleg hF hp', ae_life_top hk hleg hF, ae_continuousOn hF,
    ae_transient hk hleg.1 hF] with ω hs hζ hc ht
  obtain ⟨a, hpa, hla, hηa⟩ := hs
  refine ⟨hζ, ?_⟩
  have hr : Regular (η ω) ⊤ := by
    rw [hζ] at hc ht
    exact ⟨hc, ht⟩
  rw [hζ, map_translate_completedTrace hr x, ← hηa, ← path_eq_completedTrace hla]
  exact hpa

/-- **Chordal facts on a legal boundary line**, translated by its root. -/
theorem ae_chordal_boundary {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} (hleg : (b.word k x θ).legal) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {A : Ω → Curve} (hA : BoundaryLine k b x θ P h A) {p : Curve → Prop}
    (hp : ∀ᵐ c ∂chordal k (b.word k x θ), p c) :
    ∀ᵐ ω ∂P, p ((A ω).map (translate (-x))) := by
  obtain ⟨-, η, ζ, hF, hAe⟩ := hA
  filter_upwards [ae_chordal_flow hk hleg hF hp, hAe] with ω h1 h2
  rw [h2]
  exact h1.2

/-- **(Step 2) The pockets of a legal boundary line**: with 4.5 clause 3 (`h45`), every component
of `H` off the translated trace is the domain of a pocket of the translated curve. -/
theorem ae_pockets_boundary {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} (hleg : (b.word k x θ).legal) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {A : Ω → Curve} (hA : BoundaryLine k b x θ P h A)
    (h45 : ∀ᵐ c ∂chordal k (b.word k x θ), ∀ D, IsComp (H \ c.finiteTrace) D →
      ∃ p : Pocket, p.ofChord c ∧ D = points p.dom) :
    ∀ᵐ ω ∂P, ∀ D, IsComp (H \ ((A ω).map (translate (-x))).finiteTrace) D →
      ∃ p : Pocket, p.ofChord ((A ω).map (translate (-x))) ∧ D = points p.dom :=
  ae_chordal_boundary hk hleg hA h45


end IGBlueprint.Lib.N5_2
