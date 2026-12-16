import IGBlueprint.Lib.N25_2CM
import InteractingSLE.GFF.Markov
import InteractingSLE.WangWu.ReverseContactMartFilt2Markov

/-!
# Node 25.2, (R1): Markov decomposition of the proper field

"In a slightly larger relatively compact open set decompose either field into Dirichlet noise and an
independent harmonic `H`" (IG.tex 10381-10383), for the proper field.

* `gff_iff`: `GFF P h m` says that `h − m` is a zero-boundary field (Leo's `IsZeroBoundaryGFF`).
* `gff_gffLaw`: on an admissible window the proper field exists, so `gffLaw U m` is its law
  (zero-boundary field from Leo's whole-plane field and SCC's version, as in Leo's
  `exists_markovMap`).
* `isZeroBoundaryGFF_gffLaw_zero`: `gffLaw W 0` is the law of the zero-boundary field on `W`.
* `proper_markov` (R1): for `W ≤ U`, the restriction of the proper field to `W` has law
  `addLaw (gffLaw W 0) ρ`, with `ρ` carried by distributions that are harmonic functions on `W`
  (Leo's `exists_markovMap`, Proposition 3.1 of the specification).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open LQGMetric InteractingSLE.GFF

variable {U W : Window}

theorem fld_ext {T S : Fld W} (h : ∀ φ : Test W, T φ = S φ) : T = S :=
  ContinuousLinearMap.ext h

theorem regular_zero (W : Window) : regular W (fun _ => 0) = 0 :=
  fld_ext fun φ => by
    rw [regular_apply (f := fun _ => (0 : ℝ)) locallyIntegrableOn_zero]
    simp

theorem measurable_sub_fld (c : Fld W) : Measurable fun T : Fld W => T - c :=
  measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).sub_const (c φ)

/-- `GFF P h m` says that `h − m` is a zero-boundary field. -/
theorem gff_iff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) :
    GFF P h m ↔ IsProbabilityMeasure P ∧ Measurable h ∧
      IsZeroBoundaryGFF U (fun ω => h ω - regular U m) P := by
  have he : (fun φ ω => (h ω - regular U m) φ) = fun (φ : Test U) ω => h ω φ - ∫ z, m z * φ z := by
    funext φ ω
    rw [show (h ω - regular U m) φ = h ω φ - regular U m φ from rfl, regular_apply hm]
  constructor
  · rintro ⟨hP, hh, hX⟩
    refine ⟨hP, hh, (measurable_sub_fld _).comp hh, ?_⟩
    rw [he]
    exact hX
  · rintro ⟨hP, hh, hZ⟩
    refine ⟨hP, hh, ?_⟩
    have := hZ.process
    rw [he] at this
    exact this

/-- A zero-boundary field on an admissible open set exists. -/
theorem exists_zb (hU : ZBAdmissible U) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (A : Ω → Fld U),
      IsProbabilityMeasure P ∧ IsZeroBoundaryGFF U A P := by
  obtain ⟨Ω, _, P, h, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  obtain ⟨hzD, -, -, hzDm, hzDae, -⟩ := exists_markovMap_of_wholePlane hh (le_refl U) hU
  exact ⟨Ω, _, P, _, hP,
    SupercriticalConformalCovariance.Markov.isZeroBoundaryGFF_restrict_of_version hh hU hzDm hzDae⟩

/-- On an admissible window, `gffLaw U m` is the law of a proper field. -/
theorem gff_gffLaw (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U)) :
    GFF (gffLaw U m) id m := by
  obtain ⟨Ω, _, P, A, hP, hA⟩ := exists_zb hU
  have hf : Measurable fun ω => A ω + regular U m :=
    (measurable_add_fld (regular U m)).comp hA.measurable
  have hex : ∃ ν : Measure (Fld U), GFF ν id m := by
    refine ⟨P.map (fun ω => A ω + regular U m), ?_⟩
    have hP' : IsProbabilityMeasure (P.map fun ω => A ω + regular U m) :=
      inferInstance
    refine (gff_iff hm).2 ⟨hP', measurable_id, ?_⟩
    refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hA
      (measurable_sub_fld _) ?_
    show (P.map fun ω => A ω + regular U m).map (fun T => T - regular U m) = P.map A
    rw [Measure.map_map (measurable_sub_fld _) hf]
    congr 1
    funext ω
    simp
  exact Classical.epsilon_spec hex

theorem isZeroBoundaryGFF_gffLaw (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) :
    IsZeroBoundaryGFF U (fun T => T - regular U m) (gffLaw U m) :=
  ((gff_iff hm).1 (gff_gffLaw hU hm)).2.2

theorem isProbabilityMeasure_gffLaw (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) : IsProbabilityMeasure (gffLaw U m) :=
  ((gff_iff hm).1 (gff_gffLaw hU hm)).1

theorem isZeroBoundaryGFF_gffLaw_zero (hU : ZBAdmissible U) :
    IsZeroBoundaryGFF U id (gffLaw U fun _ => 0) := by
  have h := isZeroBoundaryGFF_gffLaw hU (m := fun _ => 0) locallyIntegrableOn_zero
  simp only [regular_zero, sub_zero] at h
  exact h

/-- `gffLaw W 0` is the law of every zero-boundary field on `W`. -/
theorem map_eq_gffLaw_zero (hW : ZBAdmissible W) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → Fld W} (hA : IsZeroBoundaryGFF W A P) :
    P.map A = gffLaw W fun _ => 0 := by
  rw [hA.map_eq (isZeroBoundaryGFF_gffLaw_zero hW), Measure.map_id]

/-- `restrictField` is Leo's `restrictDist` on a subwindow. -/
theorem restrictField_eq (hWU : W ≤ U) (T : Fld U) : restrictField W T = restrictDist W T := by
  have hasT : ∀ φ : Test W, asTest U φ = testIncl W U φ := fun φ => by
    have hex : ∃ ψ : Test U, ∀ z, ψ z = φ z :=
      ⟨testIncl W U φ, fun z => by rw [coe_testIncl hWU]⟩
    have hspec : ∀ z, asTest U φ z = φ z := by
      unfold asTest
      exact Classical.epsilon_spec hex
    ext z
    rw [hspec z, coe_testIncl hWU]
  have hex : ∃ k : Fld W, ∀ φ : Test W, k φ = T (asTest U φ) :=
    ⟨restrictDist W T, fun φ => by rw [restrictDist_apply, hasT]⟩
  have hspec : ∀ φ : Test W, restrictField W T φ = T (asTest U φ) := by
    unfold restrictField
    exact Classical.epsilon_spec hex
  exact fld_ext fun φ => by rw [hspec, restrictDist_apply, hasT]

theorem measurable_restrictField (hWU : W ≤ U) : Measurable (restrictField (U := U) W) := by
  have : restrictField (U := U) W = restrictDist W := funext (restrictField_eq hWU)
  rw [this]
  exact measurable_restrictDist W

/-- The law of the sum of two independent fields. -/
theorem map_add_eq_addLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → Fld W} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P) :
    P.map (fun ω => X ω + Y ω) = addLaw (P.map X) (P.map Y) := by
  have : MeasurableAdd₂ (Fld W) := measurableAdd₂_fld
  rw [addLaw, ← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY,
    Measure.map_map measurable_add (hX.prodMk hY)]
  rfl

/-- `g φ` is integrable when `g` is continuous on `W` and `φ` is a test on `W`. -/
theorem integrable_mul_test {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) (φ : Test W) :
    Integrable fun z => g z * φ z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  have hsub : tsupport φ ⊆ points W := φ.tsupport_subset
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ)
    (ContinuousOn.integrableOn_compact hK ((hg.mono hsub).mul φ.continuous.continuousOn)) ?_
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem continuousOn_of_harmonic {g : ℂ → ℝ} {A : Set ℂ}
    (hg : InnerProductSpace.HarmonicOnNhd g A) : ContinuousOn g A :=
  fun x hx => (hg x hx).1.continuousAt.continuousWithinAt

/-- **(R1)** The Markov decomposition of the proper field: on `gffLaw U m`, the restriction to
`W ≤ U` is a zero-boundary field `Z` on `W` plus an independent `K` that is almost surely a
harmonic function on `W`. -/
theorem proper_markov (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    (hWU : W ≤ U) :
    ∃ Z K : Fld U → Fld W, Measurable Z ∧ Measurable K ∧
      IsZeroBoundaryGFF W Z (gffLaw U m) ∧ IndepFun Z K (gffLaw U m) ∧
      (∀ᵐ T ∂gffLaw U m, HarmonicDist (K T) (points W)) ∧
      ∀ T, restrictField W T = Z T + K T := by
  have hmc : ContinuousOn m (points U) := continuousOn_of_harmonic hm
  have hml : LocallyIntegrableOn m (points U) := hmc.locallyIntegrableOn U.isOpen.measurableSet
  haveI := isProbabilityMeasure_gffLaw hU hml
  set μ := gffLaw U m
  set A : Fld U → Fld U := fun T => T - regular U m
  have hA : IsZeroBoundaryGFF U A μ := isZeroBoundaryGFF_gffLaw hU hml
  have hW : ZBAdmissible W := zbAdmissible_mono hWU hU
  obtain ⟨G, hGm, hG⟩ := exists_markovMap hWU hU
  have hd := hG hA
  have hAm : Measurable A := hA.measurable
  set X₁ : Fld U → Fld W := fun T => restrictDist W (G (A T))
  set X₂ : Fld U → Fld W := fun T => restrictDist W (A T - G (A T) + regular U m)
  have hX₁ : Measurable X₁ := (measurable_restrictDist W).comp (hGm.comp hAm)
  have hsub : Measurable fun T : Fld U => A T - G (A T) :=
    measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hAm).sub ((measurable_distOn_apply φ).comp (hGm.comp hAm))
  have hX₂ : Measurable X₂ :=
    (measurable_restrictDist W).comp ((measurable_add_fld _).comp hsub)
  have hind : IndepFun X₁ X₂ μ := by
    have := hd.indepFun.comp (measurable_restrictDist W)
      ((measurable_restrictDist W).comp (measurable_add_fld (regular U m)))
    exact this
  have hsplit : ∀ T, restrictField W T = X₁ T + X₂ T := fun T => by
    rw [restrictField_eq hWU]
    refine fld_ext fun φ => ?_
    simp only [X₁, X₂, A, restrictDist_apply]
    show T _ = G (T - regular U m) _ + ((T - regular U m) - G (T - regular U m) + regular U m) _
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    ring_nf
    try rfl
  refine ⟨X₁, X₂, hX₁, hX₂, hd.isZeroBoundaryGFF, hind, ?_, hsplit⟩
  filter_upwards [hd.ae_harmonic] with T ⟨g, hg, hgT⟩
  refine ⟨g + m, fun x hx => (hg x hx).add (hm x (hWU hx)), fun φ _ => ?_⟩
  have h1 : X₂ T φ = restrictDist W (A T - G (A T)) φ + regular U m (testIncl W U φ) := rfl
  rw [h1, hgT φ, regular_apply hml, coe_testIncl hWU, ← integral_add
    (integrable_mul_test (continuousOn_of_harmonic hg) φ)
    (integrable_mul_test (hmc.mono hWU) φ)]
  congr 1
  funext z
  simp only [Pi.add_apply]
  ring

end IGBlueprint.Lib.N25_2
