import IGBlueprint.Lib.N25_3FinFwdA

/-!
# Node 25.3: characters and pinned observations

`det_pin`: an integrable variable whose integrals against the characters of the allowed tests of
`M`, on every event of the window `A`, vanish has conditional mean zero given `A` and the pinned
`M`. In the gauge of turns the observation is the field modulo turns; modulo constants the pinned
characters are characters of tests of mass zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric N25_1Fin N22_1Fin

/-- Determination on rectangles. -/
theorem joint_ext {E Y ι : Type} [MeasurableSpace E] [MeasurableSpace Y] (c : ι → Y → ℂ)
    (hc : ∀ i, Measurable (c i))
    (hdet : ∀ μ ν : Measure Y, IsFiniteMeasure μ → IsFiniteMeasure ν →
      (∀ i, ∫ y, c i y ∂μ = ∫ y, c i y ∂ν) → μ = ν) (μ ν : Measure (E × Y)) (hμ : IsFiniteMeasure μ)
    (hν : IsFiniteMeasure ν)
    (h : ∀ i : {B : Set E // MeasurableSet B} × ι, ∫ p, wt i.1.1 p.1 * c i.2 p.2 ∂μ =
      ∫ p, wt i.1.1 p.1 * c i.2 p.2 ∂ν) : μ = ν := by
  have e : ∀ (ρ : Measure (E × Y)) (B : Set E) (hB : MeasurableSet B) (i : ι),
      ∫ p in Prod.fst ⁻¹' B, c i p.2 ∂ρ = ∫ p, wt B p.1 * c i p.2 ∂ρ := fun ρ B hB i => by
    rw [← integral_indicator (measurable_fst hB)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show _ = ((B.indicator (fun _ => (1 : ℝ)) p.1 : ℝ) : ℂ) * c i p.2
    by_cases hp : p.1 ∈ B
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' B from hp), indicator_of_mem hp,
        Complex.ofReal_one, one_mul]
    · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' B from hp), indicator_of_notMem hp,
        Complex.ofReal_zero, zero_mul]
  have rect (B : Set E) (hB : MeasurableSet B) (D : Set Y) (hD : MeasurableSet D) :
      μ (B ×ˢ D) = ν (B ×ˢ D) := by
    have he : (μ.restrict (Prod.fst ⁻¹' B)).map Prod.snd =
        (ν.restrict (Prod.fst ⁻¹' B)).map Prod.snd := by
      refine hdet _ _ inferInstance inferInstance fun i => ?_
      rw [integral_map measurable_snd.aemeasurable (hc i).aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable (hc i).aestronglyMeasurable, e μ B hB, e ν B hB]
      exact h (⟨B, hB⟩, i)
    have he' := congrArg (fun M : Measure Y => M D) he
    simp only [Measure.map_apply measurable_snd hD, Measure.restrict_apply (measurable_snd hD),
      inter_comm (Prod.snd ⁻¹' D)] at he'
    exact he'
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨B, hB, D, hD, rfl⟩
    exact rect B hB D hD
  · simpa using rect _ MeasurableSet.univ _ MeasurableSet.univ

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Ω → Window} {u : Ω → ℝ}

/-- Zero means given a pair. -/
theorem zero_pair {Y ι : Type} [MeasurableSpace Y] {X : Ω → Y} (hX : Measurable X)
    (hA : Measurable A) (hu : Integrable u P) (c : ι → Y → ℂ) (hc : ∀ i, Measurable (c i))
    (hc1 : ∀ i y, ‖c i y‖ ≤ 1)
    (hdet : ∀ μ ν : Measure Y, IsFiniteMeasure μ → IsFiniteMeasure ν →
      (∀ i, ∫ y, c i y ∂μ = ∫ y, c i y ∂ν) → μ = ν)
    (h0 : ∀ B, MeasurableSet B → ∀ i,
      ∫ x, (u x : ℂ) * (wt (A ⁻¹' B) x * c i (X x)) ∂P = 0) :
    P[u | observed fun x => (A x, X x)] =ᵐ[P] 0 := by
  refine condExp_zero_of_char (hA.prodMk hX)
    (fun (i : {B : Set Window // MeasurableSet B} × ι) p => wt i.1.1 p.1 * c i.2 p.2)
    (fun i => ?_) (fun i p => ?_) (joint_ext c hc hdet) hu fun i => ?_
  · exact ((Complex.measurable_ofReal.comp (measurable_const.indicator i.1.2)).comp
      measurable_fst).mul ((hc i.2).comp measurable_snd)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_wt _ _)).trans (hc1 _ _)
  · exact h0 i.1.1 i.1.2 i.2

theorem obs_le {Ω Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] (A : Ω → Window) (X : Ω → Y)
    {g : Y → Z} (hg : Measurable g) :
    (observed fun x => (A x, g (X x))) ≤ observed fun x => (A x, X x) := by
  have h2 : Measurable[observed fun x => (A x, X x)] fun x => (A x, X x) := comap_measurable _
  exact measurable_iff_comap_le.1 ((measurable_fst.comp h2).prodMk
    (hg.comp (measurable_snd.comp h2)))

/-- **Zero means given the window and the pinned mean.** -/
theorem det_pin {b : Background} (hb : b.valid) {M : Ω → Fld b.U} (hM : Measurable M)
    (hA : Measurable A) (hu : Integrable u P)
    (h0 : ∀ B, MeasurableSet B → ∀ χ : Test b.U, Fr b χ →
      ∫ x, (u x : ℂ) * (wt (A ⁻¹' B) x * cis (M x χ)) ∂P = 0) :
    P[u | observed fun x => (A x, b.gauge.pin (M x))] =ᵐ[P] 0 := by
  obtain ⟨U, m, g⟩ := b
  cases g with
  | absolute =>
    exact zero_pair hM hA hu (fun (χ : Test U) k => cis (k χ)) N21_2Fin.measurable_cis_pair
      (fun _ _ => (norm_cis1 _).le) (fun μ ν _ _ h => N21_2Fin.finite_law_fld h)
      fun B hB χ => h0 B hB χ trivial
  | constants =>
    have hne : (points U).Nonempty := by
      rcases hb with ⟨-, -, -, hg⟩ | ⟨hU, -, -⟩
      · exact Gauge.noConfusion hg
      · dsimp only at hU
        rw [hU]; exact ⟨0, trivial⟩
    refine zero_pair (N25_2Pin.measurable_pin_constants.comp hM) hA hu
      (fun (χ : Test U) k => cis (k χ)) N21_2Fin.measurable_cis_pair
      (fun _ _ => (norm_cis1 _).le) (fun μ ν _ _ h => N21_2Fin.finite_law_fld h)
      fun B hB χ => ?_
    have h1 := h0 B hB (χ - mass χ • unitTest U) (by
      show mass (χ - mass χ • unitTest U) = 0
      rw [N21_2Fin.mass_eq, map_sub, map_smul, ← N21_2Fin.mass_eq, ← N21_2Fin.mass_eq,
        N25_2Pin.mass_unitTest hne, smul_eq_mul, mul_one, sub_self])
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ * (_ * cis (Gauge.constants.pin (M x) χ)) =
      _ * (_ * cis (M x (χ - mass χ • unitTest U)))
    rw [N25_2Pin.pin_constants_apply, map_sub, map_smul, smul_eq_mul, mul_comm (M x (unitTest U))]
  | turns r =>
    rcases hb with ⟨-, -, -, hg⟩ | ⟨hU, -, hg⟩
    · exact Gauge.noConfusion hg
    · dsimp only at hU
      have hr : 0 < r := hg
      have : Fact (points U).Nonempty := ⟨by rw [hU]; exact ⟨0, trivial⟩⟩
      have h1 := zero_pair ((N21_2Fin.measurable_reduce r).comp hM) hA hu
        (fun (χ : {χ : Test U // resonant r χ}) y => y.character χ.1)
        (fun χ => N21_2Fin.measurable_character hr χ.2) (fun χ y => by
          obtain ⟨k, rfl⟩ : ∃ k, reduceField r k = y := ⟨y.rep, (N21_2Fin.rep_spec hr y).1⟩
          rw [N21_2Fin.character_reduce hr χ.2]; exact (norm_cis1 _).le)
        (fun μ ν _ _ h => N21_2Fin.finite_law hr fun φ hφ => h ⟨φ, hφ⟩) fun B hB χ => by
          rw [← h0 B hB χ.1 χ.2]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          show _ * (_ * (reduceField r (M x)).character χ.1) = _
          rw [N21_2Fin.character_reduce hr χ.2]
      have hm : Measurable fun x => (A x, (reduceField r ∘ M) x) :=
        hA.prodMk ((N21_2Fin.measurable_reduce r).comp hM)
      have hle : (observed fun x => (A x, (Gauge.turns r).pin (M x))) ≤
          observed fun x => (A x, (reduceField r ∘ M) x) :=
        obs_le A (reduceField r ∘ M) (N21_2Fin.measurable_rep hr)
      have h3 := condExp_condExp_of_le (μ := P) (f := u) hle hm.comap_le
      refine h3.symm.trans ((condExp_congr_ae h1).trans ?_)
      rw [condExp_zero]

end IGBlueprint.Lib.N25_3Fin
