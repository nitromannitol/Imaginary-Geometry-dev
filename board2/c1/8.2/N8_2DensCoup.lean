import IGBlueprint.Laws
import IGBlueprint.Lib.N6_1

/-!
# Node 8.2, row 10 glue: a density gives a coupling (C1 board draft, not compiled)

IG.tex 3285-3300 (FarStage). The Girsanov step of row 10 (`N6_1Gir.girsanov_energy`, through the
6.1 pattern `N6_1Tilt.densityBound_of_setup`) gives the changed law as a density tilt
`ν = μ.withDensity ρ` of the original one, while `N8_2Up.FarStage` asks for a coupling under which
the two stages agree with probability tending to one. This module turns a density into a coupling:

* `exists_coupling_of_density`: for a probability measure `μ`, a measurable density `ρ` with
  `∫⁻ ρ dμ = 1` and any measurable relation `r` that is reflexive `μ`-a.e., there is a coupling `J` of `μ` and
  `μ.withDensity ρ` with `J {¬ r} ≤ ∫⁻ (1 - ρ) dμ`;
* `lintegral_one_sub_le`: for a real density, `∫⁻ (1 - ρ) dμ ≤ √(∫ ρ² dμ - 1)` (Cauchy-Schwarz,
  through Lib `N6_1.sq_integral_abs_le`, as in `N6_1.tv_weight_le`);
* `exists_coupling_of_weight`: the coupling in the form of the 6.1 density bound
  (`N6_1Assembly.DensityBound`: `ν = weight μ ρ`, `ρ ≥ 0` integrable with square integrable,
  `∫ ρ = 1`, no measurability assumed), with disagreement mass at most `√(∫ ρ² dμ - 1)`;
* `exists_coupling_of_tilt`: on a probability space `(Ω, P)` with a tilt `Q = weight P ρ`, two
  measurable observables `X, Y` that land a.s. in a measurable set `G` of good pairs give a coupling
  of `P.map X` and `Q.map Y` whose mass off `G`'s relation is at most `√(∫ ρ² dP - 1)`. No
  disintegration is needed, and the relation itself need not be measurable (only `G`);
* `tendsto_sqrt_exp_sub_one`, `tendsto_bad_of_energy`: energies `e n → 0` with `∫ ρ² ≤ exp (e n)`
  make the disagreement masses tend to `0`.

Construction: the common part `min ρ 1 · μ` on the diagonal, plus the normalized product of the two
excesses `(1 - ρ) · μ` and `(ρ - 1) · μ`, which have the same mass `ε = ∫⁻ (1 - ρ) dμ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N8_2DensCoup
open IGBlueprint

variable {S : Type} [MeasurableSpace S]

/-- **A density gives a coupling** whose disagreement mass is at most `∫⁻ (1 - ρ) dμ`. -/
theorem exists_coupling_of_density {μ : Measure S} [IsProbabilityMeasure μ] {ρ : S → ℝ≥0∞}
    (hρ : Measurable ρ) (h1 : ∫⁻ x, ρ x ∂μ = 1) {r : S → S → Prop}
    (hr : MeasurableSet {p : S × S | r p.1 p.2}) (hrefl : ∀ᵐ x ∂μ, r x x) :
    ∃ J : Measure (S × S), Coupling J μ (μ.withDensity ρ) ∧
      J {p | ¬ r p.1 p.2} ≤ ∫⁻ x, (1 - ρ x) ∂μ := by
  -- the common part and the two excesses, pointwise
  have hm1 (x : S) : min (ρ x) 1 + (1 - ρ x) = 1 := by
    rcases le_total (ρ x) 1 with h | h
    · rw [min_eq_left h, add_tsub_cancel_of_le h]
    · rw [min_eq_right h, tsub_eq_zero_iff_le.2 h, add_zero]
  have hmρ (x : S) : min (ρ x) 1 + (ρ x - 1) = ρ x := by
    rcases le_total (ρ x) 1 with h | h
    · rw [min_eq_left h, tsub_eq_zero_iff_le.2 h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  have hmm : Measurable fun x => min (ρ x) 1 := hρ.min measurable_const
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ≥0∞, ε = ∫⁻ x, (1 - ρ x) ∂μ := ⟨_, rfl⟩
  rw [← hε]
  -- the masses
  have hmfin : ∫⁻ x, min (ρ x) 1 ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, (1 : ℝ≥0∞) ∂μ) ?_
      (lintegral_mono fun x => min_le_right _ _)
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_ne_top
  have hsum1 : ∫⁻ x, min (ρ x) 1 ∂μ + ε = 1 := by
    rw [hε, ← lintegral_add_left hmm]
    simp_rw [hm1]
    rw [lintegral_const, measure_univ, mul_one]
  have hsumρ : ∫⁻ x, min (ρ x) 1 ∂μ + ∫⁻ x, (ρ x - 1) ∂μ = 1 := by
    rw [← lintegral_add_left hmm]
    simp_rw [hmρ]
    exact h1
  have hεB : ∫⁻ x, (ρ x - 1) ∂μ = ε := (ENNReal.add_right_inj hmfin).1 (hsumρ.trans hsum1.symm)
  have hεfin : ε ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← hsum1]
    exact le_add_self
  have hAu : μ.withDensity (fun x => 1 - ρ x) univ = ε := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hε]
  have hBu : μ.withDensity (fun x => ρ x - 1) univ = ε := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hεB]
  -- normalizing a measure of mass `ε`
  have key (ν : Measure S) (hν : ν univ = ε) : (ε⁻¹ * ε) • ν = ν := by
    by_cases h0 : ε = 0
    · rw [h0] at hν
      rw [Measure.measure_univ_eq_zero.1 hν, smul_zero]
    · rw [ENNReal.inv_mul_cancel h0 hεfin, one_smul]
  have hdiag : Measurable fun x : S => (x, x) := measurable_id.prodMk measurable_id
  have hfd : (Prod.fst ∘ fun x : S => (x, x)) = id := rfl
  have hsd : (Prod.snd ∘ fun x : S => (x, x)) = id := rfl
  refine ⟨(μ.withDensity fun x => min (ρ x) 1).map (fun x => (x, x)) +
      ε⁻¹ • (μ.withDensity fun x => 1 - ρ x).prod (μ.withDensity fun x => ρ x - 1),
      ⟨?_, ?_⟩, ?_⟩
  · -- first marginal
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_map measurable_fst hdiag,
      hfd, Measure.map_id, Measure.map_fst_prod, hBu, smul_smul, key _ hAu,
      ← withDensity_add_left hmm,
      show ((fun x => min (ρ x) 1) + fun x => 1 - ρ x) = (1 : S → ℝ≥0∞) from funext hm1,
      withDensity_one]
    exact measurable_fst.aemeasurable
  · -- second marginal
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_map measurable_snd hdiag,
      hsd, Measure.map_id, Measure.map_snd_prod, hAu, smul_smul, key _ hBu,
      ← withDensity_add_left hmm,
      show ((fun x => min (ρ x) 1) + fun x => ρ x - 1) = ρ from funext hmρ]
    exact measurable_snd.aemeasurable
  · -- the disagreement mass
    have hset : {p : S × S | ¬ r p.1 p.2} = {p : S × S | r p.1 p.2}ᶜ := rfl
    have hnull : μ {x | ¬ r x x} = 0 := ae_iff.1 hrefl
    have hpre : (fun x : S => (x, x)) ⁻¹' {p : S × S | r p.1 p.2}ᶜ = {x | ¬ r x x} := rfl
    rw [hset, Measure.add_apply, Measure.map_apply hdiag hr.compl, hpre, withDensity_apply' _ _,
      setLIntegral_measure_zero _ _ hnull, zero_add, Measure.smul_apply, smul_eq_mul]
    calc ε⁻¹ * ((μ.withDensity fun x => 1 - ρ x).prod (μ.withDensity fun x => ρ x - 1))
          {p : S × S | r p.1 p.2}ᶜ
        ≤ ε⁻¹ * ((μ.withDensity fun x => 1 - ρ x).prod (μ.withDensity fun x => ρ x - 1)) univ :=
          mul_le_mul' le_rfl (measure_mono (subset_univ _))
      _ = ε⁻¹ * (ε * ε) := by
          rw [← univ_prod_univ, Measure.prod_prod, hAu, hBu]
      _ ≤ ε := by
          by_cases h0 : ε = 0
          · simp [h0]
          · exact (show ε⁻¹ * (ε * ε) = ε by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hεfin, one_mul]).le

/-- **The disagreement mass from the second moment of a real density.** -/
theorem lintegral_one_sub_le {μ : Measure S} [IsProbabilityMeasure μ] {ρ : S → ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hint : Integrable ρ μ) (hint2 : Integrable (fun x => ρ x ^ 2) μ)
    (h1 : ∫ x, ρ x ∂μ = 1) :
    ∫⁻ x, (1 - ENNReal.ofReal (ρ x)) ∂μ ≤ ENNReal.ofReal (√(∫ x, ρ x ^ 2 ∂μ - 1)) := by
  have hf : Integrable (fun x => 1 - ρ x) μ := (integrable_const 1).sub hint
  have hf2 : Integrable (fun x => (1 - ρ x) ^ 2) μ := by
    have h := ((integrable_const (1 : ℝ)).sub (hint.const_mul 2)).add hint2
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hsq : ∫ x, (1 - ρ x) ^ 2 ∂μ = ∫ x, ρ x ^ 2 ∂μ - 1 := by
    have e : (fun x => (1 - ρ x) ^ 2) = fun x => (1 - 2 * ρ x) + ρ x ^ 2 := by
      funext x; ring
    rw [e, integral_add (f := fun x => 1 - 2 * ρ x) ((integrable_const 1).sub (hint.const_mul 2))
      hint2, integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => 2 * ρ x) (integrable_const 1)
      (hint.const_mul 2), integral_const_mul, h1]
    simp
    ring
  have hL1 : ∫ x, |1 - ρ x| ∂μ ≤ √(∫ x, ρ x ^ 2 ∂μ - 1) := by
    rw [← hsq]
    have h := Real.abs_le_sqrt (N6_1.sq_integral_abs_le μ hf.aestronglyMeasurable hf2)
    rwa [abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)] at h
  calc ∫⁻ x, (1 - ENNReal.ofReal (ρ x)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal |1 - ρ x| ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hρ0 x)]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = ENNReal.ofReal (∫ x, |1 - ρ x| ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun x => abs_nonneg _)).symm
    _ ≤ ENNReal.ofReal (√(∫ x, ρ x ^ 2 ∂μ - 1)) := ENNReal.ofReal_le_ofReal hL1

/-- **A 6.1 density bound gives a coupling** with disagreement mass at most `√(∫ ρ² dμ - 1)`. -/
theorem exists_coupling_of_weight {μ : Measure S} [IsProbabilityMeasure μ] {ρ : S → ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hint : Integrable ρ μ) (hint2 : Integrable (fun x => ρ x ^ 2) μ)
    (h1 : ∫ x, ρ x ∂μ = 1) {r : S → S → Prop}
    (hr : MeasurableSet {p : S × S | r p.1 p.2}) (hrefl : ∀ᵐ x ∂μ, r x x) :
    ∃ J : Measure (S × S), Coupling J μ (weight μ ρ) ∧
      J {p | ¬ r p.1 p.2} ≤ ENNReal.ofReal (√(∫ x, ρ x ^ 2 ∂μ - 1)) := by
  obtain ⟨g, hgm, hge⟩ : ∃ g : S → ℝ, Measurable g ∧ ρ =ᵐ[μ] g :=
    ⟨_, hint.aemeasurable.measurable_mk, hint.aemeasurable.ae_eq_mk⟩
  have hρe : (fun x => ENNReal.ofReal (ρ x)) =ᵐ[μ] fun x => ENNReal.ofReal (g x) :=
    hge.mono fun x hx => congrArg ENNReal.ofReal hx
  have hl1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = 1 := by
    rw [← lintegral_congr_ae hρe,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hρ0), h1, ENNReal.ofReal_one]
  obtain ⟨J, hJ, hbad⟩ := exists_coupling_of_density
    (ENNReal.measurable_ofReal.comp hgm : Measurable fun x => ENNReal.ofReal (g x)) hl1 hr hrefl
  refine ⟨J, ?_, hbad.trans ?_⟩
  · have hw : weight μ ρ = μ.withDensity fun x => ENNReal.ofReal (g x) :=
      withDensity_congr_ae hρe
    rw [hw]
    exact hJ
  · show ∫⁻ x, 1 - ENNReal.ofReal (g x) ∂μ ≤ _
    rw [← lintegral_congr_ae (hge.mono fun x hx =>
      congrArg (fun t => 1 - ENNReal.ofReal t) hx)]
    exact lintegral_one_sub_le hρ0 hint hint2 h1

/-- **A tilt gives a coupling of the image laws.** Under `P` the observable `X`, under the tilt
`weight P ρ` the observable `Y`; if `(X, Y)` lies `P`-a.s. in a measurable set `G` of pairs related
by `r`, the image laws are coupled with mass off `r` at most `√(∫ ρ² dP - 1)`. -/
theorem exists_coupling_of_tilt {Ω T U : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace U] {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Ω → ℝ}
    (hρ0 : ∀ ω, 0 ≤ ρ ω) (hint : Integrable ρ P) (hint2 : Integrable (fun ω => ρ ω ^ 2) P)
    (h1 : ∫ ω, ρ ω ∂P = 1) {X : Ω → T} {Y : Ω → U} (hX : Measurable X) (hY : Measurable Y)
    {r : T → U → Prop} {G : Set (T × U)} (hG : MeasurableSet G) (hGr : ∀ p ∈ G, r p.1 p.2)
    (hXY : ∀ᵐ ω ∂P, (X ω, Y ω) ∈ G) :
    ∃ J : Measure (T × U), Coupling J (P.map X) ((weight P ρ).map Y) ∧
      J {p | ¬ r p.1 p.2} ≤ ENNReal.ofReal (√(∫ ω, ρ ω ^ 2 ∂P - 1)) := by
  have hF : Measurable fun q : Ω × Ω => (X q.1, Y q.2) :=
    (hX.comp measurable_fst).prodMk (hY.comp measurable_snd)
  have hGm : MeasurableSet {q : Ω × Ω | (X q.1, Y q.2) ∈ G} := hF hG
  obtain ⟨J₀, ⟨hJ1, hJ2⟩, hbad⟩ := exists_coupling_of_weight (S := Ω) hρ0 hint hint2 h1
    (r := fun ω ω' => (X ω, Y ω') ∈ G) hGm hXY
  refine ⟨J₀.map fun q : Ω × Ω => (X q.1, Y q.2), ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hF,
      show (Prod.fst ∘ fun q : Ω × Ω => (X q.1, Y q.2)) = X ∘ Prod.fst from rfl,
      ← Measure.map_map hX measurable_fst, hJ1]
  · rw [Measure.map_map measurable_snd hF,
      show (Prod.snd ∘ fun q : Ω × Ω => (X q.1, Y q.2)) = Y ∘ Prod.snd from rfl,
      ← Measure.map_map hY measurable_snd, hJ2]
  · calc (J₀.map fun q : Ω × Ω => (X q.1, Y q.2)) {p | ¬ r p.1 p.2}
        ≤ (J₀.map fun q : Ω × Ω => (X q.1, Y q.2)) Gᶜ :=
          measure_mono fun p hp hpG => hp (hGr p hpG)
      _ = J₀ ((fun q : Ω × Ω => (X q.1, Y q.2)) ⁻¹' Gᶜ) := Measure.map_apply hF hG.compl
      _ ≤ _ := hbad

/-- Energies tending to `0` make `√(exp e - 1)` tend to `0`. -/
theorem tendsto_sqrt_exp_sub_one {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (√(Real.exp (e n) - 1))) atTop (𝓝 0) := by
  have h : Tendsto (fun n => √(Real.exp (e n) - 1)) atTop (𝓝 (√(Real.exp 0 - 1))) :=
    (Real.continuous_sqrt.tendsto _).comp
      (((Real.continuous_exp.tendsto _).comp he).sub tendsto_const_nhds)
  rw [Real.exp_zero, sub_self, Real.sqrt_zero] at h
  have h' := ENNReal.tendsto_ofReal h
  rwa [ENNReal.ofReal_zero] at h'

/-- **Disagreement masses tend to `0`** once each is bounded by `√(∫ ρₙ² - 1)` with
`∫ ρₙ² ≤ exp (e n)` and `e n → 0` (the 6.1 density bound, `N6_1Assembly.DensityBound`). -/
theorem tendsto_bad_of_energy {T U : Type} [MeasurableSpace T] [MeasurableSpace U]
    {J : ℕ → Measure (T × U)} {s : Set (T × U)} {e m : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, m n ≤ Real.exp (e n))
    (hJ : ∀ᶠ n in atTop, J n s ≤ ENNReal.ofReal (√(m n - 1))) :
    Tendsto (fun n => J n s) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sqrt_exp_sub_one he) (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hm, hJ] with n hmn hJn
  exact hJn.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith)))

end IGBlueprint.Lib.N8_2DensCoup
