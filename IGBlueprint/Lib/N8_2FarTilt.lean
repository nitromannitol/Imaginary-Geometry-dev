import IGBlueprint.Lib.N6_1Gir
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.N8_2AgreeMeas

/-!
# Node 8.2, C1: TiltData from a far-mark Girsanov setup (row 10T)

The 8.2 analogue of the split of node 6.1 into Lib `N6_1Tilt.GirsanovSetup` and
`N6_1Tilt.densityBound_of_setup`:

* `map_eq_stageLaw`: the law of a run (an evolution of `w`, frozen, with a generated trace) is
  `stageLaw k w`. This is the witness of Lib `StageLaw.exists_isStageLaw_of_traceStep`, closed by
  Lib `N2_3.isStageLaw_unique`;
* `FarSetup k w v R e`: a Brownian motion `B`, a drift `θ` of energy at most `e`, and a run `X` of
  `w`, such that every Girsanov density `Z` (under which `B + ∫ θ` is Brownian) carries a run `Y` of
  `v` that agrees with `X` within radius `R`;
* `tiltData_of_setup`: `FarSetup → TiltData`, via Lib `N6_1.girsanov_energy`;
* `farStage_of_farSetup`: row 10 (`N8_2Up.FarStage`) from one far-mark setup per mark, with
  energies tending to `0`; `farStage_of_farSetup_eventually`: the same from setups for far enough
  marks only.

What remains of row 10 is `FarSetup` for `v = farLeft w x c`: the splice of Lib
`N6_1Setup.girsanovSetup` with the far-mark inputs (N8_2FarDrift, N8_2FarPath, N8_2FarUnique).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2FarTilt

open IGBlueprint InteractingSLE InteractingSLE.Girsanov IGBlueprint.Lib.N8_2AgreeMeas

open scoped Classical in
/-- **The law of a run is the stage law.** -/
theorem map_eq_stageLaw {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) {Ω : Type}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Drive}
    {B : ℝ≥0 → Ω → ℝ} (hXm : Measurable X) (hEv : Evolves k w P F X B)
    (hfrz : ∀ᵐ ω ∂P, (X ω).frozen w) {η : Ω → ℝ≥0 → ℂ} (hηm : Measurable η)
    (hηc : ∀ ω, Continuous (η ω))
    (hgen : ∀ᵐ ω ∂P, Stage.generated { toDrive := X ω, η := η ω }) :
    P.map (fun ω => ({ toDrive := X ω, η := η ω } : Stage)) = stageLaw k w := by
  let Y : Ω → Stage := fun ω => { toDrive := X ω, η := η ω }
  have hYm : Measurable Y := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hXm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (hηc ω)
  have hμ : IsStageLaw k w (P.map Y) := by
    refine ⟨⟨Ω, mΩ, P⟩, Y, ⟨hYm, ⟨F, B, hEv⟩, ?_⟩, hYm.aemeasurable, rfl⟩
    filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩
  exact N2_3.isStageLaw_unique hk hw hμ (Classical.epsilon_spec (p := IsStageLaw k w) ⟨_, hμ⟩)

/-- **The far-mark Girsanov setup**, the 8.2 analogue of Lib `N6_1Tilt.GirsanovSetup`: the
comparison of stopped paths is replaced by agreement of whole stages within radius `R`. -/
def FarSetup (k : ℝ) (w v : Word) (R e : ℝ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) (B θ : ℝ≥0 → Ω → ℝ) (X : Ω → Stage),
    IsFilteredBrownianReal 𝓕 B P ∧ (∀ᵐ ω ∂P, Continuous fun t => B t ω) ∧
    IsStronglyProgressive 𝓕 θ ∧ IsRiemannRegular P θ ∧
    (∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t) ∧
    (∀ ω t, quadInt θ t ω ≤ e) ∧ Measurable X ∧ P.map X = stageLaw k w ∧
    (∀ᵐ ω ∂P, Cont (X ω)) ∧
    ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) → ∫ ω, Z ω ∂P = 1 → (∀ᵐ ω ∂P, 0 < Z ω) →
      IsFilteredBrownianReal 𝓕 (girsanovProcess B θ) (weight P Z) →
      ∃ Y : Ω → Stage, Measurable Y ∧ (weight P Z).map Y = stageLaw k v ∧
        ∀ᵐ ω ∂(weight P Z), Cont (Y ω) ∧ N8_2Up.AgreeWithin w R (X ω) (Y ω)

/-- **TiltData from the far-mark setup** (as Lib `N6_1Tilt.densityBound_of_setup`). The density
is positive, so the tilted law and the reference law have the same null sets. -/
theorem tiltData_of_setup {k : ℝ} {w v : Word} {R e : ℝ} (h : FarSetup k w v R e) :
    TiltData k w v R e := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, B, θ, X, hBF, hBc, hθ, hreg, hint, hE, hXm, hXlaw, hXc, hv⟩ := h
  obtain ⟨Z, hZm, hZ0, hZi, hZ1, hZ2, hZb, hZpos, hZB⟩ :=
    N6_1.girsanov_energy hBF hBc hθ hreg hint hE
  obtain ⟨Y, hYm, hYlaw, hYae⟩ := hv Z hZm hZ0 hZ1 hZpos hZB
  have hPQ : P ≪ weight P Z := by
    refine withDensity_absolutelyContinuous' ?_ ?_
    · exact (ENNReal.measurable_ofReal.comp hZm).aemeasurable
    · filter_upwards [hZpos] with ω hω
      exact (ENNReal.ofReal_pos.2 hω).ne'
  refine ⟨Ω, mΩ, P, Z, X, Y, hP, hXm, hYm, hZ0, hZi, hZ2, hZ1, hZb, hXlaw, hYlaw, ?_⟩
  filter_upwards [hXc, hPQ.ae_le hYae] with ω h1 h2
  exact ⟨h1, h2.1, h2.2⟩

/-- **Row 10 from far-mark setups.** -/
theorem farStage_of_farSetup {k : ℝ}
    (h : ∀ (w : Word) (c : ℝ) (x : ℕ → ℝ), w.ready → (∀ n, (N8_2Up.farLeft w (x n) c).ready) →
      Tendsto x atTop atBot → ∀ R : ℝ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, FarSetup k w (N8_2Up.farLeft w (x n) c) R (e n)) :
    N8_2Up.FarStage k :=
  farStage_of_tiltData fun w c x hw hv hx R => by
    obtain ⟨e, he, hs⟩ := h w c x hw hv hx R
    exact ⟨e, he, fun n => tiltData_of_setup (hs n)⟩

/-- **Row 10 from eventual far-mark setups.** Only far enough marks need a setup: the finitely many
earlier marks take the independent coupling, which does not affect the limit. -/
theorem farStage_of_farSetup_eventually {k : ℝ} (hk : 0 < k)
    (h : ∀ (w : Word) (c : ℝ) (x : ℕ → ℝ), w.ready → (∀ n, (N8_2Up.farLeft w (x n) c).ready) →
      Tendsto x atTop atBot → ∀ R : ℝ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, FarSetup k w (N8_2Up.farLeft w (x n) c) R (e n)) :
    N8_2Up.FarStage k := by
  intro w c x hw hv hx R
  obtain ⟨e, he, hs⟩ := h w c x hw hv hx R
  haveI := StageLaw.isProbabilityMeasure_stageLaw hk hw.1
  have hJ : ∀ n, ∃ J : Measure (Stage × Stage),
      Coupling J (stageLaw k w) (stageLaw k (N8_2Up.farLeft w (x n) c)) ∧
      (FarSetup k w (N8_2Up.farLeft w (x n) c) R (e n) →
        J {p | ¬ N8_2Up.AgreeWithin w R p.1 p.2} ≤ ENNReal.ofReal (√(Real.exp (e n) - 1))) := by
    intro n
    by_cases hn : FarSetup k w (N8_2Up.farLeft w (x n) c) R (e n)
    · obtain ⟨J, hJ, hb⟩ := exists_coupling_of_tiltData (tiltData_of_setup hn)
      exact ⟨J, hJ, fun _ => hb⟩
    · haveI := StageLaw.isProbabilityMeasure_stageLaw hk (hv n).1
      refine ⟨(stageLaw k w).prod (stageLaw k (N8_2Up.farLeft w (x n) c)), ⟨?_, ?_⟩,
        fun h' => absurd h' hn⟩
      · rw [Measure.map_fst_prod, measure_univ, one_smul]
      · rw [Measure.map_snd_prod, measure_univ, one_smul]
  choose J hJc hJb using hJ
  refine ⟨J, hJc, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (N8_2DensCoup.tendsto_sqrt_exp_sub_one he) (Eventually.of_forall fun n => zero_le) ?_⟩
  filter_upwards [hs] with n hn
  exact hJb n hn

end IGBlueprint.Lib.N8_2FarTilt
