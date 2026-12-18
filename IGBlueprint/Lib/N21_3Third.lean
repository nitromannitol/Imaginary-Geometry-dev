import IGBlueprint.Lib.N21_3Pas
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Seeds

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Node 21.3, third conjunct: the mark is restored from the unmarked capacity history

Under the established plane law the restart kernel at a deterministic cut is the radial law of the
reciprocal one-force word (`PlaneRestart`). Transport of the one-force radial law shows that it is
carried by solutions of the radial equation, whose separator gap is passive (`mem_pasSet_of_solves`). Hence almost surely the separator
is passive from every integer cut, hence from every cut (`passiveFrom_shift`), and the recovery map
`markMap` of `N21_3Meas` gives `e.past t` from `e.unmarked t` (`recovers_past`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- 20.0 gives the plane law for `p.rayLaw`. -/
theorem rayLaw_planeLaw (p : Seed) (hp : p.good) : PlaneLaw p.q p.ρ p.μ p.rayLaw := by
  obtain ⟨P, hP⟩ := N20_0.exists_planeLaw (μ := p.μ) hp.1 hp.2
  exact Classical.epsilon_spec (p := PlaneLaw p.q p.ρ p.μ) ⟨P, hP⟩

theorem neg_seed_μ (p : Seed) : -p.μ = p.b / Real.sqrt p.q := by
  simp [Seed.μ, neg_div]

/-- The reciprocal one-force word with an admissible gap has the transported
radial law of its one-mark representative. -/
theorem radialLaw_reciprocal (p : Seed) (hp : p.good) {w v : ℝ} (hX : w - v ∈ Icc 0 (2 * π)) :
    RadialLaw p.q (-p.μ) (CircleWord.reciprocal w v p.ρ)
      (radial p.q (-p.μ) (CircleWord.reciprocal w v p.ρ)) := by
  have hx : v + 2 * π - w ∈ Icc 0 (2 * π) := ⟨by linarith [hX.2], by linarith [hX.1]⟩
  have h1 := OneUnique.radialLaw_radial (q := p.q) (μ := -p.μ) (w := w) hp.2 hx
  have hword : CircleWord.one w (w + (v + 2 * π - w)) p.ρ =
      N20_1R.a1 w (v - -(2 * π)) p.ρ 0 := by
    change (⟨w, [(w + (v + 2 * π - w), p.ρ, 0)]⟩ : CircleWord) = ⟨w, [(v - -(2 * π), p.ρ, 0)]⟩
    rw [show w + (v + 2 * π - w) = v - -(2 * π) by ring]
  rw [hword] at h1
  have h2 := N20_1R.radialLaw_shift (c := -(2 * π)) (v := v) (k := 1) (k' := 0) (by push_cast; ring) h1
  exact Classical.epsilon_spec (p := RadialLaw p.q (-p.μ) (CircleWord.reciprocal w v p.ρ)) ⟨_, h2⟩

theorem isProbabilityMeasure_of_radialLaw {q μ : ℝ} {a : CircleWord} {ν : Measure Radial}
    (h : RadialLaw q μ a ν) : IsProbabilityMeasure ν := by
  obtain ⟨e, F, X, B, hSDE, hlaw⟩ := h
  haveI := hSDE.1
  rw [← hlaw.2]
  exact inferInstance

/-- The radial law of the reciprocal word charges only passive separators. -/
theorem radial_pasSet_compl (p : Seed) (hp : p.good) {w v : ℝ} (hX : w - v ∈ Icc 0 (2 * π)) :
    radial p.q (-p.μ) (CircleWord.reciprocal w v p.ρ) pasSetᶜ = 0 := by
  obtain ⟨e, F, X, B, hSDE, hlaw⟩ := radialLaw_reciprocal p hp hX
  rw [← hlaw.2, Measure.map_apply hSDE.2.1 measurableSet_pasSet.compl]
  have hae : ∀ᵐ ω ∂e.law, X ω ∈ pasSet := by
    filter_upwards [hSDE.2.2.2.2] with ω hω
    exact mem_pasSet_of_solves hp.2 hω
  exact ae_iff.1 hae

theorem measurable_planeObs : Measurable fun a : PlaneRay =>
    (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
  Measurable.of_comap_le le_rfl

theorem measurable_planeU : Measurable fun a : PlaneRay => a.U :=
  measurable_fst.comp measurable_planeObs

theorem measurable_planeη : Measurable fun a : PlaneRay => a.η :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_planeObs))

theorem continuous_cis : Continuous cis := by
  unfold cis; fun_prop

theorem measurable_unmarked (t : ℝ) : Measurable fun e : PlaneRay => e.unmarked t := by
  refine Measurable.of_eval fun s => ?_
  exact (continuous_cis.measurable.comp ((measurable_pi_apply _).comp measurable_planeU)).prodMk
    ((measurable_pi_apply _).comp measurable_planeη)

theorem continuous_of_generated {e : PlaneRay} (h : e.generated) : Continuous e.U := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  exact ((h (x + 1)).2.1).continuousAt (Iic_mem_nhds (by linarith))

/-- **Almost surely the separator is passive from every cut.** -/
theorem ae_passive (p : Seed) (hp : p.good) :
    ∀ᵐ e ∂p.rayLaw, Continuous e.U ∧ ∀ c, PassiveFrom e.U e.X c := by
  have hPL := rayLaw_planeLaw p hp
  haveI := hPL.1
  have hcut : ∀ n : ℤ, ∀ᵐ e ∂p.rayLaw, PassiveFrom e.U e.X n := by
    intro n
    obtain ⟨hF, hG, -, -, hrect⟩ := (hPL.2.2 n).2.2
    have h1 := hrect univ pasSet MeasurableSet.univ measurableSet_pasSet
    have hint : ∀ᵐ a ∂p.rayLaw,
        radial p.q (-p.μ) (a.record p.ρ (n : ℝ)).2.2 pasSet = 1 := by
      filter_upwards [hPL.2.1] with a ha
      have hX := ((ha.1 n).2.2.2 n le_rfl).1
      have hw : a.w n - a.v n ∈ Icc 0 (2 * π) := by
        simp only [PlaneRay.v, sub_sub_cancel]; exact hX
      have h0 := radial_pasSet_compl p hp hw
      haveI := isProbabilityMeasure_of_radialLaw (radialLaw_reciprocal p hp hw)
      show radial p.q (-p.μ) (CircleWord.reciprocal (a.w n) (a.v n) p.ρ) pasSet = 1
      exact (prob_compl_eq_zero_iff measurableSet_pasSet).1 h0
    have h2 : p.rayLaw {ω | ω.record p.ρ n ∈ univ ∧ ω.inward n ∈ pasSet} = 1 := by
      rw [h1, preimage_univ, Measure.restrict_univ, lintegral_congr_ae hint, lintegral_one,
        measure_univ]
    have hnull : NullMeasurableSet {ω : PlaneRay | ω.inward n ∈ pasSet} p.rayLaw :=
      hG.nullMeasurable measurableSet_pasSet
    have h3 : p.rayLaw {ω : PlaneRay | ω.inward n ∈ pasSet}ᶜ = 0 := by
      rw [measure_compl₀ hnull (measure_ne_top _ _), measure_univ]
      simp only [mem_univ, true_and] at h2
      rw [h2]; simp
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h3
    simp only [mem_setOf_eq, mem_compl_iff] at hω ⊢
    intro hin
    exact hω ((rpas_inward_iff ω n).1 hin.2)
  have hall := ae_all_iff.2 hcut
  filter_upwards [hall, hPL.2.1] with e he hgen
  refine ⟨continuous_of_generated hgen.1, fun c => ?_⟩
  have hd : (0 : ℝ) ≤ c - ⌊c⌋ := sub_nonneg.2 (Int.floor_le c)
  have := passiveFrom_shift (he ⌊c⌋) (c - ⌊c⌋).toNNReal
  rwa [Real.coe_toNNReal _ hd, add_sub_cancel] at this

/-- **Third conjunct of 21.3.** -/
theorem recovers_past (p : Seed) (hp : p.good) (t : ℝ) :
    Recovers p.rayLaw (fun e => e.unmarked t) (fun e => e.past t) := by
  refine ⟨(measurable_unmarked t).aemeasurable, markMap t, measurable_markMap t, ?_⟩
  filter_upwards [ae_passive p hp] with e he
  exact markMap_unmarked he.1 he.2 t

end IGBlueprint.Lib.N21_3
