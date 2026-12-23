import IGBlueprint.Lib.N33_1FinIBm
import IGBlueprint.Lib.N24_2FinInit

/-!
# Node 33.1: the law of the radial path

`Rig.rad_law`: the radial path seen from `u` has the radial law; `Rig.cod_ev`: the events of its code at the time `t`
are events of the stopped filtration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_1Pair

variable {K : ℝ} {w : Word} {u : ℂ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {G : Filtration ℝ≥0 mΩ} {a : Ω → Stage} {b : Ω → ℝ≥0 → ℝ} {τ : Ω → ℝ} {h : Ω → HField}

namespace Rig

variable (R : Rig K w u P G a b τ h) (hK : 0 < K) (hstr : (w.circular K u).strength K = 0)
include R hK

theorem rad_cset (ω : Ω) : rad (a ω).toDrive w u ∈ N21_3.Cset :=
  have h := (rad_solves (R.chord ω) (R.blow ω) hK).1
  ⟨h.1, h.2.1⟩

theorem rad_meas : Measurable fun ω => rad (a ω).toDrive w u := by
  refine measurable_comap_iff.2 ?_
  refine (Measurable.of_eval fun t => (R.rW_at t).mono (R.Fil.le t) le_rfl).prodMk ((Measurable.of_eval fun i =>
    Measurable.of_eval fun t => (R.rV_at _ _ i t).mono (R.Fil.le t) le_rfl).prodMk (measurable_const.prodMk ?_))
  have e : ∀ ω, decide (Continuous (rad (a ω).toDrive w u).W ∧ ∀ i, Continuous ((rad (a ω).toDrive w u).V i)) = true :=
    fun ω => decide_eq_true (R.rad_cset hK ω)
  simp only [e]
  exact measurable_const

theorem cod_ev (t : ℝ≥0) {B : Set RadialCode} (hB : MeasurableSet B) :
    MeasurableSet[R.Fil t] {ω | cod t (rad (a ω).toDrive w u) ∈ B} := by
  have h1 := adapted_encodePast (F := R.Fil) (X := fun ω => rad (a ω).toDrive w u) R.rad_adapted t hB
  convert h1 using 1
  ext ω
  show cod t _ ∈ B ↔ encodePast _ t ∈ B
  rw [encodePast_eq_stopRadialCode (R.rad_cset hK ω) t]; rfl

include hstr

/-- **The law of the radial path.** -/
theorem rad_law (hord : (w.circular K u).ordered) :
    P.map (fun ω => rad (a ω).toDrive w u) = radial K (0 / Real.sqrt K) (w.circular K u) := by
  have := R.prob
  have hs : RadialSDE K (0 / Real.sqrt K) (w.circular K u) P R.Fil (fun ω => rad (a ω).toDrive w u) (innB K w u a) := by
    rw [zero_div]
    exact ⟨R.prob, R.rad_meas hK, R.innB_brownian hK hstr, R.rad_adapted,
      ae_of_all _ fun ω => rad_solves (R.chord ω) (R.blow ω) hK⟩
  have h1 : RadialLaw K (0 / Real.sqrt K) (w.circular K u) (P.map fun ω => rad (a ω).toDrive w u) :=
    ⟨⟨Ω, mΩ, P⟩, R.Fil, _, _, hs, (R.rad_meas hK).aemeasurable, rfl⟩
  have h2 := ((N21_1Final.n21_1 K 0 0 hK).1 _ hord).2.1
  exact h2.unique h1 (Classical.epsilon_spec (p := RadialLaw K (0 / Real.sqrt K) (w.circular K u)) h2.exists)

end Rig

end IGBlueprint.Lib.N33_1Fin
