import IGBlueprint.S34InwardData

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- 34.2/06. -/
theorem LevelRead (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (j : ℕ) :
    Recovers (d.law P j) (d.Z j) (d.s j) := by
  obtain ⟨_, hZ, _, _, ⟨_, R, hR, hRae⟩, _⟩ := hd.2.2 j
  refine ⟨hZ, fun z => limsup (fun n : ℕ => (R z).2.1 (n : ℝ)) atTop, ?_, ?_⟩
  · exact Measurable.limsup fun n => (measurable_pi_apply (n:ℝ)).comp
      (measurable_fst.comp (measurable_snd.comp hR))
  · filter_upwards [hRae] with x hx
    apply Tendsto.limsup_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈d.time j x⌉₊] with n hn
    rw [hx]
    show d.s j x = (d.e x).A (min (d.time j x) n)
    rw [min_eq_left (Nat.ceil_le.1 hn)]
    rfl

end IGBlueprint.Lib.N34_2
