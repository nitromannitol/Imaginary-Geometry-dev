import IGBlueprint.Lib.N14_2Scale

/-! A scale invariant curve from zero to infinity cannot return to
the seed. A positive probability of a return from any fixed radius
would give the same lower bound at arbitrarily large radii. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint

theorem null_excursion {P : Measure Curve} [IsFiniteMeasure P]
    (hc : ∀ᵐ c ∂P, c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace)
    (hs : ∀ a, ∀ ha : 0 < a, P.map (dilate ha) = P) {r : ℝ} (hr : 0 < r) :
    P {c | (excursions r c.rep).Nonempty} = 0 := by
  let E := fun n : ℕ => {c : Curve | (excursions n c.rep).Nonempty}
  have hm : Antitone E := fun _ _ h _ hx =>
    hx.mono (excursion_anti (Nat.cast_le.mpr h) _)
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := E)
    (fun n => (measurable_excursion n).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  have hz : P (⋂ n, E n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact hc.mono fun _ h hmem => bounded_return h (mem_iInter.mp hmem)
  rw [hz] at hlim
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha := div_pos hn' hr
  change _ ≤ P (E n)
  conv_rhs => rw [← hs _ ha,Measure.map_apply (dilate ha).measurable (measurable_excursion n)]
  apply measure_mono_ae
  filter_upwards [hc] with c h he
  have h' := scale_excursion ha h.1 h.2.1 (r := r) he
  rw [div_mul_cancel₀ _ hr.ne'] at h'
  exact h'

theorem no_return {P : Measure Curve} [IsFiniteMeasure P]
    (hc : ∀ᵐ c ∂P, c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace)
    (hs : ∀ a, ∀ ha : 0 < a, P.map (dilate ha) = P) :
    ∀ᵐ c ∂P, pt 0 ∉ c.openTrace := by
  have hall := ae_all_iff.mpr fun n : ℕ => measure_eq_zero_iff_ae_notMem.mp
    (null_excursion hc hs (r := 1 / (n+1 : ℝ)) (by positivity))
  filter_upwards [hc,hall] with c h hn hr
  obtain ⟨n,he⟩ := return_excursion h.1 h.2.1 hr
  exact hn n he

end IGBlueprint.Lib.N14_2
