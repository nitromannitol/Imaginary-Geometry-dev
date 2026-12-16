import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N25_2Mix

/-!
# Node 25.2, (R5): the uniform phase

`phased g x u = g.pin (shift x (period g * u))`; with `u` uniform on `[0, 1]`, its law does not
change when `x` is shifted by a constant (`phase_inv`), since `u ↦ phased g x u` has period one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric

/-- the uniform law on `[0, 1]` -/
abbrev unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

theorem unif_real_eq {S : Set ℝ} (hS : MeasurableSet S) :
    unif.real S = ∫ x in (0 : ℝ)..1, S.indicator 1 x := by
  rw [← integral_indicator_one hS, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

/-- The law of a translate of a periodic function of a uniform variable. -/
theorem map_periodic_add {β : Type} [MeasurableSpace β] {F : ℝ → β} (hF : Measurable F)
    (hp : Function.Periodic F 1) (a : ℝ) :
    unif.map (fun u => F (u + a)) = unif.map F := by
  haveI := isProb_unif
  have hFa : Measurable fun u => F (u + a) := hF.comp (measurable_id.add_const a)
  ext A hA
  rw [Measure.map_apply hFa hA, Measure.map_apply hF hA]
  have h1 := hFa hA
  have h2 := hF hA
  rw [← ENNReal.ofReal_toReal (measure_ne_top unif _),
    ← ENNReal.ofReal_toReal (measure_ne_top unif (F ⁻¹' A))]
  congr 1
  change unif.real _ = unif.real _
  rw [unif_real_eq h1, unif_real_eq h2]
  set f : ℝ → ℝ := (F ⁻¹' A).indicator 1 with hf
  have hfp : Function.Periodic f 1 := fun u => by
    show (F ⁻¹' A).indicator 1 (u + 1) = (F ⁻¹' A).indicator (1 : ℝ → ℝ) u
    have : (u + 1 ∈ F ⁻¹' A) ↔ (u ∈ F ⁻¹' A) := by
      rw [Set.mem_preimage, Set.mem_preimage, hp u]
    by_cases hu : u ∈ F ⁻¹' A
    · rw [indicator_of_mem hu, indicator_of_mem (this.2 hu)]; rfl
    · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu (this.1 h))]
  have e : ((fun u => F (u + a)) ⁻¹' A).indicator (1 : ℝ → ℝ) = fun u => f (u + a) := by
    funext u
    by_cases hu : F (u + a) ∈ A
    · rw [indicator_of_mem (show u ∈ (fun u => F (u + a)) ⁻¹' A from hu), hf,
        indicator_of_mem (show u + a ∈ F ⁻¹' A from hu)]; rfl
    · rw [indicator_of_notMem (show u ∉ (fun u => F (u + a)) ⁻¹' A from hu), hf,
        indicator_of_notMem (show u + a ∉ F ⁻¹' A from hu)]
  rw [e, intervalIntegral.integral_comp_add_right, zero_add]
  have := hfp.intervalIntegral_add_eq a 0
  rw [zero_add] at this
  rw [add_comm 1 a, this]

/-- the pinned field with a phase -/
def phased (g : Gauge) {V : Window} (x : Fld V) (u : ℝ) : Fld V :=
  g.pin (shift x (period g * u))

theorem measurable_phased {V : Window} (hV : (points V).Nonempty) {g : Gauge} (hg : g.plane) :
    Measurable fun p : Fld V × ℝ => phased g p.1 p.2 :=
  (N25_2Pin.measurable_pin hV hg).comp (measurable_shiftMap.comp
    (measurable_fst.prodMk (measurable_snd.const_mul _)))

/-- **Phase invariance.** -/
theorem phase_inv {V : Window} (hV : (points V).Nonempty) {g : Gauge} (hg : g.plane)
    (x : Fld V) (c : ℝ) :
    unif.map (phased g (shift x c)) = unif.map (phased g x) := by
  have hp := period_pos hg
  have hF : Measurable (phased g x) :=
    (measurable_phased hV hg).comp (measurable_const.prodMk measurable_id)
  have hper : Function.Periodic (phased g x) 1 := fun u => by
    unfold phased
    rw [mul_add, mul_one, ← shift_fld_shift]
    have := pin_shift_int hV hg (shift x (period g * u)) 1
    simpa using this
  have e : phased g (shift x c) = fun u => phased g x (u + c / period g) := by
    funext u
    unfold phased
    rw [shift_fld_shift]
    congr 2
    field_simp
    ring
  rw [e, map_periodic_add hF hper]

end IGBlueprint.Lib.N25_2
