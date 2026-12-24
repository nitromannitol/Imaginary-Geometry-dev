import IGBlueprint.Lib.PrintedP2c
import IGBlueprint.Lib.PrintedIVPlane

/-!
# Theorem 1.6: the link to the coupled field with the normalised logarithms, and the collected
statement for a counterflow coupling

`mean_exact`: on the exterior of the hull the mean is the harmonic function of the word, read at
`j z`, plus the coordinate change with the two logarithms which are continuous on the exterior and
vanish at infinity. No periods are left open.

`counter_outer`: the whole plane, a counterflow coupling of `h` (the seed reads `-h`), seen from the
start `z`. At every stopping time of the record the two sides carry the data of the angles `π / 2`
and `-π / 2`, the marked point may sit at the tip, and the conditional mean of the field outside the
hull is that word, up to one constant `n r`, which is what a field modulo `r` allows.

The values on the sides are read in the disk chart. The formula for the mean is stated on the
exterior of the hull only: nothing is said here about the values on the boundary of a bounded
component cut off by the curve.

The coupling is assumed. The conditioning is on the record (the stopped path with its mark), not on
the curve alone. The formula for the mean is on the unbounded component only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.PrintedIV

/-- The mean on the exterior of the hull, with the normalised logarithms. -/
theorem mean_exact (p : Seed) (e : PlaneRay) (s : ℝ) (he : e.geometricTo s) :
    ∃ Q L : ℂ → ℂ,
      (DifferentiableOn ℂ Q (e.exterior s) ∧ Tendsto Q (cocompact ℂ) (𝓝 0) ∧
        ∀ z ∈ e.exterior s, Complex.exp (Q z) = z * e.jCoord s z / Real.exp s) ∧
      (DifferentiableOn ℂ L (e.exterior s) ∧ Tendsto L (cocompact ℂ) (𝓝 0) ∧
        ∀ z ∈ e.exterior s, Complex.exp (L z) = -z ^ 2 * deriv (e.jCoord s) z / Real.exp s) ∧
      ∀ z ∈ e.exterior s, e.mean p s z =
        (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + p.a * (Q z).im - p.σ * (L z).im
          + p.b * ((Q z).re + s) - π * p.σ := by
  have hf := Lib.N22_1Mdual.rd_of he le_rfl
  refine ⟨_, _, Lib.N21_3.extLog_Q_spec hf, Lib.N21_3.extLog_L_spec hf, fun z hz => ?_⟩
  rw [PlaneRay.mean, ite_eq_left hz, PlaneRay.extMean, PlaneRay.chartTerm]
  ring

/-- Theorem 1.6 for a counterflow coupling in the whole plane. -/
theorem counter_outer (K α β : ℝ) (hK : 4 < K) (z : ℂ)
    (J : Measure (PlanePair (Seed.counter K α β))) (hJ : CounterAt (Seed.counter K α β) z J)
    (τ : PlaneRay → ℝ) (hτ : RecordStop (J.map Prod.fst) PlaneRay.past τ) :
    let p := Seed.counter K α β
    let g : PlanePair p → PlanePair p := fun x => seenFrom p z (flip p x)
    ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J,
        let e := x.1
        let s := τ x.1
        e.X s ∈ Icc 0 fullTurn ∧
        e.lifted p.ρ s = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) p.ρ ∧
        (∀ t ∈ Ioo (-e.U s - e.X s) (-e.U s),
          chartData K α β (e.U s) (e.X s) t = flowSide' K (π / 2) (t + 3 * π / 2) 1) ∧
        (∀ t ∈ Ioo (-e.U s) (-e.U s + fullTurn - e.X s),
          chartData K α β (e.U s) (e.X s) t = flowSide' K (-(π / 2)) (t + π / 2) (-1)) ∧
        (∃ n : ℤ, Represents (M (g x)) (e.outside s) (fun w => e.mean p s w + n * p.r)) ∧
        ∃ Q L : ℂ → ℂ,
          (DifferentiableOn ℂ Q (e.exterior s) ∧ Tendsto Q (cocompact ℂ) (𝓝 0) ∧
            ∀ w ∈ e.exterior s, Complex.exp (Q w) = w * e.jCoord s w / Real.exp s) ∧
          (DifferentiableOn ℂ L (e.exterior s) ∧ Tendsto L (cocompact ℂ) (𝓝 0) ∧
            ∀ w ∈ e.exterior s, Complex.exp (L w) = -w ^ 2 * deriv (e.jCoord s) w / Real.exp s) ∧
          ∀ w ∈ e.exterior s, e.mean p s w =
            (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s w) + p.a * (Q w).im - p.σ * (L w).im
              + p.b * ((Q w).re + s) - π * p.σ) ∧
      ModGreenGiven (J.map g) (readSigma (J.map g) (fun y => y.1.record p.ρ (τ y.1))) Prod.snd M
        (fun y => y.1.outside (τ y.1)) := by
  intro p g
  have hg : AEMeasurable g J := hJ.2.1.comp_aemeasurable hJ.1
  have hmap : J.map g = (J.map (flip p)).map (seenFrom p z) :=
    (AEMeasurable.map_map_of_aemeasurable hJ.2.1 hJ.1).symm
  have h : PlanePrescription p (J.map g) := hmap ▸ hJ.2.2
  have hfst : (J.map g).map Prod.fst = J.map Prod.fst := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hg]
    rfl
  obtain ⟨M, hM, hG⟩ := h.2.2.2 τ (by rw [hfst]; exact hτ)
  refine ⟨M, ?_, hG⟩
  filter_upwards [ae_of_ae_map hg hM, ae_of_ae_map hg h.2.2.1] with x hx ha
  intro e s
  obtain ⟨-, n, hR⟩ := hx
  have hX : e.X s ∈ Icc 0 fullTurn := mark_mem e ha s
  obtain ⟨h1, h2⟩ := arc_data K α β (e.U s) (e.X s) hK hX
  exact ⟨hX, lifted_eq e p.ρ s, h1, h2, ⟨n, hR⟩, mean_exact p e s (ha.2 s).1⟩

end IGBlueprint.PrintedIV
