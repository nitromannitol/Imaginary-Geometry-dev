import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N23_1InteriorRestarts
import IGBlueprint.Lib.N29_1InteriorCanon
import IGBlueprint.Lib.N29_1InteriorEvent

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N29_1

open IGBlueprint ChartInst RadSew WinDet OneRad OneLaw
open QuantumZipper.RS (CPath)

/-- At or above the boundary avoidance weight the one-point radial law has
strictly interior tips at every positive capacity time, including the threshold. -/
theorem ae_radial_interior {q ρ μ w x : ℝ} (hq : 0 < q) (hq4 : q ≤ 4) (hρ : -2 < ρ)
    (hav : avoid q ≤ ρ) (hx : x ∈ Icc 0 (2*Real.pi)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ t : ℝ≥0, 0 < t → r.tip t ∈ D := by
  change ∀ᵐ r ∂radial q μ (CircleWord.one w (w+x) ρ), ∀ t : ℝ≥0, 0 < t → r.tip t ∈ D
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  have hc := RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq hρ hx hB hP0 (p := fun r => Continuous r.W)
    (Eventually.of_forall fun f => (continuous_radProc RadTransfer.continuous_canonBM0 hρ f).1)
  have hAll (s T z : ℚ) : ∀ᵐ r ∂radial q μ (CircleWord.one w (w+x) ρ),
      0 ≤ s → 0 < T → AvoidsMod z (r.V 0 (s : ℝ).toNNReal) →
      WinTracedInterior r.W (s : ℝ).toNNReal T z := by
    by_cases hs : 0 ≤ s
    swap
    · exact Eventually.of_forall fun _ h => (hs h).elim
    by_cases hT : 0 < T
    swap
    · exact Eventually.of_forall fun _ _ h => (hT h).elim
    have hT' : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT.le
    have hWin := RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq hρ hx hB hP0
      (p := fun r => AvoidsMod (z : ℝ) (r.V 0 (s : ℝ).toNNReal) →
        WinTracedInterior r.W (s : ℝ).toNNReal (T : ℝ) (z : ℝ)) (by
        filter_upwards [ae_canonTraced_interior (μ := μ) (w := w) hq hρ hq4 hav hx hB
          RadTransfer.measurable_canonBM0 RadTransfer.continuous_canonBM0
          (s : ℝ).toNNReal hT' (z : ℝ)] with f hf havoid
        exact winTracedInterior_of_canon (continuous_radProc RadTransfer.continuous_canonBM0 hρ f).1 hT' (hf havoid))
    exact hWin.mono fun _ h _ _ => h
  filter_upwards [ae_valid_radial (μ := μ) (w := w) hq hρ hx, hc,
    ae_all_iff.2 fun s => ae_all_iff.2 fun T => ae_all_iff.2 fun z => hAll s T z]
    with r hr hW htr
  have hgen : ∀ t : ℝ≥0, diskGenerated r.W t := fun t => hr.2.2 t (by rw [hr.1]; exact ENNReal.coe_lt_top)
  exact radialTip_interior_of_short_windows hW hgen (fun s τ hs hτ hτπ hcl =>
    window_step_interior hW (r.V 0) htr hs hτ hτπ hcl)

/-- In the non-boundary-intersecting weight regime the actual projected whole-plane
trace is injective, by the deterministic intermediate rational restart argument. -/
theorem ae_injective_rayLaw_of_avoid {p : Seed} (hp : p.good) (hq : p.q < 4)
    (hav : avoid p.q ≤ p.ρ) : ∀ᵐ e ∂p.rayLaw, Function.Injective e.η := by
  have hP := N24_5.planeLaw_rayLaw hp
  have hdisk : ∀ w x, x ∈ Icc 0 (2*Real.pi) →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w x, ∀ t : ℝ≥0, 0 < t → r.tip t ∈ D :=
    fun w x hx => ae_radial_interior (μ := -p.μ) (w := w) hp.1 hq.le hp.2 hav hx
  filter_upwards [hP.2.1, ae_inward_interior_of_disk hp.1 hp.2 hP hdisk] with e he hi
  exact injective_tip_of_interior_restarts he.1 hi

end IGBlueprint.Lib.N29_1
