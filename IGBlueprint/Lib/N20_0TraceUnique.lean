import IGBlueprint.Lib.N20_0Plane
import IGBlueprint.Lib.N20_2ColD

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

open SphereRiemann

/-- Two generated exterior traces with the same driver obey the common-cut comparison
on the original capacity clock. -/
theorem trace_distance_of_shared_driver {a b : PlaneRay} (ha : a.generated) (hb : b.generated)
    (hU : a.U = b.U) {s t : ℝ} (hst : s ≤ t) :
    ‖a.η t - b.η t‖ ≤ 10 * Real.exp s := by
  let u := (t - s).toNNReal
  have hu : (u : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have he : s + (u : ℝ) = t := by rw [hu]; ring
  have hstepA := ((ha t).2.2.2 s hst).2.2.2 u he.le
  have hstepB := ((hb t).2.2.2 s hst).2.2.2 u he.le
  have hw : (a.inward s).W = (b.inward s).W := by
    funext v
    simp only [PlaneRay.inward, PlaneRay.w, hU]
  let z := (a.inward s).tip u
  have hsub : radialDomain (a.inward s).W u ⊆ D := by
    rintro w ⟨y, hy0, hyD, _⟩
    rw [← hy0]
    exact hyD ⟨le_rfl, u.coe_nonneg⟩
  have hz : z ∈ closure D := closure_mono hsub (N20_2.radialTip_mem_closure hstepA.1)
  have hAz : a.inv s (pt z) = pt (a.η t) := by simpa only [he] using hstepA.2.1
  have hBz : b.inv s (pt z) = pt (b.η t) := by
    have hz' : (b.inward s).tip u = z := congrArg (fun W => radialTip W u) hw.symm
    simpa only [hz', he] using hstepB.2.1
  have hz₀ : z ≠ 0 := by
    intro h
    have hA₀ : a.inv s (pt 0) = pole := (((ha t).2.2.2 s hst).2.1.1).2.1
    rw [h, hA₀] at hAz
    exact pt_ne_pole _ hAz.symm
  let k := (Real.exp s : ℂ) / z
  have hA : ‖a.η t - k‖ ≤ 5 * Real.exp s := by
    simpa only [hAz, value_pt, k] using (KoebeAreaBound.generated_exterior_estimates ha s).2 z hz hz₀
  have hB : ‖b.η t - k‖ ≤ 5 * Real.exp s := by
    simpa only [hBz, value_pt, k] using (KoebeAreaBound.generated_exterior_estimates hb s).2 z hz hz₀
  calc
    ‖a.η t - b.η t‖ = ‖(a.η t - k) + -(b.η t - k)‖ := by congr 1; ring
    _ ≤ ‖a.η t - k‖ + ‖b.η t - k‖ := by
      simpa only [norm_neg] using (norm_add_le (a.η t - k) (-(b.η t - k)))
    _ ≤ 10 * Real.exp s := by linarith

/-- The causal trace of a generated whole-plane chain is determined by its driver. -/
theorem trace_unique_of_shared_driver {a b : PlaneRay} (ha : a.generated) (hb : b.generated)
    (hU : a.U = b.U) : a.η = b.η := by
  funext t
  have hlim : Tendsto (fun s : ℝ => 10 * Real.exp s) atBot (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul (10 : ℝ)
  have hl : ‖a.η t - b.η t‖ ≤ 0 := ge_of_tendsto hlim
    ((eventually_le_atBot t).mono fun s hs => trace_distance_of_shared_driver ha hb hU hs)
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hl (norm_nonneg _)))

theorem generated_unique_of_shared_angles {a b : PlaneRay} (ha : a.generated) (hb : b.generated)
    (hU : a.U = b.U) (hX : a.X = b.X) : a = b := by
  have hη := trace_unique_of_shared_driver ha hb hU
  cases a
  cases b
  congr

end IGBlueprint.Lib.N20_0
