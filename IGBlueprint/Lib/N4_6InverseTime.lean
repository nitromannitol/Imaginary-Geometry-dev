import InteractingSLE.Spec.Sec7.FanTipFiberSimul
import InteractingSLE.Spec.Supplement.GW2LaterMeas

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped NNReal
open InteractingSLE
open QuantumZipper (fwdMapInv drive)

namespace IGBlueprint.Lib.N4_6HistoryInverse

variable {Ω : Type*} [MeasurableSpace Ω]
variable {B : ℝ≥0 → Ω → ℝ}

private theorem fixed_inv_measurable (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (t : ℝ≥0) {z : ℂ} (hz : 0 < z.im) :
    Measurable fun ω => fwdMapInv (drive 1 B ω) t z :=
  QuantumZipper.RS.measurable_fwdMapInv_drive hBm hBc hB0 1 t.coe_nonneg hz

omit [MeasurableSpace Ω] in
private theorem inv_continuous_time (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (ω : Ω) {z : ℂ} (hz : 0 < z.im) :
    Continuous fun t : ℝ≥0 => fwdMapInv (drive 1 B ω) t z := by
  have hC : Continuous (drive 1 B ω) := by
    have he : drive 1 B ω = fun r : ℝ => B r.toNNReal ω := by
      funext r
      simp [QuantumZipper.drive]
    rw [he]
    exact (hBc ω).comp continuous_real_toNNReal
  have h0 : drive 1 B ω 0 = 0 := by simp [drive,hB0]
  exact Sec7.continuous_fwdMapInv_time hC h0 hz

/-- The inverse Loewner map at a varying measurable time and fixed interior
point is measurable for any pointwise measurable continuous driver family. -/
theorem measurable_inv_at_time {W : Ω → ℝ≥0 → ℝ} {T : Ω → ℝ≥0}
    (hWm : ∀ s, Measurable fun ω => W ω s)
    (hWc : ∀ ω, Continuous (W ω)) (hW0 : ∀ ω, W ω 0 = 0) (hTm : Measurable T)
    {z : ℂ} (hz : z ∈ QuantumZipper.H) : Measurable fun ω => fwdMapInv (fun s : ℝ => W ω s.toNNReal) (T ω) z := by
  let B : ℝ≥0 → Ω → ℝ := fun s ω => W ω s
  let F : ℝ≥0 → Ω → ℂ := fun t ω => fwdMapInv (drive 1 B ω) t z
  have hfm : ∀ t, Measurable (F t) := fun t => fixed_inv_measurable (B := B) hWm hWc hW0 t hz
  have hfc : ∀ ω, Continuous (fun t => F t ω) := fun ω => inv_continuous_time (B := B) hWc hW0 ω hz
  have hu : Measurable (Function.uncurry F) := measurable_uncurry_of_continuous_of_measurable (u := F) hfc hfm
  have hp : Measurable (fun ω : Ω => (T ω,ω)) := hTm.prodMk measurable_id
  have h := hu.comp hp
  have he : (fun ω : Ω => fwdMapInv (drive 1 B ω) (T ω) z) =
      fun ω => fwdMapInv (fun s : ℝ => W ω s.toNNReal) (T ω) z := by
    funext ω
    apply congrArg (fun W : ℝ → ℝ => fwdMapInv W (T ω) z)
    funext r
    simp [QuantumZipper.drive,B]
  change Measurable (fun ω : Ω => fwdMapInv (drive 1 B ω) (T ω) z) at h
  exact he ▸ h

end IGBlueprint.Lib.N4_6HistoryInverse
