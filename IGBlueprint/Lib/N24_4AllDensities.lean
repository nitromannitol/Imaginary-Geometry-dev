import IGBlueprint.Lib.N24_4DiskLimit
import IGBlueprint.Lib.N24_4Crossing
import IGBlueprint.Lib.N24_4ScaleNorm

/-! Dilation has a shrinking planar test norm, even with mass at the origin. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open Real Metric InteractingSLE.FlowDilate

theorem disk_late {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    {f : ℂ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hp : ∀ z, 0 ≤ f z)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {w : ℕ → ℂ → ℝ} (hw : ∀ n, Continuous (w n)) (hc : ∀ n, HasCompactSupport (w n))
    (hn : ∀ n z, 0 ≤ w n z) (hu : ∀ n, Function.support (w n) ⊆ closedBall 0 (b n))
    {M : ℝ} (hM : 0 < M) (hbw : ∀ n, b n * Real.sqrt (∫ z, w n z ^ 2) ≤ M)
    (hl : Tendsto (fun n => Real.sqrt (∫ z, w n z ^ 2)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m : ℕ in atTop, |dualCov (e.outside m) (zeroSpace (e.outside m))
      (volume.withDensity fun z => ENNReal.ofReal (f z))
      (volume.withDensity fun z => ENNReal.ofReal (w n z))| < ε := by
  obtain ⟨a,ha,hs⟩ := disk_bound hk
  obtain ⟨k,hk'⟩ := (crosses_disk he ht a).exists
  let U := fun m : ℕ => e.outside (↑(k+m) : ℝ)
  have hU : Antitone U := fun i j h => outside_anti e (Nat.add_le_add_left h k)
  have hμ : IsAdmissibleDual univ (zeroSpace (U 0))
      (volume.withDensity fun z => ENNReal.ofReal (f z)) :=
    disk_admissible ha hk' hf hk hp hs
  have hz (R) : ∀ᶠ m : ℕ in atTop, ∀ r ∈ Ioc 0 R, ∃ z, ‖z‖ = r ∧ z ∉ U m :=
    (show Tendsto (fun m : ℕ => k+m) atTop atTop from
      tendsto_atTop_mono (fun m => Nat.le_add_left _ _) tendsto_id).eventually
      (crosses_disk he ht R)
  filter_upwards [disk_limit hU hz hμ hb hw hc hn hu hM hbw hl hε] with n h
  filter_upwards [(tendsto_sub_atTop_nat k).eventually h,eventually_ge_atTop k] with m hm hkm
  simpa only [U,Nat.add_sub_of_le hkm] using hm

theorem scale_vanish {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop atTop)
    (v : ℂ → ℝ) :
    Tendsto (fun n => Real.sqrt (∫ z, ((r n)⁻¹ ^ 2 * v (aff (r n)⁻¹ 0 z)) ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp hlim).mul_const (Real.sqrt (∫ z, v z ^ 2))
  rw [zero_mul] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  have he := scale_size 1 (hr n) v
  simp only [one_mul] at he
  rw [← he,inv_mul_cancel_left₀ (hr n).ne']

theorem scale_disk {d r : ℝ} (hr : 0 < r) {v : ℂ → ℝ}
    (hv : Function.support v ⊆ closedBall 0 d) :
    Function.support (fun z => r⁻¹ ^ 2 * v (aff r⁻¹ 0 z)) ⊆ closedBall 0 (d*r) := by
  intro z hz
  have h : v (aff r⁻¹ 0 z) ≠ 0 := fun h => hz (mul_eq_zero_of_right _ h)
  have he := hv h
  rw [mem_closedBall,dist_zero_right,aff,Complex.ofReal_zero,add_zero,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le,← div_eq_inv_mul] at he
  exact mem_closedBall_zero_iff.mpr ((div_le_iff₀ hr).mp he)

end IGBlueprint.Lib.N24_4
