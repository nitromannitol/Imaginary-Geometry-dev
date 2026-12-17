import IGBlueprint.Lib.N20_2Late
import InteractingSLE.Foundations.Loewner.YuanCorollary13Finite

set_option autoImplicit false
noncomputable section

open Set Filter Topology InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

open SW RadSew QuantumZipper.RS N20_2

/-- A radial window traced on the chordal clock remains traced on every
strictly shorter window begun at an arbitrary real time inside it. -/
theorem traced_window_shift {W : Angle} {s t : ℝ≥0} {T T' : ℝ} {θ A C u : ℝ → ℝ}
    (hw : IsWindow (shiftW W s) T θ A C u) (hT' : 0 < T') (hTT : (t : ℝ) + T' < T)
    (hzero : chordDriver A C θ (shiftW W s) u T 0 = 0) {η : ℝ → ℂ}
    (hη : IsLoewnerTraceLT (chordDriver A C θ (shiftW W s) u T) (u T) η) :
    (∀ r : ℝ≥0, (r : ℝ) ≤ T' → diskGenerated (shiftW W (s + t)) r) ∧
      ContinuousOn (radialTip (shiftW W (s + t))) {r : ℝ≥0 | (r : ℝ) ≤ T'} := by
  let f := chordDriver A C θ (shiftW W s) u T
  let θ' (r : ℝ) := θ (r + t)
  let A' (r : ℝ) := A (r + t)
  let C' (r : ℝ) := C (r + t) - f (u t)
  let u' (r : ℝ) := u (r + t) - u t
  have hwin := isWindow_shift hw hT'.le hTT.le
  have hW : IsWindow (shiftW W (s + t)) T' θ' A' C' u' := by
    refine ⟨hwin.nonneg, hwin.cont, hwin.pole, hwin.sep, hwin.A_pos, hwin.A_deriv, ?_,
      hwin.u_deriv, hwin.u_zero⟩
    intro r hr
    exact (hwin.C_deriv r hr).sub_const _
  have htT : (t : ℝ) < T := by linarith
  have htime : 0 ≤ u t := (hw.u_mem ⟨t.2, htT.le⟩).1
  have hclock : u' T' < u T - u t := by
    dsimp [u']
    apply sub_lt_sub_right
    exact hw.strictMonoOn_u ⟨by linarith [t.2], by linarith⟩ ⟨by linarith [t.2], le_rfl⟩ (by linarith)
  let f' := chordDriver A' C' θ' (shiftW W (s + t)) u' T'
  have he : EqOn f' (shiftDrive f (u t)) (Icc 0 (u' T')) := by
    intro v hv
    change chordDriver A' C' θ' (shiftW W (s + t)) u' T' v = f (u t + v) - f (u t)
    have h := chordDriver_shift hw hT'.le hTT.le hv
    dsimp [f, A', C', θ', u'] at h ⊢
    rw [← h]
    simp only [chordDriver, wch]
    ring
  have h0 : f' 0 = 0 := by
    have hu : 0 ≤ u' T' := (hW.u_mem ⟨le_rfl.trans hT'.le, le_rfl⟩).1
    rw [he ⟨le_rfl, hu⟩]
    simp [shiftDrive]
  obtain ⟨hη', -⟩ := hη.isLoewnerTraceLT_shift hw.continuous_chordDriver hzero htime
  let η' := loewnerTip (shiftDrive f (u t))
  have hlt : IsLoewnerTraceLT f' (u' T') η' := by
    refine ⟨hη'.1, hη'.2.1.mono fun r hr => ⟨hr.1, hr.2.trans hclock⟩, fun v hv hvt => ?_⟩
    rw [← hη'.2.2 v hv (hvt.trans hclock)]
    exact Theorem14.SB.Cf.fwdHull_congr hv hvt he
  have hcont : ContinuousOn η' (Icc 0 (u' T')) :=
    hη'.2.1.mono fun r hr => ⟨hr.1, hr.2.trans_lt hclock⟩
  exact ⟨fun r hr => hW.diskGenerated_of_window h0 hlt hcont hT' hr,
    hW.continuousOn_radialTip h0 hlt hcont⟩

end IGBlueprint.Lib.N20_0
