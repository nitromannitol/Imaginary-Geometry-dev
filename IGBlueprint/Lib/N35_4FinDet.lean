import IGBlueprint.Lib.N35_4FinCut
import IGBlueprint.Lib.N28_4FinDimB

/-!
# Node 35.4: from the chordal trace of a window back to the radial tip

`exists_window`: a pole opposite to the driver gives a cleared window.  `tip_miss`: if the chordal
trace of the window misses the chart image of `z`, the radial tip misses `z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_4FinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open ChartProc ChartInst RadSew WinDet GapPath SW IGBlueprint.Lib.N21_1Pair

/-- A pole opposite to the driver stays in the middle of the chart while the driver moves little. -/
theorem exists_window {W : Angle} (hW : Continuous W) {τ : ℝ} (hτ0 : 0 < τ) (hτπ : τ ≤ π/16)
    (hcl : ∀ v ∈ Icc (0 : ℝ) τ, |W v.toNNReal-W 0| < π/8) {pole : ℝ}
    (hpole : |pole-(W 0-π)| < π/8) :
    ∃ (k : ℤ) (n : ℕ), ∀ a ∈ Icc 0 τ,
      Yp (1/((n : ℝ)+1)/4) (pole-W 0-2*π*k) (fun r => W r.toNNReal) a ∈
        Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1)) := by
  have hWc : Continuous (fun a : ℝ => W a.toNNReal) := hW.comp continuous_real_toNNReal
  obtain ⟨θ,hθ0,hθd⟩ := pole_exists hτ0.le hWc.continuousOn (show (0 : ℝ) < 1/2 by norm_num) pole
  have hθb : ∀ a ∈ Icc (0 : ℝ) τ, |θ a-pole| ≤ π/8 := by
    intro a ha
    have hb : ∀ v ∈ Ico (0 : ℝ) τ, ‖clampF (fun a => W a.toNNReal) (1/2) v (θ v)‖ ≤ 2 := by
      intro v _
      rw [Real.norm_eq_abs]
      exact (clampF_abs_le _ (show (0 : ℝ) < 1/2 by norm_num) v (θ v)).trans
        (by norm_num : (1 : ℝ)/(1/2) ≤ 2)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd hb a ha
    rw [Real.norm_eq_abs,hθ0,sub_zero] at h
    linarith [ha.2]
  have hsepk : ∀ a ∈ Icc (0 : ℝ) τ, 1/2 ≤ Real.sin ((W a.toNNReal-θ a)/2) := by
    intro a ha
    apply sin_ge_half
    rw [show W a.toNNReal-θ a-π = (W a.toNNReal-W 0)+((W 0-π)-pole)+(pole-θ a) by ring]
    calc |(W a.toNNReal-W 0)+((W 0-π)-pole)+(pole-θ a)|
      ≤ |W a.toNNReal-W 0|+|(W 0-π)-pole|+|pole-θ a| := abs_add_three _ _ _
      _ < π/8+π/8+π/8 := by
        rw [abs_sub_comm (W 0-π) pole,abs_sub_comm pole (θ a)]
        linarith [hcl a ha,hθb a ha]
      _ = 3*π/8 := by ring
  have hpole' := pole_of_clamp (W := W) hθd hsepk
  have hsep : ∀ a ∈ Icc (0 : ℝ) τ, Real.sin ((θ a-W a.toNNReal)/2) ≠ 0 := by
    intro a ha
    rw [show (θ a-W a.toNNReal)/2 = -((W a.toNNReal-θ a)/2) by ring,Real.sin_neg]
    have h := hsepk a ha
    intro h0
    linarith
  obtain ⟨k,n,hkn⟩ := pole_canon (w := fun r => W r.toNNReal) hWc hτ0.le hθ0 hpole' hsep
  simp only [Real.toNNReal_zero] at hkn
  exact ⟨k,n,fun a ha => (hkn a ha).2⟩

/-- The chart image of `z` at the start of a window with chart parameters `p` and driver `w0`. -/
def target (p : Prm) (w0 : ℝ) (z : ℂ) : ℂ :=
  mob 1 (-gDrift 1 0 p.ε (p.x-w0-2*π*p.k)) (cis p.x) z

theorem target_mem {p : Prm} {w0 : ℝ} {z : ℂ} (hz : z ∈ D) : target p w0 z ∈ QuantumZipper.H :=
  im_mob_pos one_pos (norm_cis _) (by simpa [D, Metric.mem_ball, dist_zero_right] using hz)

/-- **The window read in the disk.** -/
theorem tip_miss {W : Angle} (hW : Continuous W) {p : Prm} (hε : 0 < p.ε) (hεπ : p.ε < π) {T : ℝ}
    (hT : 0 < T) (hin : ∀ r ∈ Icc 0 T, Yp p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) r ∈
      Icc (4*p.ε) (2*π-4*p.ε)) {z : ℂ} {η : ℝ → ℂ}
    (hη : IsLoewnerTraceLT (chD 1 p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) T)
      (up 1 p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) T) η)
    (hηc : ContinuousOn η (Icc 0 (up 1 p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) T)))
    (hmiss : ∀ v ∈ Icc 0 (up 1 p.ε (p.x-W 0-2*π*p.k) (fun t => W t.toNNReal) T),
      η v ≠ target p (W 0) z) :
    ∀ r : ℝ≥0, (r : ℝ) ≤ T → diskGenerated W r ∧ radialTip W r ≠ z := by
  let w : ℝ≥0 → Unit → ℝ := fun t _ => W t
  let g : ℝ≥0 → Unit → ℝ := fun _ _ => 0
  have hA0 : a0F p w g () = 1 := by simp [a0F, aOf, g]
  have hcw := canonical_window (p := p) (w := w) (g := g) (ω := ()) hW hε hεπ (hA0 ▸ one_pos) hT hin
  rw [hA0] at hcw
  obtain ⟨hwin,h0,hcd,hθ0,-⟩ := hcw
  set f : ℝ → ℝ := fun t => W t.toNNReal with hf
  set y := p.x-W 0-2*π*p.k with hy
  change IsWindow W T (θp p.x p.ε y f) (Ap 1 p.ε y f) (Cp 1 p.ε y f) (up 1 p.ε y f) at hwin
  change chordDriver (Ap 1 p.ε y f) (Cp 1 p.ε y f) (θp p.x p.ε y f) W (up 1 p.ε y f) T 0 = 0 at h0
  change chordDriver (Ap 1 p.ε y f) (Cp 1 p.ε y f) (θp p.x p.ε y f) W (up 1 p.ε y f) T =
    chD 1 p.ε y f T at hcd
  change θp p.x p.ε y f 0 = p.x at hθ0
  rw [← hcd] at hη
  have hfc : Continuous f := hW.comp continuous_real_toNNReal
  intro r hr
  refine ⟨hwin.diskGenerated_of_window h0 hη hηc hT hr,fun he => ?_⟩
  have hv : up 1 p.ε y f r ∈ Icc 0 (up 1 p.ε y f T) :=
    clock_mem hT.le hwin.strictMonoOn_u hwin.u_zero ⟨r.coe_nonneg,hr⟩
  have htip := hwin.radialTip_eq h0 hη hηc hr
  have him : 0 ≤ (η (up 1 p.ε y f r)).im := hwin.trace_mem_Hbar h0 hη hηc hv
  have hA := hwin.A_pos 0 ⟨le_rfl,hT.le⟩
  have hq0 : ((η (up 1 p.ε y f r) - Cp 1 p.ε y f 0)/Ap 1 p.ε y f 0+Complex.I) ≠ 0 := by
    intro hh
    have hh' := congrArg Complex.im hh
    rw [Complex.add_im,im_q,Complex.I_im,Complex.zero_im] at hh'
    have := div_nonneg him hA.le
    linarith
  have h3 := mob_mobInv hA.ne' (cis_ne_zero (θp p.x p.ε y f 0)) hq0
  rw [← htip,he,hθ0,Ap_zero,Cp_zero,Zp,WinDet.Yp_zero hfc hε hεπ,one_mul] at h3
  exact hmiss _ hv h3.symm

end IGBlueprint.Lib.N35_4FinDet
