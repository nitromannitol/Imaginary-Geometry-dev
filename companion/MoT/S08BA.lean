import IGBlueprint.Lib.N15_3Ret
import MoT.S08EA
import MoT.S08AA

/-!
# Piece 8b, part A: the centered map of the chord at one time

For a chord `a` in good position (`S08A.Chord`) and a time `v > 0`, `f = a.centered v` maps `ℍ` minus the hull onto `ℍ`, and `back a v` is the
continuous boundary extension of its inverse. `lim_centered`: if a map `G` into the domain has a limit `c` along a filter with connected
basis, then `f ∘ G` has a limit `ζ` in the closed half-plane, and `back a v ζ = c`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull)
open InteractingSLE (IsLoewnerTrace fillH)
open scoped NNReal

namespace MoT.S08B
open Anc8 S08A S08E

variable {a : Stage}

/-- The boundary extension of the inverse of the centered map. -/
def back (a : Stage) (v : ℝ≥0) : ℂ → ℂ := extendFrom QuantumZipper.H (fwdMapInv a.realDriver v)

section Chord
variable (h : Chord a)
include h

theorem cW : Continuous a.realDriver := h.shore.cW
theorem W0 : a.realDriver 0 = 0 := by simp [Drive.realDriver, h.shore.zero]

theorem trace : IsLoewnerTrace a.realDriver (fun s : ℝ => a.η s.toNNReal) :=
  InteractingSLE.isLoewnerTrace_of_isGeneratingTrace (h.shore.top ▸ h.shore.gen.1)

theorem hull_eq (v : ℝ≥0) : fwdHull a.realDriver v = fillH (a.track v) := by
  rw [(trace h).2.2 v v.coe_nonneg]
  congr 1
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r.toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, ⟨r.coe_nonneg, hr.2⟩, by simp⟩

/-- A point of the chord in `ℍ` is not in an earlier hull. -/
theorem eta_out {v t : ℝ≥0} (hvt : v < t) (ht : 0 < (a.η t).im) : a.η t ∈ QuantumZipper.H \ fwdHull a.realDriver v := by
  refine ⟨ht, ?_⟩
  rw [hull_eq h]
  exact N29_3.notMem_fillH h.cont h.inj h.im_nonneg (N29_3.tendsto_norm_of_pole (h.shore.gen.2.2.2 h.shore.top)) hvt ht

theorem back_cont (v : ℝ≥0) : ContinuousOn (back a v) Hbar :=
  ((trace h).hasBdryLimits (cW h) (W0 h) v.coe_nonneg).continuousOn

theorem back_centered {v : ℝ≥0} {z : ℂ} (hz : z ∈ QuantumZipper.H \ fwdHull a.realDriver v) : back a v (a.centered v z) = z :=
  InteractingSLE.WangWu.extendFrom_fwdMap (cW h) (W0 h) v.coe_nonneg hz

theorem centered_mem {v : ℝ≥0} {z : ℂ} (hz : z ∈ QuantumZipper.H \ fwdHull a.realDriver v) : a.centered v z ∈ QuantumZipper.H :=
  QuantumZipper.FwdHolo.mapsTo_fwdMap (cW h) v.coe_nonneg hz

theorem back_zero {v : ℝ≥0} : back a v 0 = a.η v := by
  have h1 := (trace h).tendsto_fwdMapInv_tip (cW h) (W0 h) v.coe_nonneg
  simp only [Real.toNNReal_coe] at h1
  exact extendFrom_eq (by rw [InteractingSLE.closure_H]; show 0 ≤ (0 : ℂ).im; simp) h1

/-- A point of `ℍ` goes to the domain. -/
theorem back_mem {v : ℝ≥0} {z : ℂ} (hz : z ∈ QuantumZipper.H) : back a v z ∈ QuantumZipper.H \ fwdHull a.realDriver v ∧ a.centered v (back a v z) = z := by
  have h1 : back a v z = fwdMapInv a.realDriver v z := InteractingSLE.WangWu.extendFrom_fwdMapInv_eq (cW h) (W0 h) v.coe_nonneg hz
  rw [h1]
  exact ⟨QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (cW h) (W0 h) v.coe_nonneg hz,
    QuantumZipper.RS.fwdMap_fwdMapInv (cW h) (W0 h) v.coe_nonneg hz⟩

/-- **Limits of charts in the half-plane of the time `v`.** -/
theorem lim_centered {v : ℝ≥0} (hv : 0 < v) {l : Filter ℂ} [l.NeBot] (hl : ConnBasis l) {A : Set ℂ} (hA : A ∈ l) {G : ℂ → ℂ}
    (hG : ContinuousOn G A) (hGm : MapsTo G A (QuantumZipper.H \ fwdHull a.realDriver v)) {c : ℂ} (hc : Tendsto G l (𝓝 c)) :
    ∃ ζ ∈ Hbar, back a v ζ = c ∧ Tendsto (fun z => a.centered v (G z)) l (𝓝 ζ) := by
  have hf := N15_3Ret.extended_disc (trace h) (cW h) (W0 h) (t := v) hv
  have hcm : ∀ z ∈ A, a.centered v (G z) ∈ QuantumZipper.H := fun z hz => centered_mem h (hGm hz)
  have hcb : ∀ z ∈ A, a.centered v (G z) ∈ Hbar := fun z hz => le_of_lt (show 0 < (a.centered v (G z)).im from hcm z hz)
  have hcc : ContinuousOn (fun z => a.centered v (G z)) A :=
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap (cW h) v.coe_nonneg).continuousOn.comp hG hGm
  have hne : ∀ {w : ℂ}, w ∈ QuantumZipper.H → w + Complex.I ≠ 0 := fun hw => HydroBdry.mem_H_ne hw
  obtain ⟨ζ, hζ, h1, h2⟩ := unique_cluster hf hl hA (G := fun z => QuantumZipper.CA.cayley (a.centered v (G z))) (q := pt c)
    (fun z hz => (QuantumZipper.CA.differentiableAt_cayley (hne (hcm z hz))).continuousAt.comp_continuousWithinAt (f := fun z => a.centered v (G z)) (hcc z hz))
    (fun z hz => QuantumZipper.CA.cayley_mem_ball (hcm z hz)) (by
      refine ((OnePoint.continuous_coe.tendsto c).comp hc).congr' (mem_of_superset hA fun z hz => ?_)
      show pt (G z) = N6_3Inv.uzChart a.realDriver v (HydroBdry.T.symm (pt (QuantumZipper.CA.cayley (a.centered v (G z)))))
      rw [← HydroBdry.T_pt (hne (hcm z hz)), Homeomorph.symm_apply_apply, N4_6Zip.uzChart_coe_of_mem (hcb z hz)]
      exact congrArg pt (back_centered h (hGm hz)).symm)
  have hζ1 : ζ ≠ 1 := by
    rintro rfl
    rw [Function.comp_apply, ← HydroBdry.T_pole, Homeomorph.symm_apply_apply] at h1
    exact OnePoint.coe_ne_infty c h1.symm
  have h3 : Tendsto (fun z => a.centered v (G z)) l (𝓝 (QuantumZipper.CA.cayleyInv ζ)) := by
    refine ((QuantumZipper.CA.differentiableAt_cayleyInv hζ1).continuousAt.tendsto.comp h2).congr' (mem_of_superset hA fun z hz => ?_)
    exact QuantumZipper.CA.cayleyInv_cayley (hne (hcm z hz))
  have h4 : QuantumZipper.CA.cayleyInv ζ ∈ Hbar :=
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp h3) (mem_of_superset hA fun z hz => hcb z hz)
  refine ⟨_, h4, ?_, h3⟩
  have h5 : HydroBdry.T.symm (pt ζ) = pt (QuantumZipper.CA.cayleyInv ζ) := by
    rw [Homeomorph.symm_apply_eq, HydroBdry.T_pt (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg h4), QuantumZipper.CA.cayley_cayleyInv hζ1]
  rw [Function.comp_apply, h5, N4_6Zip.uzChart_coe_of_mem h4] at h1
  exact OnePoint.coe_injective h1

/-- The centered map is continuous on the domain. -/
theorem centered_at {v : ℝ≥0} {z : ℂ} (hz : z ∈ QuantumZipper.H \ fwdHull a.realDriver v) : ContinuousAt (a.centered v) z :=
  QuantumZipper.RS.continuousAt_fwdMap_of_mem_complHull (cW h) v.coe_nonneg hz

end Chord
end MoT.S08B
