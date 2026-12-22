import IGBlueprint.Lib.N24_1FinFill
import IGBlueprint.Lib.N24_1FinCut
import InteractingSLE.Foundations.Loewner.HullKernel

/-!
# Node 24.1: the potential of the interior pole along the opening

`Reg.poleHyp` checks the hypotheses of the potential identity `PoleHyp.greenPot_eq` for the
chordal driver of the opening.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW
open QuantumZipper (fwdMap fwdHull H Hbar)

/-- The mapping-out function of a small hull keeps a ball inside a slightly larger one. -/
theorem norm_mapOut_lt {L : Set ℂ} {g : ℂ → ℂ} (hL : IsHPHull L) (hg : IsMapOut L g) {ρ : ℝ}
    (hρ : 0 < ρ) (hLr : L ⊆ closedBall 0 ρ) {y : ℂ} (hy : y ∈ H \ L) (hyn : ‖y‖ < 4 * ρ) :
    ‖g y‖ ≤ 5 * ρ := by
  by_contra hcon
  rw [not_le] at hcon
  have hfar : ∀ w ∈ H, 4 * ρ ≤ ‖w‖ → ‖g w - w‖ ≤ ρ := fun w hw hw4 =>
    IsMapOut.norm_sub_le_of_four_mul_le (x := 0) hL hg hρ (by simpa using hLr) hw (by simpa using hw4)
  have hb := hg.1.2
  have hinv := isConformalBijection_invFunOn hL.2.2.1 hg.1
  set f := Function.invFunOn g (H \ L) with hf
  have hli : LeftInvOn f g (H \ L) := hb.injOn.leftInvOn_invFunOn
  set M := ‖g y‖ with hM
  have hM0 : 0 < M := by linarith
  -- the outside of the larger ball is connected
  set E : Set ℂ := connectedComponentIn (H \ ball (0 : ℂ) M) (((M + 1 : ℝ) : ℂ) * Complex.I) with hE
  have hEsub : E ⊆ H \ ball (0 : ℂ) M := connectedComponentIn_subset _ _
  have hEH : E ⊆ H := fun w hw => (hEsub hw).1
  have hmem : ∀ w ∈ H, M ≤ ‖w‖ → w ∈ E := fun w hw hwM =>
    mem_connectedComponentIn_of_le_norm hM0 subset_rfl hw hwM
  have hP : IsPreconnected (f '' E) :=
    isPreconnected_connectedComponentIn.image _ (hinv.1.continuousOn.mono hEH)
  have hgH : g y ∈ H := hb.mapsTo hy
  have hyP : y ∈ f '' E := ⟨g y, hmem _ hgH le_rfl, hli hy⟩
  -- it avoids the circle of radius `4 ρ`
  have havoid : ∀ w ∈ f '' E, ‖w‖ ≠ 4 * ρ := by
    rintro _ ⟨v, hv, rfl⟩ hw
    have h1 : f v ∈ H \ L := hinv.2.mapsTo (hEH hv)
    have h2 : g (f v) = v := Function.invFunOn_eq (hb.surjOn (hEH hv))
    have h3 := hfar _ h1.1 hw.ge
    rw [h2] at h3
    have h4 : M ≤ ‖v‖ := by simpa using (hEsub hv).2
    have h5 := norm_sub_norm_le v (f v)
    linarith
  -- a far point
  obtain ⟨w₀, hw₀H, hw₀⟩ : ∃ w₀ ∈ H, M + ρ + 4 * ρ ≤ ‖w₀‖ := by
    refine ⟨((M + 5 * ρ : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (((M + 5 * ρ : ℝ) : ℂ) * Complex.I).im
      simp; linarith
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      linarith
  have hw₀L : w₀ ∈ H \ L := ⟨hw₀H, fun hc => by
    have := hLr hc
    rw [mem_closedBall, dist_zero_right] at this
    linarith⟩
  have hw₀P : w₀ ∈ f '' E := by
    refine ⟨g w₀, hmem _ (hb.mapsTo hw₀L) ?_, hli hw₀L⟩
    have h3 := hfar _ hw₀H (by linarith)
    have h5 := norm_sub_norm_le w₀ (g w₀)
    rw [norm_sub_rev] at h5
    linarith
  obtain ⟨w, hwP, hw⟩ := hP.intermediate_value hyP hw₀P continuous_norm.continuousOn
    (show 4 * ρ ∈ Icc ‖y‖ ‖w₀‖ from ⟨hyn.le, by linarith⟩)
  exact havoid w hwP hw

namespace Reg

variable {o : Opening} {r : Radial} (h : Reg o r) (g : Geo o)
include h g

theorem hull_ball : fwdHull (Do o r) (eo o r) ⊆ closedBall 0 o.R := by
  have := (h.clear g.z_big g.R_pos le_rfl).2.2.2
  exact this

theorem hull_mono {u v : ℝ} (huv : u ≤ v) : fwdHull (Do o r) u ⊆ fwdHull (Do o r) v := by
  intro z hz
  by_contra hc
  exact (Ito.mem_diff_fwdHull_of_le ⟨hz.1, hc⟩ huv).2 hz

theorem hull_ball' {u : ℝ} (hu : u ≤ eo o r) : fwdHull (Do o r) u ⊆ closedBall 0 o.R :=
  (h.hull_mono g hu).trans (h.hull_ball g)

omit h in
theorem _root_.IGBlueprint.Lib.N24_1Fin.Geo.pole_far : 8 * o.R < ‖o.z‖ := by
  have h1 := Complex.abs_im_le_norm o.z
  have h2 := le_abs_self o.z.im
  have := g.z_big
  linarith

theorem pole_mem {u : ℝ} (hu : u ≤ eo o r) : o.z ∈ H \ fwdHull (Do o r) u := by
  refine ⟨g.z_pos, fun hc => ?_⟩
  have := h.hull_ball' g hu hc
  rw [mem_closedBall, dist_zero_right] at this
  linarith [g.pole_far, g.R_pos]

theorem mapOut {u : ℝ} (hu : 0 ≤ u) : IsMapOut (fwdHull (Do o r) u) (unc (Do o r) u) :=
  isMapOut_fwdMap (Do_cont h g.z_big g.R_pos) (Do_zero h g.z_big g.R_pos) hu

theorem isHull {u : ℝ} (hu : 0 ≤ u) : IsHPHull (fwdHull (Do o r) u) :=
  isHPHull_fwdHull (Do_cont h g.z_big g.R_pos) hu

/-- The hypotheses of the potential identity hold up to the exit. -/
theorem poleHyp (α b : ℝ) : PoleHyp (Do o r) (eo o r) (ηo o r) o.z α b
    (poleCut o.R α b o.z g.R_pos g.pole_far) (ball 0 (3 * o.R)) where
  cont := Do_cont h g.z_big g.R_pos
  zero := Do_zero h g.z_big g.R_pos
  t_pos := h.eo_pos g
  trace_cont := h.ηo_cont g
  fill := fun s hs => by
    have hS := h.So_mem g ⟨hs.1.le, hs.2⟩
    have := h.fill_eq g (t := (So o r s).toNNReal) (Real.toNNReal_le_iff_le_coe.2 hS.2)
    rwa [Real.coe_toNNReal _ hS.1, h.u_So g ⟨hs.1.le, hs.2⟩] at this
  pole := h.pole_mem g le_rfl
  open_N := isOpen_ball
  zero_N := mem_ball_self (by linarith [g.R_pos])
  hull_N := (closure_minimal (h.hull_ball g) isClosed_closedBall).trans
    (closedBall_subset_ball (by linarith [g.R_pos]))
  f_eq := fun z hz _ => poleCut_eq g.R_pos g.pole_far (mem_ball_zero_iff.1 hz)
  dens_N := fun z hz => poleCut_dens g.R_pos g.pole_far (mem_ball_zero_iff.1 hz)
  small := fun s hs y hyN hy u hu => by
    have hue : u ≤ eo o r := hu.2.trans hs.2
    have hR := g.R_pos
    have h1 := norm_mapOut_lt (h.isHull g hu.1) (h.mapOut g hu.1) hR (h.hull_ball' g hue)
      (Ito.mem_diff_fwdHull_of_le hy hu.2) (by linarith [mem_ball_zero_iff.1 hyN])
    have h2 := IsMapOut.norm_sub_le_of_four_mul_le (x := 0) (h.isHull g hu.1) (h.mapOut g hu.1) hR
      (by simpa using h.hull_ball' g hue) (w := o.z) g.z_pos (by simpa using by linarith [g.pole_far])
    have h3 := norm_sub_norm_le o.z (unc (Do o r) u o.z)
    rw [norm_sub_rev] at h3
    linarith [g.pole_far]

end Reg

end IGBlueprint.Lib.N24_1Fin
