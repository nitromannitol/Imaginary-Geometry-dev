import IGBlueprint.Lib.N72_0FinVsc
import IGBlueprint.Lib.N72_0FinSlx
import IGBlueprint.Lib.N57_2FinKap

/-!
# Node 72.0: the banks at a visit are the walls of the plane

`bk r Z s`: the side `s` of the banks `Z`, in the logarithm of the disk. `visit_det`: for the later path of an inward traversal between two walls the banks are,
near the target and in the logarithm of the plane, the walls, on the sheet of the turn of the marks. `germ_of`: from there to a line of the field in the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Vis

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (wp wp_cont wp_inj liftC lc Kap exists_kap lift_end Is)
open IGBlueprint.Lib.N72_3Fin.Roo (cv Ec Hc H_sub An)
open IGBlueprint.Lib.N56_4Fin (Dr)
open IGBlueprint.Lib.N72_0Fin.Wls
open IGBlueprint.Lib.N72_0Fin.Loc

/-- One side of the banks in the logarithm of the disk. -/
def bk (r : Radial) (Z : BankPair) (s : Side) : Set ℂ := {v | wp (-Complex.I * v - r.W 0) ∈ (Z s).trace}

theorem crv_of {r : Radial} (h : Whole r) (hA : AllGen r.W) : ∃ κ, Crv (liftC r) (cv r) κ := by
  obtain ⟨κ, k⟩ := exists_kap h hA
  refine ⟨κ, k.mono, fun t => ⟨?_, k.lt t⟩, k.surj, fun t => ?_, lift_end hA h⟩
  · rw [← k.zero]; exact k.mono.monotone bot_le
  · rw [k.run]
    show wp _ = wp (fullTurn * ((_ - _) / fullTurn))
    rw [mul_div_cancel₀ _ ft_ne]; rfl

/-- The lift of the chart in the logarithm of the disk. -/
theorem E_ec {L : InwardLift} {w : ℝ → ℝ} (R : Dr L w) {τ : ℝ} {n : ℤ} {U : Window} {F : SphereMap} {m : ℂ → ℝ} (hU : U = win (L.regionAt τ))
    (hF : normalizedDisk U τ F) {v : ℂ} (hv : v.re < 0) :
    (dat U τ F m).E v = deck n (Ec L w τ ((-Complex.I * v - (w τ + fullTurn * n : ℝ)) / fullTurn)) := by
  subst hU
  have C := N45_1Fin.chart R.drv.1 τ
  have h1 := N53_4Fin.logs_same (same hF C.norm).2 (-τ)
  have hft : ((fullTurn : ℝ) : ℂ) = 2 * π := by unfold fullTurn; push_cast; ring
  set z := (-Complex.I * v - (w τ + fullTurn * n : ℝ)) / fullTurn with hz
  have h2 : (w τ + 2 * π * z : ℂ) = -Complex.I * v - fullTurn * n := by
    rw [hz, ← hft, mul_div_cancel₀ _ ft_ne]; push_cast; ring
  have h3 : Complex.exp (Complex.I * (w τ + 2 * π * z)) = Complex.exp v := by
    rw [h2, show Complex.I * (-Complex.I * v - fullTurn * n) = v + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by
      rw [hft]; push_cast; linear_combination (-v) * Complex.I_sq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hvD : Complex.exp v ∈ D := by
    show _ ∈ Metric.ball (0:ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact (Real.exp_lt_exp.2 hv).trans_eq Real.exp_zero
  show v + logRatio D (localCoord F) (-τ) (Complex.exp v) = deck n (Complex.I * (w τ + 2 * π * z) + N45_1Fin.bd (L.f τ) τ (Complex.exp (Complex.I * (w τ + 2 * π * z))))
  rw [h3, C.bd_D hvD, h1.1, h2]
  show _ = _ + _ * _ * _
  unfold N45_1Fin.lg
  linear_combination v * Complex.I_sq

/-- **The banks at a visit are the walls.** -/
theorem visit_det {a c : Passage} {L : InwardLift} {w : ℝ → ℝ} (R : Dr L w) (S : Sl a c L) {τ : ℝ} {n : ℤ} {r : Radial}
    (hr : r.W = fun t => N45_1Fin.drv w τ t + fullTurn * n) (hw : Whole r) (hA : AllGen r.W) {Z : BankPair} (hZ : Is Z (liftC r)) {U : Window} {F : SphereMap} {m : ℂ → ℝ}
    (hU : U = win (L.regionAt τ)) (hF : normalizedDisk U τ F) (s : Side) :
    Same (bk r Z s) {v | v.re < 0 ∧ (dat U τ F m).E v ∈ deck n '' range (wal s a c).pos} := by
  obtain ⟨κ, hκ⟩ := crv_of hw hA
  obtain ⟨B, hB⟩ := walls_side (exists_ey R τ hr) S hκ hZ (ec_low R τ)
  have hp := ft_pos
  refine ⟨-(fullTurn * max B 0), fun v hv => ?_⟩
  have hv0 : v.re < 0 := hv.trans_le (neg_nonpos.2 (mul_nonneg hp.le (le_max_right _ _)))
  have hW0 : r.W 0 = w τ + fullTurn * n := by rw [hr]; show w (τ + (0:ℝ≥0)) + _ = _; rw [NNReal.coe_zero, add_zero]
  set z := (-Complex.I * v - (w τ + fullTurn * n : ℝ)) / fullTurn with hz
  have him : z.im = -v.re / fullTurn := by rw [hz, Complex.div_ofReal_im]; simp
  have h1 : max B 0 < z.im := by rw [him, lt_div_iff₀ hp]; linarith
  have h2 := hB z ((le_max_right _ _).trans_lt h1) ((le_max_left _ _).trans_lt h1) s
  have h3 : gp z = wp (-Complex.I * v - r.W 0) := by
    show wp (fullTurn * z) = _
    rw [hz, mul_div_cancel₀ _ ft_ne, hW0]
  rw [h3] at h2
  show _ ↔ v.re < 0 ∧ _
  rw [E_ec R (n := n) hU hF hv0]
  refine h2.trans ⟨fun h => ⟨hv0, _, h, rfl⟩, fun ⟨_, u, hu, e⟩ => ?_⟩
  rwa [← show u = Ec L w τ z from add_right_cancel e]

/-- **From the plane to the disk.** -/
theorem germ_of {E : ℂ → ℂ} (hE : Li E) {A S W : Set ℂ} (h1 : Same A {v | v.re < 0 ∧ E v ∈ W}) (h2 : Same (E '' S) W) (hS : ∀ v ∈ S, v.re < 0) : Same A S := by
  obtain ⟨R₁, h1⟩ := h1
  obtain ⟨R₂, h2⟩ := h2
  obtain ⟨R₃, h3⟩ := hE.low R₂
  refine ⟨min (min R₁ R₃) 0, fun v hv => ?_⟩
  have a1 := (hv.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have a3 := h3 v ((hv.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
  have a0 : v.re < 0 := hv.trans_le (min_le_right _ _)
  refine (h1 v a1).trans ⟨fun h => ?_, fun h => ⟨a0, (h2 _ a3).1 ⟨v, h, rfl⟩⟩⟩
  obtain ⟨u, hu, e⟩ := (h2 _ a3).2 h.2
  rwa [← hE.inj (hS u hu) a0 e]

end IGBlueprint.Lib.N72_0Fin.Vis
