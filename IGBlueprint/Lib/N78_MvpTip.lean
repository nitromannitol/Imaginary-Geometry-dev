import IGBlueprint.Lib.N79_1RulLauHul
import IGBlueprint.Lib.N72_7FinFflTip
import IGBlueprint.Lib.N16_1FinBank
import IGBlueprint.Lib.N4_1GapReal
import IGBlueprint.Lib.N78_KmvPth
import IGBlueprint.Lib.N78_MvpAng

/-!
# Node 78.1, `PathSidesStep`: the map at the time `T` near a boundary point

* `tip_zero`: near the tip the map at the time `T` tends to `0`.
* `far_left`, `far_right`: the inverse is real outside `[bL, bR]`.
* `wall_left`, `wall_right`: a free real point goes to a real point outside `(bL, bR)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N27_4Fin (zipMap zip_eq zip_plate)
open IGBlueprint.Lib.N78_Kmv (drv)
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd Hbar)
open InteractingSLE InteractingSLE.MartChar.RealFlow

local notation "QH" => QuantumZipper.H

variable {w : Word} {a : Stage} {T : ℝ≥0}

theorem drv_c (h : Reg w a) : Continuous (drv a) := h.fr.1.comp continuous_real_toNNReal

theorem drv_z (h : Reg w a) : drv a 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact h.zero

theorem zip_fwd (h : Reg w a) (hT : (T : ℝ≥0∞) ≤ a.life) {z : ℂ} (hz : z ∈ QH \ fwdHull (drv a) T) : zipMap a T (fwdMap (drv a) T z) = z := by
  rw [zip_eq h hT (QuantumZipper.FwdHolo.mapsTo_fwdMap (drv_c h) T.coe_nonneg hz)]
  exact QuantumZipper.RS.fwdMapInv_fwdMap (drv_c h) (drv_z h) T.coe_nonneg hz

/-- The value of the inverse at a limit of the map. -/
theorem zip_at (h : Reg w a) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {X : Type*} {l : Filter X} [l.NeBot] {f : X → ℂ}
    (hf : ∀ᶠ u in l, f u ∈ QH \ fwdHull (drv a) T) {p μ : ℂ} (hp : Tendsto f l (𝓝 p)) (hμ : Tendsto (fun u => fwdMap (drv a) T (f u)) l (𝓝 μ)) :
    μ ∈ Hbar ∧ zipMap a T μ = p := by
  have h1 : ∀ᶠ u in l, fwdMap (drv a) T (f u) ∈ Hbar := hf.mono fun u hu =>
    QuantumZipper.H_subset_Hbar (QuantumZipper.FwdHolo.mapsTo_fwdMap (drv_c h) T.coe_nonneg hu)
  have h2 : μ ∈ Hbar := (isClosed_le continuous_const Complex.continuous_im : IsClosed {z : ℂ | 0 ≤ z.im}).mem_of_tendsto hμ h1
  refine ⟨h2, tendsto_nhds_unique (((zip_plate h hT0 hT).cont μ h2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hμ, h1⟩)) (hp.congr' ?_)⟩
  exact hf.mono fun u hu => (zip_fwd h hT hu).symm

/-- **Near the tip the map tends to `0`.** -/
theorem tip_zero (h : Reg w a) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) :
    Tendsto (fwdMap (drv a) T) (𝓝[QH \ fwdHull (drv a) T] (a.η T)) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := WangWu.exists_norm_fwdMap_sub_le (drv_c h) (drv_z h) T.coe_nonneg
  refine (isCompact_closedBall (0 : ℂ) (‖a.η T‖ + 1 + C)).tendsto_nhds_of_unique_mapClusterPt ?_ fun μ _ hμ => ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a.η T) one_pos)] with z h1 h2
    rw [mem_closedBall_zero_iff]
    rw [mem_ball, dist_eq_norm] at h2
    have h3 := hC z h1
    have h4 := norm_add_le (fwdMap (drv a) T z - z) (z - a.η T + a.η T)
    have h5 := norm_add_le (z - a.η T) (a.η T)
    rw [show fwdMap (drv a) T z - z + (z - a.η T + a.η T) = fwdMap (drv a) T z by ring] at h4
    linarith
  · obtain ⟨U, hU, hU'⟩ := mapClusterPt_iff_ultrafilter.1 hμ
    obtain ⟨h1, h2⟩ := zip_at h hT0 hT (l := (U : Filter ℂ)) (f := id) (hU self_mem_nhdsWithin) (hU.trans nhdsWithin_le_nhds) hU'
    exact N72_7Fin.Fot.Tu.Ffl.tip_only h hT0 hT h1 h2

/-! ### Free real points -/

/-- The inverse at the image of a free real point. -/
theorem zip_free (h : Reg w a) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {y : ℝ} (hy : ∃ u, IsForwardSol (drv a) (y : ℂ) T u) :
    zipMap a T (fwdMap (drv a) T y) = y ∧ Tendsto (fwdMap (drv a) T) (𝓝[QH] (y : ℂ)) (𝓝 (fwdMap (drv a) T y)) := by
  obtain ⟨u, hu⟩ := hy
  have h1 := tendsto_fwdMap_of_isForwardSol_real (drv_c h) (drv_z h) T.coe_nonneg hu
  rw [← QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨T.coe_nonneg, le_rfl⟩] at h1
  have h2 := Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol (drv_c h) T.coe_nonneg hu
  have : (𝓝[QH] (y : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real y
  refine ⟨(zip_at h hT0 hT (l := 𝓝[QH] (y : ℂ)) (f := id) ?_ (tendsto_id.mono_left nhdsWithin_le_nhds) h1).2, h1⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h2)] with z h3 h4
  exact ⟨h3, fun h5 => h4 (subset_closure h5)⟩

theorem re_eq (_h : Reg w a) {y : ℝ} : fwdMap (drv a) T y = (((fwdMap (drv a) T y).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact Exist.StagedLaw.im_fwdMap_ofReal (drv a) T.coe_nonneg y)

/-- The inverse is real to the right of `bR`. -/
theorem far_right (h : Reg w a) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {m : ℝ} (hm : bR (drv a) T < m) : (zipMap a T m).im = 0 := by
  obtain ⟨y, hy, hal, he⟩ := N16_1Fin.attain (drv_c h) T.coe_nonneg (x := 0) (c := m + drv a T) (by unfold bR at hm; linarith)
  have hs := (Certify2426.exists_isForwardSol_iff_alive (drv_c h) (by rw [drv_z h]; exact hy)).2 hal
  have h1 := (N4_1Gap.right_flow (drv_c h) (drv_z h) T.coe_nonneg hy hs).2
  have h2 : (fwdMap (drv a) T y).re = m := by linarith
  have h3 := (zip_free h hT0 hT hs).1
  rw [re_eq h, h2] at h3
  rw [h3, Complex.ofReal_im]

/-- The inverse is real to the left of `bL`. -/
theorem far_left (h : Reg w a) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {m : ℝ} (hm : m < bL (drv a) T) : (zipMap a T m).im = 0 := by
  obtain ⟨y, hy, hal, he⟩ := N16_1Fin.attain (V := fun s => -drv a s) (drv_c h).neg T.coe_nonneg (x := 0) (c := -m - drv a T) (by unfold bL at hm; linarith)
  have hs' := (Certify2426.exists_isForwardSol_iff_alive (W := fun s => -drv a s) (drv_c h).neg (by show -drv a 0 < y; rw [drv_z h, neg_zero]; exact hy)).2 hal
  have hs : ∃ u, IsForwardSol (drv a) ((-y : ℝ) : ℂ) T u := by
    refine Certify2426.exists_isForwardSol_neg_iff.2 ?_
    simpa using hs'
  have h1 := (N4_1Gap.left_flow (drv_c h) (drv_z h) T.coe_nonneg (neg_neg_iff_pos.2 hy) hs).2
  rw [neg_neg, he] at h1
  have h2 : (fwdMap (drv a) T ((-y : ℝ) : ℂ)).re = m := by linarith
  have h3 := (zip_free h hT0 hT hs).1
  rw [re_eq h, h2] at h3
  rw [h3, Complex.ofReal_im]

/-- **A free point of the right half line** goes to a point right of `bR`. -/
theorem wall_right (h : Reg w a) {y : ℝ} (hy : 0 < y) (hc : (y : ℂ) ∉ closure (fwdHull (drv a) T)) :
    ∃ m : ℝ, bR (drv a) T ≤ m ∧ Tendsto (fwdMap (drv a) T) (𝓝[QH] (y : ℂ)) (𝓝 (m : ℂ)) := by
  have hs := Supp8.BHMean.exists_isForwardSol_of_notMem_closure (drv_c h) (drv_z h) T.coe_nonneg hc hy.ne'
  obtain ⟨h1, h2⟩ := N4_1Gap.right_flow (drv_c h) (drv_z h) T.coe_nonneg hy hs
  obtain ⟨u, hu⟩ := hs
  have h3 := tendsto_fwdMap_of_isForwardSol_real (drv_c h) (drv_z h) T.coe_nonneg hu
  rw [← QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨T.coe_nonneg, le_rfl⟩, re_eq h] at h3
  refine ⟨_, ?_, h3⟩
  have h4 := rightImg_le_gImg (drv_c h) T.coe_nonneg hy h1
  unfold bR; linarith

/-- **A free point of the left half line** goes to a point left of `bL`. -/
theorem wall_left (h : Reg w a) {y : ℝ} (hy : y < 0) (hc : (y : ℂ) ∉ closure (fwdHull (drv a) T)) :
    ∃ m : ℝ, m ≤ bL (drv a) T ∧ Tendsto (fwdMap (drv a) T) (𝓝[QH] (y : ℂ)) (𝓝 (m : ℂ)) := by
  have hs := Supp8.BHMean.exists_isForwardSol_of_notMem_closure (drv_c h) (drv_z h) T.coe_nonneg hc hy.ne
  obtain ⟨h1, h2⟩ := N4_1Gap.left_flow (drv_c h) (drv_z h) T.coe_nonneg hy hs
  obtain ⟨u, hu⟩ := hs
  have h3 := tendsto_fwdMap_of_isForwardSol_real (drv_c h) (drv_z h) T.coe_nonneg hu
  rw [← QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨T.coe_nonneg, le_rfl⟩, re_eq h] at h3
  refine ⟨_, ?_, h3⟩
  have h4 := rightImg_le_gImg (w := fun s => -drv a s) (drv_c h).neg T.coe_nonneg (neg_pos.2 hy) h1
  unfold bL; linarith

end IGBlueprint.Lib.N78_Mvp
