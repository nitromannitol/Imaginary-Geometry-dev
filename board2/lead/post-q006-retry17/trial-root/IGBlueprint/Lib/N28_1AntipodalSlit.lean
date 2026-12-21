import IGBlueprint.Lib.N28_1InitialSlit
import IGBlueprint.Lib.N23_1FirstCircleHit
import IGBlueprint.Lib.N23_1CutGeometry
import IGBlueprint.Lib.N20_1G

/-! The actual antipodal one-force law has a simple initial slit
away from its original boundary. The initial local chart is chosen
from the already verified countable family. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N28_1AntipodalSlit

open IGBlueprint IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet
open IGBlueprint.Lib.N23_1 IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.RadTransfer IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw

theorem ae_antipodal_gap_zero {q ρ μ w : ℝ} (hq : 0<q) (hρ : -2<ρ) :
    ∀ᵐ r∂OneRadial q ρ μ w Real.pi,r.oneGap 0=Real.pi := by
  have hx : Real.pi∈Icc (0:ℝ) (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  obtain ⟨P,hP,hB,hP0⟩ := exists_wiener
  letI := hP
  apply ae_radial_of_ae (μ:=μ) (w:=w) hq hρ hx hB hP0
  filter_upwards [ae_fin_eq (q:=q) (μ:=μ) (x:=Real.pi) hB measurable_canonBM0 continuous_canonBM0 hρ hx]
    with f ⟨hfin,heq⟩
  have hg := goodGap_gapPath continuous_canonBM0 hρ hfin heq
  have hbuild : radProc q ρ μ w Real.pi canonBM0 f =
      build w Real.pi (gapPath q ρ μ Real.pi canonBM0 f) := by
    unfold radProc
    rw [if_pos hfin]
  rw [hbuild,N20_1G.oneGap_build]
  exact goodGap_zero hg (canonBM0_zero f)

theorem ae_antipodal_slit {q ρ μ w : ℝ} (hq : flowing q) (hρ : -2<ρ) :
    ∀ᵐ r∂OneRadial q ρ μ w Real.pi,∃ ε : ℝ≥0,0<ε ∧
      InjOn r.tip (Icc 0 ε) ∧ MapsTo r.tip (Ioc 0 ε) D := by
  have hx : Real.pi∈Icc (0:ℝ) (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  have hgap := ae_antipodal_gap_zero (μ:=μ) (w:=w) hq.1 hρ
  filter_upwards [N20_1G.good (μ:=μ) (w:=w) hq.1 hρ hx,hgap,
    ae_radial_window_geometry_full (μ:=μ) (w:=w) hq hρ hx] with r hgood hgap hWin
  have hW := hgood.2.2.1
  obtain ⟨pole,hpl,hpr,hav,-⟩ := exists_rat_avoids_two
    (show r.W 0+Real.pi/4<r.W 0+3*Real.pi/4 by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (r.V 0 0) (r.W 0)
  let y := (pole:ℝ)-r.W 0
  have hy : y∈Ioo (0:ℝ) Real.pi := by dsimp [y];constructor <;> linarith [Real.pi_pos]
  have hyM : y∈Ioo (1/2:ℝ) (2*Real.pi-1/2) := by
    dsimp [y]
    constructor <;> linarith [Real.pi_gt_three]
  let W₀ (t : ℝ) := r.W t.toNNReal
  have hW₀ : Continuous W₀ := continuous_toNNReal_comp hW
  let Y := Yp (1/8) y W₀
  have hY0 : Y 0=y := Yp_zero hW₀ (by norm_num) (by linarith [Real.pi_gt_three])
  have hYc : ContinuousWithinAt Y (Icc (0:ℝ) 1) 0 :=
    continuousOn_Yp hW₀ (by norm_num) (by linarith [Real.pi_gt_three]) zero_le_one 0 (by norm_num)
  have hnear : Y ⁻¹' Ioo (1/2:ℝ) (2*Real.pi-1/2) ∈ 𝓝[Icc (0:ℝ) 1] 0 :=
    hYc (Ioo_mem_nhds (by rw [hY0];exact hyM.1) (by rw [hY0];exact hyM.2))
  obtain ⟨δ,hδ,hδnear⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let T := min (δ/2) (1/2)
  have hT : 0<T := lt_min (by positivity) (by norm_num)
  have hT1 : T<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hinside : ∀ u∈Icc (0:ℝ) T,Y u∈Icc (1/2:ℝ) (2*Real.pi-1/2) := by
    intro u hu
    have hd : dist u 0<δ := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
      linarith [hu.2.trans (min_le_left _ _)]
    exact Ioo_subset_Icc_self (hδnear ⟨hd,⟨hu.1,hu.2.trans hT1.le⟩⟩)
  have hs0 : ((0:ℚ):ℝ).toNNReal=0 := by norm_num
  have hw0 : wOf r.W 0=W₀ := by funext t;simp [wOf,shiftW,W₀]
  have hY : ∀ u∈Icc (0:ℝ) T,
      Yp (1/((1:ℝ)+1)/4) ((pole:ℝ)-wOf r.W 0 0-2*Real.pi*(0:ℤ)) (wOf r.W 0) u
        ∈Icc (1/((1:ℝ)+1)) (2*Real.pi-1/((1:ℝ)+1)) := by
    have he : (1/((1:ℝ)+1)/4)=1/8 := by norm_num
    have hd : (1/((1:ℝ)+1))=1/2 := by norm_num
    rw [hw0]
    norm_num [W₀,y,Y,Real.toNNReal_zero] at hinside ⊢
    exact hinside
  have hwindow := hWin 0 pole le_rfl 0 1
  dsimp only at hwindow
  simp only [hs0] at hwindow
  have hY' := hY
  norm_num at hY' hwindow
  obtain ⟨hgeo,_,hc⟩ := hwindow hav T hT hT1 hY'
  have hshift : shiftW r.W 0=r.W := by funext t;simp [shiftW]
  rw [hshift,hw0] at hgeo
  rw [hshift] at hc
  have hgap' : r.V 0 0-r.W 0=Real.pi := hgap
  rw [hgap'] at hgeo
  have hgeo' : RadialWindowGeometry r.W pole y Real.pi T := by
    simpa [W₀,y] using hgeo
  obtain ⟨ε,hε,_,hI,hD⟩ := N28_1InitialSlit.exists_initial_slit hW hT rfl hy hgeo' hc
  exact ⟨ε,hε,hI,hD⟩

end IGBlueprint.Lib.N28_1AntipodalSlit

#print axioms IGBlueprint.Lib.N28_1AntipodalSlit.ae_antipodal_slit

#print axioms IGBlueprint.Lib.N28_1AntipodalSlit.ae_antipodal_gap_zero
