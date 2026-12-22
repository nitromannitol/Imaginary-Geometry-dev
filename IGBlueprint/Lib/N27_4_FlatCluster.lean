import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N62_4ImReflection
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# Node 27.4: a boundary cluster of the local chart lies on one of the two traces (card 34)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem flat_cluster {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin} (hp : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf))
    (hb : MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)))
    {z : ℕ → ℂ} {x : ℝ} {u : ℂ} (hz : ∀ n, z n ∈ halfDisk 4)
    (hx : Tendsto z atTop (𝓝 (x : ℂ)))
    (hu : Tendsto (fun n => localRec_F Ψ j w (z n)) atTop (𝓝 u)) :
    pt u ∈ (Ψ w).1.run '' Icc 0 1 ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w) := by
  have hr : 0 < (j.D.rad : ℝ) := j.hDv.1
  have hunit : ‖pythUnit j.u‖ = 1 := norm_pythUnit j.u
  have hucb : u ∈ Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8) :=
    Metric.isClosed_closedBall.mem_of_tendsto hu (Eventually.of_forall fun n => hb (hz n))
  have huball : u ∈ Metric.ball j.D.center (j.D.rad : ℝ) := by
    rw [Metric.mem_closedBall] at hucb
    rw [Metric.mem_ball]
    linarith
  have huH : rotMobiusDiskToH j.D (pythUnit j.u) u ∈ H :=
    rotMobiusDiskToH_im_pos j.hDv hunit huball
  have hpoleball : rotPole j.D (pythUnit j.u) ∉ Metric.ball j.D.center (j.D.rad : ℝ) := by
    have hd : dist (rotPole j.D (pythUnit j.u)) j.D.center = (j.D.rad : ℝ) := by
      have hc : ((j.D.rad : ℂ)) = (((j.D.rad : ℝ)) : ℂ) := by push_cast; rfl
      rw [dist_eq_norm, rotPole, add_sub_cancel_left, norm_mul, hunit, mul_one, hc,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [Metric.mem_ball, hd]
    exact lt_irrefl _
  have hRc : ContinuousAt (rotMobiusDiskToH j.D (pythUnit j.u)) u :=
    (continuousOn_rotMobiusDiskToH j.hDv hunit hpoleball).continuousAt
      (Metric.isOpen_ball.mem_nhds huball)
  have hconf := localRec_F_conformal_of_preconnected Ψ j hp
  have h2 := hconf.2.1
  have hζ : ∀ n, rotMobiusDiskToH j.D (pythUnit j.u) (localRec_F Ψ j w (z n)) =
      localRec_ζInv Ψ j w (z n) := fun n => by
    have hζH := (h2 (z n) (hz n).1).1.1
    have hne : localRec_ζInv Ψ j w (z n) ≠ -Complex.I := fun h => by
      have h' : 0 < (localRec_ζInv Ψ j w (z n)).im := hζH
      rw [h, Complex.neg_im, Complex.I_im] at h'
      linarith
    unfold localRec_F
    exact rotMobiusDiskToH_rotMobiusHToDisk j.hDv hunit hne
  have htend : Tendsto (fun n => localRec_ζInv Ψ j w (z n)) atTop
      (𝓝 (rotMobiusDiskToH j.D (pythUnit j.u) u)) :=
    (hRc.tendsto.comp hu).congr hζ
  have hcl : rotMobiusDiskToH j.D (pythUnit j.u) u ∈
      closure (H \ InteractingSLE.fillH (localRec_Kpre Ψ j w)) :=
    mem_closure_of_tendsto htend (Eventually.of_forall fun n => (h2 (z n) (hz n).1).1)
  have hnV : rotMobiusDiskToH j.D (pythUnit j.u) u ∉
      H \ InteractingSLE.fillH (localRec_Kpre Ψ j w) := fun hV => by
    have hg := ConformalImage.isMapOut_mapOut hconf.1
    have htW : Tendsto (fun n => localRec_ζInv Ψ j w (z n)) atTop
        (𝓝[H \ InteractingSLE.fillH (localRec_Kpre Ψ j w)]
          (rotMobiusDiskToH j.D (pythUnit j.u) u)) :=
      tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall fun n => (h2 (z n) (hz n).1).1⟩
    have h1 := (hg.1.1.continuousOn _ hV).tendsto.comp htW
    have h3 : Tendsto (fun n => (j.q_scale : ℂ) * z n + (localRec_xTip Ψ j w : ℂ)) atTop
        (𝓝 (ConformalImage.mapOut (InteractingSLE.fillH (localRec_Kpre Ψ j w))
          (rotMobiusDiskToH j.D (pythUnit j.u) u))) :=
      h1.congr fun n => (h2 (z n) (hz n).1).2
    have h4 := tendsto_nhds_unique h3 ((tendsto_const_nhds.mul hx).add tendsto_const_nhds)
    have h5 : 0 < (ConformalImage.mapOut (InteractingSLE.fillH (localRec_Kpre Ψ j w))
        (rotMobiusDiskToH j.D (pythUnit j.u) u)).im := hg.1.2.mapsTo hV
    rw [h4] at h5
    have hc : ((j.q_scale : ℂ)) = (((j.q_scale : ℝ)) : ℂ) := by push_cast; rfl
    rw [hc] at h5
    simp at h5
  have hfr : rotMobiusDiskToH j.D (pythUnit j.u) u ∈
      frontier (H \ InteractingSLE.fillH (localRec_Kpre Ψ j w)) ∩ H :=
    ⟨⟨hcl, fun h => hnV (interior_subset h)⟩, huH⟩
  obtain ⟨y, ⟨s, ⟨⟨v, hv, rfl⟩, htr⟩, rfl⟩, hRy⟩ :=
    frontier_compl_fillH_inter_H_subset_compact (localRec_Kpre_isCompact Ψ j w) hfr
  have hRv : rotMobiusDiskToH j.D (pythUnit j.u) v = rotMobiusDiskToH j.D (pythUnit j.u) u := hRy
  have hvne : v ≠ rotPole j.D (pythUnit j.u) := fun h =>
    rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u) (h ▸ hv)
  have hune : u ≠ rotPole j.D (pythUnit j.u) := fun h => hpoleball (h ▸ huball)
  have hvu : v = u := by
    rw [← rotMobiusHToDisk_rotMobiusDiskToH j.hDv hunit hvne, hRv,
      rotMobiusHToDisk_rotMobiusDiskToH j.hDv hunit hune]
  rw [← hvu]
  exact htr

end IGBlueprint.Lib.N27_4
