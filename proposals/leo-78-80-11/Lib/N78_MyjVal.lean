import IGBlueprint.Lib.N78_MubRun
import InteractingSLE.Spec.Supplement.BR4aInWordFlow
import InteractingSLE.Spec.Sec5.GlueCondUnionImgLim
import InteractingSLE.Spec.Sec7.ColCovIncoming
import InteractingSLE.Spec.Restart.FCAux79MeanFlow

/-!
# Node 78.1, `FlowWallStep`, second part: the boundary value at a fixed time

`stage_wall`: before the end of the life of a run the mean has at a free real point the height of the word there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Myj

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Kmv
open InteractingSLE InteractingSLE.MartChar.RealFlow InteractingSLE.Theorem14.BR4aIn
open QuantumZipper (H fwdHull fwdMap)
open IGBlueprint.Lib.N7_3Fin (Facts)

variable {k : ℝ} {w : Word} {a : Stage} {c : Curve}

theorem le_img {W : ℝ → ℝ} (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : W s ≤ rightImg W x s :=
  le_csInf (imgSet_nonempty hW x hs) fun _ ⟨_, _, hy, hg⟩ => hg ▸ (hy.lt_gImg hW ⟨hs, le_rfl⟩).le

/-- **The mean at a time before the end of the life has the height of the word at a free real point.** -/
theorem stage_wall (hF : Facts w a) (h : IsRunOf w c a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {y : ℝ} (hy : y ∉ w.marks) {ρ : ℝ} (hρ : 0 < ρ)
    (hd : Disjoint (ball (y : ℂ) ρ) (fwdHull (drv a) t)) : Tendsto (N4_5W.stageMean k w a t) (𝓝[H] (y : ℂ)) (𝓝 (w.heights k y)) := by
  have hW : Continuous (drv a) := cont_drv hF
  have hW0 : drv a 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact hF.zero
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hy0 : y ≠ 0 := fun e => hy (e ▸ Or.inl rfl)
  have hyL : ∀ i, w.xL i ≠ y := fun i e => hy (Or.inr (Or.inl ⟨i, e⟩))
  have hyR : ∀ i, w.xR i ≠ y := fun i e => hy (Or.inr (Or.inr ⟨i, e⟩))
  have hcl : (y : ℂ) ∉ closure (fwdHull (drv a) t) := fun hc => by
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hc _ isOpen_ball (mem_ball_self hρ)
    exact Set.disjoint_left.1 hd hz hz'
  have eW : drv a t = a.W t := by show a.W (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  have eL : (fun i => N2_2Integrand.drvL w (fun _ : Unit => a) i t () - N2_2Integrand.drvW (fun _ : Unit => a) t ()) =
      fun i => -rightImg (fun s => -drv a s) (-w.xL i) t - drv a t := by
    funext i; rw [eW]; exact congrArg (· - a.W t) (N78_Mub.force_left h ht i)
  have eR : (fun i => N2_2Integrand.drvR w (fun _ : Unit => a) i t () - N2_2Integrand.drvW (fun _ : Unit => a) t ()) =
      fun i => rightImg (drv a) (w.xR i) t - drv a t := by
    funext i; rw [eW]; exact congrArg (· - a.W t) (N78_Mub.force_right h ht i)
  have hu := N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () t
  rw [eL, eR] at hu
  obtain ⟨hb, hcase⟩ := flowVal_spec hW hW0 ht0 hcl hy0
  have hre : (ConformalImageFull.bdryVal (drv a) y t - drv a t).re = flowVal (drv a) t y - drv a t := by
    rw [hb, ← Complex.ofReal_sub, Complex.ofReal_re]
  have hWn : Continuous fun s => -drv a s := hW.neg
  have key : flowVal (drv a) t y - drv a t ∉ forceJumpSet (fun i => -rightImg (fun s => -drv a s) (-w.xL i) t - drv a t)
        (fun i => rightImg (drv a) (w.xR i) t - drv a t) ∧
      forceBoundaryData k w.ρL w.ρR (fun i => -rightImg (fun s => -drv a s) (-w.xL i) t - drv a t)
        (fun i => rightImg (drv a) (w.xR i) t - drv a t) (flowVal (drv a) t y - drv a t) = w.heights k y := by
    rcases hcase with ⟨hp, hal, hv⟩ | ⟨hn, hal, hv⟩
    · have hlt := hal.lt_gImg hW ⟨ht0, le_rfl⟩
      rw [hv]
      refine ⟨?_, Restart.FCAux79.forceBoundaryData_flow_right _ _ hW ht0 hp hal hyR⟩
      rintro (h1 | ⟨i, h1⟩ | ⟨i, h1⟩)
      · linarith
      · have := le_img hWn ht0 (-w.xL i)
        simp only at h1 this
        linarith
      · simp only at h1
        exact hyR i (InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hW ht0 hal (by linarith))
    · have hlt := hal.lt_gImg hWn ⟨ht0, le_rfl⟩
      have hne : ∀ i, -gImg (fun s => -drv a s) (-y) t - drv a t ≠ -rightImg (fun s => -drv a s) (-w.xL i) t - drv a t := fun i h1 =>
        hyL i (neg_injective (InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hWn ht0 hal (by linarith)))
      rw [hv]
      refine ⟨?_, ?_⟩
      · rintro (h1 | ⟨i, h1⟩ | ⟨i, h1⟩)
        · linarith
        · exact hne i h1.symm
        · have := le_img hW ht0 (w.xR i)
          simp only at h1
          linarith
      · have := Restart.FCAux79.forceBoundaryData_flow_left (κ := k) (xR := w.xR) w.ρL w.ρR hW ht0 (neg_pos.2 hn) hal
          (fun i e => hyL i (neg_injective e)) hne
        rw [neg_neg] at this
        exact this
  have := Sec5.GlueImg.tendsto_couplingMean_of_real hW hW0 ht0 hρ hd k hu (by rw [hre]; exact key.1)
  rw [hre, key.2] at this
  exact this

end IGBlueprint.Lib.N78_Myj
