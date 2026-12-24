import IGBlueprint.Lib.N11_4SdmShf
import IGBlueprint.Lib.N11_1RepConvFree
import IGBlueprint.Lib.N11_1RepNearRai
import IGBlueprint.Lib.N11_4RnfLim

/-! # Node 11.4, seen twins: the chart of the rest near a free point of the line

`chart_free`: near a real point which the path up to `t` does not visit and which is seen, the chart of the past is a reflected one and its argument tends to 0.
`mark_back`: a mark of the word after the cut comes from a mark. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Sdm

open IGBlueprint InteractingSLE
open InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd IsForwardSol)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1Rep (Free₀ near_log flow_nearLin rad rad_pos rad_lt)
open IGBlueprint.Lib.N11_1RepNear (Fr)

variable {w v : Word} {a b : Stage} {t : ℝ≥0} {T : ℝ≥0∞} {k : ℝ}

/-- **The chart of the past near a free point.** -/
theorem chart_free (h : Fine w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) {x : ℝ} (hx : ∀ s ≤ t, a.η s ≠ (x : ℂ))
    (hcl : (x : ℂ) ∈ closure (IGBlueprint.H \ fwdHull a.toDrive.realDriver t)) :
    Tendsto (fun z => (logDerivFwd a.toDrive.realDriver t z).im) (𝓝[IGBlueprint.H \ fwdHull a.toDrive.realDriver t] (x : ℂ)) (𝓝 0) ∧
    (∃ u, IsForwardSol a.toDrive.realDriver (x : ℂ) t u) ∧
    ∃ r Yh, Fr (fwdMap a.toDrive.realDriver t) x r Yh ∧ ball (x : ℂ) r ∩ IGBlueprint.H ⊆ IGBlueprint.H \ fwdHull a.toDrive.realDriver t ∧
      Yh x = fwdMap a.toDrive.realDriver t x := by
  have hW := drv_c h
  have h0 := drv_0 h
  obtain ⟨-, -, -, -, -, hC⟩ := zip_data h ht0 ht
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hC.compact.isClosed.isOpen_compl (x : ℂ) (by rintro ⟨s, hs, e⟩; exact hx s hs.2 e)
  have h00 : (0 : ℂ) ∉ ball (x : ℂ) r := fun hh => h1 hh ⟨0, ⟨le_rfl, zero_le⟩, h.traced.generated.1.1⟩
  have hsub : ball (x : ℂ) r ∩ IGBlueprint.H ⊆ IGBlueprint.H \ fwdHull a.toDrive.realDriver t := by
    refine hC.absorb ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected (fun z hz => ⟨hz.2, h1 hz.1⟩) ?_
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hr)
    exact ⟨y, ⟨hy, hyO.1⟩, hyO⟩
  have hf : Free₀ a.toDrive.realDriver t x r := ⟨hW, h0, t.coe_nonneg, Set.disjoint_left.2 fun z hz hz' => (hsub ⟨hz, hz'.1⟩).2 hz'⟩
  refine ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, ?_⟩
  · set θ := min (1 / 2) (ε / 2)
    have hθ : 0 < θ := lt_min (by norm_num) (half_pos hε)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) (rad_pos (half_pos hr) hθ))] with z hz hzb
    have h2 := near_log hr h00 hθ (min_le_left _ _) hf hzb hz.1
    rw [Real.dist_eq, sub_zero]
    have : θ ≤ ε / 2 := min_le_right _ _
    linarith
  · have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    obtain ⟨f, A, h2, h3, h4⟩ := flow_nearLin hW h0 t.coe_nonneg hr hhalf (by norm_num) hf.dis h00
    have hρ := rad_pos (half_pos hr) hhalf
    have hsub' : ball (x : ℂ) (rad (r / 2) (1 / 2)) ⊆ ball (x : ℂ) r := ball_subset_ball (rad_lt hr).le
    have hup : ∀ z ∈ ball (x : ℂ) (rad (r / 2) (1 / 2)), 0 < z.im → 0 < (f z).im := fun z hz hzi => by
      rw [h3 ⟨hz, hzi⟩]; exact (hf.im_pos (hsub' hz) hzi).2
    have hS := N11_4Rnf.sym_of_lin hρ h2 hup
    obtain ⟨h5, h6⟩ := h4 x (mem_ball_self hρ)
    exact ⟨h5, _, f, ⟨hρ, h2.diff, hS.inj, h3, h2.real, fun z hz => (hf.im_pos (hsub' hz.1) hz.2).2⟩, fun z hz => hsub ⟨hsub' hz.1, hz.2⟩, h6⟩

/-- **A mark after the cut comes from a mark.** -/
theorem mark_back (h : Fine w a) (hw : w.ordered) (ht : (t : ℝ≥0∞) ≤ a.life) {x : ℝ} (hx : ∃ u, IsForwardSol a.toDrive.realDriver (x : ℂ) t u)
    (hm : (fwdMap a.toDrive.realDriver t (x : ℂ)).re ∈ (a.reword w t).marks) : x ∈ w.marks := by
  have hW := drv_c h
  have h0 := drv_0 h
  have ho := N4_1Gap.reword_ordered h.traced hw ht
  have e0 : a.toDrive.realDriver t = a.W t := by show a.W (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  obtain ⟨u, hu⟩ := hx
  have hz : fwdMap a.toDrive.realDriver t (x : ℂ) = u t := InteractingSLE.fwdMap_eq_of_isForwardSol hW hu ⟨t.coe_nonneg, le_rfl⟩
  have hu0 : u t ≠ 0 := (hu.2 t ⟨t.coe_nonneg, le_rfl⟩).1
  rw [hz] at hm
  rcases Restart.RetAux79.isForwardSol_real_cases hW h0 t.coe_nonneg hu with ⟨hx0, hal, e⟩ | ⟨hx0, hal, e⟩
  · rw [e, Complex.ofReal_re] at hm
    rw [e, Complex.ofReal_ne_zero] at hu0
    have hpos : 0 ≤ gImg a.toDrive.realDriver x t - a.toDrive.realDriver t := by
      have h1 := Restart.RetAux79.isForwardSol_real_cases hW h0 t.coe_nonneg hu
      have h2 := rightImg_mono_index hW t.coe_nonneg hx0.le
      have h3 := Sec5.Aux61Cpt.le_rightImg_zero hW t.coe_nonneg
      rw [rightImg_eq_gImg hW t.coe_nonneg hal] at h2
      linarith
    rcases hm with hm | ⟨i, hm⟩ | ⟨j, hm⟩
    · exact absurd hm hu0
    · exact absurd (le_antisymm ((show _ = _ from hm) ▸ ho.2.1 i) hpos) hu0
    · refine Or.inr (Or.inr ⟨Fin.cast N15_1M.length_right_rw j, ?_⟩)
      rw [N15_1M.xR_rw, N4_1Gap.right_img h.traced hw ht, ← e0] at hm
      exact Sec7.ColCov.eq_of_rightImg_eq_gImg hW t.coe_nonneg hal (by linarith)
  · rw [e, Complex.ofReal_re] at hm
    rw [e, Complex.ofReal_ne_zero] at hu0
    have hneg : -gImg (fun s => -a.toDrive.realDriver s) (-x) t - a.toDrive.realDriver t ≤ 0 := by
      have h2 := rightImg_mono_index hW.neg t.coe_nonneg (neg_pos.2 hx0).le
      have h3 := Sec5.Aux61Cpt.le_rightImg_zero hW.neg t.coe_nonneg
      have h4 := rightImg_eq_gImg hW.neg t.coe_nonneg hal
      have h5 : -a.toDrive.realDriver t ≤ gImg (fun s => -a.toDrive.realDriver s) (-x) t := h3.trans (h2.trans h4.le)
      linarith
    rcases hm with hm | ⟨i, hm⟩ | ⟨j, hm⟩
    · exact absurd hm hu0
    · refine Or.inr (Or.inl ⟨Fin.cast N15_1M.length_left_rw i, ?_⟩)
      rw [N15_1M.xL_rw, N4_1Gap.left_img h.traced hw ht, ← e0] at hm
      have hWn : Continuous fun s => -a.toDrive.realDriver s := hW.neg
      have := Sec7.ColCov.eq_of_rightImg_eq_gImg hWn (m := -w.xL (Fin.cast N15_1M.length_left_rw i)) t.coe_nonneg hal (by
        linarith)
      linarith
    · exact absurd (le_antisymm hneg ((show _ = _ from hm) ▸ ho.2.2.2 j)) hu0

end IGBlueprint.Lib.N11_4Sdm
