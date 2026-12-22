import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N4_5

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

private theorem rot_sphere_im {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ}
    (hz : dist z D.center = (D.rad : ℝ)) : (rotMobiusDiskToH D u z).im = 0 := by
  unfold rotMobiusDiskToH mobiusDiskToH
  set w : ℂ := (rotToNorth D u z - D.center) / (((D.rad : ℝ) : ℂ) * Complex.I) with hw
  have hr : (0 : ℝ) < (D.rad : ℝ) := hDv.1
  have hn : ‖w‖ = 1 := by
    rw [hw, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
      norm_rotToNorth_sub D hu, ← dist_eq_norm, hz, div_self hr.ne']
  have hs : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
  change (Complex.I * ((1 + w) / (1 - w))).im = 0
  rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul, Complex.div_re,
    ← add_div]
  have : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 0 := by
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im]
    linear_combination -hs
  rw [this, zero_div]

theorem isPreconnected_localRec_Kpre_union_lowerHalf {g : GatePair} {δ_col : ℝ}
    {p : CorridorNestSpec g δ_col} (Ψ : Fld p.obsWin → Curve × Curve)
    (j : LocalRecSpec p) (w : Fld p.obsWin)
    (hfin1 : ∀ u ∈ Icc (0 : ℝ) 1, (Ψ w).1.run u ≠ pole)
    (hfin2 : ∀ u ∈ Icc (0 : ℝ) (localRec_tRec Ψ j w), (Ψ w).2.run u ≠ pole)
    (h0_1 : value ((Ψ w).1.run 0) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
    (h0_2 : value ((Ψ w).2.run 0) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
    (hmiss1 : ∀ u ∈ Icc (0 : ℝ) 1,
      (j.D.δ : ℝ) ≤ dist (value ((Ψ w).1.run u)) (rotPole j.D (pythUnit j.u)))
    (hmiss2 : ∀ u ∈ Icc (0 : ℝ) (localRec_tRec Ψ j w),
      (j.D.δ : ℝ) ≤ dist (value ((Ψ w).2.run u)) (rotPole j.D (pythUnit j.u))) :
    IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) := by
  have hLH_conn : IsPreconnected Restart.lowerHalf := (convex_halfSpace_im_le 0).isPreconnected
  have hmob_c := continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u)
    (rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u))
  have hconnect_curve : ∀ (c : Curve) (T : ℝ) (hT0 : 0 ≤ T)
      (hfin : ∀ u ∈ Icc 0 T, c.run u ≠ pole)
      (h0_out : value (c.run 0) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
      (hmiss : ∀ u ∈ Icc 0 T, (j.D.δ : ℝ) ≤ dist (value (c.run u)) (rotPole j.D (pythUnit j.u)))
      (u : ℝ) (hu : u ∈ Icc 0 T) (hcb : value (c.run u) ∈ rotCompactBase j.D (pythUnit j.u)),
      ∃ C : Set ℂ, IsPreconnected C ∧
        rotMobiusDiskToH j.D (pythUnit j.u) (value (c.run u)) ∈ C ∧
        (C ∩ Restart.lowerHalf).Nonempty ∧
        C ⊆ rotMobiusDiskToH j.D (pythUnit j.u) '' (rotCompactBase j.D (pythUnit j.u) ∩
          (fun t => value (c.run t)) '' Icc 0 T) := by
    intro c T hT0 hfin h0_out hmiss u hu hcb
    have hval_c : ContinuousOn (fun t : ℝ => value (c.run t)) (Icc 0 T) := fun t ht =>
      ((N4_5.continuousAt_value (hfin t ht)).comp (N17_2Window.continuous_run c).continuousAt).continuousWithinAt
    let S_out : Set ℝ := {v ∈ Icc 0 u | (j.D.rad : ℝ) ≤ dist (value (c.run v)) j.D.center}
    have h0_mem : (0 : ℝ) ∈ S_out := ⟨⟨le_rfl, hu.1⟩, le_of_not_ge (by simpa [Metric.mem_closedBall] using h0_out)⟩
    have hSout_cl' : IsClosed S_out := by
      have h1 : ContinuousOn (fun v => dist (value (c.run v)) j.D.center) (Icc 0 u) := fun x hx =>
        (hval_c.mono (Icc_subset_Icc_right hu.2) x hx).dist continuousWithinAt_const
      exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let v₀ : ℝ := sSup S_out
    have hv₀_mem : v₀ ∈ S_out := hSout_cl'.csSup_mem ⟨0, h0_mem⟩ ⟨u, fun v hv => hv.1.2⟩
    have hv₀_in : ∀ v ∈ Icc v₀ u, value (c.run v) ∈ rotCompactBase j.D (pythUnit j.u) := fun v hv => by
      have hv_T : v ∈ Icc 0 T := ⟨hv₀_mem.1.1.trans hv.1, hv.2.trans hu.2⟩
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hv.1 with rfl | hlt
        · -- By continuity from the right (or `v₀ = u`), `dist (value (c.run v₀)) D.center ≤ D.rad`!
          rcases eq_or_lt_of_le hv₀_mem.1.2 with heq | hv0_lt
          · rw [heq]; exact hcb.1
          · change dist (value (c.run v₀)) j.D.center ≤ (j.D.rad : ℝ)
            have hlt_all : ∀ w ∈ Ioc v₀ u, dist (value (c.run w)) j.D.center < (j.D.rad : ℝ) := fun w hw => by
              by_contra hge; push Not at hge
              exact hw.1.not_ge (le_csSup ⟨u, fun t ht => ht.1.2⟩ ⟨⟨hv₀_mem.1.1.trans hw.1.le, hw.2⟩, hge⟩)
            have hlim : Tendsto (fun w => dist (value (c.run w)) j.D.center) (𝓝[Icc 0 T] v₀)
                (𝓝 (dist (value (c.run v₀)) j.D.center)) :=
              Filter.Tendsto.dist (hval_c v₀ ⟨hv₀_mem.1.1, hv₀_mem.1.2.trans hu.2⟩) tendsto_const_nhds
            haveI := left_nhdsWithin_Ioc_neBot hv0_lt
            refine le_of_tendsto (hlim.mono_left (nhdsWithin_mono (s := Ioc v₀ u) _ ?_)) ?_
            · exact Ioc_subset_Icc_self.trans (Icc_subset_Icc hv₀_mem.1.1 hu.2)
            · filter_upwards [self_mem_nhdsWithin] with w hw
              exact (hlt_all w hw).le
        · have hlt' : dist (value (c.run v)) j.D.center < (j.D.rad : ℝ) := by
            by_contra hge; push Not at hge
            exact hlt.not_ge (le_csSup ⟨u, fun t ht => ht.1.2⟩ ⟨⟨hv₀_mem.1.1.trans hv.1, hv.2⟩, hge⟩)
          exact Metric.mem_closedBall.2 hlt'.le
      · rw [Metric.mem_ball, not_lt]; exact hmiss v hv_T
    have hv₀_sph : dist (value (c.run v₀)) j.D.center = (j.D.rad : ℝ) :=
      le_antisymm (Metric.mem_closedBall.1 (hv₀_in v₀ ⟨le_rfl, hv₀_mem.1.2⟩).1) hv₀_mem.2
    let C := rotMobiusDiskToH j.D (pythUnit j.u) '' ((fun v => value (c.run v)) '' Icc v₀ u)
    refine ⟨C, ?_, ⟨value (c.run u), ⟨u, ⟨hv₀_mem.1.2, le_rfl⟩, rfl⟩, rfl⟩, ?_, ?_⟩
    · exact ((isPreconnected_Icc.image _ (hval_c.mono (Icc_subset_Icc hv₀_mem.1.1 hu.2))).image _
        (hmob_c.mono (by rintro _ ⟨v, hv, rfl⟩; exact hv₀_in v hv)))
    · refine ⟨rotMobiusDiskToH j.D (pythUnit j.u) (value (c.run v₀)),
        ⟨value (c.run v₀), ⟨v₀, ⟨le_rfl, hv₀_mem.1.2⟩, rfl⟩, rfl⟩, ?_⟩
      change (rotMobiusDiskToH j.D (pythUnit j.u) (value (c.run v₀))).im ≤ 0
      have him0 : (rotMobiusDiskToH j.D (pythUnit j.u) (value (c.run v₀))).im = 0 :=
        rot_sphere_im j.hDv (norm_pythUnit j.u) hv₀_sph
      linarith
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨value (c.run v), ⟨hv₀_in v hv, ⟨v, ⟨hv₀_mem.1.1.trans hv.1, hv.2.trans hu.2⟩, rfl⟩⟩, rfl⟩
  have h0_LH : (0 : ℂ) ∈ Restart.lowerHalf := by simp [Restart.lowerHalf]
  refine isPreconnected_of_forall (0 : ℂ) fun z hz => ?_
  rcases hz with hzK | hzL
  · obtain ⟨x, ⟨_, ⟨⟨x', hx'_cb, rfl⟩, hx_tr⟩, rfl⟩, rfl⟩ := hzK
    have hval_x' : value (pt x') = x' := rfl
    rw [hval_x'] at *
    have hex_C : ∃ C : Set ℂ, IsPreconnected C ∧ rotMobiusDiskToH j.D (pythUnit j.u) x' ∈ C ∧
        (C ∩ Restart.lowerHalf).Nonempty ∧ C ⊆ localRec_Kpre Ψ j w := by
      rcases hx_tr with ⟨u, hu, hrun⟩ | ⟨u, hu, hrun⟩
      · have hx'_eq : x' = value ((Ψ w).1.run u) := by rw [hrun]; rfl
        rw [hx'_eq] at hx'_cb ⊢
        obtain ⟨C, hCc, hzC, hCL, hCsub⟩ := hconnect_curve (Ψ w).1 1 zero_le_one
          hfin1 h0_1 hmiss1 u hu hx'_cb
        refine ⟨C, hCc, hzC, hCL, hCsub.trans ?_⟩
        rintro _ ⟨y, ⟨hy_cb, ⟨v, hv, rfl⟩⟩, rfl⟩
        exact ⟨value ((Ψ w).1.run v), ⟨pt (value ((Ψ w).1.run v)), ⟨⟨_, hy_cb, rfl⟩,
          Or.inl ⟨v, hv, by exact (N4_5.pt_value' (hfin1 v hv)).symm⟩⟩, rfl⟩, rfl⟩
      · have hx'_eq : x' = value ((Ψ w).2.run u) := by rw [hrun]; rfl
        rw [hx'_eq] at hx'_cb ⊢
        obtain ⟨C, hCc, hzC, hCL, hCsub⟩ := hconnect_curve (Ψ w).2 (localRec_tRec Ψ j w) (localRec_tRec_nonneg Ψ j w)
          hfin2 h0_2 hmiss2 u hu hx'_cb
        refine ⟨C, hCc, hzC, hCL, hCsub.trans ?_⟩
        rintro _ ⟨y, ⟨hy_cb, ⟨v, hv, rfl⟩⟩, rfl⟩
        exact ⟨value ((Ψ w).2.run v), ⟨pt (value ((Ψ w).2.run v)), ⟨⟨_, hy_cb, rfl⟩,
          Or.inr ⟨v, hv, by exact (N4_5.pt_value' (hfin2 v hv)).symm⟩⟩, rfl⟩, rfl⟩
    obtain ⟨C, hCc, hzC, hCL, hCsub⟩ := hex_C
    refine ⟨Restart.lowerHalf ∪ C, union_subset subset_union_right (hCsub.trans subset_union_left),
      Or.inl h0_LH, Or.inr hzC, ?_⟩
    exact IsPreconnected.union' (by rwa [inter_comm]) hLH_conn hCc
  · exact ⟨Restart.lowerHalf, subset_union_right, h0_LH, hzL, hLH_conn⟩

end IGBlueprint.Lib.N27_4
