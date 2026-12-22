import IGBlueprint.Lib.N27_4_HistRead
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N6_3Inv
import IGBlueprint.Lib.N29_3
import InteractingSLE.Spec.Sec7.SideHeightGeom
import QuantumZipper.Proofs.Thm14.FromThm13
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.RS.HullBasics

/-! Node 27.4, cards 86–88: the value of the mapping-out function at a real point which the
zipping chart reaches from the real line. -/

namespace IGBlueprint.Lib.N27_4

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N4_6

theorem prefix_data {Q : Stage} (hQ : Q.generated) (hQW : Continuous Q.W)
    (hQ0 : Q.W 0 = 0) (hl : Q.life = ⊤) {sq : ℝ≥0} (hsq : 0 < sq) :
    ∃ V : ℝ → ℝ, Continuous V ∧ V 0 = 0 ∧ V sq = Q.W sq ∧
      QuantumZipper.fwdHull V sq = fillH (Q.track sq) ∧
      ContinuousOn (Q.zipChart sq) (closure half) ∧
      ∀ w ∈ IGBlueprint.H, Q.zipChart sq (pt w) = pt (QuantumZipper.fwdMapInv V sq w) := by
  have hsqlt : (sq : ℝ≥0∞) < Q.life := hl ▸ ENNReal.coe_lt_top
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, -⟩ := N4_6Zip.exists_global_prefix hQ hQW hQ0 hsqlt
  have hZ := N4_6Zip.zipChart_of_global hsq hγ hV hV0 hr hVE
  have hVsq : EqOn V (fun s : ℝ => Q.W s.toNNReal) (Icc 0 (sq : ℝ)) := fun s hs => by
    rw [hVE ⟨hs.1, hs.2.trans hr.le⟩]; rfl
  refine ⟨V, hV, hV0, ?_, ?_, hZ.1, fun w hw => ?_⟩
  · simpa using hVsq ⟨sq.coe_nonneg, le_rfl⟩
  · rw [QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hV
      (hQW.comp continuous_real_toNNReal) sq.coe_nonneg hVsq]
    exact InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hQ.1 hsqlt
  · rw [hZ.2 (N1_1.pt_mem_cl (H_subset_Hbar hw)), N6_3Inv.uzChart_pt hV hV0 sq.coe_nonneg hw]

/-- Card 86: a half disc at `z` misses the filled past. -/
theorem ball_sub_compl_fill {Q : Stage} (hQ : Q.generated) (hQW : Continuous Q.W)
    (hQ0 : Q.W 0 = 0) (hl : Q.life = ⊤) {sq : ℝ≥0} (hsq : 0 < sq) {x z : ℝ}
    (hz : (z : ℂ) ∉ Q.track sq) (hzx : Q.zipChart sq (realPt x) = realPt z) :
    ∃ δ : ℝ, 0 < δ ∧
      Metric.ball (z : ℂ) δ ∩ IGBlueprint.H ⊆ IGBlueprint.H \ fillH (Q.track sq) := by
  obtain ⟨V, hV, hV0, -, hhull, hcont, hZ⟩ := prefix_data hQ hQW hQ0 hl hsq
  have hcl : IsClosed (Q.track sq) :=
    (isCompact_Icc.image (N2_5.continuous_eta_of_generated hQ)).isClosed
  obtain ⟨δ, hδ, hdisj⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (z : ℂ) hz
  refine ⟨δ, hδ, ?_⟩
  have hopen : IsOpen (pt '' Metric.ball (z : ℂ) δ : Set Sph) :=
    OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hmem : pt (z : ℂ) ∈ (pt '' Metric.ball (z : ℂ) δ : Set Sph) :=
    ⟨z, Metric.mem_ball_self hδ, rfl⟩
  have hxcl : pt (x : ℂ) ∈ closure half := N1_1.pt_mem_cl (by simp [QuantumZipper.Hbar])
  change Q.zipChart sq (pt (x : ℂ)) = pt (z : ℂ) at hzx
  have hc : Tendsto (Q.zipChart sq) (𝓝[closure half] (pt (x : ℂ))) (𝓝 (pt (z : ℂ))) :=
    hzx ▸ hcont _ hxcl
  obtain ⟨U, hUo, hxU, hUsub⟩ := mem_nhdsWithin.1 (hc (hopen.mem_nhds hmem))
  obtain ⟨r, hr, hrsub⟩ :=
    Metric.isOpen_iff.1 (hUo.preimage OnePoint.continuous_coe) (x : ℂ) hxU
  set w : ℂ := (x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I with hwdef
  have hwH : w ∈ IGBlueprint.H := by
    change 0 < w.im
    simp [hwdef]; linarith
  have hwr : w ∈ Metric.ball (x : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, hwdef, add_sub_cancel_left, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h := hUsub ⟨hrsub hwr, N1_1.pt_mem_cl (H_subset_Hbar hwH)⟩
  change Q.zipChart sq (pt w) ∈ (pt '' Metric.ball (z : ℂ) δ : Set Sph) at h
  rw [hZ w hwH] at h
  obtain ⟨y, hy, hye⟩ := h
  have hyd : y ∈ IGBlueprint.H \ fillH (Q.track sq) := by
    rw [show y = QuantumZipper.fwdMapInv V sq w from OnePoint.coe_injective hye, ← hhull]
    exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hV hV0 sq.coe_nonneg hwH
  have hconn : IsPreconnected (Metric.ball (z : ℂ) δ ∩ IGBlueprint.H) :=
    ((convex_ball (z : ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hsub : Metric.ball (z : ℂ) δ ∩ IGBlueprint.H ⊆ IGBlueprint.H \ Q.track sq :=
    fun u hu => ⟨hu.2, hdisj hu.1⟩
  intro u hu
  have hcc := hconn.subset_connectedComponentIn ⟨hy, hyd.1⟩ hsub hu
  exact (HalfPlaneSep.mem_H_diff_fillH_of_isClosed hcl).2 ⟨hsub hu, fun hbd =>
    ((HalfPlaneSep.mem_H_diff_fillH_of_isClosed hcl).1 hyd).2 (by
      change Bornology.IsBounded (connectedComponentIn (IGBlueprint.H \ Q.track sq) y)
      rw [connectedComponentIn_eq hcc]
      exact hbd)⟩

/-- Card 87: the centred mapping-out function tends to `x` at `z`. -/
theorem tendsto_mapOut_sub_at_real {Q : Stage} (hQ : Q.generated) (hQW : Continuous Q.W)
    (hQ0 : Q.W 0 = 0) (hl : Q.life = ⊤) {sq : ℝ≥0} (hsq : 0 < sq) {x z : ℝ}
    (hz : (z : ℂ) ∉ Q.track sq) (hzx : Q.zipChart sq (realPt x) = realPt z) :
    Tendsto (fun u => ConformalImage.mapOut (fillH (Q.track sq)) u - (Q.W sq : ℂ))
      (𝓝[IGBlueprint.H] (z : ℂ)) (𝓝 (x : ℂ)) := by
  obtain ⟨δ, hδ, hball⟩ := ball_sub_compl_fill hQ hQW hQ0 hl hsq hz hzx
  obtain ⟨V, hV, hV0, hVsq, hhull, hcont, hZ⟩ := prefix_data hQ hQW hQ0 hl hsq
  have hmo := InteractingSLE.isMapOut_fwdMap hV hV0 sq.coe_nonneg
  rw [hhull] at hmo
  have hA : IsHPHull (fillH (Q.track sq)) :=
    N29_3.isHPHull (N2_5.continuous_eta_of_generated hQ) hQ.1.1 sq
  have heq : ∀ u ∈ IGBlueprint.H \ fillH (Q.track sq),
      ConformalImage.mapOut (fillH (Q.track sq)) u - (Q.W sq : ℂ)
        = QuantumZipper.fwdMap V sq u := fun u hu => by
    have h := InteractingSLE.IsMapOut.eqOn hA (ConformalImage.isMapOut_mapOut hA) hmo hu
    rw [h, hVsq, add_sub_cancel_right]
  have hdom : ∀ u ∈ Metric.ball (z : ℂ) δ ∩ IGBlueprint.H,
      u ∈ QuantumZipper.H \ QuantumZipper.fwdHull V sq := fun u hu => by
    rw [hhull]; exact hball hu
  have hΦd : DifferentiableOn ℂ (QuantumZipper.fwdMap V sq)
      (Metric.ball (z : ℂ) δ ∩ IGBlueprint.H) :=
    ((hmo.1.1.sub_const (V sq : ℂ)).mono hball).congr fun u _ => by simp
  have him : ∀ u ∈ Metric.ball (z : ℂ) δ ∩ IGBlueprint.H,
      0 < (QuantumZipper.fwdMap V sq u).im := fun u hu => by
    have h := hmo.1.2.mapsTo (hball hu)
    change 0 < (QuantumZipper.fwdMap V sq u + (V sq : ℂ)).im at h
    simpa using h
  have hinj : InjOn (QuantumZipper.fwdMap V sq) (Metric.ball (z : ℂ) δ ∩ IGBlueprint.H) :=
    fun a ha b hb e => hmo.1.2.injOn (hball ha) (hball hb) (by simp only [e])
  have him0 : ∀ t ∈ Ioo (z - δ) (z + δ),
      Tendsto (fun u => (QuantumZipper.fwdMap V sq u).im)
        (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) := fun t ht => by
    have htb : (t : ℂ) ∈ Metric.ball (z : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hev : ∀ᶠ u in 𝓝[IGBlueprint.H] (t : ℂ), u ∈ Metric.ball (z : ℂ) δ ∩ IGBlueprint.H :=
      inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds htb)) self_mem_nhdsWithin
    have hu0 : Tendsto (fun u : ℂ => u.im) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) := by
      simpa using (Complex.continuous_im.tendsto (t : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := IGBlueprint.H))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu0 ?_ ?_
    · filter_upwards [hev] with u hu using (him u hu).le
    · filter_upwards [hev] with u hu using
        QuantumZipper.RS.im_fwdMap_le_im hV sq.coe_nonneg (hdom u hu)
  obtain ⟨τ, hτd, hτeq, -, -, -⟩ :=
    exists_schwarz_inj_extension_of_im_zero hδ hΦd him hinj him0
  have hτcont : ContinuousAt τ (z : ℂ) :=
    hτd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hτz : τ (z : ℂ) = (x : ℂ) := by
    let w : ℕ → ℂ := fun n => (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have hwH : ∀ n, w n ∈ IGBlueprint.H := fun n => by
      change 0 < (w n).im
      simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add]
      positivity
    have hwlim : Tendsto w atTop (𝓝 (x : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := (tendsto_const_nhds (x := (x : ℂ))).add (h.mul_const Complex.I)
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2
    have hxcl : pt (x : ℂ) ∈ closure half := N1_1.pt_mem_cl (by simp [QuantumZipper.Hbar])
    change Q.zipChart sq (pt (x : ℂ)) = pt (z : ℂ) at hzx
    have hc : Tendsto (Q.zipChart sq) (𝓝[closure half] (pt (x : ℂ))) (𝓝 (pt (z : ℂ))) :=
      hzx ▸ hcont _ hxcl
    have hZlim : Tendsto (fun n => Q.zipChart sq (pt (w n))) atTop (𝓝 (pt (z : ℂ))) :=
      hc.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp hwlim,
        Eventually.of_forall fun n => N1_1.pt_mem_cl (H_subset_Hbar (hwH n))⟩)
    have hylim : Tendsto (fun n => QuantumZipper.fwdMapInv V sq (w n)) atTop (𝓝 (z : ℂ)) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2
        (hZlim.congr fun n => hZ _ (hwH n))
    have hτy : ∀ᶠ n in atTop, τ (QuantumZipper.fwdMapInv V sq (w n)) = w n := by
      filter_upwards [hylim (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))] with n hn
      have hyH := QuantumZipper.RS.fwdMapInv_mem_H hV hV0 sq.coe_nonneg (hwH n)
      rw [hτeq ⟨hn, hyH⟩]
      exact QuantumZipper.RS.fwdMap_fwdMapInv hV hV0 sq.coe_nonneg (hwH n)
    exact tendsto_nhds_unique (hτcont.tendsto.comp hylim)
      (hwlim.congr' (hτy.mono fun _ h => h.symm))
  have hτc : Tendsto τ (𝓝[IGBlueprint.H] (z : ℂ)) (𝓝 (x : ℂ)) :=
    hτz ▸ hτcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hτc.congr' ?_
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hδ))) self_mem_nhdsWithin] with u hu
  rw [hτeq hu, heq u (hball hu)]

/-- The rational-height approach point to the real number `z`. -/
noncomputable def approxPt (z : ℝ) (n : ℕ) : ℂ :=
  ((gridPt n (z : ℂ)).re : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

/-- The boundary value read from the past `K`, the driver value `c` and the point `z`. -/
noncomputable def boundaryRead (K : Set ℂ) (c z : ℝ) : ℝ :=
  limUnder atTop fun n => (hullMap K (approxPt z n)).re - c

/-- Card 88: `x` is determined by the track, the driver value and `z`. -/
theorem eq_boundaryRead {Q : Stage} (hQ : Q.generated) (hQW : Continuous Q.W)
    (hQ0 : Q.W 0 = 0) (hl : Q.life = ⊤) {sq : ℝ≥0} (hsq : 0 < sq) {x z : ℝ}
    (hz : (z : ℂ) ∉ Q.track sq) (hzx : Q.zipChart sq (realPt x) = realPt z) :
    x = boundaryRead (Q.track sq) (Q.W sq) z := by
  obtain ⟨δ, hδ, hball⟩ := ball_sub_compl_fill hQ hQW hQ0 hl hsq hz hzx
  have hp : Tendsto (approxPt z) atTop (𝓝[IGBlueprint.H] (z : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 := (Complex.continuous_ofReal.tendsto _).comp
        ((Complex.continuous_re.tendsto _).comp (tendsto_gridPt (z : ℂ)))
      have h := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := h1.add (h.mul_const Complex.I)
      rw [Complex.ofReal_re, Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2
    · change 0 < (approxPt z n).im
      simp only [approxPt, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add]
      positivity
  have h := (Complex.continuous_re.tendsto _).comp
    ((tendsto_mapOut_sub_at_real hQ hQW hQ0 hl hsq hz hzx).comp hp)
  rw [Complex.ofReal_re] at h
  refine (Tendsto.limUnder_eq (h.congr' ?_)).symm
  filter_upwards [hp (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hδ))) self_mem_nhdsWithin)] with n hn
  rw [hullMap, if_pos (by exact hball hn)]
  simp

/-- Card 88, uniqueness across two receiving curves with equal track and driver value. -/
theorem boundary_value_unique {Q Q' : Stage} (hQ : Q.generated) (hQW : Continuous Q.W)
    (hQ0 : Q.W 0 = 0) (hl : Q.life = ⊤) (hQ' : Q'.generated) (hQW' : Continuous Q'.W)
    (hQ0' : Q'.W 0 = 0) (hl' : Q'.life = ⊤) {sq : ℝ≥0} (hsq : 0 < sq)
    (htr : Q.track sq = Q'.track sq) (hW : Q.W sq = Q'.W sq) {x x' z : ℝ}
    (hz : (z : ℂ) ∉ Q.track sq) (hzx : Q.zipChart sq (realPt x) = realPt z)
    (hzx' : Q'.zipChart sq (realPt x') = realPt z) : x = x' := by
  rw [eq_boundaryRead hQ hQW hQ0 hl hsq hz hzx,
    eq_boundaryRead hQ' hQW' hQ0' hl' hsq (htr ▸ hz) hzx', htr, hW]

end IGBlueprint.Lib.N27_4
