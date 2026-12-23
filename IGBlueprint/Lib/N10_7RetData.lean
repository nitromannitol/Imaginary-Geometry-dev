import IGBlueprint.Restart
import IGBlueprint.Chordal
import InteractingSLE.Spec.Supplement.SB2VsVer
import InteractingSLE.Spec.Supplement.SB2VrRad
import InteractingSLE.Spec.Sec5.Aux22StripAvoid
import InteractingSLE.Spec.Sec6.Aux39Fresh
import InteractingSLE.Spec.Sec7.LocalExtGChart
import QuantumZipper.Proofs.Loewner.CoreArc3b
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.Loewner.ForwardHolo

/-! Deterministic data of the unzipping map at the first exit time of a disk, for node 10.7. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)
open InteractingSLE

namespace IGBlueprint.Lib.N10_7

/-- The continuous extension of the unzipping map. -/
def exitMap (a : Stage) (τ : ℝ≥0) : ℂ → ℂ := extendFrom H (a.unzip τ)

/-- A global driver with a global Loewner trace which agrees with the stage up to `τ`. -/
theorem exit_trace {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : (τ : ℝ≥0∞) < a.life) :
    ∃ V : ℝ → ℝ, ∃ η : ℝ → ℂ, Continuous V ∧ V 0 = 0 ∧ IsLoewnerTrace V η ∧
      (∀ u : ℝ≥0, u ≤ τ → η u = a.η u) ∧ (∀ s ∈ Icc (0 : ℝ) τ, V s = a.W s.toNNReal) := by
  obtain ⟨η, hLT, heq⟩ := InteractingSLE.Theorem14.SB.Vs.exists_loewnerTrace_min (Wf := a.W)
    (Γ := a.η) (U := a.life) hτ0 hτ hW0 hW.continuousOn
    (fun T hT => InteractingSLE.IsGeneratingTrace.mono_horizon hg.1 hT.le)
  refine ⟨fun r => a.W (min r.toNNReal τ), η,
    hW.comp (continuous_real_toNNReal.min continuous_const), by simp [hW0], hLT, ?_, ?_⟩
  · intro u hu
    rcases hu.lt_or_eq with h | h
    · exact heq u (by exact_mod_cast h)
    · rw [h]
      have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ0⟩
      have h1 : Tendsto (fun q : ℝ≥0 => η q) (𝓝[<] τ) (𝓝 (η τ)) :=
        ((hLT.2.1.comp_continuous NNReal.continuous_coe (fun q => q.2)).tendsto τ).mono_left
          nhdsWithin_le_nhds
      have h2 : Tendsto a.η (𝓝[<] τ) (𝓝 (a.η τ)) := by
        have hc : ContinuousWithinAt a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} τ := hg.1.2.1 τ hτ.le
        refine hc.mono_left (nhdsWithin_mono _ fun q hq => ?_)
        exact (ENNReal.coe_le_coe.2 (le_of_lt hq)).trans hτ.le
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact heq q (by exact_mod_cast hq)
  · intro s hs
    show a.W (min s.toNNReal τ) = a.W s.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]

/-- The outside of a closed disk in the half plane is connected. -/
theorem isConnected_outer {r : ℝ} (hr : 0 < r) : IsConnected {z : ℂ | z ∈ H ∧ r < ‖z‖} := by
  set S : Set ℂ := Ioi (Real.log r) ×ℂ Ioo 0 π with hS
  have hSc : IsConnected S := by
    have hconv : Convex ℝ S := by
      refine Convex.inter ?_ ?_
      · exact (convex_Ioi (Real.log r)).linear_preimage Complex.reLm
      · exact (convex_Ioo (0 : ℝ) π).linear_preimage Complex.imLm
    refine hconv.isConnected ⟨(Real.log r + 1 : ℝ) + (π / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · simp
    · simp [Real.pi_pos]
  have himg : Complex.exp '' S = {z : ℂ | z ∈ H ∧ r < ‖z‖} := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := hw
      refine ⟨?_, ?_⟩
      · show 0 < (Complex.exp w).im
        rw [Complex.exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2)
      · rw [Complex.norm_exp]
        calc r = Real.exp (Real.log r) := (Real.exp_log hr).symm
          _ < Real.exp w.re := Real.exp_lt_exp.2 h1
    · rintro z ⟨hz, hzr⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hzr
        linarith
      have hzim : 0 < z.im := hz
      refine ⟨Complex.log z, ⟨?_, ?_, ?_⟩, Complex.exp_log hz0⟩
      · show Real.log r < (Complex.log z).re
        rw [Complex.log_re]
        exact Real.log_lt_log hr hzr
      · rw [Complex.log_im]
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hzim.le) fun h => ?_
        have := (Complex.arg_eq_zero_iff.1 h.symm).2
        linarith
      · rw [Complex.log_im]
        exact Complex.arg_lt_pi_iff.2 (Or.inr hzim.ne')
  rw [← himg]
  exact hSc.image _ Complex.continuous_exp.continuousOn

/-- The data of the unzipping map at the first exit time of the disk of radius `r`. -/
theorem exit_data {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : (τ : ℝ≥0∞) < a.life) {r : ℝ} (hr : 0 < r)
    (hnorm : ‖a.η τ‖ = r) (hbefore : ∀ v ≤ τ, ‖a.η v‖ ≤ r)
    (hfirst : ∀ v, r ≤ ‖a.η v‖ → τ ≤ v) (him : 0 < (a.η τ).im) :
    DifferentiableOn ℂ (exitMap a τ) H ∧ ContinuousOn (exitMap a τ) Hbar ∧
      InjOn (exitMap a τ) H ∧ MapsTo (exitMap a τ) H H ∧ exitMap a τ 0 = a.η τ ∧
      (∀ y ∈ Hbar, ‖exitMap a τ y - y‖ ≤ 150 * r) ∧
      IsOpen {y : ℂ | y ∈ H ∧ r < ‖exitMap a τ y‖} ∧
      IsConnected {y : ℂ | y ∈ H ∧ r < ‖exitMap a τ y‖} ∧
      (∀ M : ℝ, ∃ y ∈ {y : ℂ | y ∈ H ∧ r < ‖exitMap a τ y‖}, M < ‖y‖) ∧
      (0 : ℂ) ∈ closure {y : ℂ | y ∈ H ∧ r < ‖exitMap a τ y‖} ∧
      EqOn (exitMap a τ) (a.unzip τ) H := by
  obtain ⟨V, η, hV, hV0, hLT, hη, hVW⟩ := exit_trace hg hW hW0 hτ0 hτ
  have hτR : (0 : ℝ) ≤ τ := τ.2
  have hrd : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hunz : a.unzip τ = fwdMapInv V τ := by
    funext w
    refine LocalExt.fwdMapInv_congr_of_continuousOn (t' := (τ : ℝ) + 1) hrd.continuousOn
      hV.continuousOn hτR (lt_add_one _) (fun s hs => ?_) w
    exact (hVW s hs).symm
  have hF : exitMap a τ = extendFrom H (fwdMapInv V τ) := by rw [exitMap, hunz]
  obtain ⟨hFd, hFc, hFi, -⟩ := hLT.fiber_hyps hV hV0 hτR
  have hcb := isConformalBijection_fwdMapInv hV hV0 hτR
  have heq : EqOn (extendFrom H (fwdMapInv V τ)) (fwdMapInv V τ) H := fun x hx =>
    extendFrom_H_eq hcb.1.continuousOn hx
  -- the hull lies in the disk
  have hηle : ∀ s ∈ Icc (0 : ℝ) τ, ‖η s‖ ≤ r := by
    intro s hs
    have h := hη s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
    rw [Real.coe_toNNReal s hs.1] at h
    rw [h]
    exact hbefore _ (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hK : fwdHull V τ ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    rw [hLT.2.2 τ hτR] at hz
    rw [mem_closedBall_zero_iff]
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hcl : closure (η '' Icc (0 : ℝ) τ) ⊆ ball 0 (r + δ) := by
      refine (closure_minimal ?_ isClosed_closedBall).trans
        (closedBall_subset_ball (show r < r + δ by linarith))
      rintro _ ⟨s, hs, rfl⟩
      exact mem_closedBall_zero_iff.2 (hηle s hs)
    exact mem_ball_zero_iff.1 (fillH_subset_ball (by linarith) hcl hz)
  have hVb : ∀ s ∈ Icc (0 : ℝ) τ, |V s| ≤ 6 * r := fun s hs =>
    InteractingSLE.Theorem14.SB.Vr.abs_le_of_fwdHull_subset hV hV0 hr hs.1
      (((QuantumZipper.fwdHull_mono).1 hs.2).trans hK)
  have hτr : 2 * (τ : ℝ) ≤ r ^ 2 :=
    InteractingSLE.Sec5.Aux22Strip.two_mul_le_sq_of_isGeneratingTrace hW.continuousOn hW0 hg.1 hτ
      hbefore
  have hsq : Real.sqrt τ ≤ 3 / 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  -- displacement
  have hdisp : ∀ y ∈ H, ‖extendFrom H (fwdMapInv V τ) y - y‖ ≤ 150 * r := by
    intro y hy
    rw [heq hy]
    have hz := hcb.2.mapsTo hy
    have hτpos : (0 : ℝ) < τ := by exact_mod_cast hτ0
    have h := QuantumZipper.CoreArc.norm_fwdMap_sub_le_uniform hV hV0 hτpos hVb hz
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hV hV0 hτR hy, norm_sub_rev] at h
    linarith
  have hdispbar : ∀ y ∈ Hbar, ‖extendFrom H (fwdMapInv V τ) y - y‖ ≤ 150 * r := by
    intro y hy
    have hcl : y ∈ closure H := by
      show y ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOf_lt_im]
      exact hy
    have : (𝓝[H] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hsub : H ⊆ Hbar := fun w hw => show 0 ≤ w.im from le_of_lt hw
    have ht : Tendsto (fun w => ‖extendFrom H (fwdMapInv V τ) w - w‖) (𝓝[H] y)
        (𝓝 ‖extendFrom H (fwdMapInv V τ) y - y‖) :=
      (((hFc y hy).mono hsub).sub continuousWithinAt_id).norm
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using hdisp w hw
  have hmaps : MapsTo (extendFrom H (fwdMapInv V τ)) H H := fun y hy => by
    rw [heq hy]; exact (hcb.2.mapsTo hy).1
  have htip : extendFrom H (fwdMapInv V τ) 0 = a.η τ := by
    have h := hLT.loewnerTip_eq hV hV0 hτR
    rw [hη τ le_rfl] at h
    exact h
  -- the outer region and its preimage
  set U : Set ℂ := {z : ℂ | z ∈ H ∧ r < ‖z‖} with hU
  have hUK : U ⊆ H \ fwdHull V τ := fun z hz =>
    ⟨hz.1, fun h => (not_le.2 hz.2) (mem_closedBall_zero_iff.1 (hK h))⟩
  set B : Set ℂ := {y : ℂ | y ∈ H ∧ r < ‖extendFrom H (fwdMapInv V τ) y‖} with hB
  have hBimg : B = fwdMap V τ '' U := by
    apply Subset.antisymm
    · rintro y ⟨hy, hyr⟩
      rw [heq hy] at hyr
      exact ⟨fwdMapInv V τ y, ⟨(hcb.2.mapsTo hy).1, hyr⟩,
        QuantumZipper.RS.fwdMap_fwdMapInv hV hV0 hτR hy⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hfz : fwdMap V τ z ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hV hτR (hUK hz)
      refine ⟨hfz, ?_⟩
      rw [heq hfz, QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 hτR (hUK hz)]
      exact hz.2
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hBo : IsOpen B := by
    have h := (hFd.continuousOn.norm).isOpen_inter_preimage hHo (isOpen_Ioi (a := r))
    exact h
  have hBc : IsConnected B := by
    rw [hBimg]
    exact (isConnected_outer hr).image _
      ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hV hτR).continuousOn.mono hUK)
  have hnorm' : ∀ z ∈ U, ‖fwdMap V τ z - z‖ ≤ 150 * r ∧ fwdMap V τ z ∈ B := by
    intro z hz
    have hmem : fwdMap V τ z ∈ B := by rw [hBimg]; exact mem_image_of_mem _ hz
    refine ⟨?_, hmem⟩
    have h := hdisp _ hmem.1
    rwa [heq hmem.1, QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 hτR (hUK hz), norm_sub_rev] at h
  have hBfar : ∀ M : ℝ, ∃ y ∈ B, M < ‖y‖ := by
    intro M
    set c : ℝ := |M| + 151 * r + 1 with hc
    have hcpos : 0 < c := by positivity
    have hn : ‖(c : ℂ) * Complex.I‖ = c := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hcpos]
    have hz : (c : ℂ) * Complex.I ∈ U := by
      refine ⟨show 0 < ((c : ℂ) * Complex.I).im by simpa using hcpos, ?_⟩
      rw [hn]
      have := abs_nonneg M
      linarith
    obtain ⟨h1, h2⟩ := hnorm' _ hz
    refine ⟨_, h2, ?_⟩
    have h3 := norm_le_norm_add_norm_sub (fwdMap V τ ((c : ℂ) * Complex.I)) ((c : ℂ) * Complex.I)
    rw [hn] at h3
    have := le_abs_self M
    linarith
  have h0cl : (0 : ℂ) ∈ closure B := by
    set v : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hv
    have hv0 : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hvpos : ∀ n, 0 < v n := fun n => by positivity
    set z : ℕ → ℂ := fun n => ((1 + v n : ℝ) : ℂ) * a.η τ with hz
    have hzU : ∀ n, z n ∈ U := by
      intro n
      have h1 : (0 : ℝ) < 1 + v n := by linarith [hvpos n]
      refine ⟨?_, ?_⟩
      · show 0 < (z n).im
        simp only [hz, Complex.im_ofReal_mul]
        exact mul_pos h1 him
      · simp only [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1, hnorm]
        nlinarith [hvpos n]
    set y : ℕ → ℂ := fun n => fwdMap V τ (z n) with hy
    have hyB : ∀ n, y n ∈ B := fun n => (hnorm' _ (hzU n)).2
    have hybd : ∀ n, y n ∈ closedBall (0 : ℂ) (152 * r) := by
      intro n
      rw [mem_closedBall_zero_iff]
      have h1 := (hnorm' _ (hzU n)).1
      have h2 := norm_le_norm_add_norm_sub' (y n) (z n)
      have h3 : ‖z n‖ ≤ 2 * r := by
        have h4 : (0 : ℝ) < 1 + v n := by linarith [hvpos n]
        have h5 : v n ≤ 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) + 1 := by
            have := Nat.cast_nonneg (α := ℝ) n
            linarith
          exact (div_le_one (by positivity)).2 this
        simp only [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h4, hnorm]
        nlinarith
      have h6 : ‖y n - z n‖ ≤ 150 * r := h1
      linarith
    obtain ⟨x, -, φ, hφ, hlim⟩ :=
      tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℂ)) (r := 152 * r)) hybd
    have hxbar : x ∈ Hbar := by
      have hcl : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
      exact hcl.mem_of_tendsto hlim (Eventually.of_forall fun n =>
        show 0 ≤ (y (φ n)).im from le_of_lt (hyB (φ n)).1)
    have hFlim : Tendsto (fun n => extendFrom H (fwdMapInv V τ) (y (φ n))) atTop
        (𝓝 (extendFrom H (fwdMapInv V τ) x)) := by
      refine (hFc x hxbar).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
      exact Eventually.of_forall fun n => show 0 ≤ (y (φ n)).im from le_of_lt (hyB (φ n)).1
    have hFval : ∀ n, extendFrom H (fwdMapInv V τ) (y n) = z n := fun n => by
      rw [heq (hyB n).1]
      exact QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 hτR (hUK (hzU n))
    have hzlim : Tendsto z atTop (𝓝 (a.η τ)) := by
      have h1 : Tendsto (fun n => ((1 + v n : ℝ) : ℂ)) atTop (𝓝 ((1 + 0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add hv0)
      have h2 := h1.mul_const (a.η τ)
      rwa [add_zero, Complex.ofReal_one, one_mul] at h2
    have hFx : extendFrom H (fwdMapInv V τ) x = a.η τ := by
      refine tendsto_nhds_unique hFlim ?_
      simp only [hFval]
      exact hzlim.comp hφ.tendsto_atTop
    have hηK : a.η τ ∈ fwdHull V τ := by
      rw [hLT.2.2 τ hτR]
      refine ⟨him, Or.inl (subset_closure ⟨τ, ⟨hτR, le_rfl⟩, hη τ le_rfl⟩)⟩
    have hxim : x.im = 0 := by
      by_contra hne
      have hxH : x ∈ H := lt_of_le_of_ne hxbar (Ne.symm hne)
      rw [heq hxH] at hFx
      exact (hcb.2.mapsTo hxH).2 (hFx ▸ hηK)
    have hx0 : x = 0 := by
      have hxr : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [hxim])
      have hfresh : η τ ∉ η '' Ico (0 : ℝ) τ := by
        rintro ⟨s, hs, hsτ⟩
        have h := hη s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2.le)
        rw [Real.coe_toNNReal s hs.1, hsτ, hη τ le_rfl] at h
        have h1 := hfirst s.toNNReal (by rw [← h, hnorm])
        have h2 : (τ : ℝ) ≤ (s.toNNReal : ℝ) := by exact_mod_cast h1
        rw [Real.coe_toNNReal s hs.1] at h2
        exact absurd hs.2 (not_lt.2 h2)
      have hτpos : (0 : ℝ) < τ := by exact_mod_cast hτ0
      have h := Sec6.fresh_tip_fibre hLT hV hV0 hτpos (x := x.re)
        (by rw [hη τ le_rfl]; exact him) hfresh
        (by rw [YuanSimpleApprox.trMap_zero_left hV0, ← hxr, hη τ le_rfl]; exact hFx)
      rw [hxr, h, Complex.ofReal_zero]
    rw [hx0] at hlim
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hyB (φ n))
  rw [hF]
  exact ⟨hFd, hFc, hFi, hmaps, htip, hdispbar, hBo, hBc, hBfar, h0cl, by rw [hunz]; exact heq⟩

end IGBlueprint.Lib.N10_7
