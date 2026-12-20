import IGBlueprint.Lib.ChartPathSLE
import IGBlueprint.Lib.N23_1TargetWindow
import InteractingSLE.WangWu.SideValues

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory InteractingSLE
open QuantumZipper (Hbar)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib ChartPath WinDet SW InteractingSLE.MartChar.RealFlow

/-- In the chordal clock of a cleared one-force window, the actual
force is its geometric image, with the reflection chosen by the
initial pole/force sign. -/
theorem clock_force_eq_rightImg {q ρ ε y A0 T : ℝ} {w g τ : ℝ → ℝ} {b : ℝ≥0 → ℝ}
    (h : ClockPath q ρ ε y A0 w g T τ b) {D : ℝ → ℝ} (hDc : Continuous D) (hD0 : D 0 = 0)
    (hD : ∀ v ∈ Icc 0 (up A0 ε y w T), D v = Wh A0 ε y w (τ v))
    {s : Side} (hs : 0 < s.sign*Real.sin (bb ε y w g 0)) {v : ℝ}
    (hv : v ∈ Icc 0 (up A0 ε y w T)) :
    s.sign*Vh A0 ε y w g (τ v) = rightImg (fun r => s.sign*D r) (s.sign*Vh A0 ε y w g 0) v := by
  let U := up A0 ε y w T
  let V : ℝ → ℝ := fun r => Vh A0 ε y w g (τ r)
  let σ := s.sign
  have hU0 : 0 ≤ U := up_nonneg h.hw h.hε h.hεπ h.hA0 h.hT
  have hσne : σ ≠ 0 := by cases s <;> norm_num [σ,Side.sign]
  have hWv : ∀ r ∈ Icc 0 U, σ*D r ≤ σ*V r := by
    intro r hr
    rw [hD r hr]
    cases s with
    | right =>
      change 0 < 1*Real.sin (bb ε y w g 0) at hs
      change 1*Wh A0 ε y w (τ r) ≤ 1*Vh A0 ε y w g (τ r)
      simpa using h.Wh_le_Vh (by linarith) (h.tau_mem hr)
    | left =>
      change 0 < (-1)*Real.sin (bb ε y w g 0) at hs
      change (-1)*Wh A0 ε y w (τ r) ≤ (-1)*Vh A0 ε y w g (τ r)
      have hh := h.Vh_le_Wh (by linarith) (h.tau_mem hr)
      linarith
  have hV0 : V 0 = Vh A0 ε y w g 0 := by dsimp [V]; rw [h.tau_zero]
  have hx : 0 ≤ σ*Vh A0 ε y w g 0 := by
    have hh := hWv 0 ⟨le_rfl,hU0⟩
    rwa [hD0,mul_zero,hV0] at hh
  have hVc : ContinuousOn V (Icc 0 U) := h.continuousOn_Vh.comp h.cont fun r hr => h.tau_mem hr
  have hsign (a c : ℝ) : 2/(σ*a-σ*c) = σ*(2/(a-c)) := by
    cases s with
    | right => simp [σ,Side.sign]
    | left =>
      change 2/((-1)*a-(-1)*c) = (-1)*(2/(a-c))
      rw [show (-1 : ℝ)*a-(-1)*c = -(a-c) by ring,div_neg_eq_neg_div,neg_one_mul]
  have hint0 : IntervalIntegrable (fun r => (Wh A0 ε y w (τ r)-V r)⁻¹) volume 0 U := by
    have hi := h.integrable_gap (s := U.toNNReal) (by rw [Real.coe_toNNReal _ hU0])
    rwa [Real.coe_toNNReal _ hU0] at hi
  have hint : IntervalIntegrable (fun r => 2/(σ*V r-σ*D r)) volume 0 U := by
    refine (hint0.const_mul (-2*σ)).congr ?_
    intro r hr
    rw [uIoc_of_le hU0] at hr
    change -2*σ*(Wh A0 ε y w (τ r)-V r)⁻¹ = 2/(σ*V r-σ*D r)
    rw [hsign,hD r ⟨hr.1.le,hr.2⟩,div_eq_mul_inv,show V r-Wh A0 ε y w (τ r) = -(Wh A0 ε y w (τ r)-V r) by ring,inv_neg]
    ring
  have heq : ∀ r ∈ Icc 0 U, σ*V r = σ*Vh A0 ε y w g 0 +
      ∫ p in (0 : ℝ)..r, 2/(σ*V p-σ*D p) := by
    intro r hr
    have hh := h.V_eq (s := r.toNNReal) (by rw [Real.coe_toNNReal _ hr.1]; exact hr.2)
    rw [Real.coe_toNNReal _ hr.1] at hh
    change V r = _ at hh
    rw [hh,mul_add,←intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun p hp => ?_
    rw [uIcc_of_le hr.1] at hp
    change σ*(2/(V p-Wh A0 ε y w (τ p))) = 2/(σ*V p-σ*D p)
    rw [hsign,hD p ⟨hp.1,hp.2.trans hr.2⟩]
  have hnull : volume {r : ℝ | r ∈ Icc 0 U ∧ σ*D r = σ*V r} = 0 := by
    refine measure_mono_null (fun r hr => ?_) h.volume_collision
    exact ⟨hr.1.1,hr.1.2,by rw [←hD r hr.1]; exact mul_left_cancel₀ hσne hr.2⟩
  exact WangWu.eq_rightImg_of_forceEq (continuous_const.mul hDc) (by simp [hD0]) hx
    (continuousOn_const.mul hVc) hWv hint heq hnull hv

/-- The explicit canonical clock is an admissible clock for the
geometric force image. No stochastic change of law is needed for
this deterministic identification. -/
theorem canonical_force_eq_rightImg {A0 ε y T : ℝ} {w g : ℝ → ℝ}
    (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T) (hA : 0 < A0)
    (hgap : GapOn w g T) (hin : Inside ε y w T)
    {s : Side} (hs : 0 < s.sign*Real.sin (bb ε y w g 0))
    (hDc : Continuous (chD A0 ε y w T)) (hD0 : chD A0 ε y w T 0 = 0)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    s.sign*Vh A0 ε y w g r = rightImg (fun v => s.sign*chD A0 ε y w T v)
      (s.sign*Vh A0 ε y w g 0) (up A0 ε y w r) := by
  let u := up A0 ε y w
  let τ := invClock u T
  let b : ℝ≥0 → ℝ := fun v => Wh A0 ε y w (τ v)-Rp 0 ε y A0 w g (τ v)
  have huc : ContinuousOn u (Icc 0 T) := fun v hv =>
    (hasDerivWithinAt_up hw hε hεπ hT (A0 := A0) (y0 := y) hv).continuousWithinAt
  have hum : StrictMonoOn u (Icc 0 T) := (up_strictMonoOn (y0 := y) hw hε hεπ hA).mono Icc_subset_Ici_self
  have hinv : IsInvClock A0 ε y w T τ := fun v hv => invClock_spec hT huc up_zero hv
  have hclock : ClockPath 1 0 ε y A0 w g T τ b := by
    refine ⟨hw,hε,hεπ,hT,hA,hgap,hin,?_,hinv,(continuous_invClock hT huc hum up_zero).continuousOn,?_⟩
    · intro he; rw [he,mul_zero] at hs; exact (lt_irrefl _ hs)
    · intro v hv
      simp [b]
  have hD (v : ℝ) (hv : v ∈ Icc 0 (u T)) : chD A0 ε y w T v = Wh A0 ε y w (τ v) := by
    have ht := (hinv v hv).1
    unfold chD
    change Ap A0 ε y w (max 0 (min T (τ v)))*Zp ε y w (max 0 (min T (τ v)))+
      Cp A0 ε y w (max 0 (min T (τ v))) = _
    rw [min_eq_right ht.2,max_eq_right ht.1]
    rfl
  have he := clock_force_eq_rightImg hclock hDc hD0 hD hs (clock_mem hT hum up_zero hr)
  change s.sign*Vh A0 ε y w g (τ (u r)) = _ at he
  rw [hinv.up_eq hw hε hεπ hA hr] at he
  exact he

/-- The chordal inverse formula holds at every non-pole boundary
access of a cleared radial window. -/
theorem radialInv_eq_boundary_of_window {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ}
    (hw : IsWindow W T θ A C u) (hc0 : chordDriver A C θ W u T 0 = 0)
    {η : ℝ → ℂ} (hη : IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) {t : ℝ≥0} (ht : (t : ℝ) ≤ T)
    {z : ℂ} (hz : z ∈ circle) (hne : cis (θ t) ≠ z) :
    radialInv W t z = mobInv (A 0) (C 0) (cis (θ 0))
      (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (chordDriver A C θ W u T) (u t))
        (mob (A t) (C t-wch A C θ W t) (cis (θ t)) z)) := by
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg,ht⟩
  let G := mob (A t) (C t-wch A C θ W t) (cis (θ t))
  let F := QuantumZipper.fwdMapInv (chordDriver A C θ W u T) (u t)
  let M := mobInv (A 0) (C 0) (cis (θ 0))
  have hzcl : z ∈ closure D := by rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,mem_sphere_zero_iff_norm.1 hz]
  have hcont := hw.continuousOn_radialInv_closure hc0 hη hηc ht
  have hval : Tendsto (radialInv W t) (𝓝[D] z) (𝓝 (radialInv W t z)) := (hcont z hzcl).mono subset_closure
  have hGc : ContinuousAt G z := continuousAt_mob _ _ (sub_ne_zero.2 hne)
  have hGH : ∀ w ∈ D, G w ∈ QuantumZipper.H := fun w hwD =>
    im_mob_pos (hw.A_pos t htm) (norm_cis _) (mem_ball_zero_iff.1 hwD)
  have hGz : G z ∈ Hbar := by
    change 0 ≤ (mob (A t) (C t-wch A C θ W t) (cis (θ t)) z).im
    rw [im_mob_eq_zero (norm_cis _) (mem_sphere_zero_iff_norm.1 hz)]
  have h1 : Tendsto G (𝓝[D] z) (𝓝[QuantumZipper.H] (G z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hGc.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin hGH⟩
  have hs := hw.u_mem htm
  have hb := hw.hasBdryLimits_chord hc0 hη hηc hs
  have h2 : Tendsto F (𝓝[QuantumZipper.H] (G z)) (𝓝 (extendFrom QuantumZipper.H F (G z))) := hb.tendsto hGz
  have hFh : extendFrom QuantumZipper.H F (G z) ∈ Hbar := by
    haveI : (𝓝[QuantumZipper.H] (G z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rwa [InteractingSLE.closure_H])
    have hev : ∀ᶠ w in 𝓝[QuantumZipper.H] (G z), F w ∈ QuantumZipper.H :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun w hw' =>
        QuantumZipper.RS.fwdMapInv_mem_H hw.continuous_chordDriver hc0 hs.1 hw')
    have hh := mem_closure_of_tendsto h2 hev
    rwa [InteractingSLE.closure_H] at hh
  have h2' : Tendsto F (𝓝[QuantumZipper.H] (G z)) (𝓝[Hbar] (extendFrom QuantumZipper.H F (G z))) :=
    tendsto_nhdsWithin_iff.2 ⟨h2,Filter.eventually_of_mem self_mem_nhdsWithin fun v hv =>
      QuantumZipper.H_subset_Hbar (QuantumZipper.RS.fwdMapInv_mem_H hw.continuous_chordDriver hc0 hs.1 hv)⟩
  have h3 := (hw.tendsto_mobInv0 hc0 hFh).comp (h2'.comp h1)
  have heq : radialInv W t =ᶠ[𝓝[D] z] fun w => M (F (G w)) := by
    filter_upwards [self_mem_nhdsWithin] with w hwD
    exact hw.radialInv_eq hc0 ht hwD
  haveI : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzcl
  exact tendsto_nhds_unique hval (h3.congr' heq.symm)

end IGBlueprint.Lib.N23_1
