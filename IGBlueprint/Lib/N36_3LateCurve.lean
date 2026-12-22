import IGBlueprint.Lib.N36_3Late
import IGBlueprint.Lib.N36_3CutDefs
import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N20_1Interior
import IGBlueprint.Lib.N59_2CoverLocalInjection
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N27_1CapTrap
import IGBlueprint.Lib.N34_3_Pockets
import IGBlueprint.Lib.N27_5ExitCurve

/-!
# Node 36.3: every excursion of the usual tree is eventually late

The branch of probe `0` and the branch of any other probe agree until they separate, which is
after a positive time. The cut times of probe `0` tend to zero, and no excursion starts at time
zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

local notation "I" => unitInterval

/-- The branch towards `u` in the half plane, on the unit interval. -/
def branchFun (u : ℂ) (r : Radial) (x : ℝ) : Sph :=
  diskToHalf u (if x < 1 then pt (r.tip (x/(1-x)).toNNReal) else pt 0)

theorem branchFun_continuousOn {u : ℂ} (hu : u ∈ H) {r : Radial} (hr : r.valid) (hl : r.life = ⊤)
    (ht : Tendsto r.tip atTop (𝓝 0)) : ContinuousOn (branchFun u r) I := by
  refine (N59_2.diskToHalf_continuous hu).comp_continuousOn ?_
  have htc : Continuous r.tip := by
    have h : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by
      ext t
      simp [hl]
    rw [← continuousOn_univ, ← h]
    exact hr.1
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hx1 | hx1
  · refine ContinuousAt.continuousWithinAt ?_
    have h : (fun y : ℝ => if y < 1 then pt (r.tip (y/(1-y)).toNNReal) else pt 0) =ᶠ[𝓝 x]
        fun y => pt (r.tip (y/(1-y)).toNNReal) := by
      filter_upwards [Iio_mem_nhds hx1] with y hy using if_pos hy
    refine ContinuousAt.congr ?_ h.symm
    have hd : ContinuousAt (fun y : ℝ => y/(1-y)) x :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)
    exact (OnePoint.continuous_coe.comp
      (htc.comp continuous_real_toNNReal)).continuousAt.comp hd
  · subst hx1
    have h1 : ContinuousWithinAt
        (fun y : ℝ => if y < 1 then pt (r.tip (y/(1-y)).toNNReal) else pt 0) (Iio 1) 1 := by
      have hinf : Tendsto (fun y : ℝ => (y/(1-y)).toNNReal) (𝓝[<] 1) atTop := by
        refine tendsto_real_toNNReal_atTop.comp ?_
        have h0 : Tendsto (fun y : ℝ => 1 - y) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have : Tendsto (fun y : ℝ => 1 - y) (𝓝 1) (𝓝 (1-1)) :=
              tendsto_const_nhds.sub tendsto_id
            rw [sub_self] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1) using
              show 0 < 1 - y by linarith
        exact Tendsto.pos_mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds)
          (tendsto_inv_nhdsGT_zero.comp h0)
      show Tendsto _ (𝓝[<] 1) (𝓝 _)
      dsimp only
      rw [if_neg (lt_irrefl _)]
      refine Tendsto.congr' ?_ ((OnePoint.continuous_coe.tendsto _).comp (ht.comp hinf))
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1) using (if_pos hy).symm
    exact (continuousWithinAt_Iio_iff_Iic.1 h1).mono fun y hy => hy.2

theorem path_map_eq {u : ℂ} (hu : u ∈ H) {r : Radial} (hr : r.valid) (hl : r.life = ⊤)
    (ht : Tendsto r.tip atTop (𝓝 0)) :
    r.path.map (diskToHalf u) = Curve.ofFun (branchFun u r) := by
  have hc : ContinuousOn
      (fun x : ℝ => if x < 1 then pt (r.tip (x/(1-x)).toNNReal) else pt 0) I := by
    have h := (N59_2.diskToHalf_injective hu)
    have h1 := branchFun_continuousOn hu hr hl ht
    have hemb : IsEmbedding (diskToHalf u) :=
      ((N59_2.diskToHalf_continuous hu).isClosedEmbedding h).isEmbedding
    exact hemb.continuousOn_iff.2 h1
  exact N5_2.map_ofFun hc (N59_2.diskToHalf_continuous hu)

/-- The tip is not constant on an initial time interval. -/
theorem tip_moves {r : Radial} (hr : r.valid) (hl : r.life = ⊤) (hW : Continuous r.W) {s : ℝ≥0}
    (hs : 0 < s) : ∃ t ≤ s, r.tip t ≠ r.tip 0 := by
  by_contra h
  push_neg at h
  have hg := hr.2 s (by rw [hl]; exact ENNReal.coe_lt_top)
  have hdom := hg.2.2.2.2.2
  refine N20_1.radialDomain_ne_D hW hs (hdom.trans ?_)
  have himg : radialTip r.W '' Icc 0 s = {r.tip 0} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact h t ht.2
    · rintro _ rfl
      exact ⟨0, ⟨le_rfl, hs.le⟩, rfl⟩
  have hD : D \ {r.tip 0} = D := by
    refine sdiff_singleton_eq_self fun hm => ?_
    rw [N27_1.CapTrap.tip_zero hr hl] at hm
    have h1 : ‖cis (r.W 0)‖ = 1 := by simp [cis, Complex.norm_exp_ofReal_mul_I]
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff, h1] at hm
    exact lt_irrefl _ hm
  rw [himg, hD]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn
    (Metric.mem_ball_self one_pos)

theorem diskToHalf_start {u : ℂ} (hu : u ∈ H) : diskToHalf u (pt (cis (2*u.arg))) = pt 0 := by
  have hu0 : (‖u‖ : ℂ) * cis u.arg = u := Complex.norm_mul_exp_arg_mul_I u
  have hs : (starRingEnd ℂ) u = (‖u‖ : ℂ) * cis (-u.arg) := by
    conv_lhs => rw [← hu0]
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    rw [cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  have h2 : cis (2*u.arg) * cis (-u.arg) = cis u.arg := by
    rw [cis, cis, cis, ← Complex.exp_add]
    push_cast
    ring_nf
  have hne : cis (2*u.arg) ≠ 1 := by
    intro h
    have him : 0 < u.im := hu
    have ha0 : 0 < u.arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h0 => ?_
      exact him.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2
    have haπ : u.arg < π := by
      refine lt_of_le_of_ne (Complex.arg_le_pi u) fun h0 => ?_
      exact him.ne' (Complex.arg_eq_pi_iff.1 h0).2
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have hn' : (2*u.arg) = n * (2*π) := by
      have := congrArg Complex.im hn
      simpa using this
    have h1 : (0:ℝ) < n := by
      have := Real.pi_pos
      nlinarith
    have h3 : (n:ℝ) < 1 := by
      have := Real.pi_pos
      nlinarith
    have h4 : 0 < n := by exact_mod_cast h1
    have h5 : n < 1 := by exact_mod_cast h3
    omega
  show (if cis (2*u.arg) = 1 then pole else
    pt ((u - cis (2*u.arg) * star u)/(1 - cis (2*u.arg)))) = pt 0
  rw [if_neg hne]
  have e : u - cis (2*u.arg) * star u = 0 := by
    rw [show star u = (starRingEnd ℂ) u from rfl, hs, ← mul_assoc,
      mul_comm (cis (2*u.arg)), mul_assoc, h2, hu0, sub_self]
  rw [e, zero_div]

/-- The parameter on the unit interval of a capacity time. -/
def unitTime (σ : ℝ≥0) : I :=
  ⟨σ/(1+σ), div_nonneg σ.2 (by positivity), (div_le_one (by positivity)).2 (by simp)⟩

theorem branchFun_time (u : ℂ) (r : Radial) (σ : ℝ≥0) {x : ℝ} (hx : x ∈ I) :
    branchFun u r ((σ*x)/(1+σ*x)) = diskToHalf u (pt (r.tip (σ*x.toNNReal))) := by
  have h0 : 0 ≤ (σ:ℝ)*x := mul_nonneg σ.2 hx.1
  have h1 : (σ*x)/(1+σ*x) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h2 : (σ*x)/(1+σ*x) / (1 - (σ*x)/(1+σ*x)) = (σ:ℝ)*x := by
    have : (1 : ℝ) + σ*x ≠ 0 := by positivity
    field_simp
    ring
  rw [branchFun, if_pos h1, h2, Real.toNNReal_mul σ.coe_nonneg, Real.toNNReal_coe]

/-- **The piece of a branch up to a positive time is a prefix of its curve.** -/
theorem piece_eq {u : ℂ} (hu : u ∈ H) {r : Radial} (hr : r.valid) (hl : r.life = ⊤)
    (ht : Tendsto r.tip atTop (𝓝 0)) (hW : Continuous r.W) {σ : ℝ≥0} (hσ : 0 < σ) :
    0 < (N4_3Rep.Phi (N5_2.rawOf (branchFun u r)) (unitTime σ) : ℝ) ∧
    Curve.ofFun (fun x => diskToHalf u (pt (r.tip (0+(σ-0)*x.toNNReal)))) =
      (Curve.ofFun (branchFun u r)).part 0
        (N4_3Rep.Phi (N5_2.rawOf (branchFun u r)) (unitTime σ)) := by
  set F := branchFun u r with hF
  have hFc : ContinuousOn F I := branchFun_continuousOn hu hr hl ht
  have hσ' : (0:ℝ) < σ := NNReal.coe_pos.2 hσ
  have hU : (unitTime σ : ℝ) = σ/(1+σ) := rfl
  have hU0 : (0:ℝ) < unitTime σ := by rw [hU]; positivity
  obtain ⟨t, hts, htne⟩ := tip_moves hr hl hW hσ
  set x0 : ℝ := t/σ with hx0
  have hx0I : x0 ∈ I := ⟨div_nonneg t.2 σ.2, (div_le_one hσ').2 (NNReal.coe_le_coe.2 hts)⟩
  have hσx : (σ:ℝ)*x0 = t := mul_div_cancel₀ _ hσ'.ne'
  have hzero : F 0 = diskToHalf u (pt (r.tip 0)) := by
    have h := branchFun_time u r σ (x := 0) (by simp)
    simpa using h
  have hne : F ((t:ℝ)/(1+t)) ≠ F 0 := by
    have h := branchFun_time u r σ hx0I
    rw [hσx] at h
    rw [hF, h, ← hF, hzero]
    have e : σ * x0.toNNReal = t := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hx0I.1, hσx]
    rw [e]
    exact fun h => htne (OnePoint.coe_injective (N59_2.diskToHalf_injective hu h))
  have htI : (t:ℝ)/(1+t) ∈ I :=
    ⟨div_nonneg t.2 (by positivity), (div_le_one (by positivity)).2 (by simp)⟩
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 :=
    N27_5.exit_clock_pos hFc htI (by simp) hne
  have hΦ : 0 < (N4_3Rep.Phi (N5_2.rawOf F) (unitTime σ) : ℝ) := by
    refine lt_of_le_of_ne (N4_3Rep.Phi (N5_2.rawOf F) (unitTime σ)).2.1 fun h0 => hne ?_
    have hle : (⟨_, htI⟩ : I) ≤ unitTime σ := by
      show (t:ℝ)/(1+t) ≤ σ/(1+σ)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := NNReal.coe_le_coe.2 hts
      nlinarith
    have h1 := N4_3Rep.Phi_mono (N5_2.rawOf F) hle
    have h2 : N4_3Rep.Phi (N5_2.rawOf F) ⟨_, htI⟩ = N4_3Rep.Phi (N5_2.rawOf F) 0 := by
      rw [N4_3Rep.Phi_zero _ hL]
      exact le_antisymm (h1.trans (le_of_eq (Subtype.ext h0.symm))) bot_le
    have h3 := N5_2.run_Phi hFc hL ⟨_, htI⟩
    have h4 := N5_2.run_Phi hFc hL 0
    rw [h2, h4] at h3
    exact h3.symm
  refine ⟨hΦ, ?_⟩
  rw [N1_1J.part0_Phi hFc hL (unitTime σ) hΦ]
  set ψ : ℝ → ℝ := fun x => x*(1+σ)/(1+σ*x) with hψ
  have hden : ∀ x ∈ I, (0:ℝ) < 1+σ*x := fun x hx => by
    have := mul_nonneg σ.2 hx.1
    positivity
  have hψI : ∀ x ∈ I, ψ x ∈ I := fun x hx => by
    refine ⟨div_nonneg (mul_nonneg hx.1 (by positivity)) (hden x hx).le,
      (div_le_one (hden x hx)).2 ?_⟩
    nlinarith [hx.2]
  have hGc : ContinuousOn (fun x => F ((unitTime σ : ℝ)*x)) I :=
    hFc.comp (continuous_const.mul continuous_id).continuousOn
      fun x hx => unitInterval.mul_mem (unitTime σ).2 hx
  have hψc : ContinuousOn ψ I :=
    (continuous_id.mul continuous_const).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun x hx => (hden x hx).ne'
  have hψm : MonotoneOn ψ I := fun x hx y hy hxy => by
    show x*(1+σ)/(1+σ*x) ≤ y*(1+σ)/(1+σ*y)
    rw [div_le_div_iff₀ (hden x hx) (hden y hy)]
    nlinarith [σ.2]
  have h1 : ψ 1 = 1 := by
    have : (1:ℝ)+σ ≠ 0 := by positivity
    simp only [hψ, one_mul, mul_one]
    exact div_self this
  rw [← N5_2.ofFun_comp hGc hψI hψc hψm (by simp [hψ]) h1]
  refine N5_2.ofFun_congr fun x hx => ?_
  have e : (unitTime σ : ℝ)*ψ x = (σ*x)/(1+σ*x) := by
    have h2 : (1:ℝ)+σ ≠ 0 := by positivity
    have h3 := (hden x hx).ne'
    rw [hU, hψ]
    field_simp
  show _ = F ((unitTime σ : ℝ)*ψ x)
  rw [e, hF, branchFun_time u r σ hx, zero_add, tsub_zero]

/-- A curve starting at `0` stays near `0` for a positive time, so it separates no two points of
the half plane before then. -/
theorem available_early (c : Curve) (hc : c.run 0 = pt 0) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ availableTogether half (pt v) (pt w) c t := by
  have hn : ∀ z ∈ H, 0 < ‖z‖ := fun z hz => norm_pos_iff.2 fun h => by
    have : 0 < z.im := hz
    rw [h] at this
    simp at this
  set ρ := min ‖v‖ ‖w‖ / 2 with hρ
  have hρ0 : 0 < ρ := by
    have := lt_min (hn v hv) (hn w hw)
    positivity
  have hρv : ρ < ‖v‖ := by
    have h1 := min_le_left ‖v‖ ‖w‖
    have h2 := lt_min (hn v hv) (hn w hw)
    rw [hρ]; linarith
  have hρw : ρ < ‖w‖ := by
    have h1 := min_le_right ‖v‖ ‖w‖
    have h2 := lt_min (hn v hv) (hn w hw)
    rw [hρ]; linarith
  set N : Set Sph := pt '' Metric.ball (0:ℂ) ρ with hN
  have hNo : IsOpen N := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have h0N : c.run 0 ∈ N := by
    rw [hc]
    exact ⟨0, Metric.mem_ball_self hρ0, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hNo.preimage (N17_2Window.continuous_run c)) 0 h0N
  set t := min (ε/2) 1 with ht
  have ht0 : 0 < t := lt_min (by linarith) one_pos
  have hB : (c.part 0 t).trace ⊆ N := by
    rw [N15_1.trace_part c le_rfl ht0.le (min_le_right _ _)]
    rintro _ ⟨s, hs, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    have : t ≤ ε/2 := min_le_left _ _
    exact lt_of_le_of_lt (hs.2.trans this) (by linarith)
  have hNn : ∀ z : ℂ, ρ < ‖z‖ → pt z ∉ N := fun z hz ⟨y, hy, e⟩ => by
    rw [mem_ball_zero_iff, OnePoint.coe_injective e] at hy
    linarith
  refine ⟨t, ht0, min_le_right _ _, fun h => hNn v hρv (hB h), fun h => hNn w hρw (hB h), ?_⟩
  set C : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) * cis p.2) '' (Ioi ρ ×ˢ Ioo 0 π) with hC
  have hCp : IsPreconnected C := by
    refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
    unfold cis
    fun_prop
  have hmem : ∀ z ∈ H, ρ < ‖z‖ → z ∈ C := fun z hz hz' => by
    have him : 0 < z.im := hz
    refine ⟨(‖z‖, z.arg), ⟨hz', ?_, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h0 => ?_
      exact him.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2
    · refine lt_of_le_of_ne (Complex.arg_le_pi z) fun h0 => ?_
      exact him.ne' (Complex.arg_eq_pi_iff.1 h0).2
  have hCsub : pt '' C ⊆ half \ (c.part 0 t).trace := by
    rintro _ ⟨_, ⟨⟨a, θ⟩, ⟨ha, hθ⟩, rfl⟩, rfl⟩
    have ha0 : 0 < a := hρ0.trans ha
    refine ⟨⟨_, ?_, rfl⟩, fun h => hNn _ ?_ (hB h)⟩
    · show 0 < ((a:ℂ) * cis θ).im
      rw [Complex.im_ofReal_mul, cis, Complex.exp_ofReal_mul_I_im]
      exact mul_pos ha0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    · rw [norm_mul, Complex.norm_of_nonneg ha0.le, cis, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ha
  have hvm : pt v ∈ pt '' C := ⟨v, hmem v hv hρv, rfl⟩
  have hwm : pt w ∈ pt '' C := ⟨w, hmem w hw hρw, rfl⟩
  have hsub := (hCp.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
    hvm hCsub
  exact ⟨_, ⟨pt v, hCsub hvm, rfl⟩, subset_closure (hsub hvm), subset_closure (hsub hwm)⟩

theorem cutTime_small (K : ℝ) (z : SeedList) (h : HField)
    (hg : EarlyGap (radialTarget K (cleWord K) (z 0) h)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 0 < cutTime K z h n ∧ (cutTime K z h n : ℝ) < δ := by
  set r := radialTarget K (cleWord K) (z 0) h with hr
  obtain ⟨hc, h0, -, hpos⟩ := hg
  have hgap : ∀ s, gapAt r 2 s = openGap r s := fun _ => rfl
  obtain ⟨t, ht0, htδ, ht⟩ := hpos δ hδ
  have hev : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < openGap r t :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds ht)
  filter_upwards [hev] with n hn
  have hn0 : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  set S := {s | gapAt r 2 s = 1/((n:ℝ)+1)} with hS
  have hcut : cutTime K z h n = sInf S := rfl
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc ht0.le hc.continuousOn
    (show 1/((n:ℝ)+1) ∈ Icc (openGap r 0) (openGap r t) by rw [h0]; exact ⟨hn0.le, hn.le⟩)
  have hsS : s ∈ S := hsv
  have hcl : IsClosed S := isClosed_eq hc continuous_const
  have hmem : sInf S ∈ S := hcl.csInf_mem ⟨s, hsS⟩ (OrderBot.bddBelow _)
  rw [hcut]
  refine ⟨pos_iff_ne_zero.2 fun e => ?_, ?_⟩
  · have : openGap r (sInf S) = 1/((n:ℝ)+1) := hmem
    rw [e, h0] at this
    exact hn0.ne this
  · have : sInf S ≤ s := csInf_le (OrderBot.bddBelow _) hsS
    exact lt_of_le_of_lt (NNReal.coe_le_coe.2 (this.trans hs.2)) htδ

theorem turn_start_pos {r : Radial} (hg : EarlyGap r) {s t : ℝ≥0} (h : turn r 2 s t) : 0 < s := by
  refine pos_iff_ne_zero.2 fun hs => ?_
  obtain ⟨hst, -, hint⟩ := h
  subst hs
  have ht : (0:ℝ) < t := NNReal.coe_pos.2 hst
  obtain ⟨u, hu0, hut, hu⟩ := hg.2.2.1 t ht
  have h1 := (hint u ⟨hu0, NNReal.coe_lt_coe.1 hut⟩).1
  exact h1.ne' hu

/-- **Every excursion is eventually late.** -/
theorem late_eventually (h35 : type_of% @IGBlueprint.n35_3) (K : ℝ) (z : SeedList) (hK : narrow K)
    (hz : inHalf z) :
    ∀ᵐ h ∂(cleWord K).field K, ∀ a, occursAt K (cleWord K) 2 z h a → ∃ n, Late K z h n a := by
  have hw := cle_branching K hK.1
  have hzH : ∀ q, z q ∈ H := fun q => hz.1.1 (mem_range_self q)
  have hid : StripChart id half (pt 0) pole := N17_2Close.stripChart_id
  have h1 : ∀ᵐ h ∂(cleWord K).field K, ∀ q, let r := radialTarget K (cleWord K) (z q) h
      r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0) ∧ Continuous r.W ∧ r.W 0 = 2*(z q).arg ∧
        EarlyGap r :=
    ae_all_iff.2 fun q => cle_earlyGap h35 hK.1 hK.2 hw (hzH q) half _ _ id hid
  have h2 : ∀ᵐ h ∂(cleWord K).field K, ∀ q, pt (z q) ≠ pt (z 0) →
      agreeToSplit half (pt (z 0)) (pt (z q))
        (targetBranch K (cleWord K) (pt (z 0)) h) (targetBranch K (cleWord K) (pt (z q)) h) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : pt (z q) = pt (z 0)
    · exact ae_of_all _ fun _ h => absurd hq h
    have hcl : ∀ q, pt (z q) ∈ closure half := fun q => subset_closure ⟨_, hzH q, rfl⟩
    filter_upwards [(h35 K (cleWord K) hK.1 hw half _ _ id hid).2.2.2 (pt (z 0)) (hcl 0)
      (pt (z q)) (hcl q) hq] with h hh _
    have hmap : ∀ c : Curve, c.map id = c := fun c => N1_2.ofFun_run (N4_3Rep.hasRep c)
    simp only [id_eq, hmap] at hh
    exact hh
  filter_upwards [h1, h2] with h hg hag a ha
  set q := a.index with hq
  set r0 := radialTarget K (cleWord K) (z 0) h with hr0
  set rq := radialTarget K (cleWord K) (z q) h with hrq
  obtain ⟨l0, v0, t0, W0, w0, e0⟩ := hg 0
  obtain ⟨lq, vq, tq, Wq, -, eq⟩ := hg q
  rw [← hr0] at l0 v0 t0 W0 w0 e0
  rw [← hrq] at lq vq tq Wq eq
  set B0 := Curve.ofFun (branchFun (z 0) r0) with hB0
  set Bq := Curve.ofFun (branchFun (z q) rq) with hBq
  have hstart : B0.run 0 = pt 0 := by
    change B0.start = pt 0
    rw [hB0, N4_3Rep.start_ofFun (branchFun_continuousOn (hzH 0) v0 l0 t0)]
    have h := branchFun_time (z 0) r0 0 (x := 0) (by simp)
    simp only [NNReal.coe_zero, mul_zero, zero_div, zero_mul] at h
    rw [h, N27_1.CapTrap.tip_zero v0 l0, w0]
    exact diskToHalf_start (hzH 0)
  have hsplit : ∃ σ0 σq : ℝ, 0 < σ0 ∧ σ0 ∈ I ∧ σq ∈ I ∧ B0.part 0 σ0 = Bq.part 0 σq := by
    by_cases hqq : pt (z q) = pt (z 0)
    · have e : z q = z 0 := OnePoint.coe_injective hqq
      have eB : B0 = Bq := by rw [hB0, hBq, hr0, hrq, e]
      exact ⟨1, 1, one_pos, by simp, by simp, by rw [eB]⟩
    have hb : ∀ p, p ≠ pt 0 → p ≠ pole → p ∈ half → targetBranch K (cleWord K) p h =
        interiorTarget K (cleWord K) (value p) h := fun p a b c => by
      rw [targetBranch, if_neg a, if_neg b, if_pos c]
    have hbr : ∀ j, targetBranch K (cleWord K) (pt (z j)) h =
        interiorTarget K (cleWord K) (z j) h := fun j => by
      refine hb _ (fun e => ?_) (OnePoint.coe_ne_infty _) ⟨_, hzH j, rfl⟩
      have h1 : z j = 0 := OnePoint.coe_injective e
      have h2 : 0 < (z j).im := hzH j
      rw [h1] at h2
      simp at h2
    have hh := hag q hqq
    rw [hbr 0, hbr q, interiorTarget, interiorTarget, ← hr0, ← hrq,
      path_map_eq (hzH 0) v0 l0 t0, path_map_eq (hzH q) vq lq tq, ← hB0, ← hBq] at hh
    have hmem : ∀ c : Curve, sSup (insert (0:ℝ) {t ∈ I | availableTogether half (pt (z 0))
        (pt (z q)) c t}) ∈ I := fun c => by
      have hb : ∀ x ∈ insert (0:ℝ) {t ∈ I | availableTogether half (pt (z 0)) (pt (z q)) c t},
          x ≤ 1 := by
        rintro x (rfl | hx)
        · exact zero_le_one
        · exact hx.1.2
      exact ⟨le_csSup ⟨1, hb⟩ (mem_insert _ _), csSup_le (insert_nonempty _ _) hb⟩
    obtain ⟨t, ht0, ht1, hav⟩ := available_early B0 hstart (hzH 0) (hzH q)
    refine ⟨_, _, ?_, hmem B0, hmem Bq, hh⟩
    refine lt_of_lt_of_le ht0 (le_csSup ⟨1, ?_⟩ (mem_insert_of_mem _ ⟨⟨ht0.le, ht1⟩, hav⟩))
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.2
  obtain ⟨σ0, σq, hσ0, hσ0I, hσqI, hpart⟩ := hsplit
  have has : 0 < a.s := turn_start_pos eq ha
  obtain ⟨hΦs, hstem⟩ := piece_eq (hzH q) vq lq tq Wq has
  set Φs := N4_3Rep.Phi (N5_2.rawOf (branchFun (z q) rq)) (unitTime a.s) with hΦsdef
  set F0 := N5_2.rawOf (branchFun (z 0) r0) with hF0
  have hL0 : 0 < Curve.clock F0 1 := by
    have h := (piece_eq (hzH 0) v0 l0 t0 W0 one_pos).1
    refine lt_of_le_of_ne (N4_3Rep.clock_nonneg F0 1) fun e => ?_
    rw [N4_3Rep.Phi] at h
    rw [← hF0, ← e, div_zero, projIcc_left] at h
    exact lt_irrefl _ h
  have hφ : Tendsto (fun n => (N4_3Rep.Phi F0 (unitTime (cutTime K z h n)) : ℝ)) atTop (𝓝 0) := by
    have hcut : Tendsto (fun n => cutTime K z h n) atTop (𝓝 0) := by
      refine NNReal.tendsto_coe.1 (Metric.tendsto_atTop.2 fun δ hδ => ?_)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (cutTime_small K z h e0 hδ)
      refine ⟨N, fun n hn => ?_⟩
      rw [NNReal.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact (hN n hn).2
    have hu : Tendsto (fun n => unitTime (cutTime K z h n)) atTop (𝓝 0) := by
      refine tendsto_subtype_rng.2 ?_
      have hc : Tendsto (fun n => (cutTime K z h n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.2 hcut
      have h := hc.div (tendsto_const_nhds.add hc : Tendsto (fun n => 1 + (cutTime K z h n : ℝ))
        atTop (𝓝 (1+0))) (by norm_num)
      rwa [zero_div] at h
    have h := ((N4_3Rep.Phi_continuous F0).tendsto 0).comp hu
    rw [N4_3Rep.Phi_zero _ hL0] at h
    exact (continuous_subtype_val.tendsto _).comp h
  have hsmall : ∀ᶠ n in atTop, (N4_3Rep.Phi F0 (unitTime (cutTime K z h n)) : ℝ) ≤ σ0 ∧
      σq * ((N4_3Rep.Phi F0 (unitTime (cutTime K z h n)) : ℝ)/σ0) ≤ Φs := by
    refine (hφ.eventually (ge_mem_nhds hσ0)).and ?_
    have h := (hφ.div_const σ0).const_mul σq
    rw [zero_div, mul_zero] at h
    exact h.eventually (ge_mem_nhds hΦs)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3, -⟩ := (hsmall.and (cutTime_small K z h e0 one_pos)).exists
  obtain ⟨-, hpiece⟩ := piece_eq (hzH 0) v0 l0 t0 W0 hn3
  set p := (N4_3Rep.Phi F0 (unitTime (cutTime K z h n)) : ℝ) with hp
  have hp0 : 0 ≤ p := (N4_3Rep.Phi F0 _).2.1
  have hv : p/σ0 ∈ I := ⟨div_nonneg hp0 hσ0.le, (div_le_one hσ0).2 hn1⟩
  have hx : σq*(p/σ0) ∈ I := unitInterval.mul_mem hσqI hv
  have hw' : σq*(p/σ0)/Φs ∈ I :=
    ⟨div_nonneg hx.1 hΦs.le, (div_le_one hΦs).2 hn2⟩
  refine ⟨n, σq*(p/σ0)/Φs, hw', ?_⟩
  show (Curve.ofFun (fun x => diskToHalf (z q) (pt (rq.tip (0+(a.s-0)*x.toNNReal))))).part 0
      (σq*(p/σ0)/Φs) =
    Curve.ofFun (fun x => diskToHalf (z 0) (pt (r0.tip (0+(cutTime K z h n-0)*x.toNNReal))))
  rw [hstem, hpiece, ← hBq, ← hB0, N1_1.part_part Bq Φs.2 hw',
    mul_div_cancel₀ _ hΦs.ne', ← N1_1.part_part Bq hσqI hv, ← hpart, N1_1.part_part B0 hσ0I hv,
    mul_div_cancel₀ _ hσ0.ne']

end IGBlueprint.Lib.N36_3
