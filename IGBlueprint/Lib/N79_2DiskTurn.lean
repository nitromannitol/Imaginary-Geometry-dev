import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2EdgeArg
import Mathlib.Topology.ExtendFrom

/-! The turning of the disk chart: a continuous argument of the derivative of the logarithm `ζ` of the disk
coordinate, `0` at the base point of the outer edge. It exists because at the outer edge the derivative is
real and positive. Also `ζ (w + 2πi) = ζ w + 2πi`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_2

open IGBlueprint

theorem disk_turn {m : ℝ} (hm : 0 < m) {F c : SphereMap} {O Dm : Region}
    (hF : Extended F (pt '' ringSet m) (O ∩ Dm)) (hO : IsOpen O) (hOc : IsPreconnected O)
    (hpole : pole ∉ O) (hDm : IsOpen Dm) (hK : Dmᶜ ⊆ O) (hKne : Dmᶜ.Nonempty)
    (hc : Extended c disc O) (h0 : c (pt 0) ∉ O ∩ Dm) {ζ : ℂ → ℂ}
    (hζd : DifferentiableOn ℂ ζ (strip m))
    (hζe : ∀ w ∈ strip m, exp (ζ w) = stripDisk m F c w)
    (hζ0 : Tendsto ζ (𝓝[strip m] (m : ℂ)) (𝓝 0)) :
    (∀ w ∈ strip m, ζ (w + (2 * π : ℝ) * I) = ζ w + (2 * π : ℝ) * I) ∧
      InnerProductSpace.HarmonicOnNhd (fun w => (ζ w).im) (strip m) ∧
      ∃ τ : ℂ → ℝ, Lift (strip m) ζ τ ∧ Tendsto τ (𝓝[strip m] (m : ℂ)) (𝓝 0) ∧
        InnerProductSpace.HarmonicOnNhd τ (strip m) ∧
        (∀ w ∈ strip m, τ (w + (2 * π : ℝ) * I) = τ w) ∧
        ∀ a : ℂ → ℝ, Lift (strip m) ζ a → Tendsto a (𝓝[strip m] (m : ℂ)) (𝓝 0) →
          EqOn a τ (strip m) := by
  have hSo := isOpen_strip m
  have hpre : IsPreconnected (strip m) := (convex_strip m).isPreconnected
  have hper2 {w : ℂ} (hw : w ∈ strip m) : w + (2 * π : ℝ) * I ∈ strip m := by
    simpa [strip] using hw
  have hmid : (((m / 2 : ℝ)) : ℂ) ∈ strip m := by
    show ((m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m
    rw [ofReal_re]; exact ⟨by linarith, by linarith⟩
  obtain ⟨-, -, hlt⟩ := stripDisk_props hF hc inter_subset_left h0 hpole
  have h1 : Tendsto (stripDisk m F c) (𝓝[strip m] (m : ℂ)) (𝓝 1) := by
    have h := hζ0.cexp
    rw [exp_zero] at h
    exact h.congr' (eventually_nhdsWithin_of_forall hζe)
  obtain ⟨-, houter⟩ := circles hm hF hO hOc hpole hDm hK hKne hc h1
  have hV : pole ∉ O ∩ Dm := fun h => hpole h.1
  obtain ⟨-, hLpt, hLV, hLinj, -⟩ := logMap_props hF hV
  -- the disk point read back
  have hback (w : ℂ) (hw : w ∈ strip m) : ∃ a ∈ ball (0 : ℂ) 1,
      stripDisk m F c w = a ∧ c (pt a) = F (pt (exp (w - m))) := by
    have hx := (hLV w hw).1
    obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := hc.1.2.2.1.surjOn hx
    have hex : ∃ x, x ∈ disc ∧ c x = pt (logMap m F w) := ⟨pt a, ⟨a, ha, rfl⟩, hax⟩
    have hsp := Classical.epsilon_spec hex
    have h : InverseOn c disc (pt (logMap m F w)) = pt a :=
      hc.1.2.2.1.injOn hsp.1 ⟨a, ha, rfl⟩ (hsp.2.trans hax.symm)
    refine ⟨a, ha, ?_, hax.trans (hLpt w hw)⟩
    show value (InverseOn c disc (pt (logMap m F w))) = a
    rw [h, value_pt]
  have hSinj (w : ℂ) (hw : w ∈ strip m) (w' : ℂ) (hw' : w' ∈ strip m)
      (h : stripDisk m F c w = stripDisk m F c w') :
      ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I := by
    obtain ⟨a, -, ha, hca⟩ := hback w hw
    obtain ⟨b, -, hb, hcb⟩ := hback w' hw'
    refine hLinj w hw w' hw' (OnePoint.coe_injective ?_)
    show pt (logMap m F w) = pt (logMap m F w')
    rw [hLpt w hw, hLpt w' hw', ← hca, ← hcb, ← ha, ← hb, h]
  have hSper (w : ℂ) : stripDisk m F c (w + (2 * π : ℝ) * I) = stripDisk m F c w :=
    stripDisk_periodic m F c w
  -- at the outer edge the disk point is on the circle
  have hrmod : ∀ y : ℝ, Tendsto (fun w => ‖stripDisk m F c w‖)
      (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 1) := by
    intro y
    set z0 := exp ((m : ℂ) + y * I - m) with hz0
    have hn0 : ‖z0‖ = 1 := by
      rw [hz0, add_sub_cancel_left, norm_exp_ofReal_mul_I]
    have he : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hz0cl : z0 ∈ closure (ringSet m) := mem_closure_ringSet hm ⟨hn0 ▸ he.le, hn0.le⟩
    have hlim : Tendsto (fun w : ℂ => F (pt (exp (w - m)))) (𝓝[strip m] ((m : ℂ) + y * I))
        (𝓝 (F (pt z0))) := by
      have h2 : Tendsto (fun w : ℂ => exp (w - m)) (𝓝[strip m] ((m : ℂ) + y * I))
          (𝓝[closure (ringSet m)] z0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Continuous (fun w : ℂ => exp (w - m)) :=
            (continuous_id.sub continuous_const).cexp
          exact (h.tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (exp_mem_ringSet hw)
      exact ((continuousOn_ring hF) z0 hz0cl).tendsto.comp h2
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    swap
    · filter_upwards [self_mem_nhdsWithin] with w hw using (hlt w hw).trans hr
    set r' := max r 0 with hr'
    have hr'1 : r' < 1 := max_lt hr one_pos
    set C : Set Sph := (fun z => c (pt z)) '' closedBall 0 r' with hC
    have hCsub : closedBall (0 : ℂ) r' ⊆ ball 0 1 := closedBall_subset_ball hr'1
    have hCc : IsCompact C := by
      refine (isCompact_closedBall _ _).image_of_continuousOn ?_
      exact hc.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn
        fun z hz => ⟨z, hCsub hz, rfl⟩
    have hz0C : F (pt z0) ∉ C := by
      rintro ⟨z, hz, hz1⟩
      exact houter z0 hn0 (hz1 ▸ hc.1.2.2.1.mapsTo ⟨z, hCsub hz, rfl⟩)
    filter_upwards [hlim.eventually_mem (hCc.isClosed.isOpen_compl.mem_nhds hz0C),
      self_mem_nhdsWithin] with w hw hwS
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨a, -, ha, hca⟩ := hback w hwS
    rw [ha] at hle
    exact hw ⟨a, mem_closedBall_zero_iff.2 (hle.trans (le_max_left _ _)), hca⟩
  -- the reflected map
  have hrefl {w : ℂ} (hw : w ∈ strip m) : (m : ℂ) - w ∈ strip m := by
    refine ⟨?_, ?_⟩ <;> simp only [sub_re, ofReal_re] <;> linarith [hw.1, hw.2]
  set G : ℂ → ℂ := fun w => stripDisk m F c ((m : ℂ) - w) with hG
  set L : ℂ → ℂ := fun w => ζ ((m : ℂ) - w) with hL
  have hLd : DifferentiableOn ℂ L (strip m) :=
    hζd.comp (differentiableOn_id.const_sub _) fun w hw => hrefl hw
  have hGper : ∀ w ∈ strip m, G (w + (2 * π : ℝ) * I) = G w := fun w _ => by
    have h := hSper ((m : ℂ) - (w + (2 * π : ℝ) * I))
    rw [show (m : ℂ) - (w + (2 * π : ℝ) * I) + (2 * π : ℝ) * I = m - w by ring] at h
    exact h.symm
  have hrefl_tendsto (y : ℝ) : Tendsto (fun w : ℂ => (m : ℂ) - w) (𝓝[strip m] ((y : ℂ) * I))
      (𝓝[strip m] ((m : ℂ) + ((-y : ℝ) : ℂ) * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_sub_left (m : ℂ)).tendsto ((y : ℂ) * I))
      rw [show (m : ℂ) - (y : ℂ) * I = m + ((-y : ℝ) : ℂ) * I by push_cast; ring] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using hrefl hw
  obtain ⟨θ, θ', -, -, -, -, hθneg, hθper, hθL, hθd⟩ := left_edge hm (G := G) (L := L) hLd
    (fun w hw => hζe _ (hrefl hw)) (fun w hw => hlt _ (hrefl hw)) hGper
    (fun w hw w' hw' h => by
      obtain ⟨j, hj⟩ := hSinj _ (hrefl hw) _ (hrefl hw') h
      exact ⟨-j, by push_cast at hj ⊢; linear_combination -hj⟩)
    (fun y => (hrmod (-y)).comp (hrefl_tendsto y))
  -- the derivative does not vanish
  have hζinj (w0 : ℂ) (r : ℝ) (hr : r ≤ 3) (hsub : ball w0 r ⊆ strip m) : InjOn ζ (ball w0 r) := by
    intro a ha b hb h
    obtain ⟨j, hj⟩ := hSinj a (hsub ha) b (hsub hb) (by
      rw [← hζe a (hsub ha), ← hζe b (hsub hb), h])
    have hd : ‖b - a‖ < 6 := by
      have h1 := norm_sub_le (b - w0) (a - w0)
      rw [sub_sub_sub_cancel_right] at h1
      rw [mem_ball_iff_norm] at ha hb
      linarith
    have hn : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos Real.two_pi_pos]
    have hj0 : j = 0 := by
      by_contra h0
      have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h2 := mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le
      linarith [Real.pi_gt_three]
    rw [hj, hj0]; simp
  set Z := deriv ζ with hZ
  have hZd : DifferentiableOn ℂ Z (strip m) := hζd.deriv hSo
  have hZ0 : ∀ w ∈ strip m, Z w ≠ 0 := fun w hw => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hSo w hw
    have h := (ball_subset_ball (min_le_left r 3)).trans hsub
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (hζd.mono h)
      (hζinj w _ (min_le_right _ _) h) (mem_ball_self (lt_min hr (by norm_num)))
  have hζat {w : ℂ} (hw : w ∈ strip m) : DifferentiableAt ℂ ζ w :=
    hζd.differentiableAt (hSo.mem_nhds hw)
  -- the period of `ζ`
  have hZper : ∀ w ∈ strip m, Z (w + (2 * π : ℝ) * I) = Z w := fun w hw => by
    set d : ℂ → ℂ := fun u => ζ (u + (2 * π : ℝ) * I) - ζ u with hd
    have hdd : HasDerivAt d (Z (w + (2 * π : ℝ) * I) - Z w) w :=
      ((hζat (hper2 hw)).hasDerivAt.comp_add_const w _).sub (hζat hw).hasDerivAt
    have hone : (fun u => exp (d u)) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
      filter_upwards [hSo.mem_nhds hw] with u hu
      simp only [hd, exp_sub, hζe _ (hper2 hu), hζe _ hu, hSper]
      rw [div_self]
      rw [← hζe u hu]; exact exp_ne_zero _
    have h := hdd.cexp.unique ((hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq hone)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (exp_ne_zero _))
  have hζper : ∀ w ∈ strip m, ζ (w + (2 * π : ℝ) * I) = ζ w + (2 * π : ℝ) * I := by
    set d : ℂ → ℂ := fun u => ζ (u + (2 * π : ℝ) * I) - ζ u with hd
    have hdd (w : ℂ) (hw : w ∈ strip m) : HasDerivAt d 0 w := by
      have h : HasDerivAt d (Z (w + (2 * π : ℝ) * I) - Z w) w :=
        ((hζat (hper2 hw)).hasDerivAt.comp_add_const w _).sub (hζat hw).hasDerivAt
      rwa [hZper w hw, sub_self] at h
    have hconst : ∀ w ∈ strip m, ∀ w' ∈ strip m, d w = d w' := fun w hw w' hw' =>
      hSo.is_const_of_deriv_eq_zero hpre
        (fun u hu => (hdd u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (hdd u hu).deriv) hw hw'
    -- read it at the left edge of the reflected strip
    have hd0 : d (((m / 2 : ℝ)) : ℂ) = (2 * π : ℝ) * I := by
      set k := d (((m / 2 : ℝ)) : ℂ) with hk
      have hne := neBot_left hm 0
      have hne' := neBot_left hm (0 + 2 * π)
      have hsh : Tendsto (fun w : ℂ => w - (2 * π : ℝ) * I) (𝓝[strip m] (((0 : ℝ) : ℂ) * I + (2 * π : ℝ) * I))
          (𝓝[strip m] (((0 : ℝ) : ℂ) * I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := (continuous_sub_right ((2 * π : ℝ) * I)).tendsto
            (((0 : ℝ) : ℂ) * I + (2 * π : ℝ) * I)
          rw [add_sub_cancel_right] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          simpa [strip] using hw
      have e : (((0 + 2 * π : ℝ)) : ℂ) * I = ((0 : ℝ) : ℂ) * I + (2 * π : ℝ) * I := by
        push_cast; ring
      have h2 := hθL (0 + 2 * π)
      rw [e] at h2 hne'
      have h3 : Tendsto L (𝓝[strip m] (((0 : ℝ) : ℂ) * I + (2 * π : ℝ) * I))
          (𝓝 ((θ 0 : ℂ) * I - k)) := by
        refine (((hθL 0).comp hsh).sub_const k).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : w - (2 * π : ℝ) * I ∈ strip m := by simpa [strip] using hw
        -- `ζ (m - w + 2πi) = ζ (m - w) + k`
        have h := hconst _ (hrefl hw) _ hmid
        simp only [Function.comp_apply, hL]
        rw [show (m : ℂ) - (w - (2 * π : ℝ) * I) = m - w + (2 * π : ℝ) * I by ring]
        simp only [hd] at h hk
        linear_combination h - hk
      have h4 := tendsto_nhds_unique h2 h3
      rw [hθper] at h4
      push_cast at h4 ⊢
      linear_combination h4
    intro w hw
    have h := hconst w hw _ hmid
    rw [hd0] at h
    simp only [hd] at h
    linear_combination h
  refine ⟨hζper, fun w hw => (hζd.analyticAt (hSo.mem_nhds hw)).harmonicAt_im, ?_⟩
  -- the argument of the derivative
  obtain ⟨Λ, hΛd, hΛe⟩ := exists_strip_log hm hZd hZ0
  set τ0 : ℂ → ℝ := fun w => (Λ w).im with hτ0
  have hτc : ContinuousOn τ0 (strip m) := continuous_im.comp_continuousOn hΛd.continuousOn
  -- the limit at the outer edge
  have hZedge (y : ℝ) : Tendsto Z (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 (-(θ' (-y)) : ℂ)) := by
    have h := ((hθd (-y)).comp (show Tendsto (fun w : ℂ => (m : ℂ) - w)
        (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝[strip m] (((-y : ℝ) : ℂ) * I)) by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (continuous_sub_left (m : ℂ)).tendsto ((m : ℂ) + y * I)
        rw [show (m : ℂ) - (m + y * I) = ((-y : ℝ) : ℂ) * I by push_cast; ring] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using hrefl hw)).neg
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hu : (m : ℂ) - ((m : ℂ) - w) = w := by ring
    have hLat : HasDerivAt L (-Z w) ((m : ℂ) - w) := by
      have h := (hζat (w := (m : ℂ) - ((m : ℂ) - w)) (by rw [hu]; exact hw)).hasDerivAt
      have h2 := h.comp ((m : ℂ) - w) ((hasDerivAt_id ((m : ℂ) - w)).const_sub (m : ℂ))
      simp only [hu, mul_neg, mul_one] at h2
      exact h2
    simp only [Function.comp_apply, hLat.deriv, neg_neg]
  have hedge (y : ℝ) : ∃ k : ℤ,
      ∀ᶠ w in 𝓝[strip m] ((m : ℂ) + y * I), τ0 w = (Z w).arg + k * (2 * π) := by
    set p : ℂ := (m : ℂ) + y * I with hp
    have hpos : 0 < -(θ' (-y)) := by linarith [hθneg (-y)]
    have hev : ∀ᶠ w in 𝓝[strip m] p, 0 < (Z w).re := by
      have h := (continuous_re.tendsto _).comp (hZedge y)
      exact h.eventually_const_lt (by simpa using hpos)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set H := strip m ∩ ball p ρ with hH
    have hHc : IsPreconnected H := ((convex_strip m).inter (convex_ball _ _)).isPreconnected
    have hZre : ∀ w ∈ H, 0 < (Z w).re := fun w hw => hsub ⟨hw.2, hw.1⟩
    have harg : ContinuousOn (fun w => (Z w).arg) H := fun w hw =>
      ((continuousAt_arg (Or.inl (hZre w hw))).comp
        (hZd.continuousOn.continuousAt (hSo.mem_nhds hw.1))).continuousWithinAt
    have hint : ∀ w ∈ H, ∃ k : ℤ, τ0 w - (Z w).arg = k * (2 * π) := fun w hw => by
      obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 ((hΛe w hw.1).trans (exp_log (hZ0 w hw.1)).symm)
      refine ⟨k, ?_⟩
      have h := congrArg Complex.im hk
      simp [log_im] at h
      simp only [hτ0]; linarith
    have hmemH : ∀ᶠ w in 𝓝[strip m] p, w ∈ H :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hρ))
    have hne : (𝓝[strip m] p).NeBot := neBot_edge hm y
    obtain ⟨w1, hw1⟩ := hmemH.exists
    obtain ⟨k, hk⟩ := hint w1 hw1
    refine ⟨k, ?_⟩
    filter_upwards [hmemH] with w hw
    have h := const_of_two_pi hHc ((hτc.mono inter_subset_left).sub harg) hint w hw w1 hw1
    simp only [Pi.sub_apply] at h
    linarith
  have hlimk : ∃ k : ℤ, ∀ y : ℝ, Tendsto τ0 (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 (k * (2 * π))) := by
    choose j hj using hedge
    have hn (y : ℝ) : Tendsto τ0 (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 (j y * (2 * π))) := by
      have hpos : 0 < -(θ' (-y)) := by linarith [hθneg (-y)]
      have harg : Tendsto (fun w => (Z w).arg) (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 0) := by
        have h := (continuousAt_arg (x := (-(θ' (-y)) : ℂ)) (Or.inl (by simpa using hpos))).tendsto
        rw [show ((-(θ' (-y)) : ℂ)) = ((-(θ' (-y)) : ℝ) : ℂ) by push_cast; rfl,
          arg_ofReal_of_nonneg hpos.le] at h
        exact h.comp (by simpa using hZedge y)
      have h := harg.add_const (j y * (2 * π) : ℝ)
      rw [zero_add] at h
      exact h.congr' ((hj y).mono fun w hw => hw.symm)
    set e : ℝ → ℂ := fun t => (m : ℂ) + t * I with he
    set B : Set ℂ := range e with hB
    have hBcl : B ⊆ closure (strip m) := by
      rintro _ ⟨t, rfl⟩
      exact mem_closure_iff_nhdsWithin_neBot.2 (neBot_edge hm t)
    have hlimB : ∀ x ∈ B, ∃ v, Tendsto τ0 (𝓝[strip m] x) (𝓝 v) := by
      rintro _ ⟨t, rfl⟩; exact ⟨_, hn t⟩
    have hec := continuousOn_extendFrom hBcl hlimB
    have hβ : Continuous fun t => extendFrom (strip m) τ0 (e t) :=
      hec.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
        fun t => ⟨t, rfl⟩
    have hβv (t : ℝ) : extendFrom (strip m) τ0 (e t) = j t * (2 * π) :=
      extendFrom_eq (hBcl ⟨t, rfl⟩) (hn t)
    have hjc : Continuous fun t => (j t : ℝ) := by
      refine (hβ.div_const (2 * π)).congr fun t => ?_
      rw [hβv, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one]
    have hjc' : Continuous j := by
      have : Continuous ((fun k : ℤ => (k : ℝ)) ∘ j) := hjc
      exact Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 this
    refine ⟨j 0, fun y => ?_⟩
    rw [PreconnectedSpace.constant inferInstance hjc' (x := 0) (y := y)]
    exact hn y
  obtain ⟨k, hk⟩ := hlimk
  set τ : ℂ → ℝ := fun w => τ0 w - k * (2 * π) with hτ
  have hτ0lim (y : ℝ) : Tendsto τ (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 0) := by
    have h := (hk y).sub_const (k * (2 * π))
    rwa [sub_self] at h
  have hτm : Tendsto τ (𝓝[strip m] (m : ℂ)) (𝓝 0) := by simpa using hτ0lim 0
  have hlift : Lift (strip m) ζ τ := by
    refine ⟨hτc.sub continuousOn_const, fun w hw => ?_⟩
    exact argOf_of_exp (k := -k) (hΛe w hw) (by simp only [hτ, hτ0]; push_cast; ring)
  have hharm : InnerProductSpace.HarmonicOnNhd τ (strip m) := fun w hw =>
    (hΛd.analyticAt (hSo.mem_nhds hw)).harmonicAt_im.sub
      (InnerProductSpace.harmonicAt_const (x := w) (k * (2 * π) : ℝ))
  have hnem : (𝓝[strip m] (m : ℂ)).NeBot := by simpa using neBot_edge hm (0 : ℝ)
  have hτper : ∀ w ∈ strip m, τ (w + (2 * π : ℝ) * I) = τ w := by
    set h : ℂ → ℝ := fun w => τ (w + (2 * π : ℝ) * I) - τ w with hh
    have hhc : ContinuousOn h (strip m) :=
      (hlift.1.comp (continuous_add_const _).continuousOn fun w hw => hper2 hw).sub hlift.1
    have hint : ∀ w ∈ strip m, ∃ j : ℤ, h w = j * (2 * π) := fun w hw => by
      have h1 := hlift.2 _ (hper2 hw)
      have h2 := hlift.2 w hw
      rw [show deriv ζ (w + (2 * π : ℝ) * I) = deriv ζ w from hZper w hw] at h1
      exact argOf_sub h1 h2
    have hconst := const_of_two_pi hpre hhc hint
    have h0' : h (((m / 2 : ℝ)) : ℂ) = 0 := by
      have hsh : Tendsto (fun w : ℂ => w + (2 * π : ℝ) * I) (𝓝[strip m] (m : ℂ))
          (𝓝[strip m] ((m : ℂ) + (2 * π : ℝ) * I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_add_const _).tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw using hper2 hw
      have h3 : Tendsto h (𝓝[strip m] (m : ℂ)) (𝓝 (0 - 0)) :=
        ((hτ0lim (2 * π)).comp hsh).sub hτm
      rw [sub_self] at h3
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
      filter_upwards [self_mem_nhdsWithin] with w hw using hconst _ hmid _ hw
    intro w hw
    have h1 := (hconst w hw _ hmid).trans h0'
    simp only [hh] at h1
    linarith
  refine ⟨τ, hlift, hτm, hharm, hτper, fun a ha ha0 => fun w hw => ?_⟩
  have hdc : ContinuousOn (fun w => a w - τ w) (strip m) := ha.1.sub hlift.1
  have hint : ∀ w ∈ strip m, ∃ j : ℤ, a w - τ w = j * (2 * π) := fun w hw =>
    argOf_sub (ha.2 w hw) (hlift.2 w hw)
  have hconst := const_of_two_pi hpre hdc hint
  have h3 : Tendsto (fun w => a w - τ w) (𝓝[strip m] (m : ℂ)) (𝓝 (0 - 0)) := ha0.sub hτm
  rw [sub_self] at h3
  have h4 : a w - τ w = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
    filter_upwards [self_mem_nhdsWithin] with u hu using hconst w hw u hu
  linarith

end IGBlueprint.Lib.N79_2
