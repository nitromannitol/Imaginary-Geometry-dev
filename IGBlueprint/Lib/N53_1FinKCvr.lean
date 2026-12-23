import IGBlueprint.Lib.N53_1FinKStr
import IGBlueprint.Lib.N47_3FinNec
import IGBlueprint.Lib.N65_4FinJ1

/-!
# Node 53.1, `HostStep`: the ray of a mark is covered by the curves of the half-plane

Let `y` be a ray and `D` an open set such that the new stretches of the stopped rays from dyadic seeds in `D` are pieces of the images of the curves `R p`.
`ray_cover`: around each time at which `y` is in `D`, the ray `y` runs along one of these images. Proof: shortly before the time there is a simple point of `y`,
and close to it a ray from a dyadic seed merges with `y`; the stretch of this ray around the time is new.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (ratW ratW_basis New ex run_ex)
open IGBlueprint.Lib.N43_4Fin (Clock)
open IGBlueprint.Lib.N28_4Fin (Nice pos Ridge Mat)
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N31_7Fin (Sim)
open IGBlueprint.Lib.N36_2Fin (Wp stp exit_trk)
open IGBlueprint.Lib.N30_1PrefixParts (prefixParam)
open IGBlueprint.Lib.N65_4Fin (param_exp param_pos)

variable {k : ℝ} {E E' : ℂ → PlaneRay} {S : Set ℂ}

/-- A compact connected set which contains the ray up to a time. -/
theorem start_cpt {z : ℝ → ℂ} {v : ℂ} (h : Ridge z v) (T : ℝ) : ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ v ∈ K ∧ (∀ r ≤ T, z r ∈ K) ∧
    ∀ w ∈ K, w = v ∨ ∃ r ≤ T, w = z r := by
  have hc := N30_1PrefixParts.continuousOn_prefixParam (T := T) h.cont.continuousOn h.bot
  refine ⟨prefixParam z v T '' Icc 0 1, isCompact_Icc.image_of_continuousOn hc, (isConnected_Icc zero_le_one).image _ hc,
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [prefixParam]⟩, fun r hr => ⟨Real.exp (r - T), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, param_exp⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases hx.1.eq_or_lt with h0 | h0
  · left; simp [prefixParam, ← h0]
  · exact .inr ⟨T + Real.log x, by linarith [Real.log_nonpos h0.le hx.2], param_pos h0⟩

/-- **The ray runs along the curves of the half-plane.** -/
theorem ray_cover (W : World k E E' S) (hdy : dy ⊆ S) {a : ℂ} (ha : a ∈ S) (hF : N31_7Fin.Fork (pth E a) (pth E)) {D : Set ℂ} (hD : IsOpen D)
    {ι : Type} {c : ι → Curve} {Φ : SphereMap} (hΦ : ∀ p, ContinuousOn Φ (c p).trace) (hΦi : ∀ p, InjOn Φ (c p).trace)
    (hP : ∀ u ∈ dy, ∀ i₂ : Wp, u ∈ points (ratW _ i₂).1 → closure (points (ratW _ i₂).2) ⊆ D →
      Pcs (stp (E u) (ratW _ i₂).1 u) fun p => (c p).map Φ) {r : ℝ} (hr : pth E a r ∈ D) :
    ∃ p, ∃ t₁ < r, ∃ t₂ > r, ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc t₁ t₂) ∧ StrictMonoOn σ (Icc t₁ t₂) ∧
      ∀ ρ ∈ Icc t₁ t₂, σ ρ ∈ Ioo (0 : ℝ) 1 ∧ Φ ((c p).run (σ ρ)) = pt (pth E a ρ) := by
  have hy := W.ridge ha
  set y := pth E a with hyd
  obtain ⟨d₀, hd₀, -, hi₀⟩ := hy.arc r
  -- a small interval of time
  obtain ⟨d, hd, hi, hin⟩ : ∃ d > 0, InjOn y (Icc (r - d) (r + d)) ∧ ∀ ρ ∈ Icc (r - d) (r + d), y ρ ∈ D := by
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (hy.cont.continuousAt.preimage_mem_nhds (hD.mem_nhds hr))
    refine ⟨min d₀ (ε / 2), lt_min hd₀ (by linarith), hi₀.mono (Icc_subset_Icc (by linarith [min_le_left d₀ (ε / 2)]) (by linarith [min_le_left d₀ (ε / 2)])),
      fun ρ hρ => h1 ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hρ.1, hρ.2, min_le_right d₀ (ε / 2)]
  -- a simple point shortly before
  obtain ⟨t', ht', hsim⟩ := N47_3Fin.time_sim W ha (show r - d < r by linarith)
  obtain ⟨ε, hε, he1, he2⟩ : ∃ ε > 0, r - d < t' - ε ∧ t' + ε < r :=
    ⟨min (t' - (r - d)) (r - t') / 2, by have := ht'.1; have := ht'.2; exact half_pos (lt_min (by linarith) (by linarith)),
      by linarith [min_le_left (t' - (r - d)) (r - t'), lt_min (show 0 < t' - (r - d) by linarith [ht'.1]) (show 0 < r - t' by linarith [ht'.2])],
      by linarith [min_le_right (t' - (r - d)) (r - t'), lt_min (show 0 < t' - (r - d) by linarith [ht'.1]) (show 0 < r - t' by linarith [ht'.2])]⟩
  have hfar := hsim _ (Ioo_mem_nhds (show t' - ε < t' by linarith) (show t' < t' + ε by linarith))
  set O := (closure (y '' (Ioo (t' - ε) (t' + ε))ᶜ))ᶜ ∩ D with hO
  have hOn : O ∈ 𝓝 (y t') := inter_mem (isClosed_closure.isOpen_compl.mem_nhds hfar) (hD.mem_nhds (hin _ ⟨ht'.1.le, by linarith [ht'.2]⟩))
  have hOt : ∀ ρ, y ρ ∈ O → ρ ∈ Ioo (t' - ε) (t' + ε) := fun ρ h => by
    by_contra hc
    exact h.1 (subset_closure ⟨ρ, hc, rfl⟩)
  obtain ⟨f, hf⟩ := N28_4Fin.exists_flat (hy.arc t')
  obtain ⟨u, hu, huO, -, s', t'', ⟨κ, hκ⟩, hz⟩ := hF t' hsim f hf O hOn .left
  have huS := hdy hu
  have hzr := W.ridge huS
  set z := pth E u with hzd
  -- the clock from `y` to `z`
  have hs' : s' ∈ Ioo (t' - ε) (t' + ε) := hOt s' (by
    have h1 := hκ ⟨s', self_mem_Ici⟩
    have h2 : κ ⟨s', self_mem_Ici⟩ = ⟨t'', self_mem_Ici⟩ := le_antisymm (by rw [← κ.le_symm_apply]; exact (κ.symm ⟨t'', self_mem_Ici⟩).2) (κ ⟨s', self_mem_Ici⟩).2
    rw [h2] at h1
    rw [← show z t'' = y s' from h1]; exact hz t'' le_rfl)
  set τ : ℝ → ℝ := fun ρ => (κ (projIci s' ρ) : ℝ) with hτ
  have τc : Continuous τ := continuous_subtype_val.comp (κ.continuous.comp (continuous_const.max continuous_id |>.subtype_mk _))
  have hpr : ∀ {ρ} (h : s' ≤ ρ), projIci s' ρ = ⟨ρ, h⟩ := fun {ρ} h => projIci_of_mem h
  have τm : StrictMonoOn τ (Ici s') := fun ρ hρ ρ' hρ' h => by
    simp only [hτ, hpr hρ, hpr hρ']
    exact κ.strictMono (Subtype.mk_lt_mk.2 h)
  have τv : ∀ ρ, s' ≤ ρ → z (τ ρ) = y ρ := fun ρ h => by simp only [hτ, hpr h]; exact hκ ⟨ρ, h⟩
  have τs : ∀ x, t'' ≤ x → ∃ ρ, s' ≤ ρ ∧ τ ρ = x := fun x hx => ⟨κ.symm ⟨x, hx⟩, (κ.symm ⟨x, hx⟩).2, by
    simp only [hτ, projIci_coe, OrderIso.apply_symm_apply]⟩
  -- the window
  obtain ⟨Kc, k1, k2, k3, k4, k5⟩ := start_cpt hzr (τ (r + d))
  have hKD : Kc ⊆ D := fun w hw => by
    rcases k5 w hw with rfl | ⟨x, hx, rfl⟩
    · exact huO.2
    · rcases le_total x t'' with h | h
      · exact (hz x h).2
      · obtain ⟨ρ, h1, rfl⟩ := τs x h
        rw [τv ρ h1]
        have h2 : ρ ≤ r + d := not_lt.1 fun h3 => hx.not_gt (τm (show s' ≤ r + d by linarith [hs'.2]) h1 h3)
        exact hin ρ ⟨by linarith [hs'.1], h2⟩
  obtain ⟨i₂, w1, w2⟩ := (ratW_basis (univ : Set ℂ)).ex Kc D k1 k2 hD hKD (subset_univ _)
  have hp := (ratW_basis (univ : Set ℂ)).pair i₂
  obtain ⟨T, -, b2, K, b3⟩ := exit_trk (W.nL u huS) (w1 k3) hp.ins.1
  have hT : τ (r + d) < T := not_le.1 fun h => b2 (w1 (k4 T h))
  obtain ⟨χ, hχ⟩ := N47_3Fin.trk_clk K
  have hPc := hP u hu i₂ (w1 k3) w2
  rw [b3] at hPc
  set C₂ := K.crv with hC₂
  -- the clock of the stopped curve
  set ω : ℝ → ℝ := fun x => χ (Real.exp (x - T)) with hω
  have ωc : Continuous ω := hχ.cont.comp (by fun_prop)
  have ωI : ∀ {x}, x ≤ T → Real.exp (x - T) ∈ unitInterval := fun h => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have ωr : ∀ {x}, x ≤ T → C₂.run (ω x) = pt (z x) := fun {x} h => by
    rw [hω]; show C₂.run (χ _) = _
    rw [hχ.run _ (ωI h), param_exp]
  have ωmo : Monotone ω := fun a b h => hχ.mono (Real.exp_le_exp.2 (by linarith))
  have hTr : ∀ {ρ}, ρ ≤ r + d → s' ≤ ρ → τ ρ ≤ T := fun h h' => (τm.monotoneOn h' (h'.trans h) h).trans hT.le
  set θ : ℝ → ℝ := fun ρ => ω (τ ρ) with hθ
  have θc : Continuous θ := ωc.comp τc
  have θr : ∀ ρ, s' ≤ ρ → ρ ≤ r + d → C₂.run (θ ρ) = pt (y ρ) := fun ρ h h' => by rw [← τv ρ h]; exact ωr (hTr h' h)
  have θm : StrictMonoOn θ (Icc s' (r + d)) := fun ρ hρ ρ' hρ' h => by
    refine lt_of_le_of_ne (ωmo (τm.monotoneOn hρ.1 hρ'.1 h.le)) fun e => h.ne ?_
    have h1 : y ρ = y ρ' := OnePoint.coe_injective ((θr ρ hρ.1 hρ.2).symm.trans ((congrArg C₂.run e).trans (θr ρ' hρ'.1 hρ'.2)))
    exact hi ⟨by linarith [hρ.1, hs'.1], hρ.2⟩ ⟨by linarith [hρ'.1, hs'.1], hρ'.2⟩ h1
  set x₀ := t' + ε with hx₀
  have o1 : s' < x₀ := hs'.2
  have o2 : x₀ < r := he2
  have o3 : r < r + d := by linarith
  have m0 : x₀ ∈ Icc s' (r + d) := ⟨o1.le, by linarith⟩
  have m1 : r ∈ Icc s' (r + d) := ⟨by linarith, o3.le⟩
  have m2 : r + d ∈ Icc s' (r + d) := ⟨by linarith, le_rfl⟩
  obtain ⟨q₁, a1, a2⟩ := exists_rat_btwn (θm m0 m1 o2)
  obtain ⟨q₀, a3, a4⟩ := exists_rat_btwn a1
  obtain ⟨q₂, a5, a6⟩ := exists_rat_btwn (θm m1 m2 o3)
  have hθ1 : θ (r + d) ≤ 1 := hχ.one ▸ hχ.mono (ωI hT.le).2
  have hθ0 : ∀ ρ, 0 ≤ θ ρ := fun ρ => hχ.zero ▸ hχ.mono (Real.exp_pos _).le
  -- times of the stretch
  have back : ∀ x ∈ Icc (θ x₀) (θ (r + d)), ∃ ρ ∈ Icc x₀ (r + d), θ ρ = x := fun x hx =>
    intermediate_value_Icc m0.2 θc.continuousOn hx
  have hinj : InjOn C₂.run (Icc (θ x₀) (θ (r + d))) := by
    intro x hx x' hx' e
    obtain ⟨ρ, hρ, rfl⟩ := back x hx
    obtain ⟨ρ', hρ', rfl⟩ := back x' hx'
    rw [θr ρ (o1.le.trans hρ.1) hρ.2, θr ρ' (o1.le.trans hρ'.1) hρ'.2] at e
    rw [hi ⟨by linarith [hρ.1, ht'.1], hρ.2⟩ ⟨by linarith [hρ'.1, ht'.1], hρ'.2⟩ (OnePoint.coe_injective e)]
  have hnew : New C₂.rep q₀ q₂ := by
    refine ⟨fun x hx x' hx' e => hinj ⟨a3.le.trans hx.1, hx.2.trans a6.le⟩ ⟨a3.le.trans hx'.1, hx'.2.trans a6.le⟩ (by rwa [run_ex, run_ex]), Set.disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    rw [← run_ex, ← run_ex] at e
    obtain ⟨ρ', hρ', rfl⟩ := back x' ⟨a3.le.trans hx'.1, hx'.2.trans a6.le⟩
    rw [θr ρ' (o1.le.trans hρ'.1) hρ'.2] at e
    -- the earlier point is on the ray `z`
    have hx1 : x ≤ 1 := hx.2.le.trans ((a4.le.trans (a2.le.trans (a5.le.trans a6.le))).trans hθ1)
    obtain ⟨v, hv, hve⟩ : ∃ v ∈ unitInterval, χ v = x := by
      have := intermediate_value_Icc zero_le_one hχ.cont.continuousOn (show x ∈ Icc (χ 0) (χ 1) by rw [hχ.zero, hχ.one]; exact ⟨hx.1, hx1⟩)
      exact this
    have h1 : prefixParam z u T v = y ρ' := OnePoint.coe_injective ((hχ.run v hv).symm.trans (by rw [hve]; exact e.symm))
    have hOy : y ρ' ∉ O := fun h => absurd (hOt _ h).2 (not_lt.2 hρ'.1)
    rcases hv.1.eq_or_lt with h0 | h0
    · have h2 : prefixParam z u T v = u := by simp [prefixParam, ← h0]
      exact hOy (by rw [← h1, h2]; exact huO)
    · rw [param_pos h0] at h1
      rcases le_total (T + Real.log v) t'' with h2 | h2
      · exact hOy (h1 ▸ hz _ h2)
      · obtain ⟨ρ, h3, h4⟩ := τs _ h2
        rw [← h4, τv ρ h3] at h1
        have h5 : θ ρ = x := by
          rw [hθ, hω]; show χ (Real.exp (τ ρ - T)) = x
          rw [h4, add_sub_cancel_left, Real.exp_log h0, hve]
        have h6 : ρ < r + d := by
          by_contra hc
          have h7 : θ (r + d) ≤ θ ρ := ωmo (τm.monotoneOn m2.1 h3 (not_lt.1 hc))
          rw [h5] at h7
          linarith [hx.2, a4, a2, a5, a6]
        have h8 := hi ⟨by linarith [hs'.1], h6.le⟩ ⟨by linarith [hρ'.1, ht'.1], hρ'.2⟩ h1
        rw [← h5, h8] at hx
        linarith [hx.2, hx'.1]
  obtain ⟨p, hp⟩ := hPc q₀ q₁ q₂ ((hθ0 _).trans_lt a3) a4 (a2.trans a5) (a6.le.trans hθ1) hnew
  have h12 : (q₁ : ℝ) < q₂ := a2.trans a5
  have hrc := (N17_2Window.continuous_run (c p)).continuousOn (s := unitInterval)
  have hsub : Icc (q₁ : ℝ) q₂ ⊆ Icc (θ x₀) (θ (r + d)) := Icc_subset_Icc a1.le a6.le
  have hqc : ContinuousOn (Φ ∘ (c p).run) unitInterval := (hΦ p).comp hrc fun x hx => mem_image_of_mem _ hx
  have hMv : N63_1Fin.Mvs (Φ ∘ (c p).run) := by
    have h1 : ∃ x ∈ unitInterval, ∃ x' ∈ unitInterval, (c p).run x ≠ (c p).run x' := by
      by_contra hcon
      push Not at hcon
      obtain ⟨v, hv, v', hv', e⟩ := hp
      obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun hqc
      have h2 : ∀ x ∈ unitInterval, ((c p).map Φ).run x = Φ ((c p).run 0) := fun x hx => by
        obtain ⟨x', hx', rfl⟩ := hφ.surj hx
        exact (hφ.run x' hx').trans (congrArg Φ (hcon _ hx' _ ⟨le_rfl, zero_le_one⟩))
      have h3 := congrArg Curve.start e
      have h4 := congrArg Curve.finish e
      rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero, h2 _ hv] at h3
      rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one, h2 _ ⟨hv.1.trans hv'.1, hv'.2⟩] at h4
      exact h12.ne (hinj (hsub ⟨le_rfl, h12.le⟩) (hsub ⟨h12.le, le_rfl⟩) (h3.symm.trans h4))
    obtain ⟨x, hx, x', hx', hne⟩ := h1
    intro v hv v' hv' hvv
    obtain ⟨t, ht, h2⟩ := mvs_run hx hx' hne v hv v' hv' hvv
    exact ⟨t, ht, fun e => h2 (hΦi p ⟨t, ⟨hv.1.trans ht.1, ht.2.trans hv'.2⟩, rfl⟩ ⟨v, hv, rfl⟩ e)⟩
  obtain ⟨σ, s1, s2, s3⟩ := follow (g := C₂.run) h12 (N17_2Window.continuous_run C₂).continuousOn (hinj.mono hsub) hqc hMv hp
  -- the interval around the time
  obtain ⟨t₁, ht₁, e1⟩ : ∃ t₁ ∈ Ioo x₀ r, (q₁ : ℝ) < θ t₁ := by
    have h1 : ∀ᶠ ρ in 𝓝[<] r, (q₁ : ℝ) < θ ρ ∧ ρ ∈ Ioo x₀ r := ((θc.continuousAt.eventually_const_lt a2).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT o2)
    obtain ⟨ρ, h2, h3⟩ := h1.exists; exact ⟨ρ, h3, h2⟩
  obtain ⟨t₂, ht₂, e2⟩ : ∃ t₂ ∈ Ioo r (r + d), θ t₂ < q₂ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] r, θ ρ < q₂ ∧ ρ ∈ Ioo r (r + d) := ((θc.continuousAt.eventually_lt_const a5).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT o3)
    obtain ⟨ρ, h2, h3⟩ := h1.exists; exact ⟨ρ, h3, h2⟩
  have hIs : Icc t₁ t₂ ⊆ Icc s' (r + d) := Icc_subset_Icc (o1.le.trans ht₁.1.le) ht₂.2.le
  have hmem : ∀ ρ ∈ Icc t₁ t₂, θ ρ ∈ Ioo (q₁ : ℝ) q₂ := fun ρ hρ =>
    ⟨e1.trans_le (θm.monotoneOn (hIs ⟨le_rfl, hρ.1.trans hρ.2⟩) (hIs hρ) hρ.1), (θm.monotoneOn (hIs hρ) (hIs ⟨hρ.1.trans hρ.2, le_rfl⟩) hρ.2).trans_lt e2⟩
  refine ⟨p, t₁, ht₁.2, t₂, ht₂.1, fun ρ => σ (θ ρ), s1.comp θc.continuousOn fun ρ hρ => Ioo_subset_Icc_self (hmem ρ hρ), fun ρ hρ ρ' hρ' h =>
    s2 (Ioo_subset_Icc_self (hmem ρ hρ)) (Ioo_subset_Icc_self (hmem ρ' hρ')) (θm (hIs hρ) (hIs hρ') h), fun ρ hρ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact (s3 q₁ ⟨le_rfl, h12.le⟩).1.1.trans_lt (s2 ⟨le_rfl, h12.le⟩ (Ioo_subset_Icc_self (hmem ρ hρ)) (hmem ρ hρ).1)
  · exact (s2 (Ioo_subset_Icc_self (hmem ρ hρ)) ⟨h12.le, le_rfl⟩ (hmem ρ hρ).2).trans_le (s3 q₂ ⟨h12.le, le_rfl⟩).1.2
  · exact (s3 _ (Ioo_subset_Icc_self (hmem ρ hρ))).2.trans (θr ρ (hIs hρ).1 (hIs hρ).2)

end IGBlueprint.Lib.N53_1Fin
