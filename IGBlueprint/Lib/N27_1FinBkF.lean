import IGBlueprint.Lib.N27_1FinBkE
import IGBlueprint.Lib.N27_1FinBnk

/-!
# Node 27.1: every isolated visit has a bank chart on both sides

`exists_access`: the points on the side `d` near the visit have preimages in the cover chart after a time `t`
shortly after the visit, and these converge to one real point on the bank `d`. `exists_Bank`: the half disc at
this point gives a `Bank`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (Psi Vis Lam Tp)

variable {e : PlaneRay} {q s t r : ℝ} {T : ℝ → ℝ} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {δ ε : ℝ}

theorem side_ne_zero (d : Side) : d.sign = 1 ∨ d.sign = -1 := by
  cases d
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- There are points on the side `d` near the visit. -/
theorem side_neBot (hS : Str e q s F L δ ε) (d : Side) : (𝓝[{z | d.sign * (F z).im < 0}] (e.η s)).NeBot := by
  have h1 : Tendsto (fun x : ℝ => F.symm (((-d.sign * x : ℝ) : ℂ) * I)) (𝓝[>] 0)
      (𝓝[{z | d.sign * (F z).im < 0}] (e.η s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun x : ℝ => F.symm (((-d.sign * x : ℝ) : ℂ) * I) := F.symm.continuous.comp (by fun_prop)
      have h3 := h2.tendsto 0
      have h4 : F.symm (((-d.sign * (0 : ℝ) : ℝ) : ℂ) * I) = e.η s := by
        rw [mul_zero, Complex.ofReal_zero, zero_mul, ← hS.zero, F.symm_apply_apply]
      rw [h4] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : 0 < x := hx
      show d.sign * (F (F.symm (((-d.sign * x : ℝ) : ℂ) * I))).im < 0
      rw [F.apply_symm_apply, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rcases side_ne_zero d with h | h <;> rw [h] <;> linarith
  exact h1.neBot

/-- **The access from one side.** -/
theorem exists_access (he : N29_7Fin.Fine e) (hS : Str e q s F L δ ε) (ht : t ∈ Ioo s (s + δ))
    (hbt : F (e.η t) ∈ ball (0 : ℂ) ε) (hT : Times e t T) (d : Side) :
    ∃ y₀ ∈ Bk d e t, T y₀ = s ∧
      ∀ ρ > 0, ∀ᶠ z in 𝓝 (e.η s), d.sign * (F z).im < 0 → z ∈ ph e t y₀ '' halfDisk ρ := by
  classical
  set l := 𝓝[{z | d.sign * (F z).im < 0}] (e.η s) with hl
  have hlN : l.NeBot := side_neBot hS d
  have ht' : t ∈ Ioo (s - δ) (s + δ) := ⟨by linarith [ht.1, hS.dpos], ht.2⟩
  have hs' : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith [hS.dpos], by linarith [hS.dpos]⟩
  have hne := he.ne s
  have hpos : 0 < (F (e.η t)).re := by
    have := (hS.time_lt hs' (Ioo_subset_Icc_self ht')).2 ht.1
    rwa [hS.zero] at this
  -- a branch of the logarithm near the visit
  let W : ℂ → ℂ := fun z => e.tipLog s + Complex.log (z / e.η s)
  have hW : Tendsto W (𝓝 (e.η s)) (𝓝 (e.tipLog s)) := by
    have h1 : ContinuousAt W (e.η s) := by
      refine continuousAt_const.add ((continuousAt_id.div_const _).clog ?_)
      simp [div_self hne]
    have h2 : W (e.η s) = e.tipLog s := by simp [W, div_self hne]
    rw [← h2]; exact h1
  have hWe : ∀ z, z ≠ 0 → cexp (W z) = z := fun z hz => by
    simp only [W]
    rw [Complex.exp_add, he.exp, Complex.exp_log (div_ne_zero hz hne), mul_div_cancel₀ _ hne]
  have hball : ∀ᶠ z in 𝓝 (e.η s), F z ∈ ball (0 : ℂ) ε ∧ z ≠ 0 :=
    ((F.continuous.tendsto _).eventually (isOpen_ball.mem_nhds (by
      rw [hS.zero]; exact mem_ball_self hS.epos))).and (isOpen_ne.mem_nhds hne)
  let Y : ℂ → ℂ := fun z => if h : ∃ y ∈ H, Psi e t y = W z then h.choose else 0
  have hY : ∀ᶠ z in l, Y z ∈ H ∧ Psi e t (Y z) = W z ∧ z ≠ 0 ∧ d.sign * (F z).im < 0 := by
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with z hz hzs
    have hzs : d.sign * (F z).im < 0 := hzs
    have h1 : z ∈ e.exterior t := hS.slit_ext he ht' hbt hz.1 fun h2 => by
      rw [h2.1, mul_zero] at hzs; exact lt_irrefl _ hzs
    have h3 : ∃ y ∈ H, Psi e t y = W z := N29_7Fin.Psi_surj he.gen t (by rw [hWe z hz.2]; exact h1)
    have h4 : Y z = h3.choose := dite_eq_left h3
    rw [h4]
    exact ⟨h3.choose_spec.1, h3.choose_spec.2, hz.2, hzs⟩
  -- the limit along an ultrafilter
  have key : ∀ 𝒰 : Ultrafilter ℂ, (𝒰 : Filter ℂ) ≤ l → ∃ y : ℝ, y ∈ Bk d e t ∧ T y = s ∧
      Tendsto Y 𝒰 (𝓝 (y : ℂ)) := fun 𝒰 h𝒰 => by
    have h1 : Tendsto (fun z => Psi e t (Y z)) 𝒰 (𝓝 (e.tipLog s)) := by
      refine (hW.mono_left (h𝒰.trans nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [h𝒰 hY] with z hz using hz.2.1.symm
    obtain ⟨y, hy1, hy2, hy3⟩ := N29_7Fin.factor_conv he.gen
      (by filter_upwards [h𝒰 hY] with z hz using hz.1) h1
    have h2 := N29_7Fin.real_of_old he ht.1.le hy2 (by rw [hy3, he.exp])
    have h3 : ((y.re : ℝ) : ℂ) = y := N29_7Fin.ofReal_re_of h2
    rw [← h3] at hy1 hy2 hy3
    obtain ⟨d', hd', hTs⟩ := exists_side he hS ht hT hy2 hy3
    have hyb : cexp (Psi e t ((y.re : ℝ) : ℂ)) = e.η s := by rw [hy3, he.exp]
    obtain ⟨r, hL, -, hside⟩ := side_at he hS ht' hT hd'
      (by rw [hyb, hS.zero]; exact mem_ball_self hS.epos) (by rw [hyb, hS.zero]; exact hpos)
    have h4 : ∀ᶠ z in (𝒰 : Filter ℂ), Y z ∈ ball ((y.re : ℝ) : ℂ) r := hy1.eventually (ball_mem_nhds _ hL.rpos)
    obtain ⟨z, hz1, hz2, hz3, hz4, hz5⟩ := (h4.and (h𝒰 hY)).exists
    have h5 : Y z - ((y.re : ℝ) : ℂ) ∈ halfDisk r := by
      refine ⟨?_, mem_ball_zero_iff.2 (by rwa [mem_ball, dist_eq_norm] at hz1)⟩
      have : 0 < (Y z).im := hz2
      show 0 < (Y z - ((y.re : ℝ) : ℂ)).im
      simpa using this
    have h6 := hside _ h5
    have h7 : ph e t y.re (Y z - ((y.re : ℝ) : ℂ)) = z := by
      unfold ph; rw [add_sub_cancel, hz3, hWe z hz4]
    rw [h7] at h6
    have h8 : d' = d := by
      cases d <;> cases d' <;> simp only [Side.sign] at h6 hz5 ⊢ <;> linarith
    exact ⟨y.re, h8 ▸ hd', hTs, hy1⟩
  obtain ⟨y₀, hy1, hy2, -⟩ := key (Ultrafilter.of l) (Ultrafilter.of_le l)
  have hlim : Tendsto Y l (𝓝 (y₀ : ℂ)) := by
    rw [tendsto_iff_ultrafilter]
    intro 𝒰 h𝒰
    obtain ⟨y, h1, h2, h3⟩ := key 𝒰 h𝒰
    have : y = y₀ := hT.inj h1 hy1 (h2.trans hy2.symm)
    rwa [this] at h3
  refine ⟨y₀, hy1, hy2, fun ρ hρ => ?_⟩
  have h1 := (hlim.eventually (ball_mem_nhds _ hρ)).and hY
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz hzs
  obtain ⟨hz1, hz2, hz3, hz4, -⟩ := hz hzs
  refine ⟨Y z - (y₀ : ℂ), ⟨?_, mem_ball_zero_iff.2 (by rwa [dist_eq_norm] at hz1)⟩, ?_⟩
  · have : 0 < (Y z).im := hz2
    show 0 < (Y z - (y₀ : ℂ)).im
    simpa using this
  · unfold ph; rw [add_sub_cancel, hz3, hWe z hz4]

/-- **Every isolated visit has a bank chart on both sides.** -/
theorem exists_Bank (he : N29_7Fin.Fine e) (hS : Str e q s F L δ ε) (d : Side) :
    ∃ (t : ℚ) (y₀ r : ℝ) (T : ℝ → ℝ), s < t ∧ (t : ℝ) < q ∧ Loc d e t y₀ r T ∧ T y₀ = s ∧
      (∀ w ∈ hdk r, F (ph e t y₀ w) ∈ ball (0 : ℂ) ε ∧ (F (ph e t y₀ w)).re < (F (e.η t)).re) ∧
      (t : ℝ) ∈ Ioo (s - δ) (s + δ) ∧ F (e.η t) ∈ ball (0 : ℂ) ε ∧
      Bank d e F L q s r (ph e t y₀) (Ar e t y₀) (fun x => T (y₀ + x)) := by
  have hηc : Continuous e.η := by
    have : e.η = fun t => cexp (e.tipLog t) := funext fun t => (he.exp t).symm
    rw [this]; exact Complex.continuous_exp.comp he.cont
  have h1 : ∀ᶠ t in 𝓝 s, F (e.η t) ∈ ball (0 : ℂ) ε :=
    ((F.continuous.comp hηc).tendsto s).eventually (isOpen_ball.mem_nhds (by
      show F (e.η s) ∈ _
      rw [hS.zero]; exact mem_ball_self hS.epos))
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show s < s + min η δ by linarith [lt_min hη hS.dpos])
  have ht : (t : ℝ) ∈ Ioo s (s + δ) := ⟨ht1, by linarith [min_le_right η δ]⟩
  have ht' : (t : ℝ) ∈ Ioo (s - δ) (s + δ) := ⟨by linarith [hS.dpos], ht.2⟩
  have hbt : F (e.η t) ∈ ball (0 : ℂ) ε := hb (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left η δ])
  have htq : (t : ℝ) < q := ht.2.trans_le hS.le
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_times he (t : ℝ)
  have hT : Times e t T := ⟨hT1, hT2, hT3⟩
  obtain ⟨y₀, hy, hys, hnear⟩ := exists_access he hS ht hbt hT d
  have hyb : cexp (Psi e t (y₀ : ℂ)) = e.η s := by rw [(hT.val y₀ (bk_sub hy)).2.1, hys, he.exp]
  have hs' : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith [hS.dpos], by linarith [hS.dpos]⟩
  have hpos : 0 < (F (e.η t)).re := by
    have := (hS.time_lt hs' (Ioo_subset_Icc_self ht')).2 ht.1
    rwa [hS.zero] at this
  obtain ⟨r, hL, hball, hside⟩ := side_at he hS ht' hT hy
    (by rw [hyb, hS.zero]; exact mem_ball_self hS.epos) (by rw [hyb, hS.zero]; exact hpos)
  have hTm : ∀ x ∈ Ioo (-r) r, T (y₀ + x) ∈ Ioo (s - δ) (s + δ) := fun x hx =>
    time_mem he hS htq.le hL (fun w hw => (hball w hw).1) hx
  refine ⟨t, y₀, r, T, ht1, htq, hL, hys, hball, ht', hbt, ?_⟩
  exact
    { rpos := hL.rpos
      diff := Loc.ph_diff he
      cont := hL.ph_cont he
      inj := hL.ph_inj he
      out := fun w hw => ⟨Complex.exp_ne_zero _, fun t' ht'q h => by
        have h2 := (hball w (half_hdk hw)).1
        rw [h] at h2
        have h3 := hS.flat _ (Ioo_subset_Icc_self (hS.away t' ht'q h2))
        have h4 := hside w hw
        rw [h, h3, mul_zero] at h4
        exact lt_irrefl _ h4⟩
      time := fun x hx => ⟨((hT.val _ (bk_sub (hL.bank x hx))).2.2).trans_lt htq, hL.ph_real he hx⟩
      zero := by simp only [add_zero]; exact hys
      tcont := hL.t_cont he
      mono := hL.t_mono
      real := fun x hx => by rw [hL.ph_real he hx]; exact hS.flat _ (Ioo_subset_Icc_self (hTm x hx))
      incr := hS.mono.mono (by rintro _ ⟨x, hx, rfl⟩; exact Ioo_subset_Icc_self (hTm x hx))
      side := hside
      acont := hL.ar_cont he
      aarg := fun z hz w hw h => hL.ar_arg he hz hw h
      adiag := fun w hw => Loc.ar_diag he hw
      asymm := fun z hz w hw => hL.ar_symm he hz hw
      arc := fun x₁ h₁ x₂ h₂ h => hL.arc he h₁ h₂ h
      near := hnear }

end IGBlueprint.Lib.N27_1Fin
