import IGBlueprint.Lib.N27_1FinBkD
import IGBlueprint.Lib.N29_6FinBank

/-!
# Node 27.1: the side of a bank

Let the ray `e` be straightened by `F` at the visit `s`, and let `t` be a time shortly after `s`. Near a real
point of the cover chart which goes to the straight arc before `t`, the chart stays on one side of the arc
(`near_side`). By the orientation this is the lower side on the right bank and the upper side on the left bank
(`bank_side`). Hence every real point with the logarithm of the visit lies on one of the two banks
(`exists_side`): it is not the point where the banks meet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (Psi Vis Lam Tp)

variable {e : PlaneRay} {q s t y r : ℝ} {T : ℝ → ℝ} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {δ ε : ℝ} {d : Side}

/-- The continuous extension to a real point. -/
theorem ph_at (he : N29_7Fin.Fine e) (hv : Vis e t (y : ℂ)) :
    ContinuousWithinAt (ph e t y) {w | 0 ≤ w.im} 0 := by
  have h0 : ((y : ℂ) + 0) = y := add_zero _
  have h1 := N29_7Fin.Psi_cont he.gen hv
  rw [← h0] at h1
  refine (h1.comp (f := fun w : ℂ => (y : ℂ) + w)
    (by fun_prop : Continuous fun w : ℂ => (y : ℂ) + w).continuousWithinAt fun v hv => ?_).cexp
  have : 0 ≤ v.im := hv
  simpa using this

/-- Near a real point over the arc before `t` the chart stays on one side of the arc. -/
theorem near_side (he : N29_7Fin.Fine e) (hS : Str e q s F L δ ε) (ht : t ∈ Ioo (s - δ) (s + δ))
    (hv : Vis e t (y : ℂ)) (hy : F (cexp (Psi e t y)) ∈ ball (0 : ℂ) ε)
    (hre : (F (cexp (Psi e t y))).re < (F (e.η t)).re) :
    ∃ ρ > 0, (∀ w ∈ hdk ρ, F (ph e t y w) ∈ ball (0 : ℂ) ε ∧ (F (ph e t y w)).re < (F (e.η t)).re) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ w ∈ halfDisk ρ, 0 < σ * (F (ph e t y w)).im := by
  have h0 : ph e t y 0 = cexp (Psi e t y) := by unfold ph; rw [add_zero]
  have hc : ContinuousWithinAt (fun w => F (ph e t y w)) {w | 0 ≤ w.im} 0 :=
    F.continuous.continuousAt.comp_continuousWithinAt (ph_at he hv)
  have hO : {w : ℂ | w ∈ ball (0 : ℂ) ε ∧ w.re < (F (e.η t)).re} ∈ 𝓝 (F (ph e t y 0)) := by
    rw [h0]
    exact (isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨hy, hre⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hc.tendsto hO)
  have h1 : ∀ w ∈ hdk ρ, F (ph e t y w) ∈ ball (0 : ℂ) ε ∧ (F (ph e t y w)).re < (F (e.η t)).re :=
    fun w hw => hb ⟨mem_ball_zero_iff.2 hw.2, hw.1⟩
  refine ⟨ρ, hρ, h1, ?_⟩
  have h2 : ∀ w ∈ halfDisk ρ, (F (ph e t y w)).im ≠ 0 := fun w hw hi => by
    obtain ⟨h3, h4⟩ := h1 w (half_hdk hw)
    exact exp_new he (up_half (y₀ := y) hw) ((hS.trace_iff (Ioo_subset_Icc_self ht) h3).2 ⟨hi, h4.le⟩)
  have h3 : ContinuousOn (fun w => (F (ph e t y w)).im) (halfDisk ρ) :=
    Complex.continuous_im.comp_continuousOn (F.continuous.comp_continuousOn (Loc.ph_diff he).continuousOn)
  have hcv : Convex ℝ (halfDisk ρ) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have h4 : ((⟨0, ρ / 2⟩ : ℂ)) ∈ halfDisk ρ := by
    refine ⟨by show 0 < ρ / 2; linarith, mem_ball_zero_iff.2 ?_⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    show |(0 : ℝ)| + |ρ / 2| < ρ
    rw [abs_zero, abs_of_pos (by linarith)]; linarith
  rcases lt_or_gt_of_ne (h2 _ h4) with h5 | h5
  · refine ⟨-1, Or.inr rfl, fun w hw => ?_⟩
    rcases lt_or_gt_of_ne (h2 w hw) with h6 | h6
    · linarith
    · obtain ⟨v, hv1, hv2⟩ := hcv.isPreconnected.intermediate_value h4 hw h3 ⟨h5.le, h6.le⟩
      exact (h2 v hv1 hv2).elim
  · refine ⟨1, Or.inl rfl, fun w hw => ?_⟩
    rcases lt_or_gt_of_ne (h2 w hw) with h6 | h6
    · obtain ⟨v, hv1, hv2⟩ := hcv.isPreconnected.intermediate_value hw h4 h3 ⟨h6.le, h5.le⟩
      exact (h2 v hv1 hv2).elim
    · linarith

/-- The times over the ball belong to the arc. -/
theorem time_mem (he : N29_7Fin.Fine e) (hS : Str e q s F L δ ε) (htq : t ≤ q) (hL : Loc d e t y r T)
    (hb : ∀ w ∈ hdk r, F (ph e t y w) ∈ ball (0 : ℂ) ε) {x : ℝ} (hx : x ∈ Ioo (-r) r) :
    T (y + x) ∈ Ioo (s - δ) (s + δ) := by
  have h1 := hb x (real_hdk hx)
  rw [hL.ph_real he hx] at h1
  exact hS.away _ (((hL.times.val _ (bk_sub (hL.bank x hx))).2.2).trans htq) h1

/-- **The side of a bank.** -/
theorem bank_side (he : N29_7Fin.Fine e) (hS : Str e q s F L δ ε) (htq : t ≤ q) (hL : Loc d e t y r T)
    (hb : ∀ w ∈ hdk r, F (ph e t y w) ∈ ball (0 : ℂ) ε) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ w ∈ halfDisk r, 0 < σ * (F (ph e t y w)).im) :
    ∀ w ∈ halfDisk r, d.sign * (F (ph e t y w)).im < 0 := by
  have hm := hL.t_mono
  have hTm : ∀ x ∈ Ioo (-r) r, T (y + x) ∈ Icc (s - δ) (s + δ) := fun x hx =>
    Ioo_subset_Icc_self (time_mem he hS htq hL hb hx)
  have hne : ∀ z ∈ hdk r, ∀ w ∈ hdk r, z ≠ w → ph e t y z ≠ ph e t y w := fun z hz w hw h h' =>
    h (hL.ph_inj he hz hw h')
  refine orient (ψ := fun w => F (ph e t y w)) (Θ := fun z w => L (ph e t y z) (ph e t y w) + Ar e t y z w)
    hL.rpos (F.continuous.comp_continuousOn (hL.ph_cont he)) ?_ ?_ ?_ ?_ hσ hs ?_
  · refine ContinuousOn.add ?_ ((hL.ar_cont he).mono fun p hp => ⟨hp.1, hp.2.1, fun h => (hp.2.2 h).elim⟩)
    refine hS.lift.1.comp (f := fun p : ℂ × ℂ => (ph e t y p.1, ph e t y p.2)) ?_ fun p hp =>
      ⟨mem_univ _, mem_univ _, hne _ hp.1 _ hp.2.1 hp.2.2⟩
    exact ((hL.ph_cont he).comp continuousOn_fst fun p hp => hp.1).prodMk
      ((hL.ph_cont he).comp continuousOn_snd fun p hp => hp.2.1)
  · intro z hz w hw hzw
    have h1 := (hS.lift.2 _ (mem_univ _) _ (mem_univ _) (hne z hz w hw hzw)).1
    have h2 := N29_1.argOf_product h1 (hL.ar_arg he hz hw hzw)
    rwa [div_mul_div_cancel₀ (sub_ne_zero.2 (hne z hz w hw hzw).symm)] at h2
  · intro z hz w hw hzw
    rw [(hS.lift.2 _ (mem_univ _) _ (mem_univ _) (hne z hz w hw hzw)).2, hL.ar_symm he hz hw]
  · intro x hx
    rw [hL.ph_real he hx]
    exact hS.flat _ (hTm x hx)
  · have h3 : ∀ x ∈ Ioo (-r) r, (F (ph e t y (x : ℂ))).re = (F (e.η (T (y + x)))).re := fun x hx => by
      rw [hL.ph_real he hx]
    cases d
    · intro x hx x' hx' hxx
      simp only [h3 x hx, h3 x' hx']
      exact hS.mono (hTm x hx) (hTm x' hx') (hm hx hx' hxx)
    · intro x hx x' hx' hxx
      simp only [h3 x hx, h3 x' hx']
      exact hS.mono (hTm x' hx') (hTm x hx) (hm hx hx' hxx)

theorem ph_period (k : ℤ) (w : ℂ) : ph e t (y + 2 * π * k) w = ph e t y w := by
  unfold ph
  have h1 : (((y + 2 * π * k : ℝ) : ℂ) + w) = ((y : ℂ) + w) + 2 * π * (k : ℂ) := by push_cast; ring
  rw [h1, N29_7Fin.Psi_period, Complex.exp_sub]
  have h2 : cexp (2 * π * (k : ℂ) * I) = 1 := Complex.exp_eq_one_iff.2 ⟨k, by ring⟩
  rw [h2, div_one]

/-- At a bank point over the ball the half discs near it lie on the side of the bank. -/
theorem side_at (he : N29_7Fin.Fine e) (hS : Str e q s F L δ ε) (ht : t ∈ Ioo (s - δ) (s + δ))
    (hT : Times e t T) (hy : y ∈ Bk d e t) (hy1 : F (cexp (Psi e t y)) ∈ ball (0 : ℂ) ε)
    (hy2 : (F (cexp (Psi e t y))).re < (F (e.η t)).re) :
    ∃ r, Loc d e t y r T ∧
      (∀ w ∈ hdk r, F (ph e t y w) ∈ ball (0 : ℂ) ε ∧ (F (ph e t y w)).re < (F (e.η t)).re) ∧
      ∀ w ∈ halfDisk r, d.sign * (F (ph e t y w)).im < 0 := by
  obtain ⟨ρ, hρ, hb, σ, hσ, hs⟩ := near_side he hS ht (hT.val y (bk_sub hy)).1 hy1 hy2
  obtain ⟨r, hL⟩ := exists_loc he hT hy
  have h1 := hL.shrink (lt_min hL.rpos hρ) (min_le_left _ _)
  have h2 : ∀ w ∈ hdk (min r ρ), w ∈ hdk ρ := fun w hw => ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩
  have h3 : ∀ w ∈ halfDisk (min r ρ), w ∈ halfDisk ρ := fun w hw =>
    ⟨hw.1, ball_subset_ball (min_le_right _ _) hw.2⟩
  exact ⟨_, h1, fun w hw => hb w (h2 w hw), bank_side he hS (ht.2.le.trans hS.le) h1
    (fun w hw => (hb w (h2 w hw)).1) hσ fun w hw => hs w (h3 w hw)⟩

/-- **The visit is on a bank.** -/
theorem exists_side (he : N29_7Fin.Fine e) (hS : Str e q s F L δ ε) (ht : t ∈ Ioo s (s + δ))
    (hT : Times e t T) (hv : Vis e t (y : ℂ)) (hy : Psi e t (y : ℂ) = e.tipLog s) :
    ∃ d, y ∈ Bk d e t ∧ T y = s := by
  have hπ := Real.pi_pos
  have ht' : t ∈ Ioo (s - δ) (s + δ) := ⟨by linarith [ht.1, hS.dpos], ht.2⟩
  have hs' : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith [hS.dpos], by linarith [hS.dpos]⟩
  have hpos : 0 < (F (e.η t)).re := by
    have := (hS.time_lt hs' (Ioo_subset_Icc_self ht')).2 ht.1
    rwa [hS.zero] at this
  -- move the point into one period
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, y + 2 * π * k + e.U t ∈ Ioc (-e.X t) (2 * π - e.X t) ∧ True := by
    refine ⟨-(toIocDiv (show (0 : ℝ) < 2 * π by linarith) (-e.X t) (y + e.U t)), ?_, trivial⟩
    have := toIocMod_mem_Ioc (show (0 : ℝ) < 2 * π by linarith) (-e.X t) (y + e.U t)
    rw [toIocMod, zsmul_eq_mul] at this
    push_cast
    constructor <;> [have h1 := this.1; have h1 := this.2] <;> linarith
  clear hk2
  set y' := y + 2 * π * k with hy'
  have hP : Psi e t (y' : ℂ) = e.tipLog s - 2 * π * k * I := by
    rw [hy', show ((y + 2 * π * k : ℝ) : ℂ) = (y : ℂ) + 2 * π * (k : ℂ) by push_cast; ring,
      N29_7Fin.Psi_period, hy]
  have hexp : cexp (Psi e t (y' : ℂ)) = e.η s := by
    have := ph_period (e := e) (t := t) (y := y) k 0
    unfold ph at this
    rw [add_zero, add_zero, hy, he.exp] at this
    exact this
  have hv' : Vis e t (y' : ℂ) := by
    have := N29_7Fin.vis_period hv k
    rwa [show (y : ℂ) + 2 * π * k = ((y' : ℝ) : ℂ) by rw [hy']; push_cast; ring] at this
  have hb : F (cexp (Psi e t (y' : ℂ))) ∈ ball (0 : ℂ) ε := by
    rw [hexp, hS.zero]; exact mem_ball_self hS.epos
  have hre : (F (cexp (Psi e t (y' : ℂ)))).re < (F (e.η t)).re := by rw [hexp, hS.zero]; exact hpos
  -- a point of a bank
  have key : ∀ d, y' ∈ Bk d e t → ∃ d, y ∈ Bk d e t ∧ T y = s := fun d hd => by
    obtain ⟨-, h1, h2⟩ := hT.val y' (bk_sub hd)
    have h3 : e.η (T y') = e.η s := by rw [← he.exp, ← h1, hexp]
    have h4 : T y' ∈ Icc (s - δ) (s + δ) := Ioo_subset_Icc_self (hS.away _ (h2.trans (ht.2.le.trans hS.le))
      (by rw [h3, hS.zero]; exact mem_ball_self hS.epos))
    have h5 : T y' = s := hS.mono.injOn h4 hs' (by simp only [h3])
    have h6 : k = 0 := by
      rw [h1, h5] at hP
      have h7 : (2 * π * k * I : ℂ) = 0 := by linear_combination hP
      have h8 : (k : ℂ) = 0 := by simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h7
      exact_mod_cast h8
    have h9 : y' = y := by rw [hy', h6]; simp
    exact ⟨d, h9 ▸ hd, h9 ▸ h5⟩
  have hX := N29_6Fin.X_mem he.gen t
  -- the tip
  have htip : y' + e.U t ≠ 0 := fun h0 => by
    have h1 : y' = -e.U t := by linarith
    rw [h1, N29_7Fin.Psi_tip, he.exp] at hexp
    rw [hexp, hS.zero] at hpos
    simp at hpos
  rcases lt_trichotomy (y' + e.U t) 0 with h0 | h0 | h0
  · exact key .left ⟨hk1.1, h0⟩
  · exact (htip h0).elim
  rcases hk1.2.lt_or_eq with h1 | h1
  · exact key .right ⟨h0, h1⟩
  exfalso
  -- the point where the banks meet
  have hX0 : 0 < e.X t := by
    refine lt_of_le_of_ne hX.1 fun h2 => ?_
    have h3 : y' = -e.U t + 2 * π * (1 : ℤ) := by push_cast; linarith
    have h4 := ph_period (e := e) (t := t) (y := -e.U t) 1 0
    unfold ph at h4
    rw [add_zero, add_zero, ← h3, hexp, N29_7Fin.Psi_tip, he.exp] at h4
    rw [← h4, hS.zero] at hpos
    simp at hpos
  have hX1 : e.X t < 2 * π := by linarith
  obtain ⟨ρ, hρ, hbρ, σ, hσ, hs⟩ := near_side he hS ht' hv' hb hre
  set u := min (ρ / 2) (min (e.X t / 2) ((2 * π - e.X t) / 2)) with hu
  have hu0 : 0 < u := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hu1 : u ≤ ρ / 2 := min_le_left _ _
  have hu2 : u ≤ e.X t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hu3 : u ≤ (2 * π - e.X t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hR : y' - u ∈ Bk .right e t := by
    show (y' - u) + e.U t ∈ Ioo 0 (2 * π - e.X t)
    constructor <;> linarith
  have hLf : y' + u + 2 * π * ((-1 : ℤ) : ℝ) ∈ Bk .left e t := by
    show (y' + u + 2 * π * ((-1 : ℤ) : ℝ)) + e.U t ∈ Ioo (-e.X t) 0
    push_cast
    constructor <;> linarith
  -- both charts are pieces of the chart at `y'`
  have hsub : ∀ v : ℝ, |v| = u → ∀ w ∈ hdk (ρ / 2), ((v : ℂ) + w) ∈ hdk ρ := fun v hv w hw => by
    refine ⟨by simpa using hw.1, ?_⟩
    have h2 := norm_add_le (v : ℂ) w
    rw [Complex.norm_real, Real.norm_eq_abs, hv] at h2
    linarith [hw.2]
  have hsub' : ∀ v : ℝ, |v| = u → ∀ w ∈ halfDisk (ρ / 2), ((v : ℂ) + w) ∈ halfDisk ρ := fun v hv w hw =>
    ⟨by have : 0 < w.im := hw.1
        show 0 < ((v : ℂ) + w).im
        simpa using this, mem_ball_zero_iff.2 (hsub v hv w (half_hdk hw)).2⟩
  have hmv : ∀ (v : ℝ) (w : ℂ), ph e t (y' + v) w = ph e t y' ((v : ℂ) + w) := fun v w => by
    unfold ph; congr 2; push_cast; ring
  have side : ∀ (d : Side) (v : ℝ) (Y : ℝ), |v| = u → Y ∈ Bk d e t → (∀ w, ph e t Y w = ph e t (y' + v) w) →
      d.sign * σ < 0 := fun d v Y hvu hY hYv => by
    obtain ⟨r, hL⟩ := exists_loc he hT hY
    have h1 := hL.shrink (lt_min hL.rpos (half_pos hρ)) (min_le_left _ _)
    have h2 : ∀ w ∈ hdk (min r (ρ / 2)), w ∈ hdk (ρ / 2) := fun w hw => ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩
    have h3 : ∀ w ∈ halfDisk (min r (ρ / 2)), w ∈ halfDisk (ρ / 2) := fun w hw =>
      ⟨hw.1, ball_subset_ball (min_le_right _ _) hw.2⟩
    have h4 := bank_side he hS (ht.2.le.trans hS.le) h1
      (fun w hw => by rw [hYv, hmv]; exact (hbρ _ (hsub v hvu w (h2 w hw))).1) hσ
      fun w hw => by rw [hYv, hmv]; exact hs _ (hsub' v hvu w (h3 w hw))
    set m := min r (ρ / 2) with hm
    have hm0 : 0 < m := h1.rpos
    have h5 : ((⟨0, m / 2⟩ : ℂ)) ∈ halfDisk m := by
      refine ⟨by show 0 < m / 2; linarith, mem_ball_zero_iff.2 ?_⟩
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      show |(0 : ℝ)| + |m / 2| < m
      rw [abs_zero, abs_of_pos (by linarith)]; linarith
    have h6 := h4 _ h5
    have h7 := hs _ (hsub' v hvu _ (h3 _ h5))
    rw [hYv, hmv] at h6
    set i := (F (ph e t y' ((v : ℂ) + (⟨0, m / 2⟩ : ℂ)))).im
    rcases hσ with rfl | rfl
    · have : 0 < i := by linarith
      nlinarith
    · have : i < 0 := by linarith
      nlinarith
  have s1 := side .right (-u) (y' - u) (by rw [abs_neg, abs_of_pos hu0]) hR fun w => by rw [sub_eq_add_neg]
  have s2 := side .left u _ (abs_of_pos hu0) hLf fun w => ph_period _ _
  simp only [Side.sign] at s1 s2
  linarith

end IGBlueprint.Lib.N27_1Fin
