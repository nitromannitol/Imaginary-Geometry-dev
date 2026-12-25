import IGBlueprint.Lib.N76_5InitDiscs

/-! Gluing the two pasts of an overlap loop: beads are matched by their strip coordinates, the seam
by a time map which carries one bank to the other. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N76_4Rigid (edge sgn bdry_cases pt_closure_half pole_closure_half)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

variable {D D' : BeadSequence} {A A' : Curve} {K K' : Set ℕ} {n₀ n₀' : ℕ} {xs : Side → ℝ}
  {σ : ℕ → ℕ} {g : ℝ → ℝ}

/-- A time map between the two pasts which carries the banks of the one to those of the other. -/
structure TimeMap (D : BeadSequence) (M : Maps D A) (M' : Maps D' A') (K : Set ℕ) (n₀ : ℕ)
    (xs : Side → ℝ) (σ : ℕ → ℕ) (g : ℝ → ℝ) : Prop where
  maps : MapsTo g (Icc 0 (tmeet M n₀ xs)) (Icc 0 (tmeet M' (σ n₀) xs))
  cont : ContinuousOn g (Icc 0 (tmeet M n₀ xs))
  top : g (tmeet M n₀ xs) = tmeet M' (σ n₀) xs
  resp : ∀ τ ∈ Icc 0 (tmeet M n₀ xs), ∀ τ' ∈ Icc 0 (tmeet M n₀ xs),
    A.run τ = A.run τ' → A'.run (g τ) = A'.run (g τ')
  bank : ∀ n ∈ earlySet D K n₀, ∀ s y, (n = n₀ → y ≤ xs s) → M'.u (σ n) s y = g (M.u n s y)

theorem u_atBot (M : Maps D A) (n : ℕ) (s : Side) :
    Tendsto (M.u n s) atBot (𝓝 (M.a n s)) := by
  have h := tendsto_atBot_ciInf (M.umono n s).monotone
    ⟨M.a n s, by rintro _ ⟨x, rfl⟩; exact (u_mem M n s x).1.le⟩
  have e : ⨅ x, M.u n s x = M.a n s := by
    rw [iInf, M.urange]; exact csInf_Ioo (M.lt n s).2.1
  rwa [e] at h

theorem u_atTop (M : Maps D A) (n : ℕ) (s : Side) :
    Tendsto (M.u n s) atTop (𝓝 (M.b n s)) := by
  have h := tendsto_atTop_ciSup (M.umono n s).monotone
    ⟨M.b n s, by rintro _ ⟨x, rfl⟩; exact (u_mem M n s x).2.le⟩
  have e : ⨆ x, M.u n s x = M.b n s := by
    rw [iSup, M.urange]; exact csSup_Ioo (M.lt n s).2.1
  rwa [e] at h

/-- The time map carries a limit of bank times to the limit of the image bank times. -/
theorem end_map (M : Maps D A) (M' : Maps D' A') {n m : ℕ} {s : Side} {l : Filter ℝ} [l.NeBot]
    {T t t' : ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hmem : ∀ᶠ y in l, M.u n s y ∈ Icc 0 T) (heq : ∀ᶠ y in l, M'.u m s y = g (M.u n s y))
    (h : Tendsto (M.u n s) l (𝓝 t)) (h' : Tendsto (M'.u m s) l (𝓝 t')) :
    t ∈ Icc 0 T ∧ g t = t' := by
  have ht : t ∈ Icc 0 T := isClosed_Icc.mem_of_tendsto h hmem
  refine ⟨ht, tendsto_nhds_unique ?_ h'⟩
  have h1 : Tendsto (M.u n s) l (𝓝[Icc 0 T] t) := tendsto_nhdsWithin_iff.2 ⟨h, hmem⟩
  exact Tendsto.congr' (heq.mono fun y hy => hy.symm) ((hg t ht).tendsto.comp h1)

section

variable {M : Maps D A} {M' : Maps D' A'}

/-- The boundary value of the bead `n` at `q`, and that of the matched bead, at matched times. -/
theorem bdry_match (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs)
    (T : TimeMap D M M' K n₀ xs σ g) {n : ℕ} (hn : n ∈ earlySet D K n₀) {q : Sph}
    (hq : q ∈ closure half) (hqh : q ∉ half)
    (hsmall : n = n₀ → ∃ w : ℂ, q = pt w ∧ w.im = 0 ∧ ‖w‖ ≤ 1)
    (p : Sph) (hp : n = n₀ → p = stretchS xs q) (hp' : n ≠ n₀ → p = q) :
    ∃ τ ∈ Icc 0 (tmeet M n₀ xs), N76_4Rigid.disc (M.F n) p = A.run τ ∧
      N76_4Rigid.disc (M'.F (σ n)) p = A'.run (g τ) := by
  have key : ∀ (s : Side) (x : ℝ), (n = n₀ → x ≤ xs s) →
      ∃ τ ∈ Icc 0 (tmeet M n₀ xs), N76_4Rigid.disc (M.F n) (pt (edge s x)) = A.run τ ∧
        N76_4Rigid.disc (M'.F (σ n)) (pt (edge s x)) = A'.run (g τ) := by
    intro s x hx
    refine ⟨M.u n s x, ⟨(u_mem01 M n s x).1.le, ?_⟩, M.edge n s x, ?_⟩
    · by_cases e : n = n₀
      · subst e
        exact ((M.umono n s).monotone (hx rfl)).trans (h s).le
      · have h1 := P.later n hn.1 n₀ hn₀
          (lt_of_le_of_ne hn.2 fun e' => e (P.inj hn.1 hn₀ e')) s x (xs s)
        rw [h s] at h1
        exact h1.le
    · rw [M'.edge, T.bank n hn s x hx]
  have hlow : ∀ s : Side, ∀ᶠ y in atBot, M.u n s y ∈ Icc 0 (tmeet M n₀ xs) ∧
      M'.u (σ n) s y = g (M.u n s y) := by
    intro s
    filter_upwards [eventually_le_atBot (xs s)] with y hy
    refine ⟨⟨(u_mem01 M n s y).1.le, ?_⟩, T.bank n hn s y fun _ => hy⟩
    by_cases e : n = n₀
    · subst e
      exact ((M.umono n s).monotone hy).trans (h s).le
    · have h1 := P.later n hn.1 n₀ hn₀
        (lt_of_le_of_ne hn.2 fun e' => e (P.inj hn.1 hn₀ e')) s y (xs s)
      rw [h s] at h1
      exact h1.le
  have zero : ∃ τ ∈ Icc 0 (tmeet M n₀ xs), N76_4Rigid.disc (M.F n) (pt 0) = A.run τ ∧
      N76_4Rigid.disc (M'.F (σ n)) (pt 0) = A'.run (g τ) := by
    obtain ⟨h1, h2⟩ := end_map M M' T.cont ((hlow .right).mono fun _ h => h.1)
      ((hlow .right).mono fun _ h => h.2) (u_atBot M n .right) (u_atBot M' (σ n) .right)
    exact ⟨_, h1, M.atZero n .right, by rw [M'.atZero (σ n) .right, h2]⟩
  -- the value of `p`
  by_cases e : n = n₀
  · obtain ⟨w, rfl, him, hw1⟩ := hsmall e
    rw [hp e]
    have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
    have hn1 : |w.re| ≤ 1 := by rwa [hwr, Complex.norm_real, Real.norm_eq_abs] at hw1
    rcases lt_trichotomy w.re 0 with hr | hr | hr
    · have hr1 : -w.re ≤ 1 := by rwa [abs_of_neg hr] at hn1
      have hang : angle (w.re : ℂ) = π := by
        rw [angle, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr,
          div_neg, div_self hr.ne, Real.arccos_neg_one]
      have es : stretch xs (w.re : ℂ) = (edge .left (Real.log (-w.re) + xs .left) : ℝ) := by
        have : edge .left (Real.log (-w.re) + xs .left) = Real.exp (xs .left) * w.re := by
          simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
          rw [if_pos trivial, Real.exp_add, Real.exp_log (by linarith)]
          ring
        have el : line xs π = xs .left := by
          unfold line; rw [div_self Real.pi_ne_zero]; ring
        rw [this, stretch, hang, el, Complex.ofReal_mul]
      rw [hwr, stretchS_pt, es]
      exact key .left _ fun _ => by
        linarith [Real.log_nonpos (by linarith : 0 ≤ -w.re) hr1]
    · have ew : w = 0 := by rw [hwr, hr, Complex.ofReal_zero]
      have es : stretch xs 0 = 0 := by simp [stretch]
      rw [ew, stretchS_pt, es]
      exact zero
    · have hr1 : w.re ≤ 1 := by rwa [abs_of_pos hr] at hn1
      have hang : angle (w.re : ℂ) = 0 := by
        rw [angle, Complex.ofReal_re, Complex.norm_of_nonneg hr.le, div_self hr.ne',
          Real.arccos_one]
      have es : stretch xs (w.re : ℂ) = (edge .right (Real.log w.re + xs .right) : ℝ) := by
        have : edge .right (Real.log w.re + xs .right) = Real.exp (xs .right) * w.re := by
          simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
          rw [if_neg (by decide), Real.exp_add, Real.exp_log hr, mul_comm]
        rw [this, stretch, hang]
        simp [line]
      rw [hwr, stretchS_pt, es]
      exact key .right _ fun _ => by linarith [Real.log_nonpos hr.le hr1]
  rw [hp' e]
  rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
  · have hlt := lt_of_le_of_ne hn.2 fun e' => e (P.inj hn.1 hn₀ e')
    have hup : ∀ᶠ y in atTop, M.u n .right y ∈ Icc 0 (tmeet M n₀ xs) ∧
        M'.u (σ n) .right y = g (M.u n .right y) := by
      refine Eventually.of_forall fun y => ⟨⟨(u_mem01 M n _ y).1.le, ?_⟩,
        T.bank n hn .right y fun e' => absurd e' e⟩
      have h1 := P.later n hn.1 n₀ hn₀ hlt .right y (xs .right)
      rw [h .right] at h1
      exact h1.le
    obtain ⟨h1, h2⟩ := end_map M M' T.cont (hup.mono fun _ h => h.1) (hup.mono fun _ h => h.2)
      (u_atTop M n .right) (u_atTop M' (σ n) .right)
    exact ⟨_, h1, M.atPole n, by rw [M'.atPole (σ n), h2]⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have ex : edge .left (Real.log (-x)) = x := by
      unfold N76_4Rigid.edge N76_4Rigid.sgn
      rw [if_pos rfl, Real.exp_log (neg_pos.2 hx), neg_neg]
    rw [← ex]
    exact key .left _ fun e' => absurd e' e
  · exact_mod_cast zero
  · have ex : edge .right (Real.log x) = x := by
      unfold N76_4Rigid.edge N76_4Rigid.sgn
      rw [if_neg (by decide), Real.exp_log hx]
    rw [← ex]
    exact key .right _ fun e' => absurd e' e

/-- The loop strictly between its ends lies in the open disc of the cut bead. -/
theorem loopPt_mem (M : Maps D A) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    loopPt M n₀ xs θ ∈ (D n₀).2.openDisk ∧
      stretchS xs (pt (Complex.exp (θ * Complex.I))) ∈ half := by
  have hin : stretchS xs (pt (Complex.exp (θ * Complex.I))) ∈ half := by
    rw [stretchS_pt, pt_mem_half]
    refine stretch_im_pos ?_
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  refine ⟨?_, hin⟩
  rw [loopPt, clamp_eq (Ioo_subset_Icc_self hθ), ← M.image]
  exact mem_image_of_mem _ hin

theorem loopPt_inj (M : Maps D A) {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 π) (hθ' : θ' ∈ Ioo 0 π)
    (e : loopPt M n₀ xs θ = loopPt M n₀ xs θ') : θ = θ' := by
  have h1 := (loopPt_mem (n₀ := n₀) (xs := xs) M hθ).2
  have h2 := (loopPt_mem (n₀ := n₀) (xs := xs) M hθ').2
  rw [loopPt, loopPt, clamp_eq (Ioo_subset_Icc_self hθ), clamp_eq (Ioo_subset_Icc_self hθ')] at e
  have e' := stretch_injective (pt_injective (M.inj n₀ h1 h2 e))
  have := congrArg angle e'
  rwa [angle_exp (Ioo_subset_Icc_self hθ), angle_exp (Ioo_subset_Icc_self hθ')] at this

/-- The seam time of the parameter `u` of the curve, away from the inside of the loop. -/
def seamTime (M : Maps D A) (n₀ : ℕ) (xs : Side → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then tmeet M n₀ xs else tmeet M n₀ xs * (2 - 2 * u)

def paramMap (M : Maps D A) (M' : Maps D' A') (n₀ n₀' : ℕ) (xs : Side → ℝ) (g : ℝ → ℝ)
    (u : unitInterval) : ℝ :=
  if (u:ℝ) ≤ 1 / 2 then u
  else 1 - g (tmeet M n₀ xs * (2 - 2 * (u:ℝ))) / (2 * tmeet M' n₀' xs)

theorem seamTime_mem (M : Maps D A) (u : unitInterval) :
    seamTime M n₀ xs u ∈ Icc 0 (tmeet M n₀ xs) := by
  have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
  unfold seamTime
  split_ifs with h
  · exact right_mem_Icc.2 ht.1.le
  · have h1 : 0 ≤ 2 - 2 * (u:ℝ) := by linarith [u.2.2]
    have h2 : 2 - 2 * (u:ℝ) ≤ 1 := by linarith [not_le.1 h]
    exact ⟨mul_nonneg ht.1.le h1, mul_le_of_le_one_right ht.1.le h2⟩

theorem param_cases (M : Maps D A) (h : Meets M n₀ xs) (u : unitInterval) :
    ((u:ℝ) ∈ Ioo 0 (1/2) ∧ pastCurve M n₀ xs u = loopPt M n₀ xs (2 * π * u)) ∨
      ((u:ℝ) ∉ Ioo 0 (1/2) ∧ pastCurve M n₀ xs u = A.run (seamTime M n₀ xs u)) := by
  by_cases hu : (u:ℝ) ∈ Ioo 0 (1/2)
  · exact Or.inl ⟨hu, by rw [pastCurve, if_pos hu.2.le]⟩
  refine Or.inr ⟨hu, ?_⟩
  unfold seamTime pastCurve
  split_ifs with h2
  · rcases u.2.1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, loopPt_zero M h]
    · have e : (u:ℝ) = 1 / 2 := le_antisymm h2 (not_lt.1 fun c => hu ⟨h0, c⟩)
      rw [e, show 2 * π * (1 / 2) = π by ring, loopPt_pi]
  · rfl

/-- **The two pasts of an overlap loop glue.** -/
theorem past_glue (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs)
    (P' : PastData D' M' K') (hn₀' : σ n₀ ∈ K') (h' : Meets M' (σ n₀) xs)
    (hσ : BijOn σ (earlySet D K n₀) (earlySet D' K' (σ n₀)))
    (T : TimeMap D M M' K n₀ xs σ g) :
    ∃ Φ : Sph → Sph,
      ContinuousOn Φ (body (pastCurve M n₀ xs) (earlySet D K n₀) (famH' n₀) (famG M n₀ xs)) ∧
      (∀ n ∈ earlySet D K n₀, n ≠ n₀ → ∀ q ∈ closure half,
        Φ (N76_4Rigid.disc (M.F n) q) = N76_4Rigid.disc (M'.F (σ n)) q) ∧
      (∀ q ∈ cutH', Φ (N76_4Rigid.disc (M.F n₀) (stretchS xs q)) =
        N76_4Rigid.disc (M'.F (σ n₀)) (stretchS xs q)) ∧
      (∀ θ ∈ Icc 0 π, Φ (loopPt M n₀ xs θ) = loopPt M' (σ n₀) xs θ) ∧
      ∀ τ ∈ Icc 0 (tmeet M n₀ xs), Φ (A.run τ) = A'.run (g τ) := by
  set n₁ := σ n₀ with hn₁
  have hbase : n₀ ∈ earlySet D K n₀ := ⟨hn₀, le_rfl⟩
  have heq : ∀ n ∈ earlySet D K n₀, (σ n = n₁ ↔ n = n₀) := fun n hn =>
    ⟨fun e => hσ.injOn hn hbase e, fun e => by rw [e]⟩
  have Q := past_discs M P hn₀ h
  have Q' : Discs (pastCurve M' n₁ xs) (earlySet D K n₀) (famH' n₀) (famI' n₀)
      (fun n => famG M' n₁ xs (σ n)) := by
    refine (past_discs M' P' hn₀' h').reindex hσ (fun n hn => ?_) (fun n hn => ?_) fun n _ => rfl
    · unfold famH'; exact if_congr (heq n hn).symm rfl rfl
    · unfold famI'; exact if_congr (heq n hn).symm rfl rfl
  have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
  have ht' := (tmeet_mem (n₀ := n₁) (xs := xs) M')
  have htop : g (tmeet M n₀ xs) = tmeet M' n₁ xs := T.top
  have hmaps : MapsTo g (Icc 0 (tmeet M n₀ xs)) (Icc 0 (tmeet M' n₁ xs)) := T.maps
  have harg : ∀ u : unitInterval, ¬ (u:ℝ) ≤ 1 / 2 →
      tmeet M n₀ xs * (2 - 2 * (u:ℝ)) ∈ Icc 0 (tmeet M n₀ xs) := fun u hu => by
    have := seamTime_mem (n₀ := n₀) (xs := xs) M u
    rwa [seamTime, if_neg hu] at this
  have hpm : ∀ u : unitInterval, paramMap M M' n₀ n₁ xs g u ∈ unitInterval := by
    intro u
    unfold paramMap
    split_ifs with hu
    · exact u.2
    · have h1 := hmaps (harg u hu)
      have h2 : 0 < 2 * tmeet M' n₁ xs := by linarith [ht'.1]
      have h3 := (div_le_iff₀ h2).2 (show g (tmeet M n₀ xs * (2 - 2 * (u:ℝ))) ≤
        1 * (2 * tmeet M' n₁ xs) by linarith [h1.2, ht'.1])
      exact ⟨by linarith, by linarith [div_nonneg h1.1 h2.le]⟩
  set hh : unitInterval → unitInterval := fun u => ⟨_, hpm u⟩ with hhh
  have hcont : Continuous hh := by
    refine Continuous.subtype_mk ?_ _
    set ĝ := IccExtend ht.1.le (fun τ : Icc 0 (tmeet M n₀ xs) => g τ) with hĝ
    have hĝc : Continuous ĝ := (continuousOn_iff_continuous_restrict.1 T.cont).Icc_extend'
    have e : paramMap M M' n₀ n₁ xs g = fun u : unitInterval => if (u:ℝ) ≤ 1 / 2 then (u:ℝ)
        else 1 - ĝ (tmeet M n₀ xs * (2 - 2 * (u:ℝ))) / (2 * tmeet M' n₁ xs) := by
      funext u
      unfold paramMap
      split_ifs with hu
      · rfl
      · rw [hĝ, IccExtend_of_mem ht.1.le _ (harg u hu)]
    rw [e]
    refine Continuous.if_le continuous_subtype_val ?_ continuous_subtype_val continuous_const
      fun u hu => ?_
    · exact continuous_const.sub ((hĝc.comp (by fun_prop)).div_const _)
    · have e1 : tmeet M n₀ xs * (2 - 2 * (u:ℝ)) = tmeet M n₀ xs := by rw [hu]; ring
      rw [e1, hĝ, IccExtend_of_mem ht.1.le _ (right_mem_Icc.2 ht.1.le)]
      dsimp only
      rw [htop, hu]
      field_simp [ht'.1.ne']
      ring
  -- the image of a parameter
  have himg : ∀ u : unitInterval, (u:ℝ) ∉ Ioo 0 (1/2) →
      pastCurve M' n₁ xs (hh u) = A'.run (g (seamTime M n₀ xs u)) := by
    intro u hu
    have hv : ((hh u : unitInterval) : ℝ) = paramMap M M' n₀ n₁ xs g u := rfl
    by_cases h2 : (u:ℝ) ≤ 1 / 2
    · have e : ((hh u : unitInterval) : ℝ) = u := by rw [hv, paramMap, if_pos h2]
      have ehu : hh u = u := Subtype.ext e
      rw [ehu, seamTime, if_pos h2, htop]
      rcases param_cases M' h' u with ⟨hc, -⟩ | ⟨-, hc⟩
      · exact absurd hc hu
      · rw [hc, seamTime, if_pos h2]
    · have h1 := hmaps (harg u h2)
      have h3 : 0 < 2 * tmeet M' n₁ xs := by linarith [ht'.1]
      have e : ((hh u : unitInterval) : ℝ) =
          1 - g (tmeet M n₀ xs * (2 - 2 * (u:ℝ))) / (2 * tmeet M' n₁ xs) := by
        rw [hv, paramMap, if_neg h2]
      have h4 := (div_le_iff₀ h3).2 (show g (tmeet M n₀ xs * (2 - 2 * (u:ℝ))) ≤
        (1/2) * (2 * tmeet M' n₁ xs) by linarith [h1.2])
      rw [pastCurve_run M' (show 1 / 2 ≤ ((hh u : unitInterval) : ℝ) by rw [e]; linarith),
        seamTime, if_neg h2, e]
      congr 1
      field_simp [ht'.1.ne']
      ring
  have hin : ∀ u : unitInterval, (u:ℝ) ∈ Ioo 0 (1/2) →
      2 * π * (u:ℝ) ∈ Ioo 0 π := fun u hu => by
    have := Real.pi_pos
    exact ⟨mul_pos (by positivity) hu.1, by nlinarith [hu.2]⟩
  have himg' : ∀ u : unitInterval, (u:ℝ) ∈ Ioo 0 (1/2) →
      pastCurve M' n₁ xs (hh u) = loopPt M' n₁ xs (2 * π * u) := by
    intro u hu
    have ehu : hh u = u := Subtype.ext (show paramMap M M' n₀ n₁ xs g u = u by
      rw [paramMap, if_pos hu.2.le])
    rw [ehu, pastCurve, if_pos hu.2.le]
  have hnot : ∀ u : unitInterval, (u:ℝ) ∈ Ioo 0 (1/2) → ∀ τ ∈ Icc (0:ℝ) 1,
      pastCurve M n₀ xs u ≠ A.run τ := by
    intro u hu τ hτ e
    have h1 : pastCurve M n₀ xs u = loopPt M n₀ xs (2 * π * u) := by
      rw [pastCurve, if_pos hu.2.le]
    refine openDisk_sub M n₀ (loopPt_mem (n₀ := n₀) (xs := xs) M (hin u hu)).1 ?_
    rw [← h1, e]
    exact ⟨τ, hτ, rfl⟩
  have h01 : ∀ τ ∈ Icc 0 (tmeet M n₀ xs), τ ∈ Icc (0:ℝ) 1 := fun τ hτ =>
    ⟨hτ.1, hτ.2.trans ht.2.le⟩
  have hA : ∀ s t, pastCurve M n₀ xs s = pastCurve M n₀ xs t →
      pastCurve M' n₁ xs (hh s) = pastCurve M' n₁ xs (hh t) := by
    intro s t e
    rcases param_cases M h s with ⟨hs, es⟩ | ⟨hs, es⟩ <;>
      rcases param_cases M h t with ⟨ht2, et⟩ | ⟨ht2, et⟩
    · rw [es, et] at e
      have := loopPt_inj M (hin s hs) (hin t ht2) e
      have est : s = t := Subtype.ext (mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) this)
      rw [est]
    · exact absurd (e.trans et) (hnot s hs _ (h01 _ (seamTime_mem M t)))
    · exact absurd (e.symm.trans es) (hnot t ht2 _ (h01 _ (seamTime_mem M s)))
    · rw [es, et] at e
      rw [himg s hs, himg t ht2]
      exact T.resp _ (seamTime_mem M s) _ (seamTime_mem M t) e
  -- a value on the seam
  have onSeam : ∀ u : unitInterval, ∀ τ ∈ Icc 0 (tmeet M n₀ xs), A.run τ = pastCurve M n₀ xs u →
      A'.run (g τ) = pastCurve M' n₁ xs (hh u) := by
    intro u τ hτ e
    rcases param_cases M h u with ⟨hu, -⟩ | ⟨hu, eu⟩
    · exact absurd e.symm (hnot u hu _ (h01 _ hτ))
    · rw [himg u hu]
      exact T.resp _ hτ _ (seamTime_mem M u) (e.trans eu)
  have hm : ∀ n ∈ earlySet D K n₀, ∀ q ∈ famH' n₀ n, q ∉ famI' n₀ n → ∀ u,
      famG M n₀ xs n q = pastCurve M n₀ xs u →
      famG M' n₁ xs (σ n) q = pastCurve M' n₁ xs (hh u) := by
    intro n hn q hq hqI u e
    have G'eq : famG M' n₁ xs (σ n) q =
        N76_4Rigid.disc (M'.F (σ n)) (if n = n₀ then stretchS xs q else q) := by
      unfold famG
      by_cases c : n = n₀
      · rw [if_pos c, if_pos ((heq n hn).2 c), (heq n hn).2 c]
      · rw [if_neg c, if_neg (mt (heq n hn).1 c)]
    have Geq : famG M n₀ xs n q =
        N76_4Rigid.disc (M.F n) (if n = n₀ then stretchS xs q else q) := by
      unfold famG
      by_cases c : n = n₀
      · rw [if_pos c, if_pos c, c]
      · rw [if_neg c, if_neg c]
    have viaSeam : q ∈ closure half → q ∉ half →
        (n = n₀ → ∃ w : ℂ, q = pt w ∧ w.im = 0 ∧ ‖w‖ ≤ 1) →
        famG M' n₁ xs (σ n) q = pastCurve M' n₁ xs (hh u) := by
      intro c1 c2 c3
      obtain ⟨τ, hτ, v, v'⟩ := bdry_match (M := M) (M' := M') P hn₀ h T hn c1 c2 c3
        (if n = n₀ then stretchS xs q else q) (fun c => if_pos c) (fun c => if_neg c)
      rw [G'eq, v']
      exact onSeam u τ hτ (by rw [← v, ← Geq]; exact e)
    by_cases c : n = n₀
    swap
    · simp only [famH', famI', if_neg c] at hq hqI
      exact viaSeam hq hqI fun c' => absurd c' c
    simp only [famH', famI', if_pos c] at hq hqI
    obtain ⟨w, rfl, hw, hw1⟩ := cutH'_cases hq
    rcases hw.eq_or_lt with him | him
    · refine viaSeam (cutH'_sub_closure hq) (fun c' => ?_) fun _ => ⟨w, rfl, him.symm, hw1⟩
      rw [pt_mem_half, ← him] at c'
      exact lt_irrefl _ c'
    have h1 : ‖w‖ = 1 := by
      refine le_antisymm hw1 ?_
      by_contra hlt
      exact hqI ⟨w, ⟨him, not_le.1 hlt⟩, rfl⟩
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [h1]; exact one_pos)
    have ha : angle w = Complex.arg w := by
      rw [angle, ← Complex.cos_arg hw0,
        Real.arccos_cos (Complex.arg_nonneg_iff.2 him.le) (Complex.arg_le_pi _)]
    have hw' : Complex.exp ((angle w : ℝ) * Complex.I) = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [h1, Complex.ofReal_one, one_mul, ← ha] at this
    have hθ : angle w ∈ Ioo 0 π := by
      have h1' : 0 < angle w := by
        refine lt_of_le_of_ne (Real.arccos_nonneg _) fun c' => ?_
        rw [← hw', ← c'] at him
        simp at him
      refine ⟨h1', lt_of_le_of_ne (Real.arccos_le_pi _) fun c' => ?_⟩
      have c'' : angle w = π := c'
      rw [← hw', c'', Complex.exp_pi_mul_I] at him
      simp at him
    have hloop : ∀ (N : ℕ) {E : BeadSequence} {B : Curve} (L : Maps E B),
        N76_4Rigid.disc (L.F N) (stretchS xs (pt w)) = loopPt L N xs (angle w) := by
      intro N E B L
      rw [loopPt, clamp_eq (Ioo_subset_Icc_self hθ), hw']
    rw [Geq, if_pos c, c, hloop n₀ M] at e
    rcases param_cases M h u with ⟨hu, eu⟩ | ⟨-, eu⟩
    swap
    · rw [eu] at e
      exact absurd (e ▸ ⟨_, h01 _ (seamTime_mem M u), rfl⟩ :
        loopPt M n₀ xs (angle w) ∈ A.trace) fun c' =>
          openDisk_sub M n₀ (loopPt_mem M hθ).1 c'
    rw [eu] at e
    have eθ := loopPt_inj M hθ (hin u hu) e
    rw [G'eq, if_pos c, (heq n hn).2 c, hloop n₁ M', himg' u hu, eθ]
  obtain ⟨Φ, hΦ, hΦα, hΦG⟩ := glueOn Q Q' hcont hA hm
  have hseam : ∀ τ ∈ Icc 0 (tmeet M n₀ xs), Φ (A.run τ) = A'.run (g τ) := by
    intro τ hτ
    obtain ⟨u, hu⟩ := run_mem_range (n₀ := n₀) (xs := xs) M hτ
    rw [← hu, hΦα u]
    exact (onSeam u τ hτ hu.symm).symm
  refine ⟨Φ, hΦ, fun n hn hne q hq => ?_, fun q hq => ?_, fun θ hθ => ?_, hseam⟩
  · have := hΦG n hn q (by unfold famH'; rwa [if_neg hne])
    unfold famG at this
    rwa [if_neg hne, if_neg (mt (heq n hn).1 hne)] at this
  · have := hΦG n₀ hbase q (by unfold famH'; rwa [if_pos rfl])
    unfold famG at this
    rwa [if_pos rfl, if_pos ((heq n₀ hbase).2 rfl)] at this
  · have := hΦG n₀ hbase (pt (Complex.exp (θ * Complex.I))) (by
      unfold famH'
      rw [if_pos rfl]
      exact ⟨pt_closure_half (by
          rw [Complex.exp_ofReal_mul_I_im]
          exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2),
        _, (Complex.norm_exp_ofReal_mul_I θ).le, rfl⟩)
    unfold famG at this
    rw [if_pos rfl, if_pos ((heq n₀ hbase).2 rfl)] at this
    rw [loopPt, loopPt, clamp_eq hθ]
    exact this

end

end IGBlueprint.Lib.N76_5Tail.Init
