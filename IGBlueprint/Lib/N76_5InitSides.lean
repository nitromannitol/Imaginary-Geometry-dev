import IGBlueprint.Lib.N76_5InitGlue

/-! The two sides of an overlap loop: the past and the future cover the sphere and meet only in the
loop, so the component of the initial tip off the loop is the past without the loop. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N76_4Rigid (edge sgn bdry_cases pt_closure_half pole_closure_half)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

variable {D : BeadSequence} {A : Curve} {K : Set ℕ} {n₀ : ℕ} {xs : Side → ℝ}

/-- The beads of `K` from `n₀` on. -/
def lateK (D : BeadSequence) (K : Set ℕ) (n₀ : ℕ) : Set ℕ := {n | n ∈ K ∧ (D n₀).1 ≤ (D n).1}

theorem future_discs' (M : Maps D A) (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs) :
    Discs (futureCurve M n₀ xs) (lateK D K n₀) (famH n₀) (famI n₀) (famG M n₀ xs) := by
  have hopen : ∀ n, famG M n₀ xs n '' famI n₀ n ⊆ (D n).2.openDisk := famI_image M
  have late : ∀ n ∈ lateK D K n₀, n ≠ n₀ → (D n₀).1 < (D n).1 := fun n hn e =>
    lt_of_le_of_ne hn.2 fun e' => e (P.inj hn.1 hn₀ e'.symm)
  have after : ∀ n ∈ lateK D K n₀, n ≠ n₀ → ∀ s, tmeet M n₀ xs < M.a n s := by
    intro n hn e s
    have h1 := (u_mem M n₀ s (xs s)).2
    rw [h s] at h1
    exact h1.trans_le (b_le_a M P hn₀ hn.1 (late n hn e) s)
  have cont : Continuous (futureCurve M n₀ xs) := by
    refine Continuous.if_le ((continuous_loopPt M).comp (by fun_prop))
      ((N17_2Window.continuous_run A).comp (by fun_prop)) continuous_subtype_val continuous_const
      fun s hs => ?_
    rw [hs, show 2 * π * (1 / 2) = π by ring, loopPt_pi,
      show tmeet M n₀ xs + (2 * (1 / 2) - 1) * (1 - tmeet M n₀ xs) = tmeet M n₀ xs by ring]
  have runR : ∀ τ ∈ Icc (tmeet M n₀ xs) 1, A.run τ ∈ range (futureCurve M n₀ xs) := by
    intro τ hτ
    have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
    have h1 : 0 < 1 - tmeet M n₀ xs := by linarith [ht.2]
    set r := (τ - tmeet M n₀ xs) / (1 - tmeet M n₀ xs) with hr
    have hr0 : 0 ≤ r := div_nonneg (by linarith [hτ.1]) h1.le
    have hr1 : r ≤ 1 := (div_le_one h1).2 (by linarith [hτ.2])
    have e : tmeet M n₀ xs + r * (1 - tmeet M n₀ xs) = τ := by
      rw [hr, div_mul_cancel₀ _ h1.ne']; ring
    refine ⟨⟨(1 + r) / 2, by linarith, by linarith⟩, ?_⟩
    unfold futureCurve
    dsimp only
    by_cases hc : (1 + r) / 2 ≤ 1 / 2
    · have h0 : r = 0 := le_antisymm (by linarith) hr0
      rw [if_pos hc, h0, show 2 * π * ((1 + 0) / 2) = π by ring, loopPt_pi]
      rw [h0, zero_mul, add_zero] at e
      rw [e]
    · rw [if_neg hc, show 2 * ((1 + r) / 2) - 1 = r by ring, e]
  refine ⟨cont, fun n _ => ?_, fun n _ => ?_, fun n _ => ?_,
    fun n _ => ?_, fun n hn q hq hqI => ?_, fun n hn q hq => ?_, fun n _ => famI_open M n,
    fun n hn k hk hne => ?_, fun ε hε => ?_⟩
  · unfold famH; split
    · exact cutH_compact
    · exact isClosed_closure.isCompact
  · unfold famH famI; split
    · exact cutI_sub
    · exact subset_closure
  · unfold famG famH; split
    · exact (M.cont _).comp continuousOn_stretchS fun q hq => stretchS_closure hq
    · exact M.cont _
  · unfold famG famI; split
    · intro q hq q' hq' e
      have e' := M.inj _ (stretchS_half hq) (stretchS_half hq') e
      obtain ⟨w, -, rfl⟩ := hq
      obtain ⟨w', -, rfl⟩ := hq'
      rw [stretch_injective (pt_injective e')]
    · exact M.inj _
  · by_cases e : n = n₀
    · subst e
      simp only [famH, famI, famG, if_true] at hq hqI ⊢
      have hmono : ∀ s y, xs s ≤ y → tmeet M n xs ≤ M.u n s y ∧ M.u n s y ≤ 1 := fun s y hy =>
        ⟨(h s).symm.le.trans ((M.umono n s).monotone hy), (u_mem01 M n s y).2.le⟩
      rcases cutH_cases hq with rfl | ⟨w, rfl, hw, hw1⟩
      · rw [stretchS_pole, M.atPole]
        refine runR _ ⟨?_, (M.lt n .right).2.2.le⟩
        have := (u_mem M n .right (xs .right)).2
        rw [h .right] at this
        exact this.le
      rcases hw.eq_or_lt with him | him
      · have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [← him])
        have hn1 : 1 ≤ |w.re| := by rwa [hwr, Complex.norm_real, Real.norm_eq_abs] at hw1
        rcases le_or_gt 0 w.re with hr | hr
        · have hr1 : 1 ≤ w.re := by rwa [abs_of_nonneg hr] at hn1
          have hang : angle (w.re : ℂ) = 0 := by
            rw [angle, Complex.ofReal_re, Complex.norm_of_nonneg hr,
              div_self (by linarith : w.re ≠ 0), Real.arccos_one]
          have es : stretch xs (w.re : ℂ) = (edge .right (Real.log w.re + xs .right) : ℝ) := by
            have : edge .right (Real.log w.re + xs .right) = Real.exp (xs .right) * w.re := by
              simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
              rw [if_neg (by decide), Real.exp_add, Real.exp_log (by linarith), mul_comm]
            rw [this, stretch, hang]
            simp [line]
          have hy : xs .right ≤ Real.log w.re + xs .right := by linarith [Real.log_nonneg hr1]
          rw [hwr, stretchS_pt, es, M.edge]
          exact runR _ (hmono .right _ hy)
        · have hr1 : 1 ≤ -w.re := by rwa [abs_of_neg hr] at hn1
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
          have hy : xs .left ≤ Real.log (-w.re) + xs .left := by linarith [Real.log_nonneg hr1]
          rw [hwr, stretchS_pt, es, M.edge]
          exact runR _ (hmono .left _ hy)
      · have h1 : ‖w‖ = 1 := by
          refine le_antisymm ?_ hw1
          by_contra hlt
          exact hqI ⟨w, ⟨him, not_le.1 hlt⟩, rfl⟩
        have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [h1]; exact one_pos)
        have ha : angle w = Complex.arg w := by
          rw [angle, ← Complex.cos_arg hw0,
            Real.arccos_cos (Complex.arg_nonneg_iff.2 him.le) (Complex.arg_le_pi _)]
        have hmem : angle w ∈ Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hw' : Complex.exp ((angle w : ℝ) * Complex.I) = w := by
          have := Complex.norm_mul_exp_arg_mul_I w
          rwa [h1, Complex.ofReal_one, one_mul, ← ha] at this
        have : N76_4Rigid.disc (M.F n) (stretchS xs (pt w)) = loopPt M n xs (angle w) := by
          rw [loopPt, clamp_eq hmem, hw']
        rw [this]
        have h2 : (0:ℝ) < 2 * π := by positivity
        have h3 : angle w / (2 * π) ≤ 1 / 2 := by
          rw [div_le_iff₀ h2]; linarith [hmem.2]
        refine ⟨⟨angle w / (2 * π), div_nonneg hmem.1 h2.le, h3.trans (by norm_num)⟩, ?_⟩
        unfold futureCurve
        rw [if_pos (by exact h3)]
        dsimp only
        rw [mul_div_cancel₀ _ h2.ne']
    · simp only [famH, famI, famG, if_neg e] at hq hqI ⊢
      obtain ⟨s, τ, hτ, et⟩ := bdry_time M n hq hqI
      rw [et]
      refine runR _ ⟨?_, hτ.2.trans (M.lt n s).2.2.le⟩
      exact (after n hn e s).le.trans hτ.1
  · rintro ⟨u, hu⟩
    have hp : famG M n₀ xs n q ∈ (D n).2.openDisk := hopen n (mem_image_of_mem _ hq)
    rcases futureCurve_cases M u with ⟨θ, hθ, et⟩ | ht
    swap
    · exact openDisk_sub M n hp (hu ▸ ht)
    have hl : loopPt M n₀ xs θ = famG M n₀ xs n q := et.symm.trans hu
    rw [loopPt, clamp_eq hθ] at hl
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    rcases hsin.eq_or_lt with h0 | h0
    · have : loopPt M n₀ xs θ ∈ A.trace := by
        have h01 : θ = 0 ∨ θ = π := by
          by_contra hc
          rw [not_or] at hc
          exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm hc.1))
            (lt_of_le_of_ne hθ.2 hc.2)).ne h0
        have ht : A.run (tmeet M n₀ xs) ∈ A.trace :=
          ⟨_, ⟨(tmeet_mem M).1.le, (tmeet_mem M).2.le⟩, rfl⟩
        rcases h01 with e | e <;> rw [e]
        · rwa [loopPt_zero M h]
        · rwa [loopPt_pi]
      rw [loopPt, clamp_eq hθ, hl] at this
      exact openDisk_sub M n hp this
    have hin : stretchS xs (pt (Complex.exp (θ * Complex.I))) ∈ half := by
      rw [stretchS_pt, pt_mem_half]
      refine stretch_im_pos ?_
      rwa [Complex.exp_ofReal_mul_I_im]
    have h1 : N76_4Rigid.disc (M.F n₀) (stretchS xs (pt (Complex.exp (θ * Complex.I)))) ∈
        (D n₀).2.openDisk := by
      rw [← M.image]; exact mem_image_of_mem _ hin
    rw [hl] at h1
    have e := P.disj n hn.1 n₀ hn₀ _ hp h1
    subst e
    simp only [famI, if_true] at hq
    simp only [famG, if_true] at hl
    have h2 := M.inj _ hin (stretchS_half hq) hl
    obtain ⟨w, hw, rfl⟩ := hq
    have h3 := stretch_injective (pt_injective h2)
    have h4 := hw.2
    rw [← h3, Complex.norm_exp_ofReal_mul_I] at h4
    exact lt_irrefl _ h4
  · obtain ⟨p, hp1, hp2⟩ := hne
    exact P.disj n hn.1 k hk.1 p (hopen n hp1) (hopen k hp2)
  · refine ((finite_singleton n₀).union (small_beads M P hε)).subset fun n hn => ?_
    by_cases e : n = n₀
    · exact Or.inl e
    obtain ⟨hn, q, hq, q', hq', hd⟩ := hn
    simp only [famH, famI, famG, if_neg e] at hq hq' hd
    exact Or.inr ⟨hn.1, q, hq, q', hq', hd⟩

/-! ### The two sides -/

/-- The overlap loop. -/
def loopSet (M : Maps D A) (n₀ : ℕ) (xs : Side → ℝ) : Set Sph := loopPt M n₀ xs '' Icc 0 π

/-- The past of the loop. -/
def pastBody (D : BeadSequence) (M : Maps D A) (K : Set ℕ) (n₀ : ℕ) (xs : Side → ℝ) : Set Sph :=
  body (pastCurve M n₀ xs) (earlySet D K n₀) (famH' n₀) (famG M n₀ xs)

/-- The future of the loop. -/
def futureBody (D : BeadSequence) (M : Maps D A) (K : Set ℕ) (n₀ : ℕ) (xs : Side → ℝ) : Set Sph :=
  body (futureCurve M n₀ xs) (lateK D K n₀) (famH n₀) (famG M n₀ xs)

/-- The seam does not cross the meeting time: a time before it and a time after it visit the same
point only if both are the meeting time. -/
def Splits (M : Maps D A) (n₀ : ℕ) (xs : Side → ℝ) : Prop :=
  ∀ τ ∈ Icc 0 (tmeet M n₀ xs), ∀ τ' ∈ Icc (tmeet M n₀ xs) 1, A.run τ = A.run τ' → τ = τ'

theorem pastBody_mem (M : Maps D A) (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs)
    {p : Sph}
    (hp : p ∈ pastBody D M K n₀ xs) :
    p ∈ loopSet M n₀ xs ∨ p ∈ A.run '' Icc 0 (tmeet M n₀ xs) ∨
      (∃ n ∈ K, (D n).1 ≤ (D n₀).1 ∧ n ≠ n₀ ∧ p ∈ N76_4Rigid.disc (M.F n) '' half) ∨
      (∃ q ∈ cutI', p = N76_4Rigid.disc (M.F n₀) (stretchS xs q)) := by
  have seam : ∀ s, pastCurve M n₀ xs s ∈ loopSet M n₀ xs ∨
      pastCurve M n₀ xs s ∈ A.run '' Icc 0 (tmeet M n₀ xs) := by
    intro s
    rcases param_cases M h s with ⟨hs, e⟩ | ⟨-, e⟩
    · have := Real.pi_pos
      exact Or.inl (e ▸ mem_image_of_mem _
        ⟨(mul_pos (by positivity) hs.1).le, by nlinarith [hs.2]⟩)
    · exact Or.inr (e ▸ mem_image_of_mem _ (seamTime_mem M s))
  rcases hp with ⟨s, rfl⟩ | hp
  · rcases seam s with h1 | h1
    exacts [Or.inl h1, Or.inr (Or.inl h1)]
  obtain ⟨n, hn, q, hq, rfl⟩ := mem_iUnion₂.1 hp
  by_cases hqI : q ∈ famI' n₀ n
  · by_cases e : n = n₀
    · subst e
      simp only [famI', if_true] at hqI
      exact Or.inr (Or.inr (Or.inr ⟨q, hqI, by simp [famG]⟩))
    · simp only [famI', if_neg e] at hqI
      exact Or.inr (Or.inr (Or.inl ⟨n, hn.1, hn.2, e, q, hqI, by simp [famG, if_neg e]⟩))
  · have hG : famG M n₀ xs n q ∈ range (pastCurve M n₀ xs) :=
      (past_discs M P hn₀ h).bdry n hn q hq hqI
    obtain ⟨s, hs⟩ := hG
    rw [← hs]
    rcases seam s with h1 | h1
    exacts [Or.inl h1, Or.inr (Or.inl h1)]

theorem futureBody_mem (M : Maps D A) (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs)
    {p : Sph} (hp : p ∈ futureBody D M K n₀ xs) :
    p ∈ loopSet M n₀ xs ∨ p ∈ A.run '' Icc (tmeet M n₀ xs) 1 ∨
      (∃ n ∈ K, (D n₀).1 ≤ (D n).1 ∧ n ≠ n₀ ∧ p ∈ N76_4Rigid.disc (M.F n) '' half) ∨
      (∃ q ∈ cutI, p = N76_4Rigid.disc (M.F n₀) (stretchS xs q)) := by
  have seam : ∀ s, futureCurve M n₀ xs s ∈ loopSet M n₀ xs ∨
      futureCurve M n₀ xs s ∈ A.run '' Icc (tmeet M n₀ xs) 1 := by
    intro s
    unfold futureCurve
    split_ifs with hs
    · refine Or.inl (mem_image_of_mem _ ⟨mul_nonneg (by positivity) s.2.1, ?_⟩)
      have := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 2 * π by positivity)
      linarith
    · refine Or.inr (mem_image_of_mem _ ?_)
      have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
      have h1 : 0 ≤ 2 * (s:ℝ) - 1 := by linarith [not_le.1 hs]
      have h2 : 2 * (s:ℝ) - 1 ≤ 1 := by linarith [s.2.2]
      have h3 : 0 ≤ 1 - tmeet M n₀ xs := by linarith [ht.2]
      exact ⟨le_add_of_nonneg_right (mul_nonneg h1 h3),
        by linarith [mul_le_of_le_one_left h3 h2]⟩
  rcases hp with ⟨s, rfl⟩ | hp
  · rcases seam s with h1 | h1
    exacts [Or.inl h1, Or.inr (Or.inl h1)]
  obtain ⟨n, hn, q, hq, rfl⟩ := mem_iUnion₂.1 hp
  by_cases hqI : q ∈ famI n₀ n
  · by_cases e : n = n₀
    · subst e
      simp only [famI, if_true] at hqI
      exact Or.inr (Or.inr (Or.inr ⟨q, hqI, by simp [famG]⟩))
    · simp only [famI, if_neg e] at hqI
      exact Or.inr (Or.inr (Or.inl ⟨n, hn.1, hn.2, e, q, hqI, by simp [famG, if_neg e]⟩))
  · have hG : famG M n₀ xs n q ∈ range (futureCurve M n₀ xs) :=
      (future_discs' M P hn₀ h).bdry n hn q hq hqI
    obtain ⟨s, hs⟩ := hG
    rw [← hs]
    rcases seam s with h1 | h1
    exacts [Or.inl h1, Or.inr (Or.inl h1)]

/-- A point of the loop which lies on the seam is the meeting point. -/
theorem loop_trace (M : Maps D A) (h : Meets M n₀ xs) {p : Sph} (hp : p ∈ loopSet M n₀ xs)
    (ht : p ∈ A.trace) : p = A.run (tmeet M n₀ xs) := by
  obtain ⟨θ, hθ, rfl⟩ := hp
  rcases eq_or_lt_of_le hθ.1 with e | h1
  · rw [← e, loopPt_zero M h]
  rcases eq_or_lt_of_le hθ.2 with e | h2
  · rw [e, loopPt_pi]
  exact absurd ht (openDisk_sub M n₀ (loopPt_mem M ⟨h1, h2⟩).1)

theorem meet_mem_loop (M : Maps D A) : A.run (tmeet M n₀ xs) ∈ loopSet M n₀ xs :=
  ⟨π, ⟨Real.pi_pos.le, le_rfl⟩, loopPt_pi M⟩

/-- The two sides meet only in the loop. -/
theorem sides_inter (M : Maps D A) (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs)
    (hs : Splits M n₀ xs) :
    pastBody D M K n₀ xs ∩ futureBody D M K n₀ xs ⊆ loopSet M n₀ xs := by
  rintro p ⟨hp, hf⟩
  have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
  have dp : ∀ n, p ∈ N76_4Rigid.disc (M.F n) '' half → p ∈ (D n).2.openDisk ∧ p ∉ A.trace := by
    intro n hn
    rw [M.image] at hn
    exact ⟨hn, openDisk_sub M n hn⟩
  have cp : ∀ q : Sph, stretchS xs q ∈ half →
      N76_4Rigid.disc (M.F n₀) (stretchS xs q) ∈ N76_4Rigid.disc (M.F n₀) '' half :=
    fun q hq => mem_image_of_mem _ hq
  have tr1 : p ∈ A.run '' Icc 0 (tmeet M n₀ xs) → p ∈ A.trace := by
    rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, ⟨hτ.1, hτ.2.trans ht.2.le⟩, rfl⟩
  have tr2 : p ∈ A.run '' Icc (tmeet M n₀ xs) 1 → p ∈ A.trace := by
    rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, ⟨ht.1.le.trans hτ.1, hτ.2⟩, rfl⟩
  rcases pastBody_mem M P hn₀ h hp with h1 | h1 | ⟨n, hn, hle, hne, h1⟩ | ⟨q, hq, e1⟩
  · exact h1
  all_goals rcases futureBody_mem M P hn₀ h hf with h2 | h2 | ⟨k, hk, hle', hne', h2⟩ | ⟨q', hq', e2⟩
  all_goals try exact h2
  · obtain ⟨τ, hτ, e⟩ := h1
    obtain ⟨τ', hτ', e'⟩ := h2
    have := hs τ hτ τ' hτ' (e.trans e'.symm)
    have e3 : τ = tmeet M n₀ xs := le_antisymm hτ.2 (this ▸ hτ'.1)
    rw [← e, e3]
    exact meet_mem_loop M
  · exact absurd (tr1 h1) (dp k h2).2
  · exact absurd (tr1 h1) (dp n₀ (e2 ▸ cp q' (stretchS_half hq'))).2
  · exact absurd (tr2 h2) (dp n h1).2
  · have := P.disj n hn k hk p (dp n h1).1 (dp k h2).1
    subst this
    exact absurd (P.inj hn hn₀ (le_antisymm hle hle')) hne
  · have := P.disj n hn n₀ hn₀ p (dp n h1).1 (dp n₀ (e2 ▸ cp q' (stretchS_half hq'))).1
    exact absurd this hne
  · exact absurd (tr2 h2) (dp n₀ (e1 ▸ cp q (stretchS_half' hq))).2
  · have := P.disj k hk n₀ hn₀ p (dp k h2).1 (dp n₀ (e1 ▸ cp q (stretchS_half' hq))).1
    exact absurd this hne'
  · have h3 := M.inj n₀ (stretchS_half' hq) (stretchS_half hq') (e1.symm.trans e2)
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨w', hw', rfl⟩ := hq'
    have h4 := stretch_injective (pt_injective h3)
    have h5 := hw.2
    rw [h4] at h5
    exact absurd h5 (not_lt.2 hw'.2.le)

/-- The two sides cover the sphere. -/
theorem sides_cover (M : Maps D A) (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs)
    (cover : A.traceᶜ ⊆ ⋃ n ∈ K, (D n).2.openDisk) :
    pastBody D M K n₀ xs ∪ futureBody D M K n₀ xs = univ := by
  refine eq_univ_of_forall fun p => ?_
  have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
  by_cases hp : p ∈ A.trace
  · obtain ⟨τ, hτ, rfl⟩ := hp
    rcases le_total τ (tmeet M n₀ xs) with h1 | h1
    · exact Or.inl (Or.inl (run_mem_range M ⟨hτ.1, h1⟩))
    · refine Or.inr (Or.inl ?_)
      have h2 : 0 < 1 - tmeet M n₀ xs := by linarith [ht.2]
      set r := (τ - tmeet M n₀ xs) / (1 - tmeet M n₀ xs) with hr
      have hr0 : 0 ≤ r := div_nonneg (by linarith) h2.le
      have hr1 : r ≤ 1 := (div_le_one h2).2 (by linarith [hτ.2])
      have e : tmeet M n₀ xs + r * (1 - tmeet M n₀ xs) = τ := by
        rw [hr, div_mul_cancel₀ _ h2.ne']; ring
      refine ⟨⟨(1 + r) / 2, by linarith, by linarith⟩, ?_⟩
      unfold futureCurve
      dsimp only
      by_cases hc : (1 + r) / 2 ≤ 1 / 2
      · have h0 : r = 0 := le_antisymm (by linarith) hr0
        rw [if_pos hc, h0, show 2 * π * ((1 + 0) / 2) = π by ring, loopPt_pi]
        rw [h0, zero_mul, add_zero] at e
        rw [e]
      · rw [if_neg hc, show 2 * ((1 + r) / 2) - 1 = r by ring, e]
  obtain ⟨n, hn, hpn⟩ := mem_iUnion₂.1 (cover hp)
  rw [← M.image] at hpn
  obtain ⟨q, hq, rfl⟩ := hpn
  have inP : (D n).1 ≤ (D n₀).1 → n ≠ n₀ →
      N76_4Rigid.disc (M.F n) q ∈ pastBody D M K n₀ xs := fun c e =>
    Or.inr (mem_iUnion₂.2 ⟨n, ⟨hn, c⟩, q, by
      simp only [famH', if_neg e]; exact subset_closure hq, by simp [famG, if_neg e]⟩)
  have inF : (D n₀).1 ≤ (D n).1 → n ≠ n₀ →
      N76_4Rigid.disc (M.F n) q ∈ futureBody D M K n₀ xs := fun c e =>
    Or.inr (mem_iUnion₂.2 ⟨n, ⟨hn, c⟩, q, by
      simp only [famH, if_neg e]; exact subset_closure hq, by simp [famG, if_neg e]⟩)
  by_cases e : n = n₀
  swap
  · rcases le_total (D n).1 (D n₀).1 with c | c
    exacts [Or.inl (inP c e), Or.inr (inF c e)]
  subst e
  obtain ⟨z, hz, rfl⟩ := hq
  have hz0 : 0 < z.im := hz
  set c := (Real.exp (line xs (angle z)))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (Real.exp_pos _)
  have es : stretch xs ((c:ℂ) * z) = z := by
    rw [stretch, angle_smul hc0, hc, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.exp_pos _).ne', Complex.ofReal_one, one_mul]
  have hw : 0 < ((c:ℂ) * z).im := by rw [Complex.im_ofReal_mul]; exact mul_pos hc0 hz0
  have eq : N76_4Rigid.disc (M.F n) (pt z) =
      famG M n xs n (pt ((c:ℂ) * z)) := by
    simp only [famG, if_true]
    rw [stretchS_pt, es]
  change N76_4Rigid.disc (M.F n) (pt z) ∈ _ ∨ N76_4Rigid.disc (M.F n) (pt z) ∈ _
  rcases le_or_gt ‖(c:ℂ) * z‖ 1 with h1 | h1
  · refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨n, ⟨hn, le_rfl⟩, pt ((c:ℂ) * z), ?_, eq.symm⟩))
    simp only [famH', if_true]
    exact ⟨subset_closure (pt_mem_half.2 hw), _, h1, rfl⟩
  · refine Or.inr (Or.inr (mem_iUnion₂.2 ⟨n, ⟨hn, le_rfl⟩, pt ((c:ℂ) * z), ?_, eq.symm⟩))
    simp only [famH, if_true]
    exact cutI_sub ⟨_, ⟨hw, h1⟩, rfl⟩

/-- The past without the loop is connected. -/
theorem past_preconnected (M : Maps D A) (P : PastData D M K) (hn₀ : n₀ ∈ K)
    (h : Meets M n₀ xs) (hs : Splits M n₀ xs) (h0 : A.run 0 ∉ loopSet M n₀ xs) :
    IsPreconnected (pastBody D M K n₀ xs \ loopSet M n₀ xs) := by
  have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
  set S := A.run '' Ico 0 (tmeet M n₀ xs) with hS
  have Sc : IsPreconnected S :=
    isPreconnected_Ico.image _ (N17_2Window.continuous_run A).continuousOn
  have S0 : A.run 0 ∈ S := mem_image_of_mem _ ⟨le_rfl, ht.1⟩
  have SV : S ⊆ pastBody D M K n₀ xs \ loopSet M n₀ xs := by
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨Or.inl (run_mem_range M ⟨hτ.1, hτ.2.le⟩), fun c => ?_⟩
    have e := loop_trace M h c ⟨τ, ⟨hτ.1, hτ.2.le.trans ht.2.le⟩, rfl⟩
    exact hτ.2.ne (hs τ ⟨hτ.1, hτ.2.le⟩ _ ⟨le_rfl, ht.2.le⟩ e)
  have seamS : ∀ τ ∈ Icc 0 (tmeet M n₀ xs), A.run τ ∉ loopSet M n₀ xs → A.run τ ∈ S := by
    intro τ hτ c
    refine mem_image_of_mem _ ⟨hτ.1, lt_of_le_of_ne hτ.2 fun e => c ?_⟩
    rw [e]
    exact meet_mem_loop M
  refine isPreconnected_of_forall (A.run 0) fun p hp => ?_
  have piece : ∀ C : Set Sph, IsPreconnected C → p ∈ C →
      C ⊆ pastBody D M K n₀ xs \ loopSet M n₀ xs → (∃ y ∈ C, y ∈ closure S ∧ y ∈ S) →
      ∃ t ⊆ pastBody D M K n₀ xs \ loopSet M n₀ xs, A.run 0 ∈ t ∧ p ∈ t ∧ IsPreconnected t := by
    rintro C hC hpC hCV ⟨y, hy, -, hyS⟩
    exact ⟨S ∪ C, union_subset SV hCV, Or.inl S0, Or.inr hpC,
      IsPreconnected.union y hyS hy Sc hC⟩
  have Q := past_discs M P hn₀ h
  -- the closed disc of a bead, without the loop
  have disc : ∀ n ∈ earlySet D K n₀, ∀ q ∈ famH' n₀ n, famG M n₀ xs n q = p →
      ∃ t ⊆ pastBody D M K n₀ xs \ loopSet M n₀ xs, A.run 0 ∈ t ∧ p ∈ t ∧ IsPreconnected t := by
    intro n hn q hq e
    have inB : famG M n₀ xs n '' famH' n₀ n ⊆ pastBody D M K n₀ xs := fun y hy =>
      Or.inr (mem_iUnion₂.2 ⟨n, hn, hy⟩)
    by_cases c : n = n₀
    swap
    · have eG : famG M n₀ xs n = N76_4Rigid.disc (M.F n) := by simp [famG, if_neg c]
      have eH : famH' n₀ n = closure half := by simp [famH', if_neg c]
      set C := N76_4Rigid.disc (M.F n) '' closure half \ loopSet M n₀ xs with hC
      have hsub : N76_4Rigid.disc (M.F n) '' half ⊆ C := by
        refine subset_diff.2 ⟨image_mono subset_closure, disjoint_left.2 fun y hy c' => ?_⟩
        rw [M.image] at hy
        obtain ⟨θ, hθ, rfl⟩ := c'
        rcases eq_or_lt_of_le hθ.1 with e0 | h1
        · rw [← e0, loopPt_zero M h] at hy
          exact openDisk_sub M n hy ⟨_, ⟨ht.1.le, ht.2.le⟩, rfl⟩
        rcases eq_or_lt_of_le hθ.2 with e0 | h2
        · rw [e0, loopPt_pi] at hy
          exact openDisk_sub M n hy ⟨_, ⟨ht.1.le, ht.2.le⟩, rfl⟩
        exact c (P.disj n hn.1 n₀ hn₀ _ hy (loopPt_mem M ⟨h1, h2⟩).1)
      have hcl : C ⊆ closure (N76_4Rigid.disc (M.F n) '' half) :=
        diff_subset.trans ((M.cont n).image_closure)
      have hconv : IsPreconnected (N76_4Rigid.disc (M.F n) '' half) := by
        refine IsPreconnected.image ?_ _ ((M.cont n).mono subset_closure)
        exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
      have Cc : IsPreconnected C := hconv.subset_closure hsub hcl
      have a0 : N76_4Rigid.disc (M.F n) (pt 0) = A.run (M.a n .left) := M.atZero n .left
      have alt : M.a n .left < tmeet M n₀ xs := by
        have h1 := b_le_a M P hn.1 hn₀
          (lt_of_le_of_ne hn.2 fun e' => c (P.inj hn.1 hn₀ e')) .left
        have h2 := (u_mem M n₀ .left (xs .left)).1
        exact (M.lt n .left).2.1.trans (h1.trans_lt h2)
      have aS : A.run (M.a n .left) ∈ S := mem_image_of_mem _ ⟨(M.lt n .left).1.le, alt⟩
      have aC : A.run (M.a n .left) ∈ C :=
        ⟨⟨pt 0, pt_closure_half (by simp), a0⟩, (SV aS).2⟩
      refine piece C Cc ?_ (diff_subset_diff_left (by rw [← eG, ← eH]; exact inB))
        ⟨_, aC, subset_closure aS, aS⟩
      exact ⟨⟨q, eH ▸ hq, by rw [← eG]; exact e⟩, hp.2⟩
    · subst c
      have eH : famH' n n = cutH' := by simp [famH']
      have eI : famI' n n = cutI' := by simp [famI']
      by_cases hqI : q ∈ famI' n n
      swap
      · -- a boundary point off the loop lies on the seam
        obtain ⟨s, es⟩ := Q.bdry n hn q hq hqI
        rcases param_cases M h s with ⟨hs', es'⟩ | ⟨-, es'⟩
        · have : p ∈ loopSet M n xs := by
            have := Real.pi_pos
            rw [← e, ← es, es']
            exact mem_image_of_mem _ ⟨(mul_pos (by positivity) hs'.1).le, by nlinarith [hs'.2]⟩
          exact absurd this hp.2
        have hpS : p ∈ S := by
          have h1 : p = A.run (seamTime M n xs s) := by rw [← e, ← es, es']
          rw [h1]
          exact seamS _ (seamTime_mem M s) (h1 ▸ hp.2)
        exact ⟨S, SV, S0, hpS, Sc⟩
      -- the inner part of the cut disc, with its flat side
      set V : Set ℂ := {w | 0 ≤ w.im ∧ ‖w‖ < 1} with hV
      set g : ℂ → Sph := fun w => N76_4Rigid.disc (M.F n) (stretchS xs (pt w)) with hg
      have gc : ContinuousOn g V := by
        refine (M.cont n).comp (continuousOn_stretchS'.comp OnePoint.continuous_coe.continuousOn
          fun w hw => ?_) fun w hw => ?_
        · exact ⟨pt_closure_half hw.1, w, le_of_lt hw.2, rfl⟩
        · exact stretchS_closure' ⟨pt_closure_half hw.1, w, le_of_lt hw.2, rfl⟩
      have Vc : Convex ℝ V := by
        have e1 : V = {w : ℂ | 0 ≤ w.im} ∩ ball 0 1 := by
          ext w; simp [hV]
        rw [e1]
        exact (convex_halfSpace_im_ge 0).inter (convex_ball 0 1)
      have Cc : IsPreconnected (g '' V) := Vc.isPreconnected.image _ gc
      have flat : ∀ w : ℂ, w.im = 0 → ‖w‖ < 1 → g w ∈ S := by
        intro w him hw1
        have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
        have hn1 : |w.re| < 1 := by rwa [hwr, Complex.norm_real, Real.norm_eq_abs] at hw1
        have key : ∀ (s : Side) (x : ℝ), x < xs s → stretch xs w = (edge s x : ℝ) → g w ∈ S := by
          intro s x hx es
          have e1 : g w = A.run (M.u n s x) := by
            simp only [hg]
            rw [stretchS_pt, es, M.edge]
          rw [e1]
          exact mem_image_of_mem _ ⟨(u_mem01 M n s x).1.le, (M.umono n s hx).trans_eq (h s)⟩
        rcases lt_trichotomy w.re 0 with hr | hr | hr
        · have hr1 : -w.re < 1 := by rwa [abs_of_neg hr] at hn1
          have hang : angle (w.re : ℂ) = π := by
            rw [angle, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr,
              div_neg, div_self hr.ne, Real.arccos_neg_one]
          refine key .left (Real.log (-w.re) + xs .left)
            (by linarith [Real.log_neg (by linarith : 0 < -w.re) hr1]) ?_
          have : edge .left (Real.log (-w.re) + xs .left) = Real.exp (xs .left) * w.re := by
            simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
            rw [if_pos trivial, Real.exp_add, Real.exp_log (by linarith)]
            ring
          have el : line xs π = xs .left := by
            unfold line; rw [div_self Real.pi_ne_zero]; ring
          rw [this, hwr]
          simp only [Complex.ofReal_re]
          rw [stretch, hang, el, Complex.ofReal_mul]
        · have ew : w = 0 := by rw [hwr, hr, Complex.ofReal_zero]
          have es : stretch xs 0 = 0 := by simp [stretch]
          have e1 : g w = A.run (M.a n .right) := by
            simp only [hg]
            rw [ew, stretchS_pt, es, M.atZero n .right]
          rw [e1]
          exact mem_image_of_mem _ ⟨(M.lt n .right).1.le,
            (u_mem M n .right (xs .right)).1.trans_eq (h .right)⟩
        · have hr1 : w.re < 1 := by rwa [abs_of_pos hr] at hn1
          have hang : angle (w.re : ℂ) = 0 := by
            rw [angle, Complex.ofReal_re, Complex.norm_of_nonneg hr.le, div_self hr.ne',
              Real.arccos_one]
          refine key .right (Real.log w.re + xs .right)
            (by linarith [Real.log_neg hr hr1]) ?_
          have : edge .right (Real.log w.re + xs .right) = Real.exp (xs .right) * w.re := by
            simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
            rw [if_neg (by decide), Real.exp_add, Real.exp_log hr, mul_comm]
          rw [this, hwr]
          simp only [Complex.ofReal_re]
          rw [stretch, hang]
          simp [line]
      have VV : g '' V ⊆ pastBody D M K n xs \ loopSet M n xs := by
        rintro _ ⟨w, hw, rfl⟩
        rcases hw.1.eq_or_lt with him | him
        · exact SV (flat w him.symm hw.2)
        have mem : (pt w : Sph) ∈ cutH' := ⟨pt_closure_half hw.1, w, le_of_lt hw.2, rfl⟩
        refine ⟨inB ⟨pt w, by rw [eH]; exact mem, by simp [famG, hg]⟩, fun c' => ?_⟩
        have hin : stretchS xs (pt w) ∈ half := stretchS_half' ⟨w, ⟨him, hw.2⟩, rfl⟩
        have hgd : g w ∈ (D n).2.openDisk := by
          rw [← M.image]; exact mem_image_of_mem _ hin
        obtain ⟨θ, hθ, et⟩ := c'
        have hθ' : θ ∈ Ioo 0 π := by
          refine ⟨lt_of_le_of_ne hθ.1 fun c0 => ?_, lt_of_le_of_ne hθ.2 fun c0 => ?_⟩
          · rw [← c0, loopPt_zero M h] at et
            exact openDisk_sub M n hgd (et ▸ ⟨_, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
          · rw [c0, loopPt_pi] at et
            exact openDisk_sub M n hgd (et ▸ ⟨_, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
        rw [loopPt, clamp_eq hθ] at et
        have h3 := M.inj n (loopPt_mem (n₀ := n) (xs := xs) M hθ').2 hin et
        have h4 := stretch_injective (pt_injective h3)
        have h5 := hw.2
        rw [← h4, Complex.norm_exp_ofReal_mul_I] at h5
        exact lt_irrefl _ h5
      have h00 : (0:ℂ).im = 0 ∧ ‖(0:ℂ)‖ < 1 := ⟨rfl, by simp⟩
      refine piece (g '' V) Cc ?_ VV ⟨g 0, mem_image_of_mem _ ⟨le_of_eq h00.1.symm, h00.2⟩,
        subset_closure (flat 0 h00.1 h00.2), flat 0 h00.1 h00.2⟩
      rw [eI] at hqI
      obtain ⟨w, hw, rfl⟩ := hqI
      exact ⟨w, ⟨hw.1.le, hw.2⟩, by rw [← e]; simp [famG, hg]⟩
  rcases hp.1 with ⟨s, es⟩ | hp'
  · rcases param_cases M h s with ⟨hs', es'⟩ | ⟨-, es'⟩
    · have : p ∈ loopSet M n₀ xs := by
        have := Real.pi_pos
        rw [← es, es']
        exact mem_image_of_mem _ ⟨(mul_pos (by positivity) hs'.1).le, by nlinarith [hs'.2]⟩
      exact absurd this hp.2
    have h1 : p = A.run (seamTime M n₀ xs s) := by rw [← es, es']
    have hpS : p ∈ S := by
      rw [h1]
      exact seamS _ (seamTime_mem M s) (h1 ▸ hp.2)
    exact ⟨S, SV, S0, hpS, Sc⟩
  obtain ⟨n, hn, q, hq, e⟩ := mem_iUnion₂.1 hp'
  exact disc n hn q hq e

/-- **The initial side of an overlap loop.** The component of the initial tip off the loop is the
past without the loop. -/
theorem side_component (M : Maps D A) (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs)
    (hs : Splits M n₀ xs) (h0 : A.run 0 ∉ loopSet M n₀ xs)
    (cover : A.traceᶜ ⊆ ⋃ n ∈ K, (D n).2.openDisk) :
    connectedComponentIn (loopSet M n₀ xs)ᶜ (A.run 0) =
      pastBody D M K n₀ xs \ loopSet M n₀ xs := by
  have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
  set L := loopSet M n₀ xs with hL
  set B := pastBody D M K n₀ xs with hB
  set F := futureBody D M K n₀ xs with hF
  have Bc : IsClosed B := (past_discs M P hn₀ h).body_compact.isClosed
  have Fc : IsClosed F := (future_discs' M P hn₀ h).body_compact.isClosed
  have h0B : A.run 0 ∈ B \ L :=
    ⟨Or.inl (run_mem_range M ⟨le_rfl, ht.1.le⟩), h0⟩
  refine Subset.antisymm (fun p hp => ?_)
    ((past_preconnected M P hn₀ h hs h0).subset_connectedComponentIn h0B
      fun p hp => hp.2)
  refine ⟨?_, connectedComponentIn_subset _ _ hp⟩
  have cov := sides_cover M P hn₀ h cover
  have int := sides_inter M P hn₀ h hs
  have h1 : connectedComponentIn Lᶜ (A.run 0) ⊆ Fᶜ := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      Fc.isOpen_compl Bc.isOpen_compl ?_ ?_ ⟨A.run 0, mem_connectedComponentIn h0B.2, fun c => ?_⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      have : x ∈ B ∪ F := by rw [cov]; exact mem_univ x
      rcases this with c | c
      exacts [hx' c, hx c]
    · intro x hx
      by_cases c : x ∈ F
      · exact Or.inr fun c' => connectedComponentIn_subset _ _ hx (int ⟨c', c⟩)
      · exact Or.inl c
    · exact h0B.2 (int ⟨h0B.1, c⟩)
  have : p ∈ B ∪ F := by rw [cov]; exact mem_univ p
  rcases this with c | c
  exacts [c, absurd c (h1 hp)]

end IGBlueprint.Lib.N76_5Tail.Init
