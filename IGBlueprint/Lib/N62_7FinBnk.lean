import IGBlueprint.Lib.N62_7FinWnd

/-!
# Node 62.7: the two lifts of the stem from the seam

`bankStep : BankStep`: the two banks lift to two neighbouring sheets of the cover, and the lifts meet only at the seam.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ}

/-- The coordinate of the point with parameter `θ` on a bank. -/
def yb (p q θ : ℝ) : ℝ := -(θ * (q - p))⁻¹

theorem qm_yb {p q θ : ℝ} (hq : q ≠ p) (hθ : 0 < θ) : qm p (yb p q θ : ℂ) = realPt (p + θ * (q - p)) := by
  have h : θ * (q - p) ≠ 0 := mul_ne_zero hθ.ne' (sub_ne_zero.2 hq)
  unfold yb
  rw [qm_real p (neg_ne_zero.2 (inv_ne_zero h))]
  congr 1; rw [inv_neg, inv_inv]; ring

/-- **The sheet of a bank.** -/
theorem exists_sheet (S : Slit A z x e p) (hT : LogLift z A T) {Λ : ℂ → ℂ} (hc : ContinuousOn Λ Hc)
    (hΛ : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y) {s : Side} {τ : ℝ} {σ : ℝ → ℝ} (h : BankClock A p (e s) τ σ) :
    ∃ m : ℤ, ∀ θ ∈ Ioc (0:ℝ) 1, Λ (yb p (e s) θ : ℂ) = T (σ θ) + m * (2 * π * Complex.I) := by
  have hsub : Ioc (0:ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  refine InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq isPreconnected_Ioc
    (f₁ := fun θ : ℝ => Λ (yb p (e s) θ : ℂ)) (f₂ := fun θ => T (σ θ)) ?_
    (hT.cont.comp (h.cont.mono hsub) fun θ hθ => h.pos S hθ) fun θ hθ => ?_
  · refine hc.comp (Complex.continuous_ofReal.comp_continuousOn ?_) fun θ _ => ofReal_mem_Hc _
    refine ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) fun θ hθ => ?_)
    exact mul_ne_zero hθ.1.ne' (sub_ne_zero.2 (S.corner_ne s))
  · rw [hΛ _ (ofReal_mem_Hc _), hT.exp _ (h.pos S hθ)]
    unfold ph
    rw [qm_yb (S.corner_ne s) hθ.1, h.run θ (hsub hθ)]

theorem bank_start (S : Slit A z x e p) (hT : LogLift z A T) {s : Side} {τ : ℝ} {σ : ℝ → ℝ} (h : BankClock A p (e s) τ σ) :
    A.run τ = A.hydroChart (realPt p) ∧ (A.hydroChart (realPt p) = pt z ↔ τ = 0) := by
  have h1 := h.run 0 ⟨le_rfl, zero_le_one⟩
  rw [zero_mul, add_zero, h.zero] at h1
  refine ⟨h1.symm, fun h2 => ?_, fun h2 => ?_⟩
  · by_contra h3
    exact hT.run_ne ⟨lt_of_le_of_ne h.tau.1 (Ne.symm h3), h.tau.2.le⟩ (h1.symm.trans h2)
  · rw [h1, h2]; exact S.start

/-- At the seam the logarithm of the slit chart tends to the logarithm of the stem on the sheet. -/
theorem sheet_lim (S : Slit A z x e p) (hT : LogLift z A T) {Λ : ℂ → ℂ} {s : Side} {τ : ℝ} {σ : ℝ → ℝ}
    (h : BankClock A p (e s) τ σ) (hτ : τ ≠ 0) {m : ℤ}
    (hm : ∀ θ ∈ Ioc (0:ℝ) 1, Λ (yb p (e s) θ : ℂ) = T (σ θ) + m * (2 * π * Complex.I)) {c : ℂ}
    (hc : Tendsto (fun y : ℝ => Λ y) atTop (𝓝 c) ∧ Tendsto (fun y : ℝ => Λ y) atBot (𝓝 c)) :
    T τ + m * (2 * π * Complex.I) = c := by
  have h1 : Tendsto (fun θ => Λ (yb p (e s) θ : ℂ)) (𝓝[>] 0) (𝓝 (T τ + m * (2 * π * Complex.I))) := by
    have h2 : ContinuousWithinAt (fun θ => T (σ θ)) (Icc 0 1) 0 :=
      (hT.cont (σ 0) (by rw [h.zero]; exact ⟨lt_of_le_of_ne h.tau.1 (Ne.symm hτ), h.tau.2.le⟩)).comp
        (h.cont 0 ⟨le_rfl, zero_le_one⟩) fun θ hθ =>
          ⟨(lt_of_le_of_ne h.tau.1 (Ne.symm hτ)).trans_le (h.maps hθ).1, (h.maps hθ).2⟩
    have h3 : Tendsto (fun θ => T (σ θ)) (𝓝[>] 0) (𝓝 (T (σ 0))) :=
      h2.tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    rw [h.zero] at h3
    refine (h3.add_const _).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ using (hm θ hθ).symm
  have h4 : Tendsto (fun θ : ℝ => θ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have e1 : ∀ θ, yb p (e s) θ = -(e s - p)⁻¹ * θ⁻¹ := fun θ => by unfold yb; rw [mul_inv]; ring
  have h5 : Tendsto (fun θ => Λ (yb p (e s) θ : ℂ)) (𝓝[>] 0) (𝓝 c) := by
    have hs := yc_sign S
    simp only [e1]
    cases s
    · exact hc.1.comp (h4.const_mul_atTop hs.2)
    · exact hc.2.comp (h4.const_mul_atTop_of_neg hs.1)
  exact tendsto_nhds_unique h1 h5

/-- Two values of the stem on one closed bank are equal only at the seam. -/
theorem bank_two (S : Slit A z x e p) {s : Side} {τ : ℝ} {σ : ℝ → ℝ} (h : BankClock A p (e s) τ σ)
    {r r' : ℝ} (hr : r ∈ Icc τ 1) (hr' : r' ∈ Icc τ 1) (hrr : r < r') (he : A.run r = A.run r') : r = τ := by
  obtain ⟨θ, hθ, rfl⟩ := h.surj hr
  obtain ⟨θ', hθ', rfl⟩ := h.surj hr'
  have h1 : θ < θ' := by
    by_contra hn; exact absurd (h.mono hθ' hθ (not_lt.1 hn)) (not_le.2 hrr)
  rcases hθ.1.eq_or_lt with h2 | h2
  · rw [← h2, h.zero]
  · exfalso
    rcases hθ'.2.eq_or_lt with h3 | h3
    · rw [h3, h.one, S.run_one] at he
      have := (S.run_real ⟨h.tau.1.trans hr.1, hr.2⟩ he).1
      rw [this, h3, h.one] at hrr
      exact lt_irrefl _ hrr
    · exact h1.ne (h.eq_of S ⟨h2, h1.trans h3⟩ ⟨h2.trans h1, h3⟩ he)

theorem two_pi_I_inj {a b : ℂ} {m n : ℤ} (h : a = b) (h' : a + m * (2 * π * Complex.I) = b + n * (2 * π * Complex.I)) :
    m = n := by
  rw [h] at h'
  have h1 := mul_right_cancel₀ Complex.two_pi_I_ne_zero (add_left_cancel h')
  exact_mod_cast h1

/-- **The two lifts of the stem from the seam.** -/
theorem bankStep : BankStep := by
  intro A z x e p T S hT
  obtain ⟨Λ, hΛc, hΛ⟩ := exists_log_ph S hT
  choose τ σ hσ using fun s => bank_clock S hT s
  choose m hm using fun s => exists_sheet S hT hΛc hΛ (hσ s)
  -- the two sheets are neighbours
  have hyb : ∀ s, yb p (e s) 1 = yc p e s := fun s => by unfold yb yc; rw [one_mul]
  have h1m : ∀ s, Λ (yc p e s : ℂ) = T 1 + m s * (2 * π * Complex.I) := fun s => by
    have := hm s 1 ⟨one_pos, le_rfl⟩
    rwa [hyb, (hσ s).one] at this
  obtain ⟨n, hn, hw⟩ := wind S hΛc hΛ
  have hmn : m .left = m .right + n := by
    rw [h1m, h1m] at hw
    refine two_pi_I_inj (a := T 1) (b := T 1) rfl ?_
    rw [hw]; push_cast; ring
  have hne : m .left ≠ m .right := by rcases hn with h | h <;> omega
  choose t ht hproj htr hst using fun s => lift_part S hT (m s) (hσ s).tau
  -- the lifts start at the same point
  have hstart : lm T (m .left) (τ .left) = lm T (m .right) (τ .right) := by
    by_cases hz : A.hydroChart (realPt p) = pt z
    · rw [(bank_start S hT (hσ .left)).2.1 hz, (bank_start S hT (hσ .right)).2.1 hz, lm_zero, lm_zero]
    · have h0 : ∀ s, τ s ≠ 0 := fun s h => hz ((bank_start S hT (hσ s)).2.2 h)
      obtain ⟨c, hc⟩ := lim_seam S hz hΛc hΛ
      have h2 := fun s => sheet_lim S hT (hσ s) (h0 s) (hm s) hc
      have h3 : ∀ s, 0 < τ s := fun s => lt_of_le_of_ne (hσ s).tau.1 (Ne.symm (h0 s))
      rw [lm_pos _ (h3 _), lm_pos _ (h3 _), h2, h2]
  refine ⟨fun s => Curve.ofFun (lm T (m s)), t, ?_, fun s => ?_, ?_, ?_⟩
  · show (Curve.ofFun (lm T (m .left))).map (coverShift 1) = _ ∨ (Curve.ofFun (lm T (m .left))).map (coverShift (-1)) = _
    rw [lift_shift S hT, lift_shift S hT]
    rcases hn with h | h
    · right; rw [show m .left + -1 = m .right by omega]
    · left; rw [show m .left + 1 = m .right by omega]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := lift_facts S hT (m s)
    exact ⟨h1, h2, h3, h4, h5, ht s, (hproj s).trans (hσ s).part⟩
  · show ((Curve.ofFun (lm T (m .left))).part (t .left) 1).trace ∩ ((Curve.ofFun (lm T (m .right))).part (t .right) 1).trace =
      {((Curve.ofFun (lm T (m .left))).part (t .left) 1).start}
    rw [htr, htr, hst]
    refine Subset.antisymm ?_ ?_
    · rintro q ⟨⟨r, hr, hq⟩, r', hr', hq'⟩
      have hr0 : r ∈ Icc (0:ℝ) 1 := ⟨(hσ _).tau.1.trans hr.1, hr.2⟩
      have hr0' : r' ∈ Icc (0:ℝ) 1 := ⟨(hσ _).tau.1.trans hr'.1, hr'.2⟩
      have he : A.run r = A.run r' := by
        rw [← lm_cover S hT (m .left) hr0, ← lm_cover S hT (m .right) hr0', hq, hq']
      rw [mem_singleton_iff]
      rcases lt_trichotomy r r' with h | h | h
      · rw [← hq, bank_two S (hσ .left) hr ⟨hr.1.trans h.le, hr'.2⟩ h he]
      · subst h
        rcases hr0.1.eq_or_lt with h0 | h0
        · rw [← hq, show r = τ .left from le_antisymm (h0 ▸ (hσ .left).tau.1) hr.1]
        · exfalso
          rw [← hq'] at hq
          rw [lm_pos _ h0, lm_pos _ h0] at hq
          exact hne (two_pi_I_inj rfl (up_inj hq))
      · rw [← hq', bank_two S (hσ .right) hr' ⟨hr'.1.trans h.le, hr.2⟩ h he.symm, hstart]
    · rintro q hq
      rw [mem_singleton_iff] at hq
      rw [hq]
      exact ⟨⟨_, ⟨le_rfl, (hσ _).tau.2.le⟩, rfl⟩, by rw [hstart]; exact ⟨_, ⟨le_rfl, (hσ _).tau.2.le⟩, rfl⟩⟩
  · show ((Curve.ofFun (lm T (m .left))).part (t .left) 1).start = ((Curve.ofFun (lm T (m .right))).part (t .right) 1).start
    rw [hst, hst, hstart]

end IGBlueprint.Lib.N62_7Fin
