import IGBlueprint.Lib.N11_1RepNearBnd
import IGBlueprint.Lib.N11_1FinCloseB

/-! # Node 11.1, `Near`: the uniform bound and the decay in a long band -/

set_option autoImplicit false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open QuantumZipper (H isOpen_H)

namespace IGBlueprint.Lib.N11_1RepNear

variable {Q : Set ℂ} {β : ℂ → ℝ} {l X C₀ : ℝ}

/-- The point of the circle. -/
def cp (N θ : ℝ) : ℂ := (N : ℂ) * Complex.exp (Complex.I * θ)

theorem cp_norm {N : ℝ} (hN : 0 < N) (θ : ℝ) : ‖cp N θ‖ = N := by
  rw [cp, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hN.le]

theorem cp_sub {N : ℝ} (hN : 0 < N) (θ t : ℝ) : ‖cp N (θ - t) - cp N θ‖ ≤ N * |t| := by
  have e : cp N (θ - t) - cp N θ =
      cp N θ * (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) - 1) := by
    unfold cp
    rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  rw [e, norm_mul, cp_norm hN]
  refine mul_le_mul_of_nonneg_left ?_ hN.le
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -t)
  rwa [Real.norm_eq_abs, abs_neg] at this

theorem cp_zero (N : ℝ) : cp N 0 = N := by simp [cp]

/-- **Steps along a circle.** -/
theorem Zb.steps (h : Zb Q β l X C₀) {Y A N ρ : ℝ} (hY : Y < X) (hA0 : 0 ≤ A) (hN : 0 < N)
    (hA : ∀ z ∈ Q, |lv l z| < Y → |β z| * wg l Y z ≤ A) (hNl : |Real.log N - l| < Y)
    (hρ : ρ = min 1 (Y - |Real.log N - l|)) : ∀ (k : ℕ) (θ : ℝ), cp N θ ∈ Q → 0 ≤ θ →
      θ ≤ k * (ep * ρ / 16) → |β (cp N θ)| ≤ k * C₀ + A / (2 * ρ) := by
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min one_pos (by linarith)
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have hep := ep_pos
  set t := ep * ρ / 16 with ht
  have ht0 : 0 < t := by positivity
  have hreal : (N : ℂ) ∉ Q := fun hQ => by
    have : (0 : ℝ) < ((N : ℂ)).im := h.sub hQ
    simp at this
  have hlv : ∀ θ, lv l (cp N θ) = Real.log N - l := fun θ => by unfold lv; rw [cp_norm hN]
  intro k
  induction k with
  | zero =>
    intro θ hθQ h0 h1
    rw [Nat.cast_zero, zero_mul] at h1
    rw [le_antisymm h1 h0, cp_zero] at hθQ
    exact absurd hθQ hreal
  | succ k ih =>
    intro θ hθQ h0 h1
    have hne : (Qᶜ).Nonempty := ⟨_, hreal⟩
    obtain ⟨p, hp, hpd⟩ := (h.op.isClosed_compl).exists_infDist_eq_dist hne (cp N θ)
    set d := infDist (cp N θ) Qᶜ with hd
    have hb : ball (cp N θ) d ⊆ Q := fun w hw => by
      by_contra hwQ
      have h2 : d ≤ dist (cp N θ) w := infDist_le_dist_of_mem hwQ
      rw [mem_ball, dist_comm] at hw
      linarith
    have hC0 : 0 ≤ C₀ := by
      have hz := h.ne hθQ
      obtain ⟨ε, he, hεb⟩ := Metric.isOpen_iff.1 h.op _ hθQ
      have hc : ∀ᶠ w in 𝓝 (cp N θ), |lv l w| < X := by
        have : ContinuousAt (fun w : ℂ => |lv l w|) (cp N θ) :=
          (((Real.continuousAt_log (norm_ne_zero_iff.2 hz)).comp continuous_norm.continuousAt).sub
            continuousAt_const).abs
        exact this.eventually (gt_mem_nhds (by
          show |lv l (cp N θ)| < X
          rw [hlv]; linarith))
      obtain ⟨ε', he', hεb'⟩ := Metric.eventually_nhds_iff_ball.1 hc
      have := h.osc (cp N θ) (min ε ε') (fun w hw => ⟨hεb (ball_subset_ball (min_le_left _ _) hw),
        hεb' w (ball_subset_ball (min_le_right _ _) hw)⟩) (cp N θ) (by
          rw [sub_self, norm_zero]; positivity) (by positivity)
      rwa [sub_self, abs_zero] at this
    have hwg : wg l Y (cp N θ) = ρ := by rw [wg, hlv, hρ]
    by_cases hdc : d ≤ ep * (N * ρ / 8)
    · have h2 := h.near hY hA0 hA hθQ (by rw [hlv]; exact hNl) hp (d := d) (by
        rw [hpd, dist_eq_norm]) hb (by rw [hwg, cp_norm hN]; exact hdc)
      rw [hwg] at h2
      have h3 : |β (cp N θ)| ≤ A / (2 * ρ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have : (0 : ℝ) ≤ (k + 1 : ℕ) * C₀ := by positivity
      linarith
    · push Not at hdc
      have hdt : 2 * (N * t) < d := by rw [ht]; linarith
      have hθt : t < θ := by
        by_contra hcon
        push Not at hcon
        have h2 : d ≤ dist (cp N θ) N := infDist_le_dist_of_mem hreal
        have h3 := cp_sub hN θ θ
        rw [sub_self, cp_zero, abs_of_nonneg h0, ← dist_eq_norm, dist_comm] at h3
        nlinarith
      have h4 := cp_sub hN θ t
      rw [abs_of_pos ht0] at h4
      have hNt : 0 < N * t := by positivity
      have h5 := ih (θ - t) (hb (by rw [mem_ball, dist_eq_norm]; linarith)) (by linarith) (by
        push_cast at h1
        linarith)
      have h6 := h.osc (cp N θ) (2 * (N * t)) (fun w hw => ?_) (cp N (θ - t)) (by linarith) (by positivity)
      · have h7 := abs_sub_abs_le_abs_sub (β (cp N θ)) (β (cp N (θ - t)))
        rw [abs_sub_comm] at h7
        push_cast
        linarith
      · rw [mem_ball, dist_eq_norm] at hw
        have hep1 := ep_le
        have ht1 : t ≤ ρ / 16 := by rw [ht]; nlinarith
        have h8 := (lv_near (l := l) (h.ne hθQ) (t := 2 * t) (by linarith) (w := w) (by
          rw [cp_norm hN]; linarith)).2
        refine ⟨hb (by rw [mem_ball, dist_eq_norm]; linarith), ?_⟩
        have h9 := abs_add_le (lv l w - lv l (cp N θ)) (lv l (cp N θ))
        rw [sub_add_cancel, hlv] at h9
        have h10 : ρ ≤ Y - |Real.log N - l| := by rw [hρ]; exact min_le_right _ _
        rw [hlv] at h8
        linarith

/-- The number of the steps. -/
def KB : ℝ := 2 * (16 * Real.pi / ep + 1)

theorem KB_pos : 0 < KB := by have := ep_pos; have := Real.pi_pos; unfold KB; positivity

/-- **The uniform bound.** -/
theorem Zb.uniform (h : Zb Q β l X C₀) (hC0 : 0 ≤ C₀) {z : ℂ} (hz : z ∈ Q) (hzl : |lv l z| ≤ X - 2) :
    |β z| ≤ KB * C₀ := by
  have hpi := Real.pi_pos
  have hep := ep_pos
  set Y := X - 1 with hY
  obtain ⟨K, hK0, hK⟩ := h.exists_bd (Y := Y) (by linarith)
  set T : Set ℝ := {a | ∃ w ∈ Q, |lv l w| < Y ∧ a = |β w| * wg l Y w} with hT
  have hTz : |β z| * wg l Y z ∈ T := ⟨z, hz, by linarith, rfl⟩
  have hTb : BddAbove T := ⟨K, by
    rintro _ ⟨w, hw, hwl, rfl⟩
    have h1 := hK w hw hwl.le
    have h2 : wg l Y w ≤ 1 := min_le_left _ _
    have h3 : 0 ≤ wg l Y w := le_min zero_le_one (by linarith)
    nlinarith [abs_nonneg (β w)]⟩
  set A := sSup T with hA
  have hA1 : ∀ w ∈ Q, |lv l w| < Y → |β w| * wg l Y w ≤ A := fun w hw hwl =>
    le_csSup hTb ⟨w, hw, hwl, rfl⟩
  have hw1 : wg l Y z = 1 := min_eq_left (by linarith)
  have hA0 : 0 ≤ A := by
    have := hA1 z hz (by linarith)
    rw [hw1, mul_one] at this
    exact (abs_nonneg _).trans this
  have hstep : A ≤ (16 * Real.pi / ep + 1) * C₀ + A / 2 := by
    refine csSup_le ⟨_, hTz⟩ ?_
    rintro _ ⟨w, hw, hwl, rfl⟩
    set ρ := wg l Y w with hρ
    have hρ0 : 0 < ρ := lt_min one_pos (by linarith)
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (h.ne hw)
    have hwc : cp ‖w‖ w.arg = w := by
      rw [cp, mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I w
    have hwi : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 (le_of_lt (h.sub hw))
    set t := ep * ρ / 16 with ht
    have ht0 : 0 < t := by positivity
    have h1 := h.steps (Y := Y) (by linarith) hA0 hw0 hA1 (ρ := ρ) hwl rfl ⌈Real.pi / t⌉₊ w.arg
      (by rw [hwc]; exact hw) hwi (by
        have h2 := Nat.le_ceil (Real.pi / t)
        rw [div_le_iff₀ ht0] at h2
        exact (Complex.arg_le_pi w).trans h2)
    rw [hwc] at h1
    have h3 : (⌈Real.pi / t⌉₊ : ℝ) ≤ Real.pi / t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h4 : (Real.pi / t + 1) * ρ ≤ 16 * Real.pi / ep + 1 := by
      have : Real.pi / t * ρ = 16 * Real.pi / ep := by rw [ht]; field_simp
      rw [add_mul, this]; linarith
    calc |β w| * ρ ≤ (⌈Real.pi / t⌉₊ * C₀ + A / (2 * ρ)) * ρ := by gcongr
      _ = ⌈Real.pi / t⌉₊ * ρ * C₀ + A / 2 := by field_simp
      _ ≤ (Real.pi / t + 1) * ρ * C₀ + A / 2 := by gcongr
      _ ≤ _ := by gcongr
  have := hA1 z hz (by linarith)
  rw [hw1, mul_one] at this
  unfold KB
  linarith

/-- **Decay in the middle of the band.** -/
theorem Zb.decay (h : Zb Q β l X C₀) (hC0 : 0 ≤ C₀) {z : ℂ} (hz : z ∈ Q) (hzl : |lv l z| < X - 2) :
    |β z| ≤ √2 * (KB * C₀) * Real.cosh (lv l z / 2) / Real.cosh ((X - 2) / 2) := by
  set O := Q ∩ {w | |lv l w| < X - 2} with hO
  have hcont : ∀ w : ℂ, w ≠ 0 → ContinuousAt (fun w : ℂ => |lv l w|) w := fun w hw =>
    (((Real.continuousAt_log (norm_ne_zero_iff.2 hw)).comp continuous_norm.continuousAt).sub
      continuousAt_const).abs
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun w hw =>
    inter_mem (h.op.mem_nhds hw.1) ((hcont w (h.ne hw.1)).eventually (gt_mem_nhds hw.2))
  have hKB := KB_pos
  have h1 := N11_1FinRail.band_abs (O := O) hOo (fun w hw => h.sub hw.1) (l := l) (R := X - 2)
    (B := KB * C₀) (by positivity) (v := β) (W₀ := fun _ => 0) (W₁ := fun _ => 0)
    (fun w hw => h.harm w hw.1 (by linarith [show |lv l w| < X - 2 from hw.2])) (fun w hw => hw.2)
    (fun w hw => h.uniform hC0 hw.1 (le_of_lt hw.2)) (fun w _ => harmonicAt_const _) (fun _ _ => le_rfl)
    (fun w _ => harmonicAt_const _) (fun _ _ => le_rfl) (fun p hp hpl => Or.inr fun η hη ε _ => ?_) z
    ⟨hz, hzl⟩
  · simpa [lv] using h1
  · have hp0 : p ≠ 0 := by
      have h2 : closure O ⊆ {w : ℂ | Real.exp (l - (X - 2)) ≤ ‖w‖} := by
        refine closure_minimal (fun w hw => ?_) (isClosed_le continuous_const continuous_norm)
        have h3 : |lv l w| < X - 2 := hw.2
        rw [abs_lt] at h3
        unfold lv at h3
        show Real.exp (l - (X - 2)) ≤ ‖w‖
        rw [← Real.le_log_iff_exp_le (norm_pos_iff.2 (h.ne hw.1))]
        linarith [h3.1]
      have h3 : Real.exp (l - (X - 2)) ≤ ‖p‖ := h2 hp.1
      exact norm_pos_iff.1 ((Real.exp_pos _).trans_le h3)
    have hpl' : |lv l p| < X - 2 := hpl
    have hpQ : p ∉ Q := fun hpQ => by
      have := hp.2
      rw [hOo.interior_eq] at this
      exact this ⟨hpQ, hpl'⟩
    have h4 := ((h.zero p hpQ hp0 (by linarith)).mono_left (nhdsWithin_mono p
      (inter_subset_left : O ⊆ Q))).abs
    rw [abs_zero] at h4
    filter_upwards [h4.eventually (gt_mem_nhds hη)] with w hw
    rw [mul_zero, zero_add]
    exact le_of_lt hw

end IGBlueprint.Lib.N11_1RepNear
