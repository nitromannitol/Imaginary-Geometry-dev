import IGBlueprint.Lib.N53_1FinWSid
import IGBlueprint.Lib.N53_1FinWCht
import IGBlueprint.Lib.N40_4FinClb

/-!
# Node 53.1, landing of the arms: the height at a contact, read on one side of the line

`loc_d`: a path `z` comes on the side `e` of the line `a` to a point of the line, and the strand `c` follows it. The side of the contact is `e`
and the height difference of the contact is read from the argument `Λ` of the secants on this side of the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N27_3Fin (argOf_diff argOf_arg argOf_mul)
open IGBlueprint.Lib.N40_4Fin (LineP)

theorem sign_sq (e : Side) : e.sign * e.sign = 1 := by rcases sign_cases e with h | h <;> rw [h] <;> norm_num

/-- The closed half disc is in the closure of the open one. -/
theorem cl_half {e : Side} {ρ : ℝ} {ζ : ℂ} (h1 : ζ ∈ ball (0 : ℂ) ρ) (h2 : 0 ≤ -e.sign * ζ.im) : ζ ∈ closure (Hf e ρ) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h9 : ‖ζ‖ < ρ := mem_ball_zero_iff.1 h1
  set t := min (ε / 2) ((ρ - ‖ζ‖) / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have t1 : t ≤ ε / 2 := min_le_left _ _
  have t2 : t ≤ (ρ - ‖ζ‖) / 2 := min_le_right _ _
  have hEn : ‖((-e.sign * t : ℝ) : ℂ) * Complex.I‖ = t := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
    have : |e.sign| = 1 := by rcases sign_cases e with h | h <;> rw [h] <;> simp
    rw [this, one_mul, abs_of_pos ht]
  refine ⟨ζ + ((-e.sign * t : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [hEn]; linarith
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have : -e.sign * (ζ.im + -e.sign * t) = -e.sign * ζ.im + t := by linear_combination t * sign_sq e
    rw [this]; linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hEn]; linarith

/-- The clock of a germ on the left. -/
theorem germ_clock {x y : ℝ → ℂ} {t v : ℝ} (h : Germ x y t v) :
    ∃ σ : ℝ → ℝ, Tendsto σ (𝓝[<] t) (𝓝[<] v) ∧ ∀ᶠ u in 𝓝[<] t, y (σ u) = x u := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  have hJ : Icc (t - ε) (t + ε) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine ⟨σ, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, ?_⟩
  · have := hσ.cont.continuousAt hJ
    rw [ContinuousAt, h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds hJ, self_mem_nhdsWithin] with r h1 h2
    rw [mem_Iio, ← h0]
    exact hσ.mono h1 ⟨by linarith, by linarith⟩ h2
  · filter_upwards [nhdsWithin_le_nhds hJ] with r h1 using hσ.pos r h1

/-- **The height at a contact.** -/
theorem loc_d {k : ℝ} {a c : Passage} (ha : LineP a) {z : ℝ → ℂ} (hz : Continuous z) {s t v : ℝ} (h0 : a.pos s = z t) {e : Side}
    (hside : ∀ᶠ u in 𝓝[<] t, z u ∈ closure (sd1 a.pos e) ∧ z u ≠ a.pos s) (hg : Germ (ex z) c.pos t v) {σ : ℝ → ℝ}
    (hσ : Tendsto σ (𝓝[<] t) (𝓝[<] v)) (hc : ∀ᶠ u in 𝓝[<] t, c.pos (σ u) = ex z u) {Λ : ℂ → ℝ} (hΛ : Sl a.pos s e Λ) {e' : Side} {d : ℝ}
    (hd : (a.project 0).signed c k s v e' d) :
    e' = e ∧ ∀ᶠ u in 𝓝[<] t, d = c.offset - a.offset + chi k * (c.arg (σ u) v - Λ (z u) - expTurn (z u) (z t)) := by
  obtain ⟨⟨lA, -, hp⟩, F, hF, hfrom, m, n, ⟨hm, hn⟩, hdd⟩ := hd
  have hcv : c.pos v = ex z t := hg.pos
  have hzt : Tendsto z (𝓝[<] t) (𝓝 (z t)) := (hz.tendsto t).mono_left nhdsWithin_le_nhds
  obtain ⟨W, hW, hs⟩ := N29_1.oriented_projected_sides ha.line hF
  simp only [add_zero] at hs
  rw [h0] at hW
  have hsd : ∀ (e₁ : Side), ∀ w ∈ W, (0 < -e₁.sign * (F.F (Complex.exp w)).im ↔ w ∈ sd1 a.pos e₁) := fun e₁ w hw => by
    cases e₁
    · have := (hs w hw).1
      show 0 < -(-1 : ℝ) * _ ↔ _
      rw [neg_neg, one_mul]; exact this
    · have := (hs w hw).2
      show 0 < -(1 : ℝ) * _ ↔ _
      rw [neg_mul, one_mul, neg_pos]; exact this
  -- the side
  have hee : e' = e := by
    by_contra hne
    have h1 : e' = e.opp := by cases e <;> cases e' <;> simp_all [Side.opp]
    have h2 := Germ.tendsto_left (Germ.symm hg) (p := fun w => 0 < -e'.sign * (F.F w).im) hfrom.2
    obtain ⟨u, h3, h4, h5⟩ := (h2.and_eventually (hside.and (hzt.eventually hW))).exists
    exact not_opp ha.line h4.1 (h1 ▸ (hsd e' (z u) h5).1 h3)
  subst hee
  refine ⟨rfl, ?_⟩
  have hF0 : F.F (Complex.exp (z t)) = 0 := by
    have : F.F (Complex.exp (a.pos s) + 0) = 0 := hF.2.1
    rwa [add_zero, h0] at this
  have hch := chart_of hF.1 hF0
  obtain ⟨ρ, hρ, κ, k1, k0, k2, k3⟩ := exists_inv hF0 (inter_mem hW (ball_mem_nhds (z t) hch.pos))
  let S : Set ℂ := {ζ | ζ ∈ ball (0 : ℂ) ρ ∧ 0 ≤ -e'.sign * ζ.im ∧ ζ ≠ 0}
  have hSH : Hf e' ρ ⊆ S := fun ζ h => ⟨h.1, h.2.le, fun h' => by have := h.2; rw [h'] at this; simp at this⟩
  have hSc : IsPreconnected S := (hf_conv e' ρ).isPreconnected.subset_closure hSH fun ζ h => cl_half h.1 h.2.1
  have hSn : S.Nonempty := by
    refine ⟨((-e'.sign * (ρ / 2) : ℝ) : ℂ) * Complex.I, ?_, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
      have : |e'.sign| = 1 := by rcases sign_cases e' with h | h <;> rw [h] <;> simp
      rw [this, one_mul, abs_of_pos (by linarith)]; linarith
    · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      nlinarith [sign_sq e']
    · refine mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero (neg_ne_zero.2 ?_) (by linarith))) Complex.I_ne_zero
      rcases sign_cases e' with h | h <;> rw [h] <;> norm_num
  have hκC : ∀ ζ ∈ S, κ ζ ∈ Csd a.pos s e' := fun ζ hζ => by
    refine ⟨?_, fun h => ?_⟩
    · have h1 : κ '' Hf e' ρ ⊆ sd1 a.pos e' := by
        rintro _ ⟨ξ, hξ, rfl⟩
        refine (hsd e' _ (k2 ξ hξ.1).1.1).1 ?_
        rw [(k2 ξ hξ.1).2]; exact hξ.2
      exact closure_mono h1 (mem_closure_image (k1.continuousAt (isOpen_ball.mem_nhds hζ.1)) (cl_half hζ.1 hζ.2.1))
    · have h : κ ζ = a.pos s := h
      have h1 := (k2 ζ hζ.1).2
      rw [h, h0, hF0] at h1
      exact hζ.2.2 h1.symm
  have hκne : ∀ ζ ∈ S, κ ζ ≠ z t := fun ζ hζ h => (hκC ζ hζ).2 (show κ ζ = a.pos s from h.trans h0.symm)
  -- one branch on the side
  obtain ⟨m', hm'⟩ := lift_const hSc hSn
    (f := fun ζ => Λ (κ ζ) + (expTurn (κ ζ) (z t) + F.L (Complex.exp (κ ζ)) (Complex.exp (z t))))
    (g := fun ζ => hf e'.opp (-ζ)) (B := fun ζ => -ζ)
    ((hΛ.cont.comp (k1.mono fun _ h => h.1) hκC).add
      (hch.lift.comp ((k1.mono fun _ h => h.1).prodMk continuousOn_const) fun ζ hζ =>
        ⟨(k2 ζ hζ.1).1.2, mem_ball_self hch.pos, hκne ζ hζ⟩))
    ((hf_cont e'.opp).comp continuousOn_neg fun ζ hζ => ⟨by
      rw [Complex.neg_im]; have := hζ.2.1
      have h1 : e'.opp.sign = -e'.sign := by cases e' <;> simp [Side.opp, Side.sign]
      rw [h1]; linarith, neg_ne_zero.2 hζ.2.2⟩)
    (fun ζ hζ => by
      have h1 := hΛ.arg _ (hκC ζ hζ)
      rw [h0] at h1
      have h2 := argOf_mul h1 (hch.arg (κ ζ) (k2 ζ hζ.1).1.2 (z t) (mem_ball_self hch.pos) (hκne ζ hζ))
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hκne ζ hζ).symm), (k2 ζ hζ.1).2, hF0, zero_sub] at h2
      exact h2)
    (fun ζ hζ => hf_arg _ (neg_ne_zero.2 hζ.2.2))
  have hopp : hf e'.opp = Flattening.halfArg e' := by unfold hf; cases e' <;> rfl
  have key : ∀ w, F.F (Complex.exp w) ∈ ball (0 : ℂ) ρ ∧ κ (F.F (Complex.exp w)) = w → 0 ≤ -e'.sign * (F.F (Complex.exp w)).im →
      F.F (Complex.exp w) ≠ 0 → Λ w + (expTurn w (z t) + F.L (Complex.exp w) (Complex.exp (z t))) =
        Flattening.halfArg e' (-F.F (Complex.exp w)) + fullTurn * m' := fun w hw h1 h2 => by
    have := hm' _ ⟨hw.1, h1, h2⟩
    simp only [hw.2, hopp] at this
    exact this
  -- the branch of the line
  have hmm : m' = m := by
    obtain ⟨j, hj⟩ := str_const hF lA
    have h1 : j = m := by
      have h3 : Tendsto (fun r : ℝ => (s, r)) (𝓝[>] s) (𝓝 (s, s)) :=
        ((continuous_const.prodMk continuous_id).tendsto s).mono_left nhdsWithin_le_nhds
      obtain ⟨r, h4, h5, h6⟩ := ((h3.eventually hj).and (hm.and self_mem_nhdsWithin)).exists
      have h7 := (h4 h6).symm.trans h5
      exact_mod_cast mul_left_cancel₀ N27_3Fin.ft_pos.ne' h7
    have h3 : Tendsto (fun r : ℝ => (r, s)) (𝓝[<] s) (𝓝 (s, s)) :=
      ((continuous_id.prodMk continuous_const).tendsto s).mono_left nhdsWithin_le_nhds
    have h4 : Tendsto a.pos (𝓝[<] s) (𝓝 (z t)) := h0 ▸ (ha.line.cont.tendsto s).mono_left nhdsWithin_le_nhds
    obtain ⟨-, -, M, hM, hmono, him⟩ := hF
    have hMe : ∀ᶠ r in 𝓝[<] s, r ∈ M := mem_nhdsWithin_of_mem_nhds hM
    have hse : ∀ᶠ r in 𝓝[<] s, r < s := self_mem_nhdsWithin
    obtain ⟨r, h5, h6, h7, h8⟩ := ((h3.eventually hj).and ((h4.eventually k3).and (hMe.and hse))).exists
    have h9 : (F.F (Complex.exp (a.pos r))).im = 0 := by
      have : (F.F (Complex.exp (a.pos r) + 0)).im = 0 := him r h7
      rwa [add_zero] at this
    have h10 : (F.F (Complex.exp (a.pos r))).re < 0 := by
      have h11 : (F.F (Complex.exp (a.pos r) + 0)).re < (F.F (Complex.exp (a.pos s) + 0)).re := hmono h7 (mem_of_mem_nhds hM) h8
      rw [add_zero, add_zero, h0, hF0] at h11
      simpa using h11
    have h11 := key (a.pos r) h6 (by rw [h9, mul_zero]) fun h => by rw [h] at h10; simp at h10
    rw [← hopp, hf_pos _ (by rw [Complex.neg_im, h9, neg_zero]) (by rw [Complex.neg_re]; linarith), hΛ.left r h8] at h11
    have h12 := h5 h8
    change (a.arg r s + expTurn (a.pos r) (a.pos s)) + F.L (Complex.exp (a.pos r) + 0) (Complex.exp (a.pos s) + 0) = fullTurn * j at h12
    rw [ha.arg, add_zero, add_zero, h0] at h12
    have h13 : fullTurn * (m' : ℝ) = fullTurn * m := by rw [← h1]; linarith
    exact_mod_cast mul_left_cancel₀ N27_3Fin.ft_pos.ne' h13
  filter_upwards [hside, hzt.eventually k3, hzt.eventually hW, hσ.eventually hn, hc] with u h1 h2 h3 h4 h5
  have h6 : 0 ≤ -e'.sign * (F.F (Complex.exp (z u))).im := by
    by_contra h7
    refine not_opp ha.line h1.1 ((hsd e'.opp _ h3).1 ?_)
    have h8 : e'.opp.sign = -e'.sign := by cases e' <;> simp [Side.opp, Side.sign]
    rw [h8]; linarith
  have h7 := key (z u) h2 h6 fun h => h1.2 (by
    have := h2.2
    rw [h, k0] at this
    rw [← this, h0])
  unfold Flattening.angle at h4
  rw [h5, hcv] at h4
  change c.arg (σ u) v + F.L (Complex.exp (z u)) (Complex.exp (z t)) =
    Flattening.halfArg e' (-F.F (Complex.exp (z u))) + fullTurn * n at h4
  rw [hmm] at h7
  have h8 : c.arg (σ u) v - Λ (z u) - expTurn (z u) (z t) = fullTurn * ((n : ℝ) - m) := by linarith
  rw [h8, hdd]
  show c.offset - a.offset + _ * (fullTurn * chi k) = _
  push_cast; ring

end IGBlueprint.Lib.N53_1Fin
