import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DiskMap
import IGBlueprint.Lib.N79_1RingCode
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr02
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 36198 to 36711. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefDepth.lean -/
section
set_option autoImplicit false

/-! CutRef, part `depth`: a cut of modulus `s` grown from `I` stays a distance `c > 0` away from the outer edge of the
strip of `I`, where `c` depends only on `I` and on how deep one reads. Proof: the map of the strips, Harnack, and the mean
of the real part of the map over a period. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.RefRoot IGBlueprint.Root79Transport
open IGBlueprint.Lib.N79_2

namespace IGBlueprint.CutRefDepth

def S (a b : ℝ) : Set ℂ := {w | w.re ∈ Ioo a b}

lemma isOpen_S (a b : ℝ) : IsOpen (S a b) := isOpen_Ioo.preimage Complex.continuous_re

/-- Harnack on a disk, from the Schwarz lemma. -/
theorem harnack_disk {F : ℂ → ℂ} {z0 z : ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ F (ball z0 R))
    (hpos : ∀ w ∈ ball z0 R, 0 < (F w).re) (hz : ‖z - z0‖ ≤ R / 2) : (F z).re ≤ 3 * (F z0).re := by
  set a := F z0 with ha
  have h0 : 0 < a.re := hpos z0 (mem_ball_self hR)
  have hden : ∀ w ∈ ball z0 R, F w + conj a ≠ 0 := by
    intro w hw h
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
    linarith [hpos w hw]
  set ψ : ℂ → ℂ := fun w => (F w - a) / (F w + conj a) with hψ
  have hψd : DifferentiableOn ℂ ψ (ball z0 R) := (hd.sub_const a).div (hd.add_const _) hden
  have hψ0 : ψ z0 = 0 := by simp [hψ, ha]
  have hsq : ∀ X : ℂ, ‖X - a‖ ^ 2 = (X.re - a.re) ^ 2 + (X.im - a.im) ^ 2 ∧
      ‖X + conj a‖ ^ 2 = (X.re + a.re) ^ 2 + (X.im - a.im) ^ 2 := by
    intro X
    constructor
    · rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    · rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]; ring
  have hmaps : MapsTo ψ (ball z0 R) (closedBall (ψ z0) 1) := by
    intro w hw
    rw [hψ0, mem_closedBall_zero_iff]
    show ‖(F w - a) / (F w + conj a)‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.2 (hden w hw))]
    have h1 := hsq (F w)
    have h2 := hpos w hw
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [h1.1, h1.2]
    nlinarith
  have hzR : z ∈ ball z0 R := by
    rw [mem_ball, dist_eq_norm]; linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hψd hmaps hzR
  rw [hψ0, dist_zero_right, dist_eq_norm] at h
  have h2 : ‖ψ z‖ ≤ 1 / 2 := by
    refine h.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hR]
    linarith
  have h3 : ‖F z - a‖ ≤ 1 / 2 * ‖F z + conj a‖ := by
    have : ‖ψ z‖ = ‖F z - a‖ / ‖F z + conj a‖ := by simp [hψ]
    rw [this, div_le_iff₀ (norm_pos_iff.2 (hden z hzR))] at h2
    exact h2
  have h4 : ‖F z - a‖ ^ 2 ≤ (1 / 2 * ‖F z + conj a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [mul_pow, (hsq (F z)).1, (hsq (F z)).2] at h4
  by_contra hc
  rw [not_le] at hc
  have h5 : (F z).re + a.re < 2 * ((F z).re - a.re) := by linarith
  have h6 : 0 ≤ (F z).re + a.re := by linarith [hpos z hzR]
  have h7 : ((F z).re + a.re) ^ 2 < (2 * ((F z).re - a.re)) ^ 2 := pow_lt_pow_left₀ h5 h6 two_ne_zero
  nlinarith [sq_nonneg ((F z).im - a.im)]

/-- Harnack along a vertical line of a strip, over one period. -/
theorem harnack_line {F : ℂ → ℂ} {s σ r : ℝ} (hd : DifferentiableOn ℂ F (S 0 s))
    (hpos : ∀ w ∈ S 0 s, 0 < (F w).re) (hr : 0 < r) (h1 : r ≤ σ) (h2 : r ≤ s - σ)
    (hper : ∀ w ∈ S 0 s, (F (w + (2 * π : ℝ) * Complex.I)).re = (F w).re)
    (y0 y : ℝ) : (F (σ + y * Complex.I)).re ≤ 3 ^ (⌈4 * π / r⌉₊ + 1) * (F (σ + y0 * Complex.I)).re := by
  set pt' : ℝ → ℂ := fun t => (σ : ℂ) + t * Complex.I with hpt
  have hmem : ∀ t : ℝ, pt' t ∈ S 0 s := by
    intro t
    show (pt' t).re ∈ Ioo 0 s
    simp only [hpt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      mul_zero, mul_one, sub_self, add_zero]
    exact ⟨by linarith, by linarith⟩
  have hsub : ∀ t : ℝ, ball (pt' t) r ⊆ S 0 s := by
    intro t w hw
    have h3 : |(w - pt' t).re| < r := lt_of_le_of_lt (Complex.abs_re_le_norm _) (by rwa [mem_ball, dist_eq_norm] at hw)
    have h4 : (pt' t).re = σ := by simp [hpt]
    rw [Complex.sub_re, h4, abs_lt] at h3
    exact ⟨by linarith, by linarith⟩
  have step : ∀ t t' : ℝ, |t' - t| ≤ r / 2 → (F (pt' t')).re ≤ 3 * (F (pt' t)).re := by
    intro t t' h
    refine harnack_disk hr (hd.mono (hsub t)) (fun w hw => hpos w (hsub t hw)) ?_
    have e : pt' t' - pt' t = ((t' - t : ℝ) : ℂ) * Complex.I := by simp only [hpt]; push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact h
  have chain : ∀ k : ℕ, (F (pt' (y0 + k * (r / 2)))).re ≤ 3 ^ k * (F (pt' y0)).re := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step (y0 + k * (r / 2)) (y0 + (k + 1 : ℕ) * (r / 2)) (by
        have e : y0 + ((k + 1 : ℕ) : ℝ) * (r / 2) - (y0 + k * (r / 2)) = r / 2 := by push_cast; ring
        rw [e, abs_of_pos (by linarith)])
      calc _ ≤ 3 * (F (pt' (y0 + k * (r / 2)))).re := h
        _ ≤ 3 * (3 ^ k * (F (pt' y0)).re) := by linarith
        _ = _ := by ring
  -- reduce `y` to the period above `y0`
  have hperZ : ∀ (t : ℝ) (j : ℤ), (F (pt' (t + j * (2 * π)))).re = (F (pt' t)).re := by
    have one : ∀ t : ℝ, (F (pt' (t + 2 * π))).re = (F (pt' t)).re := by
      intro t
      have e : pt' (t + 2 * π) = pt' t + (2 * π : ℝ) * Complex.I := by simp only [hpt]; push_cast; ring
      rw [e, hper _ (hmem t)]
    have per : Function.Periodic (fun t => (F (pt' t)).re) (2 * π) := one
    intro t j
    exact per.int_mul j t
  obtain ⟨j, hj, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos y y0
  rw [zsmul_eq_mul] at hj
  set y' := y + j * (2 * π) with hy'
  have hyy : (F (pt' y)).re = (F (pt' y')).re := (hperZ y j).symm
  set k := ⌊(y' - y0) / (r / 2)⌋₊ with hk
  have hr2 : 0 < r / 2 := by linarith
  have hq : 0 ≤ (y' - y0) / (r / 2) := div_nonneg (by linarith [hj.1]) hr2.le
  have hk1 : (k : ℝ) * (r / 2) ≤ y' - y0 := by
    have := Nat.floor_le hq
    rwa [le_div_iff₀ hr2] at this
  have hk2 : y' - y0 < ((k : ℝ) + 1) * (r / 2) := by
    have := Nat.lt_floor_add_one ((y' - y0) / (r / 2))
    rwa [div_lt_iff₀ hr2] at this
  have hkN : k ≤ ⌈4 * π / r⌉₊ := by
    have h3 : (y' - y0) / (r / 2) ≤ 4 * π / r := by
      rw [div_le_div_iff₀ hr2 hr]
      have := hj.2
      nlinarith
    exact (Nat.floor_le_floor h3).trans (Nat.floor_le_ceil _)
  have h := step (y0 + k * (r / 2)) y' (by
    rw [abs_le]; constructor <;> nlinarith)
  have h0 : 0 ≤ (F (pt' y0)).re := (hpos _ (hmem y0)).le
  show (F (pt' y)).re ≤ 3 ^ (⌈4 * π / r⌉₊ + 1) * (F (pt' y0)).re
  rw [hyy]
  calc (F (pt' y')).re ≤ 3 * (F (pt' (y0 + k * (r / 2)))).re := h
    _ ≤ 3 * (3 ^ k * (F (pt' y0)).re) := by linarith [chain k]
    _ = 3 ^ (k + 1) * (F (pt' y0)).re := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) h0

/-- The integral of the depth over one period is at least `2π (s - σ)`. -/
theorem mean_depth {Φ : ℂ → ℂ} {m s σ : ℝ} {k : ℤ} (hd : DifferentiableOn ℂ Φ (S 0 s))
    (hlt : ∀ w ∈ S 0 s, (Φ w).re < m)
    (hper : ∀ w ∈ S 0 s, Φ (w + (2 * π : ℝ) * Complex.I) = Φ w + (k * (2 * π) : ℝ) * Complex.I)
    (hbd : ∀ ε > 0, ∃ x < s, ∀ w ∈ S 0 s, x < w.re → m - ε < (Φ w).re)
    (hσ : σ ∈ Ioo 0 s) :
    2 * π * (s - σ) ≤ ∫ y in (0 : ℝ)..2 * π, (m - (Φ (σ + y * Complex.I)).re) := by
  set P : ℝ → ℝ → ℂ := fun x y => (x : ℂ) + y * Complex.I with hP
  have hPre : ∀ x y : ℝ, (P x y).re = x := by intro x y; simp [hP]
  have hmem : ∀ x ∈ Ioo 0 s, ∀ y : ℝ, P x y ∈ S 0 s := fun x hx y => by
    show (P x y).re ∈ Ioo 0 s
    rw [hPre]; exact hx
  have hΦd : ∀ w ∈ S 0 s, DifferentiableAt ℂ Φ w := fun w hw => hd.differentiableAt ((isOpen_S 0 s).mem_nhds hw)
  have hD : ContinuousOn (deriv Φ) (S 0 s) := (hd.deriv (isOpen_S 0 s)).continuousOn
  have hcont : ∀ x ∈ Ioo 0 s, Continuous fun y : ℝ => Φ (P x y) := fun x hx =>
    hd.continuousOn.comp_continuous (by fun_prop) (hmem x hx)
  set A : ℝ → ℂ := fun x => ∫ y in (0 : ℝ)..2 * π, Φ (P x y) with hA
  have hAd : ∀ a ∈ Ioo 0 s, ∀ b ∈ Ioo 0 s, a ≤ b → A b - A a = ((k * (2 * π) * (b - a) : ℝ) : ℂ) := by
    intro a ha b hb hab
    have hI : uIcc a b ⊆ Ioo 0 s := by
      rw [uIcc_of_le hab]
      exact fun x hx => ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    have hx : ∀ y : ℝ, (∫ x in a..b, deriv Φ (P x y)) = Φ (P b y) - Φ (P a y) := by
      intro y
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Φ (P x y)) (fun x hx => ?_) ?_
      · have h1 : HasDerivAt (fun x : ℝ => P x y) 1 x := by
          have := (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
          simpa [hP] using this
        have h2 := (hΦd _ (hmem x (hI hx) y)).hasDerivAt
        simpa [Function.comp_def] using h2.comp_of_eq x h1 rfl
      · refine ContinuousOn.intervalIntegrable ?_
        exact hD.comp (by fun_prop) fun x hx => hmem x (hI hx) y
    have hy : ∀ x ∈ uIcc a b, (∫ y in (0 : ℝ)..2 * π, deriv Φ (P x y)) = ((k * (2 * π) : ℝ) : ℂ) := by
      intro x hxm
      have hc : Continuous fun y : ℝ => deriv Φ (P x y) := hD.comp_continuous (by fun_prop) (hmem x (hI hxm))
      have h1 : (∫ y in (0 : ℝ)..2 * π, deriv Φ (P x y) * Complex.I) = Φ (P x (2 * π)) - Φ (P x 0) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Φ (P x y)) (fun y _ => ?_) ?_
        · have h2 : HasDerivAt (fun y : ℝ => P x y) Complex.I y := by
            have := ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
            simpa [hP] using this
          have h3 := (hΦd _ (hmem x (hI hxm) y)).hasDerivAt
          simpa [Function.comp_def, mul_comm] using h3.comp_of_eq y h2 rfl
        · exact (hc.mul continuous_const).intervalIntegrable _ _
      have h4 : Φ (P x (2 * π)) = Φ (P x 0) + (k * (2 * π) : ℝ) * Complex.I := by
        have e : P x (2 * π) = P x 0 + (2 * π : ℝ) * Complex.I := by simp [hP]
        rw [e, hper _ (hmem x (hI hxm) 0)]
      rw [intervalIntegral.integral_mul_const, h4, add_sub_cancel_left] at h1
      exact mul_right_cancel₀ Complex.I_ne_zero h1
    have hint : ∀ x ∈ Ioo 0 s, IntervalIntegrable (fun y => Φ (P x y)) volume 0 (2 * π) := fun x hx =>
      (hcont x hx).intervalIntegrable _ _
    have hswap : (∫ y in (0 : ℝ)..2 * π, ∫ x in a..b, deriv Φ (P x y)) =
        ∫ x in a..b, ∫ y in (0 : ℝ)..2 * π, deriv Φ (P x y) := by
      refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
      have hc : ContinuousOn (Function.uncurry fun y x => deriv Φ (P x y)) (uIcc 0 (2 * π) ×ˢ uIcc a b) := by
        refine hD.comp (f := fun q : ℝ × ℝ => P q.2 q.1) (by fun_prop) fun q hq => hmem _ (hI hq.2) _
      exact (hc.integrableOn_compact (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    rw [hA]
    dsimp only
    rw [← intervalIntegral.integral_sub (hint b hb) (hint a ha)]
    simp_rw [← hx]
    rw [hswap, intervalIntegral.integral_congr hy, intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  set α : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..2 * π, (Φ (P x y)).re with hα
  have hαA : ∀ x ∈ Ioo 0 s, α x = (A x).re := by
    intro x hx
    have := Complex.reCLM.intervalIntegral_comp_comm (a := 0) (b := 2 * π) (μ := volume)
      ((hcont x hx).intervalIntegrable _ _)
    simpa [hα, hA] using this
  have hαd : ∀ b ∈ Ioo 0 s, σ ≤ b → α b = α σ + k * (2 * π) * (b - σ) := by
    intro b hb hab
    have h := congrArg Complex.re (hAd σ hσ b hb hab)
    rw [Complex.sub_re, Complex.ofReal_re, ← hαA b hb, ← hαA σ hσ] at h
    linarith
  have hπ := Real.two_pi_pos
  have hαc : ∀ x ∈ Ioo 0 s, Continuous fun y => (Φ (P x y)).re := fun x hx => Complex.continuous_re.comp (hcont x hx)
  have hlim : α σ + k * (2 * π) * (s - σ) = 2 * π * m := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    set ε' := ε / (4 * π) with hε'
    have hε'0 : 0 < ε' := by positivity
    obtain ⟨x, hx, hxb⟩ := hbd ε' hε'0
    set K : ℝ := |(k : ℝ) * (2 * π)| + 1 with hK
    have hK0 : 0 < K := by positivity
    set b := max (max x σ) (s - ε / (2 * K)) / 2 + s / 2 with hbdef
    have hb1 : max (max x σ) (s - ε / (2 * K)) < s :=
      max_lt (max_lt hx hσ.2) (by
        have : 0 < ε / (2 * K) := by positivity
        linarith)
    have hb2 : max (max x σ) (s - ε / (2 * K)) < b := by rw [hbdef]; linarith
    have hbs : b < s := by rw [hbdef]; linarith
    have hxb' : x < b := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hb2
    have hσb : σ ≤ b := le_of_lt (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hb2)
    have hbm : b ∈ Ioo 0 s := ⟨lt_of_lt_of_le hσ.1 hσb, hbs⟩
    have hsb : s - b ≤ ε / (2 * K) := by
      have : s - ε / (2 * K) < b := lt_of_le_of_lt (le_max_right _ _) hb2
      linarith
    have h1 : α b ≤ 2 * π * m := by
      have := intervalIntegral.integral_mono_on (μ := volume) hπ.le ((hαc b hbm).intervalIntegrable _ _)
        (intervalIntegrable_const (c := m)) (fun y _ => (hlt _ (hmem b hbm y)).le)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      exact this
    have h2 : 2 * π * (m - ε') ≤ α b := by
      have := intervalIntegral.integral_mono_on (μ := volume) hπ.le (intervalIntegrable_const (c := m - ε'))
        ((hαc b hbm).intervalIntegrable _ _) (fun y _ => (hxb _ (hmem b hbm y) (by rw [hPre]; exact hxb')).le)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      exact this
    have h3 : 2 * π * ε' = ε / 2 := by rw [hε']; field_simp; ring
    have h4 : |(k : ℝ) * (2 * π) * (s - b)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s - b)]
      have h5 : |(k : ℝ) * (2 * π)| ≤ K := by rw [hK]; linarith
      calc |(k : ℝ) * (2 * π)| * (s - b) ≤ K * (ε / (2 * K)) := mul_le_mul h5 hsb (by linarith) hK0.le
        _ = ε / 2 := by field_simp
    have h6 := hαd b hbm hσb
    have e : α σ + k * (2 * π) * (s - σ) = α b + k * (2 * π) * (s - b) := by rw [h6]; ring
    rw [e, Real.dist_eq, abs_le]
    rw [abs_le] at h4
    constructor <;> nlinarith [h4.1, h4.2]
  have hu : (∫ y in (0 : ℝ)..2 * π, (m - (Φ (σ + y * Complex.I)).re)) = 2 * π * m - α σ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (show IntervalIntegrable (fun y : ℝ => (Φ (σ + y * Complex.I)).re) volume 0 (2 * π) from
        (hαc σ hσ).intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hpos : 0 < 2 * π * m - α σ := by
    rw [← hu]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun y _ => ?_) hπ
    · exact (continuous_const.sub (hαc σ hσ)).intervalIntegrable _ _
    · exact sub_pos.2 (hlt _ (hmem σ hσ y))
  have hk0 : (0 : ℝ) < k := by
    have h1 : 0 < (k : ℝ) * (2 * π) * (s - σ) := by linarith
    have h2 : 0 < (k : ℝ) * (2 * π) := (pos_iff_pos_of_mul_pos h1).2 (by linarith [hσ.2])
    exact (pos_iff_pos_of_mul_pos h2).2 hπ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast hk0 : (0 : ℤ) < k)
  rw [hu]
  have h1 : 2 * π * m - α σ = k * (2 * π) * (s - σ) := by linarith
  rw [h1]
  have h2 : 0 ≤ (2 * π) * (s - σ) := mul_nonneg hπ.le (by linarith [hσ.2])
  nlinarith

/-! ### facts of a marked cut -/
/-- A compact part of the outer region stays away from the outer edge of the strip. -/
theorem away (J : AnnularCut) (hJ : J.marked) {K : Set Sph} (hK : IsCompact K) (hKO : K ⊆ J.outer.region) :
    ∃ x < J.modulus, ∀ w : ℂ, w.re ∈ Icc 0 J.modulus → J.logPoint w ∈ K → w.re ≤ x := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hJ.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, hC, hCne, -, hO, hOc, hpole, hc, -, h1⟩ := IGBlueprint.QLines.cut_data hJ hg hs
  have hdom : IsOpen (e.domain J.time) := hf.1.1.2.1.1
  have hout := (circles hm hF hO hOc hpole hdom hC hCne hc h1).2
  set m := J.modulus with hmdef
  set Z : Set ℂ := closedBall 0 1 ∩ {z | Real.exp (-m) ≤ ‖z‖} with hZ
  have hZc : IsCompact Z := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hZr : Z ⊆ closure (ringSet m) := fun z hz =>
    mem_closure_ringSet hm ⟨hz.2, mem_closedBall_zero_iff.1 hz.1⟩
  have hgc : ContinuousOn (fun z => J.map (pt z)) Z := (continuousOn_ring hF).mono hZr
  set L : Set ℂ := Z ∩ (fun z => J.map (pt z)) ⁻¹' K with hL
  have hLc : IsCompact L :=
    hZc.of_isClosed_subset (hgc.preimage_isClosed_of_isClosed hZc.isClosed hK.isClosed) inter_subset_left
  have hZmem : ∀ w : ℂ, w.re ∈ Icc 0 m → Complex.exp (w - m) ∈ Z := by
    intro w hw
    have hn : ‖Complex.exp (w - m)‖ = Real.exp (w.re - m) := by rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [hn]; exact Real.exp_le_one_iff.2 (by linarith [hw.2])
    · show Real.exp (-m) ≤ ‖Complex.exp (w - m)‖
      rw [hn]; exact Real.exp_le_exp.2 (by linarith [hw.1])
  have hLmem : ∀ w : ℂ, w.re ∈ Icc 0 m → J.logPoint w ∈ K → Complex.exp (w - m) ∈ L := fun w hw h =>
    ⟨hZmem w hw, h⟩
  rcases L.eq_empty_or_nonempty with h | h
  · refine ⟨m - 1, by linarith, fun w hw hwK => ?_⟩
    have := hLmem w hw hwK
    rw [h] at this
    exact this.elim
  · obtain ⟨z1, hz1, hmax⟩ := hLc.exists_isMaxOn h continuous_norm.continuousOn
    have hz1n : ‖z1‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz1.1.1) fun h => ?_
      exact hout z1 h (hKO hz1.2)
    have hz1p : 0 < ‖z1‖ := lt_of_lt_of_le (Real.exp_pos _) hz1.1.2
    refine ⟨m + Real.log ‖z1‖, by linarith [Real.log_neg hz1p hz1n], fun w hw hwK => ?_⟩
    have h2 := hmax (hLmem w hw hwK)
    have h3 : Real.exp (w.re - m) ≤ ‖z1‖ := by
      have hn : ‖Complex.exp (w - m)‖ = Real.exp (w.re - m) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      rw [← hn]; exact h2
    have h4 := (Real.le_log_iff_exp_le hz1p).2 h3
    linarith

lemma strip_eq (J : AnnularCut) : J.openStrip = S 0 J.modulus := rfl

/-- The part of the strip up to `σ`, and its inner edge, land in a compact part of the outer region. -/
theorem inner_compact (J : AnnularCut) (hJ : J.marked) {σ : ℝ} (hσ : σ < J.modulus) :
    ∃ K : Set Sph, IsCompact K ∧ K ⊆ J.outer.region ∧ ∀ w : ℂ, w.re ∈ Icc 0 σ → J.logPoint w ∈ K := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have sJ := IGBlueprint.QGrow.strip_facts J hJ
  set m := J.modulus with hmdef
  set R : Set ℂ := Icc 0 σ ×ℂ Icc 0 (2 * π) with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRsub : R ⊆ {w : ℂ | w.re ∈ Icc 0 m} := fun w hw => ⟨hw.1.1, hw.1.2.trans hσ.le⟩
  refine ⟨J.logPoint '' R, hRc.image_of_continuousOn (sJ.cont.mono hRsub), ?_, fun w hw => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rcases hw.1.1.eq_or_lt with h | h
    · have h1 := sJ.edge w h.symm
      have h2 : J.logPoint w ∈ J.fill := by
        have hsub : J.stub.trace ⊆ J.fill := fun q hq h => connectedComponentIn_subset _ _ h hq
        exact hsub h1
      exact hJ.2.1 h2
    · exact (sJ.mem w ⟨h, lt_of_le_of_lt hw.1.2 hσ⟩).1
  · obtain ⟨j, hj, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos w.im 0
    rw [zsmul_eq_mul] at hj
    refine ⟨w + (j : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ, ?_, sJ.per w j⟩
    have e : w + (j : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ = w + ((j * (2 * π) : ℝ) : ℂ) * Complex.I := by
      unfold IGBlueprint.Lib.N79_1RingEdge.τ; push_cast; ring
    rw [e]
    constructor
    · simpa using hw
    · have h1 : (w + ((j * (2 * π) : ℝ) : ℂ) * Complex.I).im = w.im + j * (2 * π) := by simp
      show (w + ((j * (2 * π) : ℝ) : ℂ) * Complex.I).im ∈ Icc 0 (2 * π)
      rw [h1]
      exact ⟨hj.1, by linarith [hj.2]⟩

lemma fin_value (J : AnnularCut) (hJ : J.marked) {w : ℂ} (hw : w.re ∈ Ico 0 J.modulus) :
    pt (value (J.logPoint w)) = J.logPoint w := by
  have h := (IGBlueprint.QGrow.strip_facts J hJ).fin w hw
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 h
  rw [← hx]; rfl

lemma inj_shift (J : AnnularCut) (hJ : J.marked) {w w' : ℂ} (hw : w ∈ J.openStrip) (hw' : w' ∈ J.openStrip)
    (h : J.logPoint w = J.logPoint w') : ∃ n : ℤ, w' = w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I := by
  obtain ⟨n, hn⟩ := ((IGBlueprint.QGrow.strip_facts J hJ).inj w hw w' hw').1 (by rw [h])
  refine ⟨n, ?_⟩
  rw [hn]; unfold IGBlueprint.Lib.N79_1RingEdge.τ; push_cast; ring

/-- The image of an open part of the strip is open. -/
lemma open_image (J : AnnularCut) (hJ : J.marked) {U : Set ℂ} (hU : IsOpen U) (hUs : U ⊆ J.openStrip) :
    IsOpen ((fun w => value (J.logPoint w)) '' U) := by
  have sJ := IGBlueprint.QGrow.strip_facts J hJ
  set f : ℂ → ℂ := fun w => value (J.logPoint w) with hf
  have hfi : ∀ w0, InjOn f (U ∩ ball w0 π) := by
    intro w0 a ha b hb hab
    obtain ⟨n, hn⟩ := (sJ.inj a (hUs ha.1) b (hUs hb.1)).1 hab
    have hd : dist b a < 2 * π := by
      have h1 := mem_ball.1 ha.2
      have h2 := mem_ball'.1 hb.2
      have h3 := dist_triangle b w0 a
      rw [dist_comm w0 b] at h2
      rw [dist_comm a w0] at h1
      linarith
    have hn0 : n = 0 := by
      have e : b - a = (n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ := by rw [hn]; ring
      have e1 : dist b a = |(n : ℝ)| * (2 * π) := by
        rw [dist_eq_norm, e]
        unfold IGBlueprint.Lib.N79_1RingEdge.τ
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        norm_num
      rw [e1] at hd
      have hj1 : |(n : ℝ)| < 1 := by
        have := Real.two_pi_pos
        nlinarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
    rw [hn, hn0]; simp
  have e : f '' U = ⋃ w0 ∈ U, f '' (U ∩ ball w0 π) := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact mem_iUnion₂.2 ⟨w, hw, w, ⟨hw, mem_ball_self Real.pi_pos⟩, rfl⟩
    · exact iUnion₂_subset fun w0 _ => image_mono inter_subset_left
  rw [e]
  refine isOpen_biUnion fun w0 _ => ?_
  exact SmallGammaGeodesics.CC.isOpen_image_conf (hU.inter isOpen_ball)
    (sJ.diff.mono (inter_subset_left.trans hUs)) (hfi w0)

/-! ### the map of the strips -/
/-- A continuous `Φ` which reads the strip of `J` in the strip of `I` is holomorphic. -/
theorem holo {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {Φ : ℂ → ℂ} (hΦc : ContinuousOn Φ J.openStrip)
    (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) :
    DifferentiableOn ℂ Φ J.openStrip := by
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have sJ := IGBlueprint.QGrow.strip_facts J hJ
  have hJo : IsOpen J.openStrip := isOpen_S 0 J.modulus
  have hIo : IsOpen I.openStrip := isOpen_S 0 I.modulus
  intro w0 hw0
  set f : ℂ → ℂ := fun w => value (I.logPoint w) with hf
  set B : Set ℂ := I.openStrip ∩ ball (Φ w0) π with hB
  have hBo : IsOpen B := hIo.inter isOpen_ball
  have hfd : DifferentiableOn ℂ f B := sI.diff.mono inter_subset_left
  have hfi : InjOn f B := by
    intro a ha b hb hab
    obtain ⟨n, hn⟩ := (sI.inj a ha.1 b hb.1).1 hab
    have hd : dist b a < 2 * π := by
      have h1 := mem_ball.1 ha.2
      have h2 := mem_ball'.1 hb.2
      have h3 := dist_triangle b (Φ w0) a
      rw [dist_comm (Φ w0) b] at h2
      rw [dist_comm a (Φ w0)] at h1
      linarith
    have hn0 : n = 0 := by
      have e : b - a = (n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ := by rw [hn]; ring
      have e1 : dist b a = |(n : ℝ)| * (2 * π) := by
        rw [dist_eq_norm, e]
        unfold IGBlueprint.Lib.N79_1RingEdge.τ
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        norm_num
      rw [e1] at hd
      have hj1 : |(n : ℝ)| < 1 := by
        have := Real.two_pi_pos
        nlinarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
    rw [hn, hn0]; simp
  set g := Function.invFunOn f B with hg
  have hgf : ∀ w ∈ B, g (f w) = w := fun w hw => hfi.leftInvOn_invFunOn hw
  have hmemB : Φ w0 ∈ B := ⟨(hΦ w0 hw0).1, mem_ball_self Real.pi_pos⟩
  have hy : f (Φ w0) ∈ f '' B := mem_image_of_mem _ hmemB
  have hyo : IsOpen (f '' B) := SmallGammaGeodesics.CC.isOpen_image_conf hBo hfd hfi
  have hgd : DifferentiableAt ℂ g (f (Φ w0)) := by
    have hfg : g (f (Φ w0)) = Φ w0 := hgf _ hmemB
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hfd hfi hgf hy).differentiableAt
  have heq : ∀ w ∈ J.openStrip, f (Φ w) = value (J.logPoint w) := fun w hw => by
    simp only [hf]; rw [(hΦ w hw).2]
  have hfJ : DifferentiableAt ℂ (fun w => value (J.logPoint w)) w0 := sJ.diff.differentiableAt (hJo.mem_nhds hw0)
  have hcomp : DifferentiableAt ℂ (fun w => g (value (J.logPoint w))) w0 := by
    rw [heq w0 hw0] at hgd
    exact DifferentiableAt.comp w0 (g := g) hgd hfJ
  refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hnear : ∀ᶠ w in 𝓝 w0, w ∈ J.openStrip ∧ Φ w ∈ ball (Φ w0) π := by
    refine (hJo.eventually_mem hw0).and ?_
    exact (hΦc.continuousAt (hJo.mem_nhds hw0)).eventually_mem (ball_mem_nhds _ Real.pi_pos)
  filter_upwards [hnear] with w hw
  rw [← heq w hw.1, hgf _ ⟨(hΦ w hw.1).1, hw.2⟩]

/-- The turning of `Φ` over a period is one integer for the whole strip. -/
theorem turning {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {Φ : ℂ → ℂ} (hΦc : ContinuousOn Φ J.openStrip)
    (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) :
    ∃ k : ℤ, ∀ w ∈ J.openStrip, Φ (w + (2 * π : ℝ) * Complex.I) = Φ w + ((k * (2 * π) : ℝ) : ℂ) * Complex.I := by
  have sJ := IGBlueprint.QGrow.strip_facts J hJ
  have hsh : ∀ w ∈ J.openStrip, w + (2 * π : ℝ) * Complex.I ∈ J.openStrip := by
    intro w hw
    simpa [AnnularCut.openStrip] using hw
  have hint : ∀ w ∈ J.openStrip, ∃ n : ℤ,
      Φ (w + (2 * π : ℝ) * Complex.I) = Φ w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I := by
    intro w hw
    refine inj_shift I hI (hΦ w hw).1 (hΦ _ (hsh w hw)).1 ?_
    rw [(hΦ w hw).2, (hΦ _ (hsh w hw)).2]
    have h := sJ.per w 1
    have e : w + ((1 : ℤ) : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ = w + (2 * π : ℝ) * Complex.I := by
      unfold IGBlueprint.Lib.N79_1RingEdge.τ; push_cast; ring
    rw [e] at h
    exact h.symm
  set g : ℂ → ℝ := fun w => (Φ (w + (2 * π : ℝ) * Complex.I) - Φ w).im / (2 * π) with hg
  have hπ := Real.two_pi_pos
  have hgn : ∀ w ∈ J.openStrip, ∀ n : ℤ,
      Φ (w + (2 * π : ℝ) * Complex.I) = Φ w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I → g w = n := by
    intro w _ n h
    have h1 : (Φ (w + (2 * π : ℝ) * Complex.I) - Φ w).im = n * (2 * π) := by
      rw [h, add_sub_cancel_left]; simp
    simp only [hg]
    rw [h1, mul_div_assoc, div_self hπ.ne', mul_one]
  have hgc : ContinuousOn g J.openStrip := by
    refine ContinuousOn.div_const (Complex.continuous_im.comp_continuousOn (ContinuousOn.sub ?_ hΦc)) _
    exact hΦc.comp (by fun_prop) hsh
  have hpre : IsPreconnected J.openStrip := ((convex_Ioo 0 J.modulus).linear_preimage Complex.reLm).isPreconnected
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have hw0 : ((J.modulus / 2 : ℝ) : ℂ) ∈ J.openStrip := by
    show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
    rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := hint _ hw0
  refine ⟨k, fun w hw => ?_⟩
  obtain ⟨n, hn⟩ := hint w hw
  have hnk : n = k := by
    by_contra hne
    have h1 := hgn w hw n hn
    have h2 := hgn _ hw0 k hk
    have key : ∀ a ∈ J.openStrip, ∀ b ∈ J.openStrip, ∀ p q : ℤ, g a = p → g b = q → p < q → False := by
      intro a ha b hb p q hp hq hpq
      have hc : (p : ℝ) + 1 / 2 ∈ Icc (g a) (g b) := by
        have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
        rw [hp, hq]; exact ⟨by linarith, by linarith⟩
      obtain ⟨c, hc, hgc'⟩ := hpre.intermediate_value ha hb hgc hc
      obtain ⟨j, hj⟩ := hint c hc
      rw [hgn c hc j hj] at hgc'
      have h3 : (2 * j : ℤ) = 2 * p + 1 := by
        have : (2 : ℝ) * j = 2 * p + 1 := by linarith
        exact_mod_cast this
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact key w hw _ hw0 n k h1 h2 h
    · exact key _ hw0 w hw k n h2 h1 h
  rw [hn, hnk]

end IGBlueprint.CutRefDepth

end

end
