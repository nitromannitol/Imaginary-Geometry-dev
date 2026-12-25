import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# The turning number of a simple loop is odd

`turning_odd`: for a `τ`-periodic simple loop `c`, a continuous argument of the secant
`c (u + δ) - c u` changes over one period by an odd multiple of `2π`. In particular it does not
vanish. The proof follows the argument of `c t - c s` round the region `δ ≤ t - s ≤ τ - δ`.
-/

set_option autoImplicit false
noncomputable section

open Set Complex Real

namespace IGBlueprint.Lib.PrintedEscape

/-- A continuous argument of a function on the plane without zeros. -/
theorem exists_arg_plane {F : ℝ × ℝ → ℂ} (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) :
    ∃ Θ : ℝ × ℝ → ℝ, Continuous Θ ∧ ∀ x, F x = ‖F x‖ * Complex.exp (Θ x * I) := by
  let f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨F x, h0 x⟩, hF.subtype_mk _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.log (F 0)) (Subtype.ext (Complex.exp_log (h0 0)))
  refine ⟨fun x => (L x).im, continuous_im.comp L.continuous, fun x => ?_⟩
  have h : Complex.exp (L x) = F x := congrArg Subtype.val (congrFun hL x)
  rw [← h, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, re_add_im]

/-- Two continuous arguments which differ by a constant rotation change by the same amount. -/
theorem arg_change_eq {α β : ℝ → ℝ} {a b : ℝ} {C : ℂ} (hab : a ≤ b)
    (hα : ContinuousOn α (Icc a b)) (hβ : ContinuousOn β (Icc a b))
    (h : ∀ x ∈ Icc a b, Complex.exp (α x * I) = C * Complex.exp (β x * I)) :
    α b - α a = β b - β a := by
  set d : ℝ → ℝ := fun x => (α x - β x) - (α a - β a) with hd
  have hdc : ContinuousOn d (Icc a b) := (hα.sub hβ).sub continuousOn_const
  have hC : ∀ x ∈ Icc a b, Complex.exp (((α x - β x : ℝ) : ℂ) * I) = C := by
    intro x hx
    rw [ofReal_sub, sub_mul, Complex.exp_sub, h x hx,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have h1 : ∀ x ∈ Icc a b, Complex.exp ((d x : ℂ) * I) = 1 := by
    intro x hx
    rw [hd]
    dsimp only
    rw [ofReal_sub, sub_mul, Complex.exp_sub, hC x hx, ← hC a (left_mem_Icc.2 hab),
      div_self (Complex.exp_ne_zero _)]
  have key : ∀ y : ℝ, y ∈ d '' Icc a b → Complex.exp ((y : ℂ) * I) = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact h1 x hx
  have d0 : d a = 0 := sub_self _
  have db : d b = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 b (right_mem_Icc.2 hab))
    have hn' : d b = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have hn0 : n ≠ 0 := fun h => hne (by rw [hn', h]; simp)
    have hneg : Complex.exp ((π : ℂ) * I) ≠ 1 := by
      rw [Complex.exp_pi_mul_I]; norm_num
    have hneg' : Complex.exp (((-π : ℝ) : ℂ) * I) ≠ 1 := by
      rw [ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rcases lt_or_gt_of_ne hn0 with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hmem : -π ∈ d '' Icc a b := intermediate_value_Icc' hab hdc
        ⟨by rw [hn']; nlinarith [pi_pos], by rw [d0]; linarith [pi_pos]⟩
      exact hneg' (key _ hmem)
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      have hmem : π ∈ d '' Icc a b := intermediate_value_Icc hab hdc
        ⟨by rw [d0]; exact pi_pos.le, by rw [hn']; nlinarith [pi_pos]⟩
      exact hneg (key _ hmem)
  have := db
  simp only [hd] at this
  linarith

/-- **The turning number is odd**, if the chord map of the boundary of the region
`0 ≤ s`, `t ≤ τ`, `δ ≤ t - s ≤ τ - δ` extends without zeros. -/
theorem turning_odd_of_ext {c : ℝ → ℂ} {θ : ℝ → ℝ} {τ δ : ℝ} {G : ℝ × ℝ → ℂ} (hδ : 0 < δ)
    (h2 : 2 * δ ≤ τ) (hp : Function.Periodic c τ) (hθ : Continuous θ)
    (harg : ∀ u, c (u + δ) - c u = ‖c (u + δ) - c u‖ * Complex.exp (θ u * I))
    (hG : Continuous G) (hG0 : ∀ x, G x ≠ 0)
    (hGb : ∀ s t, 0 ≤ s → t ≤ τ → δ ≤ t - s → t - s ≤ τ - δ →
      s = 0 ∨ t = τ ∨ t - s = δ ∨ t - s = τ - δ → G (s, t) = c t - c s) :
    ∃ j : ℤ, θ τ - θ 0 = 2 * π * (2 * j + 1) := by
  have hτ : 0 < τ := by linarith
  set F : ℝ × ℝ → ℂ := fun x => G (x.1, x.1 + x.2) with hF
  have hFc : Continuous F := hG.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))
  obtain ⟨Θ, hΘc, hΘ⟩ := exists_arg_plane hFc fun x => hG0 _
  have val : ∀ s w : ℝ, δ ≤ w → w ≤ τ - δ → 0 ≤ s → s ≤ τ - w →
      s = 0 ∨ s = τ - w ∨ w = δ ∨ w = τ - δ → F (s, w) = c (s + w) - c s := by
    intro s w h1 h3 h4 h5 hb
    have e : s + w - s = w := by ring
    refine hGb s (s + w) h4 (by linarith) (by rwa [e]) (by rwa [e]) ?_
    rw [e]
    rcases hb with hb | hb | hb | hb
    · exact Or.inl hb
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl hb))
    · exact Or.inr (Or.inr (Or.inr hb))
  have hn : ∀ x, (‖F x‖ : ℂ) ≠ 0 := fun x => by
    rw [ofReal_ne_zero, norm_ne_zero_iff]; exact hG0 _
  -- the unit vector of a chord
  have unit : ∀ (s w : ℝ) (u : ℝ) (σ : ℂ), δ ≤ w → w ≤ τ - δ → 0 ≤ s → s ≤ τ - w →
      s = 0 ∨ s = τ - w ∨ w = δ ∨ w = τ - δ → ‖σ‖ = 1 →
      c (s + w) - c s = σ * (c (u + δ) - c u) →
      Complex.exp (Θ (s, w) * I) = σ * Complex.exp (θ u * I) := by
    intro s w u σ h1 h3 h4 h5 hb hσ h
    have hv := val s w h1 h3 h4 h5 hb
    refine mul_left_cancel₀ (hn (s, w)) ?_
    rw [← hΘ (s, w), hv, h]
    conv_lhs => rw [harg u]
    rw [norm_mul, hσ, one_mul]
    ring
  have hδ' : δ ≤ τ - δ := by linarith
  -- the side `t = s + δ`
  have side1 : Θ (τ - δ, δ) - Θ (0, δ) = θ (τ - δ) - θ 0 := by
    refine arg_change_eq (α := fun s => Θ (s, δ)) (C := 1) (by linarith)
      (hΘc.comp (continuous_id.prodMk continuous_const)).continuousOn hθ.continuousOn
      fun s hs' => unit s δ s 1 le_rfl hδ' hs'.1 hs'.2 (Or.inr (Or.inr (Or.inl rfl))) norm_one
        (one_mul _).symm
  -- the sides `t = τ` and `s = 0`
  have side2 : Θ (τ - δ, τ - (τ - δ)) - Θ (δ, τ - δ) = Θ (0, τ - δ) - Θ (0, δ) := by
    refine arg_change_eq (α := fun s => Θ (s, τ - s)) (β := fun s => Θ (0, s)) (C := -1) hδ'
      (hΘc.comp (continuous_id.prodMk (continuous_const.sub continuous_id))).continuousOn
      (hΘc.comp (continuous_const.prodMk continuous_id)).continuousOn fun s hs' => ?_
    have e1 : F (s, τ - s) = -F (0, s) := by
      have e3 : c (s + (τ - s)) = c 0 := by
        rw [show s + (τ - s) = 0 + τ by ring]; exact hp 0
      rw [val s (τ - s) (by linarith [hs'.2]) (by linarith [hs'.1]) (by linarith [hs'.1])
        (by linarith) (Or.inr (Or.inl (by ring))),
        val 0 s hs'.1 hs'.2 le_rfl (by linarith [hs'.2]) (Or.inl rfl), zero_add, e3]
      ring
    refine mul_left_cancel₀ (hn (0, s)) ?_
    have := hΘ (s, τ - s)
    rw [e1, norm_neg] at this
    rw [← this]
    conv_lhs => rw [hΘ (0, s)]
    ring
  -- the side `t = s + τ - δ`
  have side3 : Θ (δ, τ - δ) - Θ (0, τ - δ) = θ τ - θ (τ - δ) := by
    have := arg_change_eq (α := fun s => Θ (s, τ - δ)) (β := fun s => θ (s + (τ - δ)))
      (C := -1) hδ.le (hΘc.comp (continuous_id.prodMk continuous_const)).continuousOn
      (hθ.comp (continuous_id.add continuous_const)).continuousOn fun s hs' => by
        refine unit s (τ - δ) (s + (τ - δ)) (-1) hδ' le_rfl hs'.1 (by linarith [hs'.2])
          (Or.inr (Or.inr (Or.inr rfl))) (by simp) ?_
        have e3 : c (s + (τ - δ) + δ) = c s := by
          rw [show s + (τ - δ) + δ = s + τ by ring]; exact hp s
        rw [e3]; ring
    rwa [show δ + (τ - δ) = τ by ring, zero_add] at this
  rw [show τ - (τ - δ) = δ by ring] at side2
  -- the two corners on `s = 0`
  have hD : Complex.exp (Θ (0, τ - δ) * I) = -1 * Complex.exp (θ (τ - δ) * I) := by
    refine unit 0 (τ - δ) (τ - δ) (-1) hδ' le_rfl le_rfl (by linarith) (Or.inl rfl) (by simp) ?_
    have e3 : c (τ - δ + δ) = c 0 := by
      rw [show τ - δ + δ = 0 + τ by ring]; exact hp 0
    rw [zero_add, e3]; ring
  have hA : Complex.exp (Θ (0, δ) * I) = 1 * Complex.exp (θ τ * I) := by
    refine unit 0 δ τ 1 le_rfl hδ' le_rfl (by linarith) (Or.inl rfl) norm_one ?_
    have e3 : c (τ + δ) = c δ := by rw [add_comm]; exact hp δ
    have e4 : c τ = c 0 := by simpa using hp 0
    rw [zero_add, e3, e4, one_mul]
  set X : ℝ := (θ τ - θ (τ - δ)) + (Θ (0, τ - δ) - Θ (0, δ)) with hX
  have hXe : Complex.exp ((X : ℂ) * I) = Complex.exp ((π : ℂ) * I) := by
    rw [Complex.exp_pi_mul_I, hX, ofReal_add, ofReal_sub, ofReal_sub, add_mul, sub_mul, sub_mul,
      Complex.exp_add, Complex.exp_sub, Complex.exp_sub, hD, hA]
    have h1 := Complex.exp_ne_zero (θ τ * I)
    have h3 := Complex.exp_ne_zero (θ (τ - δ) * I)
    field_simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hXe
  have hXn : X = π + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  refine ⟨n, ?_⟩
  have h2X : θ τ - θ 0 = 2 * X := by
    rw [hX]; linarith
  rw [h2X, hXn]; ring

/-- The point of the region `0 ≤ s`, `t ≤ τ`, `δ ≤ t - s ≤ τ - δ` to which a pair is moved. -/
def clamp (τ δ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (min x.1 (τ - max δ (min (x.2 - x.1) (τ - δ)))),
    max 0 (min x.1 (τ - max δ (min (x.2 - x.1) (τ - δ)))) + max δ (min (x.2 - x.1) (τ - δ)))

theorem continuous_clamp (τ δ : ℝ) : Continuous (clamp τ δ) := by
  unfold clamp
  fun_prop

theorem clamp_mem {τ δ : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ τ) (x : ℝ × ℝ) :
    0 ≤ (clamp τ δ x).1 ∧ (clamp τ δ x).2 ≤ τ ∧ δ ≤ (clamp τ δ x).2 - (clamp τ δ x).1 ∧
      (clamp τ δ x).2 - (clamp τ δ x).1 ≤ τ - δ := by
  unfold clamp
  dsimp only
  set w := max δ (min (x.2 - x.1) (τ - δ)) with hw
  have h1 : δ ≤ w := le_max_left _ _
  have h3 : w ≤ τ - δ := max_le (by linarith) (min_le_right _ _)
  have h4 : max 0 (min x.1 (τ - w)) ≤ τ - w := max_le (by linarith) (min_le_right _ _)
  exact ⟨le_max_left _ _, by linarith, by linarith, by linarith⟩

theorem clamp_of_mem {τ δ s t : ℝ} (h0 : 0 ≤ s) (h1 : t ≤ τ) (h2 : δ ≤ t - s)
    (h3 : t - s ≤ τ - δ) : clamp τ δ (s, t) = (s, t) := by
  unfold clamp
  dsimp only
  rw [min_eq_left h3, max_eq_right h2, min_eq_left (by linarith : s ≤ τ - (t - s)),
    max_eq_right h0, add_sub_cancel]

/-- **The turning number of a simple loop is odd.** -/
theorem turning_odd {c : ℝ → ℂ} {θ : ℝ → ℝ} {τ δ : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ τ)
    (hc : Continuous c) (hp : Function.Periodic c τ)
    (hs : ∀ s t, c s = c t → ∃ k : ℤ, t - s = k * τ) (hθ : Continuous θ)
    (harg : ∀ u, c (u + δ) - c u = ‖c (u + δ) - c u‖ * Complex.exp (θ u * I)) :
    ∃ j : ℤ, θ τ - θ 0 = 2 * π * (2 * j + 1) := by
  have hτ : 0 < τ := by linarith
  refine turning_odd_of_ext (G := fun x => c (clamp τ δ x).2 - c (clamp τ δ x).1) hδ h2 hp hθ
    harg ((hc.comp (continuous_snd.comp (continuous_clamp τ δ))).sub
      (hc.comp (continuous_fst.comp (continuous_clamp τ δ)))) (fun x h => ?_)
    fun s t h0 h1 h3 h4 _ => by
      show c (clamp τ δ (s, t)).2 - c (clamp τ δ (s, t)).1 = _
      rw [clamp_of_mem h0 h1 h3 h4]
  obtain ⟨-, -, h3, h4⟩ := clamp_mem hδ h2 x
  obtain ⟨k, hk⟩ := hs _ _ (sub_eq_zero.1 h).symm
  rw [hk] at h3 h4
  have hk0 : (0 : ℝ) < k := by
    by_contra hle
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hτ.le
    linarith
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    exact_mod_cast this
  have := le_mul_of_one_le_left hτ.le hk1
  linarith

end IGBlueprint.Lib.PrintedEscape
