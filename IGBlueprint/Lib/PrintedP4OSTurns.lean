import Mathlib

/-!
# Finitely many full turns

A ray `z + exp ∘ l` with an injective continuous logarithm `l`, seen from a connected set `V` off the ray: up to any
time it is an initial stretch followed by finitely many simple stretches, and the initial stretch is either simple or
stays away from `V`.  The point is that self-contacts need a full turn, so that near the starting point they make loops
about it.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedTurns

open Set Filter Topology Metric Complex
open scoped Real

/-- `γ - w` has a continuous logarithm on `[p, q]` whose increment is `n`. -/
def Turning (γ : ℝ → ℂ) (p q : ℝ) (w n : ℂ) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L (Icc p q) ∧ (∀ u ∈ Icc p q, exp (L u) = γ u - w) ∧ L q - L p = n

theorem turning_move {γ : ℝ → ℂ} {p q : ℝ} {w w' n : ℂ} (_hpq : p ≤ q) (hc : ContinuousOn γ (Icc p q))
    (hloop : γ p = γ q) (hw : ∀ u ∈ Icc p q, ‖w - w'‖ < ‖γ u - w‖) (h : Turning γ p q w n) :
    Turning γ p q w' n := by
  obtain ⟨L, hL, he, hn⟩ := h
  have h0 : ∀ u ∈ Icc p q, γ u - w ≠ 0 := fun u hu =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (hw u hu))
  set x : ℝ → ℂ := fun u => (w - w') / (γ u - w) with hx
  have hx1 : ∀ u ∈ Icc p q, ‖x u‖ < 1 := fun u hu => by
    rw [hx]
    dsimp only
    rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 u hu))]
    exact hw u hu
  have hsl : ∀ u ∈ Icc p q, 1 + x u ∈ slitPlane := fun u hu => by
    refine Or.inl ?_
    have h1 := (abs_re_le_norm (x u)).trans_lt (hx1 u hu)
    have h2 := (abs_lt.1 h1).1
    rw [add_re, one_re]
    linarith
  have hxc : ContinuousOn x (Icc p q) := continuousOn_const.div (hc.sub continuousOn_const) h0
  refine ⟨fun u => L u + log (1 + x u), hL.add ((continuousOn_const.add hxc).clog hsl), fun u hu => ?_, ?_⟩
  · have h1 := h0 u hu
    rw [exp_add, he u hu, exp_log (slitPlane_ne_zero (hsl u hu)), hx]
    dsimp only
    rw [mul_add, mul_one, mul_div_cancel₀ _ h1]
    ring
  · have : x q = x p := by simp only [hx, hloop]
    dsimp only
    rw [this, ← hn]
    ring

theorem turning_unique {γ : ℝ → ℂ} {p q : ℝ} {w n n' : ℂ} (hpq : p ≤ q) (h : Turning γ p q w n)
    (h' : Turning γ p q w n') : n = n' := by
  obtain ⟨L, hL, he, hn⟩ := h
  obtain ⟨L', hL', he', hn'⟩ := h'
  have hk : ∀ u ∈ Icc p q, ∃ k : ℤ, L u - L' u = k * (2 * π * I) := fun u hu => by
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 ((he u hu).trans (he' u hu).symm)
    exact ⟨k, by rw [hk]; ring⟩
  obtain ⟨a, ha⟩ := hk p (left_mem_Icc.2 hpq)
  obtain ⟨b, hb⟩ := hk q (right_mem_Icc.2 hpq)
  set g : ℝ → ℝ := fun u => (L u - L' u).im / (2 * π) with hg
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hgk : ∀ (u : ℝ) (k : ℤ), L u - L' u = k * (2 * π * I) → g u = k := fun u k h => by
    rw [hg]
    dsimp only
    rw [h]
    simp [mul_im, h2π.ne']
  have hgc : ContinuousOn g (Icc p q) := (continuous_im.comp_continuousOn (hL.sub hL')).div_const _
  have hab : a = b := by
    by_contra hne
    have mid : ∃ u ∈ Icc p q, g u = (min a b : ℤ) + 1 / 2 := by
      have h1 : ((min a b : ℤ) : ℝ) + 1 ≤ ((max a b : ℤ) : ℝ) := by
        have : min a b + 1 ≤ max a b := by omega
        exact_mod_cast this
      have hmem : ((min a b : ℤ) : ℝ) + 1 / 2 ∈ uIcc (g p) (g q) := by
        rw [hgk p a ha, hgk q b hb, mem_uIcc]
        rcases le_total a b with hle | hle
        · rw [min_eq_left hle] at h1 ⊢
          rw [max_eq_right hle] at h1
          left
          constructor <;> linarith
        · rw [min_eq_right hle] at h1 ⊢
          rw [max_eq_left hle] at h1
          right
          constructor <;> linarith
      have hgc' : ContinuousOn g (uIcc p q) := by rwa [uIcc_of_le hpq]
      obtain ⟨u, hu, hgu⟩ := intermediate_value_uIcc hgc' hmem
      exact ⟨u, by rwa [uIcc_of_le hpq] at hu, hgu⟩
    obtain ⟨u, hu, hgu⟩ := mid
    obtain ⟨k, hk'⟩ := hk u hu
    rw [hgk u k hk'] at hgu
    have : (2 : ℤ) * k = 2 * min a b + 1 := by
      have : (2 : ℝ) * k = 2 * ((min a b : ℤ) : ℝ) + 1 := by linarith
      exact_mod_cast this
    omega
  rw [← hn, ← hn']
  have : L q - L' q = L p - L' p := by rw [ha, hb, hab]
  linear_combination this

/-- A loop close to `z` which turns about `z` keeps a connected set reaching far from `z` away from `z`. -/
theorem away_of_loop {z : ℂ} {l : ℝ → ℂ} {p q : ℝ} (hpq : p < q) (hc : ContinuousOn l (Icc p q))
    (hi : InjOn l (Icc p q)) (hloop : exp (l p) = exp (l q)) {V : Set ℂ} (hV : IsPreconnected V)
    (hVl : ∀ u ∈ Icc p q, exp (l u) + z ∉ V) {z0 : ℂ} (h0 : z0 ∈ V) (hfar : ∀ u ∈ Icc p q, ‖exp (l u)‖ < ‖z0 - z‖) :
    ∃ r > 0, Disjoint V (ball z r) := by
  set γ : ℝ → ℂ := fun u => exp (l u) + z with hγ
  have hγc : ContinuousOn γ (Icc p q) := (continuous_exp.comp_continuousOn hc).add continuousOn_const
  have hγl : γ p = γ q := by simp only [hγ, hloop]
  have hsub : ∀ u, γ u - z = exp (l u) := fun u => by rw [hγ]; ring
  have hturn : Turning γ p q z (l q - l p) := ⟨l, hc, fun u _ => (hsub u).symm, rfl⟩
  have hn : l q - l p ≠ 0 := fun h => by
    have := hi (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) (sub_eq_zero.1 h).symm
    exact hpq.ne this
  have hz0 : Turning γ p q z0 0 := by
    have hne : z - z0 ≠ 0 := fun h => by
      have h1 := hfar p (left_mem_Icc.2 hpq.le)
      rw [show z0 - z = 0 by linear_combination -h, norm_zero] at h1
      exact (norm_nonneg _).not_gt h1
    have h1 : Turning (fun _ => γ p) p q z0 0 := by
      refine ⟨fun _ => log (γ p - z0), continuousOn_const, fun _ _ => exp_log ?_, sub_self _⟩
      intro h
      exact hVl p (left_mem_Icc.2 hpq.le) (by
        rw [show exp (l p) + z = z0 by rw [hγ] at h; linear_combination h]
        exact h0)
    have h2 : Turning (fun _ => z) p q z0 0 :=
      ⟨fun _ => log (z - z0), continuousOn_const, fun _ _ => exp_log hne, sub_self _⟩
    obtain ⟨L, hL, he, hLn⟩ := h2
    set x : ℝ → ℂ := fun u => exp (l u) / (z - z0) with hx
    have hx1 : ∀ u ∈ Icc p q, ‖x u‖ < 1 := fun u hu => by
      rw [hx]
      dsimp only
      rw [norm_div, div_lt_one (norm_pos_iff.2 hne), norm_sub_rev z z0]
      exact hfar u hu
    have hsl : ∀ u ∈ Icc p q, 1 + x u ∈ slitPlane := fun u hu => by
      refine Or.inl ?_
      have h3 := (abs_lt.1 ((abs_re_le_norm (x u)).trans_lt (hx1 u hu))).1
      rw [add_re, one_re]
      linarith
    have hxc : ContinuousOn x (Icc p q) := (continuous_exp.comp_continuousOn hc).div_const _
    refine ⟨fun u => L u + log (1 + x u), hL.add ((continuousOn_const.add hxc).clog hsl), fun u hu => ?_, ?_⟩
    · rw [exp_add, he u hu, exp_log (slitPlane_ne_zero (hsl u hu)), hx, hγ]
      dsimp only
      rw [mul_add, mul_one, mul_div_cancel₀ _ hne]
      ring
    · have : x q = x p := by simp only [hx, hloop]
      dsimp only
      rw [this]
      linear_combination hLn
  have hne0 : ∀ w ∈ V, ∀ u ∈ Icc p q, γ u - w ≠ 0 := fun w hw u hu h => by
    refine hVl u hu ?_
    have h1 : γ u = w := sub_eq_zero.1 h
    have h2 : exp (l u) + z = w := h1
    rw [h2]
    exact hw
  -- a small ball about a point of `V` over which the turning number does not change
  have near : ∀ w ∈ V, ∃ d > 0, ∀ w' ∈ ball w d, ∀ n, (Turning γ p q w n ↔ Turning γ p q w' n) := by
    intro w hw
    obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq.le)
      ((hγc.sub (continuousOn_const (c := w))).norm)
    have hd : 0 < ‖γ u0 - w‖ := norm_pos_iff.2 (hne0 w hw u0 hu0)
    refine ⟨‖γ u0 - w‖ / 3, by positivity, fun w' hw' n => ?_⟩
    rw [mem_ball, dist_eq_norm] at hw'
    have hb : ∀ u ∈ Icc p q, ‖γ u0 - w‖ ≤ ‖γ u - w‖ := fun u hu => hmin hu
    refine ⟨turning_move hpq.le hγc hγl fun u hu => ?_, turning_move hpq.le hγc hγl fun u hu => ?_⟩
    · have := hb u hu
      rw [norm_sub_rev]
      linarith
    · have h1 := hb u hu
      have h2 : ‖γ u - w‖ ≤ ‖γ u - w'‖ + ‖w' - w‖ := by
        calc ‖γ u - w‖ = ‖(γ u - w') + (w' - w)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      linarith
  have all0 : ∀ w ∈ V, Turning γ p q w 0 := by
    set S : Set ℂ := {w | ∃ d > 0, ∀ w' ∈ ball w d, Turning γ p q w' 0} with hS
    set T : Set ℂ := {w | ∃ d > 0, ∀ w' ∈ ball w d, ¬ Turning γ p q w' 0} with hT
    have hopen : ∀ Q : ℂ → Prop, IsOpen {w | ∃ d > 0, ∀ w' ∈ ball w d, Q w'} := fun Q => by
      rw [Metric.isOpen_iff]
      rintro w ⟨d, hd, h⟩
      refine ⟨d / 2, by positivity, fun y hy => ⟨d / 2, by positivity, fun w' hw' => h w' ?_⟩⟩
      rw [mem_ball] at hy hw' ⊢
      linarith [dist_triangle w' y w]
    have hcov : V ⊆ S ∪ T := fun w hw => by
      obtain ⟨d, hd, h⟩ := near w hw
      by_cases h0' : Turning γ p q w 0
      · exact Or.inl ⟨d, hd, fun w' hw' => (h w' hw' 0).1 h0'⟩
      · exact Or.inr ⟨d, hd, fun w' hw' h1 => h0' ((h w' hw' 0).2 h1)⟩
    have hdisj : Disjoint S T := disjoint_left.2 fun w ⟨d, hd, h⟩ ⟨d', hd', h'⟩ =>
      h' w (mem_ball_self hd') (h w (mem_ball_self hd))
    have hmem : z0 ∈ S := by
      obtain ⟨d, hd, h⟩ := near z0 h0
      exact ⟨d, hd, fun w' hw' => (h w' hw' 0).1 hz0⟩
    have := hV.subset_left_of_subset_union (hopen _) (hopen _) hdisj hcov ⟨z0, h0, hmem⟩
    intro w hw
    obtain ⟨d, hd, h⟩ := this hw
    exact h w (mem_ball_self hd)
  obtain ⟨u1, hu1, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq.le)
    ((continuous_exp.comp_continuousOn hc).norm)
  refine ⟨‖exp (l u1)‖, norm_pos_iff.2 (exp_ne_zero _), disjoint_left.2 fun w hw hb => ?_⟩
  rw [mem_ball, dist_eq_norm] at hb
  have hwn : Turning γ p q w (l q - l p) := by
    refine turning_move hpq.le hγc hγl (fun u hu => ?_) hturn
    rw [hsub, norm_sub_rev]
    exact hb.trans_le (hmin hu)
  exact hn (turning_unique hpq.le hwn (all0 w hw))

/-- A compact stretch of the ray splits into finitely many simple stretches. -/
theorem simple_stretches {l : ℝ → ℂ} {a t : ℝ} (hat : a ≤ t) (hc : ContinuousOn l (Icc a t)) (hi : InjOn l (Icc a t)) :
    ∃ (n : ℕ) (c : ℕ → ℝ), c 0 = a ∧ c n = t ∧ (∀ i < n, c i < c (i + 1)) ∧
      (∀ i < n, InjOn (fun s => exp (l s)) (Icc (c i) (c (i + 1)))) ∧ ∀ i ≤ n, c i ∈ Icc a t := by
  rcases hat.eq_or_lt with rfl | hat'
  · exact ⟨0, fun _ => a, rfl, rfl, by simp, by simp, fun _ _ => left_mem_Icc.2 le_rfl⟩
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hc) π Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - a) / d)
  have hn0 : (0 : ℝ) < n := (div_pos (sub_pos.2 hat') hd).trans hn
  set m : ℝ := (t - a) / n with hm
  have hm0 : 0 < m := div_pos (sub_pos.2 hat') hn0
  have hmd : m < d := by
    rw [hm, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hd] at hn
    linarith
  set c : ℕ → ℝ := fun i => a + i * m with hcdef
  have hcn : c n = t := by
    rw [hcdef, hm]
    dsimp only
    rw [mul_div_cancel₀ _ hn0.ne']
    ring
  have hmem : ∀ i ≤ n, c i ∈ Icc a t := fun i hi' => by
    have h1 : (i : ℝ) * m ≤ n * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hm0.le
    have h2 : 0 ≤ (i : ℝ) * m := by positivity
    refine ⟨?_, ?_⟩
    · rw [hcdef]
      dsimp only
      linarith
    · rw [← hcn, hcdef]
      dsimp only
      linarith
  have hstep : ∀ i, c (i + 1) = c i + m := fun i => by
    rw [hcdef]
    push_cast
    ring
  refine ⟨n, c, by simp [hcdef], hcn, fun i _ => by rw [hstep]; linarith, fun i hi' s hs s' hs' he => ?_, hmem⟩
  have sub : Icc (c i) (c (i + 1)) ⊆ Icc a t := Icc_subset_Icc (hmem i hi'.le).1 (hmem (i + 1) hi').2
  have hdist : dist (l s) (l s') < π := by
    refine hu s (sub hs) s' (sub hs') ?_
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_sub_le_iff.2 ?_) hmd
    have := hstep i
    constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  refine hi (sub hs) (sub hs') ?_
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 he
  have hk0 : k = 0 := by
    by_contra h
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h2 : ‖(k : ℂ) * (2 * π * I)‖ = |(k : ℝ)| * (2 * π) := by
      rw [norm_mul, norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    rw [dist_eq_norm, hk, add_sub_cancel_left, h2] at hdist
    nlinarith [Real.pi_pos]
  rw [hk, hk0]
  simp

/-- **Finitely many full turns.** Seen from a connected set `V` off the ray up to time `t`, the ray is an initial stretch,
which is simple or stays in a ball about `z` missed by `V`, followed by finitely many simple stretches. -/
theorem finite_turns (z : ℂ) (l : ℝ → ℂ) (t : ℝ) (hc : ContinuousOn l (Iic t)) (hi : InjOn l (Iic t))
    (hl : Tendsto (fun s => (l s).re) atBot atBot) {V : Set ℂ} (hV : IsPreconnected V) (hVne : V.Nonempty)
    (hVF : ∀ s ≤ t, exp (l s) + z ∉ V) (hzV : z ∉ V) :
    ∃ a ≤ t, (InjOn (fun s => exp (l s)) (Iic a) ∨ ∃ r > 0, Disjoint V (ball z r) ∧ ∀ s ≤ a, ‖exp (l s)‖ < r) ∧
      ∃ (n : ℕ) (c : ℕ → ℝ), c 0 = a ∧ c n = t ∧ (∀ i < n, c i < c (i + 1)) ∧
        (∀ i < n, InjOn (fun s => exp (l s)) (Icc (c i) (c (i + 1)))) ∧ ∀ i ≤ n, c i ∈ Icc a t := by
  suffices h : ∃ a ≤ t, InjOn (fun s => exp (l s)) (Iic a) ∨
      ∃ r > 0, Disjoint V (ball z r) ∧ ∀ s ≤ a, ‖exp (l s)‖ < r by
    obtain ⟨a, hat, h⟩ := h
    exact ⟨a, hat, h, simple_stretches hat (hc.mono Icc_subset_Iic_self) (hi.mono Icc_subset_Iic_self)⟩
  by_cases hA : ∃ a ≤ t, InjOn (fun s => exp (l s)) (Iic a)
  · obtain ⟨a, hat, h⟩ := hA
    exact ⟨a, hat, Or.inl h⟩
  have small : ∀ r > 0, ∃ A ≤ t, ∀ s ≤ A, ‖exp (l s)‖ < r := by
    intro r hr
    obtain ⟨A, hA'⟩ := eventually_atBot.1 (hl.eventually_lt_atBot (Real.log r))
    refine ⟨min A t, min_le_right _ _, fun s hs => ?_⟩
    rw [norm_exp, ← Real.exp_log hr]
    exact Real.exp_lt_exp.2 (hA' s (hs.trans (min_le_left _ _)))
  obtain ⟨z0, h0⟩ := hVne
  have hz0 : 0 < ‖z0 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hzV (h ▸ h0))
  obtain ⟨A, hAt, hA'⟩ := small _ hz0
  have : ¬ InjOn (fun s => exp (l s)) (Iic A) := fun h => hA ⟨A, hAt, h⟩
  simp only [InjOn, not_forall] at this
  obtain ⟨s1, h1, s2, h2, he, hne⟩ := this
  obtain ⟨p, q, hpq, hqA, hloop⟩ : ∃ p q, p < q ∧ q ≤ A ∧ exp (l p) = exp (l q) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨s1, s2, h, h2, he⟩
    · exact ⟨s2, s1, h, h1, he.symm⟩
  have sub : Icc p q ⊆ Iic t := fun u hu => hu.2.trans (hqA.trans hAt)
  obtain ⟨r, hr, hd⟩ := away_of_loop (z := z) hpq (hc.mono sub) (hi.mono sub) hloop hV (fun u hu => hVF u (sub hu)) h0
    (fun u hu => hA' u (hu.2.trans hqA))
  obtain ⟨a, hat, ha⟩ := small r hr
  exact ⟨a, hat, Or.inr ⟨r, hr, hd, ha⟩⟩

end IGBlueprint.PrintedIV.OneSidedTurns
