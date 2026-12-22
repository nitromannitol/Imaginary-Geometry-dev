import Mathlib

/-! A continuous injective map of the closed unit disk covers a neighbourhood
of the image of the centre. -/

set_option autoImplicit false
noncomputable section

open Set Metric Complex

namespace IGBlueprint.Lib.N27_5

/-- A nonvanishing continuous function on a simply connected space has a
continuous logarithm. -/
theorem exists_continuous_log {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : A → ℂ) (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    ∃ l : A → ℂ, Continuous l ∧ ∀ a, exp (l a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  let g : C(A, {z : ℂ // z ≠ 0}) := ⟨fun a => ⟨f a, h0 a⟩, hf.subtype_mk h0⟩
  have he : (⟨_, (log (f a₀)).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = g a₀ :=
    Subtype.ext (exp_log (h0 a₀))
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    isCoveringMap_exp.existsUnique_continuousMap_lifts g a₀ (log (f a₀)) he
  exact ⟨F, F.continuous, fun a => congrArg Subtype.val (congrFun hF a)⟩

/-- Two continuous logarithms of one function differ by a constant. -/
theorem log_sub_const {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] (g₁ g₂ : A → ℂ)
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h : ∀ a, exp (g₁ a) = exp (g₂ a)) (a b : A) :
    g₁ a - g₂ a = g₁ b - g₂ b := by
  set c := g₁ a - g₂ a with hc
  have h1 : exp c = 1 := by
    rw [hc, exp_sub, h a, div_self (exp_ne_zero _)]
  have h2 : g₁ = fun x => g₂ x + c :=
    isCoveringMap_exp.eq_of_comp_eq h₁ (h₂.add continuous_const)
      (funext fun x => Subtype.ext (by simp [exp_add, h1, h x])) a (by rw [hc]; ring)
  rw [congrFun h2 b]; ring

theorem mem_interior_image_ball {Φ : ℂ → ℂ} (hc : ContinuousOn Φ (closedBall 0 1))
    (hi : InjOn Φ (closedBall 0 1)) : Φ 0 ∈ interior (Φ '' ball 0 1) := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hSK : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hS : IsCompact (Φ '' sphere 0 1) := (isCompact_sphere 0 1).image_of_continuousOn (hc.mono hSK)
  have h0S : Φ 0 ∉ Φ '' sphere 0 1 := by
    rintro ⟨x, hx, h⟩
    have := hi (hSK hx) h0 h
    subst this
    simp at hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl (Φ 0) h0S
  refine mem_interior.2 ⟨ball (Φ 0) δ, fun y hy => ?_, isOpen_ball, mem_ball_self hδ⟩
  have hyK : y ∈ Φ '' closedBall 0 1 := by
    by_contra hyK
    set ρ : ℂ → ℂ := fun z => z / ((max 1 ‖z‖ : ℝ) : ℂ) with hρ
    have hρc : Continuous ρ := by
      refine continuous_id.div (continuous_ofReal.comp (continuous_const.max continuous_norm))
        fun z => ?_
      exact ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    have hρm : ∀ z, ρ z ∈ closedBall (0 : ℂ) 1 := fun z => by
      have hm : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
      rw [mem_closedBall_zero_iff, hρ]
      simp only [norm_div, norm_real, Real.norm_of_nonneg hm.le]
      exact (div_le_one hm).2 (le_max_right _ _)
    have hρ1 : ∀ z : ℂ, ‖z‖ ≤ 1 → ρ z = z := fun z hz => by simp [hρ, max_eq_left hz]
    obtain ⟨l, hlc, hl⟩ := exists_continuous_log (fun z => Φ (ρ z) - y)
      ((hc.comp_continuous hρc hρm).sub continuous_const)
      (fun z h => hyK ⟨ρ z, hρm z, sub_eq_zero.1 h⟩)
    -- the circle
    set e : ℝ → ℂ := fun θ => exp (θ * I) with he
    have hec : Continuous e := continuous_exp.comp (continuous_ofReal.mul continuous_const)
    have hen : ∀ θ, ‖e θ‖ = 1 := fun θ => norm_exp_ofReal_mul_I θ
    have heK : ∀ θ, e θ ∈ closedBall (0 : ℂ) 1 := fun θ => by simp [hen]
    have heS : ∀ θ, e θ ∈ sphere (0 : ℂ) 1 := fun θ => by simp [hen]
    have he2 : e (2 * Real.pi) = e 0 := by simp [he, exp_two_pi_mul_I]
    have hfar : ∀ θ, δ ≤ ‖Φ (e θ) - Φ 0‖ := fun θ => by
      by_contra h
      exact hball (mem_ball_iff_norm.2 (not_le.1 h)) ⟨_, heS θ, rfl⟩
    have hGne : ∀ θ, Φ (e θ) - Φ 0 ≠ 0 := fun θ h => by
      have := hfar θ; rw [h, norm_zero] at this; linarith
    set w : ℝ → ℂ := fun θ => (Φ 0 - y) / (Φ (e θ) - Φ 0) with hw
    have hw1 : ∀ θ, ‖w θ‖ < 1 := fun θ => by
      rw [hw]
      simp only [norm_div]
      rw [div_lt_one (norm_pos_iff.2 (hGne θ)), norm_sub_rev]
      exact lt_of_lt_of_le (mem_ball_iff_norm.1 hy) (hfar θ)
    have hwc : Continuous w :=
      continuous_const.div ((hc.comp_continuous hec heK).sub continuous_const) hGne
    have hslit : ∀ θ, 1 + w θ ∈ slitPlane := fun θ => mem_slitPlane_of_norm_lt_one (hw1 θ)
    set m : ℝ → ℂ := fun θ => l (e θ) - log (1 + w θ) with hm
    have hmc : Continuous m := (hlc.comp hec).sub ((continuous_const.add hwc).clog hslit)
    have hm2 : m (2 * Real.pi) = m 0 := by simp only [hm, hw, he2]
    have hmexp : ∀ θ, exp (m θ) = Φ (e θ) - Φ 0 := fun θ => by
      have h1 : 1 + w θ = (Φ (e θ) - y) / (Φ (e θ) - Φ 0) := by
        rw [hw]; dsimp only; rw [eq_div_iff (hGne θ), add_mul, div_mul_cancel₀ _ (hGne θ)]; ring
      have h2 : Φ (e θ) - y ≠ 0 := fun h => hyK ⟨e θ, heK θ, sub_eq_zero.1 h⟩
      rw [hm]; dsimp only
      rw [exp_sub, exp_log (slitPlane_ne_zero (hslit θ)), hl, hρ1 _ (hen θ).le, h1,
        div_div_cancel₀ h2]
    -- the homotopy to an odd map
    set s : ℝ → ℝ := fun t => max 0 (min 1 t) with hs
    have hsc : Continuous s := continuous_const.max (continuous_const.min continuous_id)
    have hs0 : ∀ t, 0 ≤ s t := fun t => le_max_left _ _
    have hs1 : ∀ t, s t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
    have hsp : ∀ t, (0 : ℝ) < 1 + s t := fun t => by linarith [hs0 t]
    have hspc : ∀ t, (1 : ℂ) + (s t : ℂ) ≠ 0 := fun t => by
      rw [← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.2 (hsp t).ne'
    set P : ℝ × ℝ → ℂ := fun q => e q.1 / (1 + (s q.2 : ℂ)) with hP
    set N : ℝ × ℝ → ℂ := fun q => -(s q.2 : ℂ) * e q.1 / (1 + (s q.2 : ℂ)) with hN
    have hsC : Continuous fun q : ℝ × ℝ => (s q.2 : ℂ) :=
      continuous_ofReal.comp (hsc.comp continuous_snd)
    have hPc : Continuous P :=
      (hec.comp continuous_fst).div (continuous_const.add hsC) fun q => hspc _
    have hNc : Continuous N :=
      (hsC.neg.mul (hec.comp continuous_fst)).div (continuous_const.add hsC) fun q => hspc _
    have hnorm : ∀ t, ‖(1 : ℂ) + (s t : ℂ)‖ = 1 + s t := fun t => by
      rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (hsp t).le]
    have hPK : ∀ q, P q ∈ closedBall (0 : ℂ) 1 := fun q => by
      rw [mem_closedBall_zero_iff, hP]
      simp only [norm_div, hen, hnorm]
      exact (div_le_one (hsp _)).2 (by linarith [hs0 q.2])
    have hNK : ∀ q, N q ∈ closedBall (0 : ℂ) 1 := fun q => by
      rw [mem_closedBall_zero_iff, hN]
      simp only [norm_div, norm_mul, norm_neg, norm_real, hen, hnorm, mul_one,
        Real.norm_of_nonneg (hs0 q.2)]
      exact (div_le_one (hsp _)).2 (by linarith [hs0 q.2])
    have hPN : ∀ q, P q ≠ N q := fun q h => by
      simp only [hP, hN] at h
      rw [div_left_inj' (hspc _)] at h
      have h' : (1 + (s q.2 : ℂ)) * e q.1 = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h' | h'
      · exact hspc _ h'
      · exact exp_ne_zero _ h'
    set H : ℝ × ℝ → ℂ := fun q => Φ (P q) - Φ (N q) with hH
    obtain ⟨L, hLc, hL⟩ := exists_continuous_log H
      ((hc.comp_continuous hPc hPK).sub (hc.comp_continuous hNc hNK))
      (fun q h => hPN q (hi (hPK q) (hNK q) (sub_eq_zero.1 h)))
    have hLt : ∀ θ, Continuous fun t => L (θ, t) := fun θ => hLc.comp (Continuous.prodMk_right θ)
    have hLθ : ∀ t, Continuous fun θ => L (θ, t) := fun t => hLc.comp (Continuous.prodMk_left t)
    have hper : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by simp only [hH, hP, hN, he2]
    have hd : L (2 * Real.pi, 1) - L (0, 1) = L (2 * Real.pi, 0) - L (0, 0) :=
      log_sub_const (fun t => L (2 * Real.pi, t)) (fun t => L (0, t)) (hLt _) (hLt _)
        (fun t => by rw [hL, hL, hper]) 1 0
    have hz : L (2 * Real.pi, 0) - L (0, 0) = 0 := by
      have h := log_sub_const (fun θ => L (θ, 0)) m (hLθ 0) hmc (fun θ => by
        rw [hL, hmexp]
        have hs00 : s 0 = 0 := by simp [hs]
        simp [hH, hP, hN, hs00]) (2 * Real.pi) 0
      rw [hm2] at h
      linear_combination h
    have hs11 : s 1 = 1 := by simp [hs]
    have hepi : ∀ θ, e (θ + Real.pi) = -e θ := fun θ => by
      simp only [he, ofReal_add, add_mul, exp_add, exp_pi_mul_I, mul_neg, mul_one]
    have hodd : ∀ θ, H (θ + Real.pi, 1) = -H (θ, 1) := fun θ => by
      have h1 : P (θ + Real.pi, 1) = N (θ, 1) := by
        simp only [hP, hN, hs11, hepi, ofReal_one, neg_mul, one_mul]
      have h2 : N (θ + Real.pi, 1) = P (θ, 1) := by
        simp only [hP, hN, hs11, hepi, ofReal_one, neg_mul, one_mul, neg_neg]
      simp only [hH, h1, h2, neg_sub]
    have hhalf := log_sub_const (fun θ => L (θ + Real.pi, 1)) (fun θ => L (θ, 1) + Real.pi * I)
      ((hLθ 1).comp (continuous_id.add continuous_const)) ((hLθ 1).add continuous_const)
      (fun θ => by rw [exp_add, exp_pi_mul_I, hL, hL, hodd, mul_neg, mul_one]) Real.pi 0
    rw [zero_add, ← two_mul] at hhalf
    have hfin : L (Real.pi, 1) = L (0, 1) := by
      linear_combination (1 / 2 : ℂ) * hd + (1 / 2 : ℂ) * hz - (1 / 2 : ℂ) * hhalf
    have h := hodd 0
    rw [zero_add, ← hL, ← hL, hfin] at h
    exact exp_ne_zero (L (0, 1)) (by linear_combination (1 / 2 : ℂ) * h)
  obtain ⟨x, hx, hxy⟩ := hyK
  refine ⟨x, ?_, hxy⟩
  rcases (mem_closedBall.1 hx).lt_or_eq with h | h
  · exact mem_ball.2 h
  · exact absurd ⟨x, mem_sphere.2 h, hxy⟩ (hball hy)

end IGBlueprint.Lib.N27_5
