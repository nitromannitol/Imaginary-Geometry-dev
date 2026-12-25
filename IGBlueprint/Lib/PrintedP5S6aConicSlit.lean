import IGBlueprint.Lib.PrintedP5S6aConicBase

/-! The last arc of a line, when it is simple and avoids the earlier trace, seen from the exterior of
the whole trace: its two sides have boundary values on the circle, and the logarithm there is the one
of the tip logarithm. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedP5

open Set Filter Topology Metric Complex
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

/-- The last arc of a line, from the time `u` to the time `T`, moved by `q`. -/
def slitArc (e : PlaneRay) (u T : ℝ) (q : ℂ) (τ : ℝ) : ℂ := e.η (u + τ * (T - u)) + q

theorem slitTime_mem {u T τ : ℝ} (hu : u < T) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    u + τ * (T - u) ∈ Icc u T :=
  ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

theorem slitTime_mem' {u T τ : ℝ} (hu : u < T) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    u + τ * (T - u) ∈ Ioc u T :=
  ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

theorem arcData_slit {e : PlaneRay} {T u : ℝ} (hc : ContinuousOn e.η (Iic T)) (hu : u < T)
    (hi : InjOn e.η (Icc u T)) (q : ℂ) : ArcData (slitArc e u T q) := by
  refine ⟨?_, fun a ha b hb hab => ?_⟩
  · refine ContinuousOn.add ?_ continuousOn_const
    refine ContinuousOn.comp (g := e.η) (f := fun τ => u + τ * (T - u)) (t := Iic T) hc
      (by fun_prop) fun τ hτ => (slitTime_mem hu hτ).2
  · have h1 := hi (slitTime_mem hu ha) (slitTime_mem hu hb) (add_right_cancel hab)
    exact mul_right_cancel₀ (sub_ne_zero.2 hu.ne') (add_left_cancel h1)

/-- Near an interior point of the last arc an argument which agrees with the tip logarithm at that
point agrees with it on the arc. -/
theorem angle_slit {e : PlaneRay} {T u : ℝ} (hg : e.geometricTo T) (hu : u < T)
    (hi : InjOn e.η (Icc u T)) (hne : ∀ t ≤ T, e.η t ≠ 0) (hl : ContinuousOn e.tipLog (Iic T))
    {q x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hx : slitArc e u T q τ₀ = x) {θ : ℂ → ℝ}
    (hθ : ContinuousOn θ (ball x ρ)) (hθa : ∀ z ∈ ball x ρ, ArgOf (θ z) (z - q))
    (hθx : θ x = (e.tipLog (u + τ₀ * (T - u))).im) :
    ∃ δ ∈ Ioc 0 ρ, ∀ τ ∈ Icc (0 : ℝ) 1, slitArc e u T q τ ∈ ball x δ →
      θ (slitArc e u T q τ) = (e.tipLog (u + τ * (T - u))).im := by
  have h2π : 0 < 2 * π := by positivity
  have hA := arcData_slit hg.2.2.1 hu hi q
  set γ := slitArc e u T q with hγ
  have hγq : ∀ τ, γ τ - q = e.η (u + τ * (T - u)) := fun τ => by
    rw [hγ, slitArc, add_sub_cancel_right]
  set g : ℝ → ℝ := fun τ => θ (γ τ) - (e.tipLog (u + τ * (T - u))).im with hg'
  set S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' ball x ρ with hS
  have hτS : τ₀ ∈ S := ⟨hτ₀, by rw [mem_preimage, hx]; exact mem_ball_self hρ⟩
  have hlτ : ∀ τ ∈ Icc (0 : ℝ) 1, u + τ * (T - u) ∈ Iic T := fun τ hτ => (slitTime_mem hu hτ).2
  have hgc : ContinuousWithinAt g S τ₀ := by
    have h1 : ContinuousWithinAt γ S τ₀ := (hA.cont τ₀ hτ₀).mono inter_subset_left
    have h2 : ContinuousAt θ (γ τ₀) :=
      hθ.continuousAt (by rw [hx]; exact isOpen_ball.mem_nhds (mem_ball_self hρ))
    have h3 : ContinuousWithinAt (fun τ => e.tipLog (u + τ * (T - u))) S τ₀ :=
      ContinuousWithinAt.comp (g := e.tipLog) (f := fun τ => u + τ * (T - u)) (t := Iic T)
        (hl _ (hlτ τ₀ hτ₀)) (by fun_prop) fun τ hτ => hlτ τ hτ.1
    exact (ContinuousAt.comp_continuousWithinAt (g := θ) (f := γ) h2 h1).sub
      (Complex.continuous_im.continuousAt.comp_continuousWithinAt h3)
  have hg0 : g τ₀ = 0 := by
    simp only [hg', hx]
    rw [hθx, sub_self]
  obtain ⟨ε, hε, hεg⟩ := Metric.continuousWithinAt_iff.1 hgc (2 * π) h2π
  rw [hg0] at hεg
  simp only [Real.dist_eq, sub_zero] at hεg
  have hfar : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ τ ∈ Icc (0 : ℝ) 1, dist (γ τ) x < δ₀ → |τ - τ₀| < ε := by
    set C : Set ℝ := Icc 0 1 ∩ {τ | ε ≤ |τ - τ₀|} with hC
    have hCc : IsCompact C := isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    rcases C.eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun τ hτ _ => not_le.1 fun h => ?_⟩
      have : τ ∈ C := ⟨hτ, h⟩
      rw [h0] at this
      exact this
    · obtain ⟨σ, hσ, hmin⟩ := hCc.exists_isMinOn h0
        (show ContinuousOn (fun τ => dist (γ τ) x) C from fun τ hτ =>
          Filter.Tendsto.dist ((hA.cont τ hτ.1).mono inter_subset_left) tendsto_const_nhds)
      have hpos : 0 < dist (γ σ) x := by
        refine dist_pos.2 fun h => ?_
        have h1 := hA.inj hσ.1 hτ₀ (h.trans hx.symm)
        have h2 : ε ≤ |σ - τ₀| := hσ.2
        rw [h1, sub_self, abs_zero] at h2
        linarith
      exact ⟨_, hpos, fun τ hτ h => not_le.1 fun h1 => (not_lt.2 (hmin ⟨hτ, h1⟩)) h⟩
  obtain ⟨δ₀, hδ₀, hfar⟩ := hfar
  refine ⟨min ρ δ₀, ⟨lt_min hρ hδ₀, min_le_left _ _⟩, fun τ hτ hy => ?_⟩
  have hyρ : γ τ ∈ ball x ρ := ball_subset_ball (min_le_left _ _) hy
  have hττ : |τ - τ₀| < ε := hfar τ hτ ((mem_ball.1 hy).trans_le (min_le_right _ _))
  have h1 := hεg (x := τ) ⟨hτ, hyρ⟩ hττ
  simp only [hg'] at h1
  set s := u + τ * (T - u) with hs
  have hsT : s ≤ T := hlτ τ hτ
  have hηs : e.η s = γ τ - q := (hγq τ).symm
  have hyq : γ τ - q ≠ 0 := by rw [← hηs]; exact hne s hsT
  have h2 : Complex.exp (e.tipLog s) = γ τ - q := by
    rw [← hηs]
    exact IGBlueprint.Lib.N29_1.exp_tipLog (hg.2.2.2 s hsT).2.1 (hne s hsT)
  have h3 := (hθa (γ τ) hyρ).2
  have h4 : Complex.exp (e.tipLog s) =
      Complex.exp ((Real.log ‖γ τ - q‖ : ℂ) + (θ (γ τ) : ℂ) * I) := by
    rw [h2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hyq)]
    exact h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
  have h5 := congrArg Complex.im hn
  simp at h5
  have h6 : θ (γ τ) - (e.tipLog s).im = -(n : ℝ) * (2 * π) := by
    rw [h5]
    ring
  rw [h6, abs_mul, abs_neg, abs_of_pos h2π] at h1
  have h7 : |(n : ℝ)| < 1 := by
    by_contra h8
    exact absurd h1 (not_lt.2 (le_mul_of_one_le_left h2π.le (not_lt.1 h8)))
  have h9 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h7
    exact Int.abs_lt_one_iff.1 this
  rw [h9, Int.cast_zero, neg_zero, zero_mul, sub_eq_zero] at h6
  exact h6

/-- The points over the arc on the circle, with the values at the two ends of the arc. -/
theorem exists_sidePts_ends {arc : ℝ → ℂ} (h : ArcData arc) {τ₀ : ℝ} (hτ : τ₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ P : SidePts arc τ₀, P.φ P.θ₀ = 0 ∧ P.φ P.θ₁ = 1 := by
  obtain ⟨θ₀, θ₁, φ, h01, h1, hc, hper, hmem, hF, h0, h1', hm, ha⟩ := ArcData.circle_param h
  obtain ⟨θL, hL, hφL⟩ := intermediate_value_Ioo h01.le hc.continuousOn
    (show τ₀ ∈ Ioo (φ θ₀) (φ θ₁) by rw [h0, h1']; exact hτ)
  have h2 : φ (θ₀ + 2 * π) = 0 := by
    have := hper θ₀ 1
    rw [Int.cast_one, one_mul] at this
    rw [this, h0]
  obtain ⟨θR, hR, hφR⟩ := intermediate_value_Ioo' h1.le hc.continuousOn
    (show τ₀ ∈ Ioo (φ (θ₀ + 2 * π)) (φ θ₁) by rw [h2, h1']; exact hτ)
  exact ⟨⟨φ, θ₀, θ₁, θL, θR, h01, h1, hc, hper, hmem, hF, hm, ha, hL, hR, hφL, hφR⟩, h0, h1'⟩

namespace SidePts

variable {arc : ℝ → ℂ} {τ₀ : ℝ} (P : SidePts arc τ₀)

theorem pos_of_mem (h0 : P.φ P.θ₀ = 0) {t : ℝ} (ht : t ∈ Ioo P.θ₀ (P.θ₀ + 2 * π)) :
    P.φ t ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, (P.mem t).2⟩
  have h2 : P.φ (P.θ₀ + 2 * π) = 0 := by
    have := P.per P.θ₀ 1
    rw [Int.cast_one, one_mul] at this
    rw [this, h0]
  rcases le_or_gt t P.θ₁ with h | h
  · have := P.mono (left_mem_Icc.2 P.lt01.le) ⟨ht.1.le, h⟩ ht.1
    rwa [h0] at this
  · have := P.anti ⟨h.le, ht.2.le⟩ (right_mem_Icc.2 P.lt1.le) ht.2
    rwa [h2] at this

/-- The end of the arc has one point over it. -/
theorem cis_of_end (h0 : P.φ P.θ₀ = 0) (h1 : P.φ P.θ₁ = 1) {t : ℝ} (ht : P.φ t = 1) :
    cis t = cis P.θ₁ := by
  obtain ⟨s, hs, hst⟩ := exists_angle_window P.θ₀ (norm_cis' t)
  have hφ : P.φ s = 1 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show
      Complex.exp ((s : ℂ) * I) = Complex.exp ((t : ℂ) * I) from hst)
    have h2 : s = t + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    rw [h2, P.per, ht]
  rw [← hst]
  congr 1
  have hs0 : P.θ₀ < s := by
    refine lt_of_le_of_ne hs.1 fun h => ?_
    rw [← h, h0] at hφ
    exact zero_ne_one hφ
  rcases lt_trichotomy s P.θ₁ with h | h | h
  · have := P.mono ⟨hs0.le, h.le⟩ (right_mem_Icc.2 P.lt01.le) h
    rw [hφ, h1] at this
    exact absurd this (lt_irrefl _)
  · exact h
  · have := P.anti (left_mem_Icc.2 P.lt1.le) ⟨h.le, hs.2.le⟩ h
    rw [hφ, h1] at this
    exact absurd this (lt_irrefl _)

end SidePts

/-- A point of the unbounded complement spreads along a connected set which misses the hull. -/
theorem ext_of_preconnected {K S : Set ℂ} (hS : IsPreconnected S) (hd : Disjoint S K) {z : ℂ}
    (hz : z ∈ S) (he : z ∈ ext K) : S ⊆ ext K := by
  have h1 : IsPreconnected (pt '' S) := hS.image _ (by
    unfold pt
    exact (by fun_prop : Continuous _).continuousOn)
  have h2 : pt '' S ⊆ (pt '' K)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have : b = a := by simpa [pt] using hab
    exact hd.le_bot ⟨ha, this ▸ hb⟩
  have h3 := h1.subset_connectedComponentIn (mem_image_of_mem pt hz) h2
  have h4 : connectedComponentIn (pt '' K)ᶜ (pt z) = unboundedComp K :=
    (connectedComponentIn_eq he).symm
  intro a ha
  show pt a ∈ unboundedComp K
  rw [← h4]
  exact h3 (mem_image_of_mem pt ha)

end IGBlueprint.PrintedP5
