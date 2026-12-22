import IGBlueprint.Lib.ExtZhanFlow

/-! # The complex flow on the disc of radius `1 / (16 A)` and the Cauchy bounds for `1 / X` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap)

namespace IGBlueprint.Lib.ExtZhan

variable {W : ℝ → ℝ} {x y t T A : ℝ}

theorem Alive.exists_ctl (h : Alive W) (hx : 0 < x) (T : ℝ) : ∃ A, 0 < A ∧ Ctl W x T A := by
  have h1 : ContinuousOn (fun t => D W x t / X W x t) (Icc 0 T) :=
    ((h.contOn_D hx).div (h.contOn hx) fun _ hs => (h.X_pos hx hs).ne').mono Icc_subset_Ici_self
  have h2 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, D W x s / X W x s ^ 3) (Icc 0 T) :=
    (Alive.contOn_primitive (h.contOn_Y3 hx)).mono Icc_subset_Ici_self
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  refine ⟨max 1 (max C₁ C₂), lt_max_of_lt_left one_pos, fun t ht => ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans ((hC₁ t ht).trans (le_max_of_le_right (le_max_left _ _)))
  · exact (le_abs_self _).trans ((hC₂ t ht).trans (le_max_of_le_right (le_max_right _ _)))

/-- The flow of a complex point of the controlled disc stays away from `0`. -/
theorem Alive.near_low (h : Alive W) (hx : 0 < x) (hT : 0 ≤ T) (hA : Ctl W x T A)
    {z : ℂ} (hz : ‖z - x‖ * A ≤ 1 / 16) {v : ℝ → ℂ} (hv : IsForwardSol W z T v) :
    ∀ t ∈ Icc (0 : ℝ) T, X W x t / 2 ≤ ‖v t‖ := by
  intro t ht
  have h1 := h.near_bound hx hT hA hz hv t ht
  have hXp := h.X_pos hx ht.1
  have hAs := (hA t ht).1
  have hsmall : 2 * ‖z - x‖ * D W x t ≤ X W x t / 2 := by
    rw [div_le_iff₀ hXp] at hAs
    nlinarith [mul_le_mul_of_nonneg_left hAs (norm_nonneg (z - x)),
      mul_le_mul_of_nonneg_right hz hXp.le]
  have h3 : ‖(X W x t : ℂ)‖ = X W x t := by
    rw [Complex.norm_real, Real.norm_of_nonneg hXp.le]
  have h4 := norm_sub_norm_le (X W x t : ℂ) (v t)
  rw [h3, norm_sub_rev] at h4
  linarith

theorem Alive.exists_low (h : Alive W) (hx : 0 < x) (hT : 0 ≤ T) :
    ∃ δ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) T, 4 * δ ≤ X W x t := by
  obtain ⟨τ, hτ, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT)
    ((h.contOn hx).mono Icc_subset_Ici_self)
  exact ⟨X W x τ / 4, by linarith [h.X_pos hx hτ.1], fun t ht => by
    have := hm ht
    simp only [mem_ofPred_eq] at this
    linarith⟩

/-- Every point of the controlled disc is alive. -/
theorem Alive.near_sol (h : Alive W) (hx : 0 < x) (hT : 0 ≤ T) (hA : Ctl W x T A)
    {z : ℂ} (hz : ‖z - x‖ * A ≤ 1 / 16) : ∃ v, IsForwardSol W z T v := by
  obtain ⟨δ, hδ, hδX⟩ := h.exists_low hx hT
  set r := InteractingSLE.ZhanGT4.aliveRad T δ with hr
  have hr0 : 0 < r := InteractingSLE.ZhanGT4.aliveRad_pos hδ
  have hA0 : 0 ≤ A := (div_pos D_pos (h.X_pos hx le_rfl)).le.trans (hA 0 ⟨le_rfl, hT⟩).1
  have key : ∀ n : ℕ, ∀ z : ℂ, ‖z - x‖ * A ≤ 1 / 16 → ‖z - x‖ ≤ n * (r / 2) →
      ∃ v, IsForwardSol W z T v := by
    intro n
    induction n with
    | zero =>
      intro z _ hzn
      have : z = x := by
        rw [Nat.cast_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hzn
        exact hzn
      exact ⟨_, this ▸ h.isSol hx hT⟩
    | succ n ih =>
      intro z hzA hzn
      set z' : ℂ := x + ((n / (n + 1) : ℝ) : ℂ) * (z - x) with hz'
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hle : (n / (n + 1) : ℝ) ≤ 1 := by rw [div_le_one hn1]; linarith
      have e1 : ‖z' - x‖ = (n / (n + 1) : ℝ) * ‖z - x‖ := by
        rw [hz', add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have e2 : ‖z - z'‖ = ‖z - x‖ / (n + 1) := by
        have : z - z' = ((1 / (n + 1) : ℝ) : ℂ) * (z - x) := by
          rw [hz']; push_cast
          have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn1.ne'
          field_simp; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        ring
      have hzA' : ‖z' - x‖ * A ≤ 1 / 16 := by
        rw [e1]
        calc (n / (n + 1) : ℝ) * ‖z - x‖ * A ≤ 1 * ‖z - x‖ * A := by gcongr
          _ ≤ 1 / 16 := by rw [one_mul]; exact hzA
      push_cast at hzn
      obtain ⟨v, hv⟩ := ih z' hzA' (by
        rw [e1, div_mul_eq_mul_div, div_le_iff₀ hn1]
        calc (n : ℝ) * ‖z - x‖ ≤ n * ((n + 1) * (r / 2)) := by gcongr
          _ = _ := by ring)
      refine InteractingSLE.ZhanGT4.exists_isForwardSol_near h.cont hv hδ (fun s hs => ?_) ?_
      · linarith [h.near_low hx hT hA hzA' hv s hs, hδX s hs]
      · refine InteractingSLE.ZhanGT4.lt_of_mem_aliveDisc ?_
        rw [mem_ball, dist_eq_norm, e2, div_lt_iff₀ hn1]
        nlinarith
  obtain ⟨n, hn⟩ := exists_nat_ge (‖z - x‖ / (r / 2))
  exact key n z hz ((div_le_iff₀ (by positivity)).1 hn)

/-- Holomorphy of the flow on the controlled disc. -/
theorem Alive.near_diff (h : Alive W) (hx : 0 < x) (hA : Ctl W x T A)
    {z : ℂ} (hz : ‖z - x‖ * A ≤ 1 / 16) (ht : t ∈ Icc (0 : ℝ) T) :
    DifferentiableAt ℂ (fwdMap W t) z := by
  have hT := ht.1.trans ht.2
  obtain ⟨v, hv⟩ := h.near_sol hx hT hA hz
  obtain ⟨δ, hδ, hδX⟩ := h.exists_low hx hT
  exact (InteractingSLE.ZhanGT4.hasDerivAt_fwdMap_aliveDisc h.cont hv hδ
    (fun s hs => by linarith [h.near_low hx hT hA hz hv s hs, hδX s hs])
    (mem_ball_self (InteractingSLE.ZhanGT4.aliveRad_pos hδ)) ht).differentiableAt

theorem Alive.near_inv (h : Alive W) (hx : 0 < x) (hA : Ctl W x T A)
    {z : ℂ} (hz : ‖z - x‖ * A ≤ 1 / 16) (ht : t ∈ Icc (0 : ℝ) T) :
    fwdMap W t z ≠ 0 ∧
      ‖1 / fwdMap W t z - 1 / (X W x t : ℂ)‖ ≤ 4 * ‖z - x‖ * (D W x t / X W x t ^ 2) := by
  have hT := ht.1.trans ht.2
  obtain ⟨v, hv⟩ := h.near_sol hx hT hA hz
  have hXp := h.X_pos hx ht.1
  have h1 := h.near_low hx hT hA hz hv t ht
  have h2 := h.near_bound hx hT hA hz hv t ht
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol h.cont hv ht]
  have hvp : 0 < ‖v t‖ := by linarith [half_pos hXp]
  have hv0 : v t ≠ 0 := norm_pos_iff.1 hvp
  have hX0 : (X W x t : ℂ) ≠ 0 := by exact_mod_cast hXp.ne'
  refine ⟨hv0, ?_⟩
  have e : 1 / v t - 1 / (X W x t : ℂ) = -(v t - X W x t) / (v t * X W x t) := by
    field_simp; ring
  rw [e, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hXp.le]
  calc ‖v t - X W x t‖ / (‖v t‖ * X W x t)
      ≤ (2 * ‖z - x‖ * D W x t) / (X W x t / 2 * X W x t) := by
          have := (D_pos (W := W) (x := x) (t := t)).le
          gcongr
    _ = _ := by field_simp; ring

/-- Real and complex iterated derivatives agree. -/
theorem iteratedDeriv_ofReal {F : ℂ → ℂ} {f : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hf : ∀ y : ℝ, (y : ℂ) ∈ U → F y = (f y : ℂ)) (n : ℕ) :
    ∀ y : ℝ, (y : ℂ) ∈ U → iteratedDeriv n F y = ((iteratedDeriv n f y : ℝ) : ℂ) ∧
      HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f y) y := by
  have hdn : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n F) U := by
    intro n
    induction n with
    | zero => simpa using hF
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv hU
  have step : ∀ n : ℕ, (∀ y : ℝ, (y : ℂ) ∈ U → iteratedDeriv n F y = ((iteratedDeriv n f y : ℝ) : ℂ)) →
      ∀ y : ℝ, (y : ℂ) ∈ U → HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f y) y ∧
        iteratedDeriv (n + 1) F y = ((iteratedDeriv (n + 1) f y : ℝ) : ℂ) := by
    intro n ih y hy
    have h1 : HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F y) y := by
      rw [iteratedDeriv_succ]
      exact ((hdn n).differentiableAt (hU.mem_nhds hy)).hasDerivAt
    have hev : ∀ᶠ y' : ℝ in 𝓝 y, (y' : ℂ) ∈ U :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hy)
    have h2 : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) F y).re y := by
      refine h1.real_of_complex.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y' hy'
      rw [ih y' hy', Complex.ofReal_re]
    have h3 : iteratedDeriv (n + 1) f y = (iteratedDeriv (n + 1) F y).re := by
      rw [iteratedDeriv_succ]; exact h2.deriv
    refine ⟨h3 ▸ h2, ?_⟩
    have h4 : HasDerivAt (fun y' : ℝ => ((iteratedDeriv n f y' : ℝ) : ℂ))
        (iteratedDeriv (n + 1) F y) y := by
      refine h1.comp_ofReal.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y' hy'
      rw [ih y' hy']
    rw [h3]
    exact h4.unique h2.ofReal_comp
  have all : ∀ n : ℕ, ∀ y : ℝ, (y : ℂ) ∈ U → iteratedDeriv n F y = ((iteratedDeriv n f y : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero => simpa using hf
    | succ n ih => exact fun y hy => (step n ih y hy).2
  exact fun y hy => ⟨all n y hy, (step n (all n) y hy).1⟩

/-- The inverse of the flow. -/
def q (W : ℝ → ℝ) (t x : ℝ) : ℝ := 1 / X W x t

section Cauchy

variable (h : Alive W) (hx : 0 < x) (hA0 : 0 < A) (hA : Ctl W x T A) (ht : t ∈ Icc (0 : ℝ) T)
include h hx hA0 hA ht

theorem Alive.q_disc : DifferentiableOn ℂ (fun z => 1 / fwdMap W t z) (closedBall (x : ℂ) (1 / (16 * A))) ∧
    ∀ y : ℝ, (y : ℂ) ∈ closedBall (x : ℂ) (1 / (16 * A)) → 0 < y →
      (fun z => 1 / fwdMap W t z) (y : ℂ) = (q W t y : ℂ) := by
  constructor
  · intro z hz
    have hz' : ‖z - x‖ * A ≤ 1 / 16 := by
      rw [mem_closedBall, dist_eq_norm] at hz
      calc ‖z - x‖ * A ≤ 1 / (16 * A) * A := by gcongr
        _ = 1 / 16 := by field_simp
    exact ((differentiableAt_const _).div (h.near_diff hx hA hz' ht)
      (h.near_inv hx hA hz' ht).1).differentiableWithinAt
  · intro y _ hy
    simp only [q]
    rw [h.fwdMap_eq hy ht.1]; push_cast; rfl

/-- Cauchy bound for the derivatives of `1 / X`, and smoothness. -/
theorem Alive.q_deriv (j : ℕ) :
    |iteratedDeriv (j + 1) (q W t) x| ≤
      (j + 1).factorial * (4 * (D W x t / X W x t ^ 2)) * (16 * A) ^ j ∧
    HasDerivAt (iteratedDeriv j (q W t)) (iteratedDeriv (j + 1) (q W t) x) x := by
  set R := 1 / (16 * A) with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨hd, hreal⟩ := h.q_disc hx hA0 hA ht
  set F : ℂ → ℂ := fun z => 1 / fwdMap W t z with hF
  set U : Set ℂ := ball (x : ℂ) (min R x) with hU
  have hUR : U ⊆ closedBall (x : ℂ) R :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  have hUpos : ∀ y : ℝ, (y : ℂ) ∈ U → 0 < y := by
    intro y hy
    rw [hU, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hy
    have := (abs_lt.1 (hy.trans_le (min_le_right _ _))).1
    linarith
  have key := iteratedDeriv_ofReal isOpen_ball (hd.mono hUR)
    (fun y hy => hreal y (hUR hy) (hUpos y hy))
  have hxU : (x : ℂ) ∈ U := mem_ball_self (lt_min hR0 hx)
  refine ⟨?_, (key j x hxU).2⟩
  have hdc : DiffContOnCl ℂ (fun z => F z - 1 / (X W x t : ℂ)) (ball (x : ℂ) R) := by
    refine (DifferentiableOn.sub_const (c := 1 / (X W x t : ℂ)) ?_).diffContOnCl
    rwa [closure_ball _ hR0.ne']
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (j + 1) hR0 hdc
    (C := 4 * R * (D W x t / X W x t ^ 2)) (fun z hz => by
      rw [mem_sphere, dist_eq_norm] at hz
      have := (h.near_inv hx hA (z := z) (by rw [hz, hR]; field_simp; rfl) ht).2
      rwa [hz] at this)
  have e1 : iteratedDeriv (j + 1) (fun z => F z - 1 / (X W x t : ℂ)) (x : ℂ) =
      iteratedDeriv (j + 1) F x := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    congr 1
    funext z
    exact deriv_sub_const _
  rw [e1, (key (j + 1) x hxU).1, Complex.norm_real, Real.norm_eq_abs] at hC
  refine hC.trans (le_of_eq ?_)
  have h16 : 16 * A = R⁻¹ := by rw [hR]; simp
  rw [h16, inv_pow, pow_succ R]
  have : R ^ j ≠ 0 := (pow_pos hR0 j).ne'
  field_simp

end Cauchy

end IGBlueprint.Lib.ExtZhan
