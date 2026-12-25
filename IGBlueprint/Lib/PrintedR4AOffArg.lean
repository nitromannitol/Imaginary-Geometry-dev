import IGBlueprint.Lib.PrintedR4AOffDefs

/-! # Finitely many passages through the lifts give a bounded argument off each disc

Outside the disc of radius `δ` the argument of the curve `exp ∘ v` lies in `[A, B]`. If the path `u` passes only
boundedly often, on disjoint time intervals, from one side of a lift to the other, then its argument is bounded while it
is outside the disc. No property of the curve but `hwin` is used. -/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.R4AOff

/-- A lift between two outer points whose heights are far apart. -/
theorem fp_pair (h δ A B : ℝ) (v : ℝ → ℂ)
    (hwin : ∀ t : ℝ, 0 < t → Real.log δ ≤ (v t).re → (v t).im ∈ Set.Icc A B)
    {p q : ℂ} (hp : -h < (Complex.exp p).im) (hq : -h < (Complex.exp q).im)
    (hpδ : Real.log δ ≤ p.re) (hqδ : Real.log δ ≤ q.re)
    (hpq : p.im + (B - A + 2 * Real.pi) < q.im) :
    ∃ j : ℤ, Side h δ (liftSet v j) (fun s => s < A + 2 * Real.pi * j) p ∧
      Side h δ (liftSet v j) (fun s => B + 2 * Real.pi * j < s) q := by
  have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊(p.im - A) / (2 * Real.pi)⌋ := ⟨_, rfl⟩
  have h1 : (n : ℝ) * (2 * Real.pi) ≤ p.im - A := by
    have h := Int.floor_le ((p.im - A) / (2 * Real.pi))
    rw [← hn] at h
    exact (le_div_iff₀ h2π).1 h
  have h2 : p.im - A < ((n : ℝ) + 1) * (2 * Real.pi) := by
    have h := Int.lt_floor_add_one ((p.im - A) / (2 * Real.pi))
    rw [← hn] at h
    exact (div_lt_iff₀ h2π).1 h
  have e : 2 * Real.pi * ((n + 1 : ℤ) : ℝ) = ((n : ℝ) + 1) * (2 * Real.pi) := by
    push_cast
    ring
  have hpA : p.im < A + 2 * Real.pi * ((n + 1 : ℤ) : ℝ) := by rw [e]; linarith
  have hqB : B + 2 * Real.pi * ((n + 1 : ℤ) : ℝ) < q.im := by rw [e]; linarith
  -- outer points outside the window are off the lift
  have hsh : ∀ (u : ℂ) (j : ℤ), u ∈ liftSet v j → Real.log δ ≤ u.re →
      A + 2 * Real.pi * j ≤ u.im ∧ u.im ≤ B + 2 * Real.pi * j := by
    rintro u j ⟨t, ht, hte⟩ hu
    have e1 : u = v t + (((2 * Real.pi * j : ℝ)) : ℂ) * Complex.I := by
      have e2 : v t + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = u := hte
      rw [← e2]
      push_cast
      ring
    have hre : u.re = (v t).re := by
      rw [e1, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have him : u.im = (v t).im + 2 * Real.pi * j := by
      rw [e1, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    rw [hre] at hu
    have h3 := hwin t ht hu
    rw [him]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  refine ⟨n + 1, ⟨p, hp, hpδ, hpA, JoinedIn.refl ⟨hp, fun hmem => ?_⟩⟩,
    ⟨q, hq, hqδ, hqB, JoinedIn.refl ⟨hq, fun hmem => ?_⟩⟩⟩
  · exact absurd (hsh p (n + 1) hmem hpδ).1 (not_le.2 hpA)
  · exact absurd (hsh q (n + 1) hmem hqδ).2 (not_le.2 hqB)

theorem bounded_of_few_passages (h δ A B : ℝ) (v u : ℝ → ℂ)
    (hwin : ∀ t : ℝ, 0 < t → Real.log δ ≤ (v t).re → (v t).im ∈ Set.Icc A B)
    (hu : Continuous u) (hmem : ∀ t : ℝ, 0 ≤ t → -h < (Complex.exp (u t)).im) (N : ℕ)
    (hfew : ¬∃ (x y : Fin (N + 1) → ℝ) (j : Fin (N + 1) → ℤ),
      (∀ i, 0 ≤ x i ∧ x i < y i) ∧ (∀ i k, i < k → y i ≤ x k) ∧
        ∀ i, Passes h δ A B v u (j i) (x i) (y i)) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → Real.log δ ≤ (u t).re → |(u t).im| ≤ M := by
  by_contra hcon
  have hbig : ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ Real.log δ ≤ (u t).re ∧ M < |(u t).im| := by
    intro M
    by_contra hM
    exact hcon ⟨M, fun t h0 h1 => not_lt.1 fun h2 => hM ⟨t, h0, h1, h2⟩⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 0 (B - A + 2 * Real.pi) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact le_max_left _ _
  have hC1 : B - A + 2 * Real.pi ≤ C := by rw [hC]; exact le_max_right _ _
  -- the next outer time
  have hstep : ∀ t0 : ℝ, 0 ≤ t0 → ∃ t : ℝ, t0 < t ∧ Real.log δ ≤ (u t).re ∧
      C < |(u t).im - (u t0).im| := by
    intro t0 ht0
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t0)).exists_bound_of_continuousOn
      (f := fun t => (u t).im) (Complex.continuous_im.comp hu).continuousOn
    obtain ⟨t, h0, h1, h2⟩ := hbig (K + C)
    have hKt : ∀ s ∈ Set.Icc 0 t0, |(u s).im| ≤ K := fun s hs => by
      have h3 := hK s hs
      rwa [Real.norm_eq_abs] at h3
    refine ⟨t, ?_, h1, ?_⟩
    · by_contra hlt
      have h3 := hKt t ⟨h0, not_lt.1 hlt⟩
      linarith
    · have h3 := hKt t0 ⟨ht0, le_rfl⟩
      have h4 := abs_sub_abs_le_abs_sub (u t).im (u t0).im
      linarith
  choose! f hf using hstep
  obtain ⟨t00, h00, h01, -⟩ := hbig 0
  obtain ⟨τ, hτ0, hτs⟩ : ∃ τ : ℕ → ℝ, τ 0 = t00 ∧ ∀ n, τ (n + 1) = f (τ n) :=
    ⟨fun n => f^[n] t00, rfl, fun n => Function.iterate_succ_apply' f n t00⟩
  have hτ : ∀ n, 0 ≤ τ n ∧ Real.log δ ≤ (u (τ n)).re := by
    intro n
    induction n with
    | zero => rw [hτ0]; exact ⟨h00, h01⟩
    | succ n ih =>
      have h1 := hf (τ n) ih.1
      rw [hτs]
      exact ⟨ih.1.trans h1.1.le, h1.2.1⟩
  have hlt : ∀ n, τ n < τ (n + 1) := fun n => by
    rw [hτs]
    exact (hf (τ n) (hτ n).1).1
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ hlt
  have hpass : ∀ n, ∃ j : ℤ, Passes h δ A B v u j (τ n) (τ (n + 1)) := by
    intro n
    have hgap : C < |(u (τ (n + 1))).im - (u (τ n)).im| := by
      rw [hτs]
      exact (hf (τ n) (hτ n).1).2.2
    rcases lt_abs.1 hgap with h1 | h1
    · obtain ⟨j, hj1, hj2⟩ := fp_pair h δ A B v hwin (hmem _ (hτ n).1) (hmem _ (hτ (n + 1)).1)
        (hτ n).2 (hτ (n + 1)).2 (by linarith)
      exact ⟨j, Or.inl ⟨hj1, hj2⟩⟩
    · obtain ⟨j, hj1, hj2⟩ := fp_pair h δ A B v hwin (hmem _ (hτ (n + 1)).1) (hmem _ (hτ n).1)
        (hτ (n + 1)).2 (hτ n).2 (by linarith)
      exact ⟨j, Or.inr ⟨hj2, hj1⟩⟩
  choose j hj using hpass
  refine hfew ⟨fun i => τ i, fun i => τ ((i : ℕ) + 1), fun i => j i, fun i => ⟨(hτ i).1, hlt i⟩,
    fun i k hik => ?_, fun i => hj i⟩
  have h1 : (i : ℕ) < (k : ℕ) := hik
  exact hmono.monotone (Nat.succ_le_of_lt h1)

end IGBlueprint.R4AOff

#print axioms IGBlueprint.R4AOff.bounded_of_few_passages
