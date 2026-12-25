import IGBlueprint.Lib.N29_13FinLoop

/-!
# Node 29.13: the parity of the gap of a simple loop

`loop_parity`: a simple loop in the log plane, straight at its start, with its end on one closed side of the start: the gap
between the branches at the two ends is an odd number of periods. Nothing is assumed on the position of the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint
open IGBlueprint.Lib.N29_5Fin

variable {x : ℂ} {ρ : ℝ} {G : ℂ → ℂ} {Λ : ℂ → ℂ → ℝ} {y : ℝ → ℂ} {a b : ℝ}

/-- **The gap of a simple loop is odd.** -/
theorem loop_parity {e : Side} {ℓ : ℝ × ℝ → ℂ} {m n : ℤ} (hab : a < b) (hy : ContinuousOn y (Icc a b))
    (hxy : y a = y b) (hinj : InjOn y (Ico a b)) (hℓ : ContinuousOn ℓ (Dom a b))
    (heℓ : ∀ q ∈ Dom a b, Complex.exp (ℓ q) = y q.2 - y q.1) (hc : Chart (y a) ρ G Λ)
    (h1 : ∀ᶠ u in 𝓝[>] a, (G (y u)).im = 0 ∧ 0 < (G (y u)).re)
    (h2 : ∀ᶠ u in 𝓝[<] b, 0 ≤ -e.sign * (G (y u)).im)
    (hm : ∀ᶠ u in 𝓝[>] a, (ℓ (a, u)).im + Λ (y a) (y u) = fullTurn * m)
    (hn : ∀ᶠ u in 𝓝[<] b, (ℓ (u, b)).im + Λ (y u) (y b) =
      Flattening.halfArg e (-G (y u)) + fullTurn * n) : ∃ k : ℤ, ((n - m : ℤ) : ℝ) = 2 * k - e.sign := by
  have hball : ball (y a) ρ ∈ 𝓝 (y a) := ball_mem_nhds _ hc.pos
  -- the two short pieces
  have ca : ∀ᶠ u in 𝓝[>] a, y u ∈ ball (y a) ρ := by
    have := (hy a ⟨le_rfl, hab.le⟩).mono_left (nhdsWithin_mono a (Ioc_subset_Icc_self))
    rw [nhdsWithin_Ioc_eq_nhdsGT hab] at this
    exact this.eventually hball
  have cb : ∀ᶠ u in 𝓝[<] b, y u ∈ ball (y a) ρ := by
    have := (hy b ⟨hab.le, le_rfl⟩).mono_left (nhdsWithin_mono b (Ico_subset_Icc_self))
    rw [nhdsWithin_Ico_eq_nhdsLT hab, ← hxy] at this
    exact this.eventually hball
  obtain ⟨r₀, ha0, h0m, H0⟩ := right_run (show a < (a + b) / 2 by linarith) ((h1.and hm).and ca)
  obtain ⟨r₁, h1m, h1b, H1⟩ := left_run (show (a + b) / 2 < b by linarith) ((h2.and hn).and cb)
  have hxb : y a ∈ ball (y a) ρ := mem_ball_self hc.pos
  have A0 : ∀ u ∈ Icc a r₀, y u ∈ ball (y a) ρ ∧ (G (y u)).im = 0 ∧ 0 ≤ (G (y u)).re := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, hc.zero]; exact ⟨hxb, rfl, le_rfl⟩
    · obtain ⟨⟨h3, -⟩, h4⟩ := H0 u ⟨h, hu.2⟩
      exact ⟨h4, h3.1, h3.2.le⟩
  have A1 : ∀ u ∈ Icc r₁ b, y u ∈ ball (y a) ρ ∧ 0 ≤ -e.sign * (G (y u)).im := fun u hu => by
    rcases hu.2.eq_or_lt with h | h
    · rw [h, ← hxy, hc.zero]; exact ⟨hxb, by simp⟩
    · obtain ⟨⟨h3, -⟩, h4⟩ := H1 u ⟨hu.1, h⟩
      exact ⟨h4, h3⟩
  have I0 : Icc a r₀ ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
  have I1 : Icc r₁ b ⊆ Icc a b := Icc_subset_Icc (by linarith) le_rfl
  -- the branch near the pair of the two ends
  let R : Set (ℝ × ℝ) := {q | (a ≤ q.1 ∧ q.1 ≤ r₀) ∧ (r₁ ≤ q.2 ∧ q.2 ≤ b) ∧ q.2 - q.1 < b - a}
  have hRc : Convex ℝ R := by
    have l1 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - q.1 :=
      ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩
    have e : R = (Icc a r₀ ×ˢ Icc r₁ b) ∩ {q : ℝ × ℝ | q.2 - q.1 < b - a} := by
      ext q; simp only [R, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, and_assoc]
    rw [e]
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_halfSpace_lt l1 _)
  have hRD : R ⊆ Dom a b := fun q ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ => ⟨h3, by linarith, h6, h7⟩
  have hyR1 : ContinuousOn (fun q : ℝ × ℝ => y q.1) R :=
    hy.comp continuousOn_fst fun q hq => I0 hq.1
  have hyR2 : ContinuousOn (fun q : ℝ × ℝ => y q.2) R :=
    hy.comp continuousOn_snd fun q hq => I1 hq.2.1
  have hne : ∀ q ∈ Dom a b, y q.1 ≠ y q.2 := fun q hq => dom_ne hxy hinj hq
  have m00 : (r₀, b) ∈ R := ⟨⟨ha0.le, le_rfl⟩, ⟨h1b.le, le_rfl⟩, by show b - r₀ < _; linarith⟩
  have m11 : (a, r₁) ∈ R := ⟨⟨le_rfl, ha0.le⟩, ⟨le_rfl, h1b.le⟩, by show r₁ - a < _; linarith⟩
  have gne : ∀ q ∈ R, G (y q.2) ≠ G (y q.1) := fun q hq h =>
    hne q (hRD hq) (hc.inj (A0 _ hq.1).1 (A1 _ hq.2.1).1 h.symm)
  have Bcl : ∀ q ∈ R, G (y q.2) - G (y q.1) ∈ Cl e := fun q hq =>
    cl_sub (A1 _ hq.2.1).2 (A0 _ hq.1).2.1 (gne q hq)
  obtain ⟨k, hk⟩ := lift_const (S := R) hRc.isPreconnected ⟨_, m00⟩
    (f := fun q => (ℓ q).im + Λ (y q.1) (y q.2)) (g := fun q => hf e (G (y q.2) - G (y q.1)))
    (B := fun q => G (y q.2) - G (y q.1))
    ((Complex.continuous_im.comp_continuousOn (hℓ.mono hRD)).add
      (hc.lift.comp (hyR1.prodMk hyR2) fun q hq => ⟨(A0 _ hq.1).1, (A1 _ hq.2.1).1, hne q (hRD hq)⟩))
    ((hf_cont e).comp ((hc.cont.comp hyR2 fun q hq => (A1 _ hq.2.1).1).sub
      (hc.cont.comp hyR1 fun q hq => (A0 _ hq.1).1)) Bcl)
    (fun q hq => hc.add (A0 _ hq.1).1 (A1 _ hq.2.1).1 (hne q (hRD hq)) (heℓ q (hRD hq)))
    (fun q hq => hf_arg e (Bcl q hq).2)
  have g0 : 0 < (G (y r₀)).re := (H0 r₀ ⟨ha0, le_rfl⟩).1.1.2
  have g0' : (G (y r₀)).im = 0 := (H0 r₀ ⟨ha0, le_rfl⟩).1.1.1
  set P := G (y r₁) with hP
  have hP0 : P ∈ Cl e := by
    have := Bcl _ m11
    simpa only [hc.zero, sub_zero] using this
  have e1 : (ℓ (r₀, b)).im + Λ (y r₀) (y b) = -e.sign * π + fullTurn * k := by
    have := hk _ m00
    simp only [← hxy, hc.zero, zero_sub] at this
    rw [hf_neg e (by simpa using g0') (by simpa using g0)] at this
    rw [← hxy]; exact this
  have e2 : (ℓ (a, r₁)).im + Λ (y a) (y r₁) = hf e P + fullTurn * k := by
    have := hk _ m11
    simp only [hc.zero, sub_zero] at this
    exact this
  have e3 : (ℓ (a, r₀)).im + Λ (y a) (y r₀) = fullTurn * m := (H0 r₀ ⟨ha0, le_rfl⟩).1.2
  have e4 : (ℓ (r₁, b)).im + Λ (y r₁) (y b) = hf e P + e.sign * π + fullTurn * n := by
    rw [(H1 r₁ ⟨le_rfl, h1b⟩).1.2, ← hP, halfArg_neg e hP0]
  -- the secants to the two ends turn by the same angle
  have e5 : (ℓ (r₁, b)).im - (ℓ (r₀, b)).im = (ℓ (a, r₁)).im - (ℓ (a, r₀)).im := by
    have d1 : ∀ u ∈ Ioo a b, (u, b) ∈ Dom a b := fun u hu => ⟨hu.1.le, hu.2, le_rfl, by
      show b - u < _; linarith [hu.1]⟩
    have d2 : ∀ u ∈ Ioo a b, (a, u) ∈ Dom a b := fun u hu => ⟨le_rfl, hu.1, hu.2.le, by
      show u - a < _; linarith [hu.2]⟩
    have h3 := const_of_exp_one (S := Ioo a b) (d := fun u => ℓ (u, b) - ℓ (a, u) - π * Complex.I)
      isPreconnected_Ioo (((hℓ.comp (by fun_prop) d1).sub (hℓ.comp (by fun_prop) d2)).sub continuousOn_const)
      (fun u hu => by
        have h4 : y u - y a ≠ 0 := sub_ne_zero.2 (hne _ (d2 u hu)).symm
        rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I, heℓ _ (d1 u hu), heℓ _ (d2 u hu)]
        simp only [← hxy]
        rw [← neg_sub (y u) (y a), neg_div, div_self h4]; norm_num)
      (x := r₁) (y := r₀) ⟨by linarith, h1b⟩ ⟨ha0, by linarith⟩
    have h4 := congrArg Complex.im h3
    simp only [Complex.sub_im] at h4
    linarith
  have s1 := hc.symm (y a) hxb (y r₁) (A1 r₁ ⟨le_rfl, h1b.le⟩).1 (hne _ (hRD m11))
  have s0 := hc.symm (y a) hxb (y r₀) (A0 r₀ ⟨ha0.le, le_rfl⟩).1
    (hne (a, r₀) ⟨le_rfl, ha0, by show r₀ ≤ b; linarith, by show r₀ - a < _; linarith⟩)
  rw [← hxy] at e1 e4
  have hT : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hs : fullTurn * e.sign = 2 * (e.sign * π) := by unfold fullTurn; ring
  refine ⟨k - m, mul_left_cancel₀ hT ?_⟩
  push_cast
  first
  | linear_combination e4 - e2 - e5 - e1 + e3 + s1 - s0 + hs
  | linear_combination e2 - e4 + e5 + e1 - e3 - s1 + s0 + hs
  | linear_combination e4 - e2 - e5 - e1 + e3 + s1 - s0 - hs
  | linear_combination e2 - e4 + e5 + e1 - e3 - s1 + s0 - hs
  | linarith

end IGBlueprint.Lib.N29_13Fin
