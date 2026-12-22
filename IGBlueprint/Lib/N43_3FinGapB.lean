import IGBlueprint.Lib.N43_3FinGapA
import IGBlueprint.Lib.N43_3FinWord
import IGBlueprint.Lib.N43_3FinDefs

/-!
# Node 43.3, the gap: the wall gap of the collar is the wall gap of the ray

`gap_of_arm`: the wall gap in the collar on the sheet `j` is the wall gap of the ray in the half-plane; the turns of the sheet cancel.
`gap_arith`: the bounds of 27.6 fix the number of turns, and exclude the cumulatives in `[0, crit K]` on the wrong shore.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_6Fin (Alive posAt around_zero)

/-! ### Sheets -/

theorem deck_sub (j : ℤ) (u v : ℂ) : deck j u - deck j v = u - v := by unfold deck; ring

theorem logSecants_deck (I : Set ℝ) (L : ℝ → ℂ) (i j : ℤ) : logSecants I (deck i ∘ L) = logSecants I (deck j ∘ L) := by
  unfold logSecants liftedSecants
  simp only [Function.comp_apply, deck_sub]

theorem expTurn_deck (u v : ℂ) (j : ℤ) : expTurn (deck j u) (deck j v) = expTurn (deck 0 u) (deck 0 v) + j * fullTurn := by
  unfold expTurn
  have h1 : deck j u = deck j v ↔ deck 0 u = deck 0 v := by rw [← sub_eq_zero, deck_sub, ← sub_eq_zero (b := deck 0 v), deck_sub]
  simp only [h1, deck_sub]
  have h2 : (deck j u).im = (deck 0 u).im + j * fullTurn := by unfold deck fullTurn; simp; ring
  rw [h2]; ring

variable {k θ : ℝ} {b : Steps} {z : ℂ} {q r : ℝ} {γ : Ray}

/-- **The gap in the collar is the gap of the ray.** -/
theorem gap_of_arm (hk : 0 < k) (hw : N25_6Fin.Walks (around hWin z) γ) (hr : r ≤ z.im) {j : ℤ} {x : ℝ}
    (hl : (colr b z (θ * chi k) q r).lands (around hWin z) (.flow k 0 0) γ j x) {e : Side} {d : ℝ}
    (hd : ((colr b z (θ * chi k) q r).arm (around hWin z) (.flow k 0 0) γ j).wallGap k x
      (colr b z (θ * chi k) q r).value e d) : (Passage.ray hWin z γ k θ).wallGap k (x + q) (b.value q) e d := by
  set W := colr b z (θ * chi k) q r with hW
  set V := around hWin z with hV
  set a := W.arm V (.flow k 0 0) γ j with ha
  set v := Passage.ray hWin z γ k θ with hv
  have hI : a.I = v.I := by show {t | Ray.live (around V 0) γ t} = {t | Ray.live V γ t}; rw [around_zero]
  have hIv : v.I = Alive V γ := rfl
  -- the positions
  have hpos : ∀ᶠ t in late v.I, v.pos t = a.pos t + q := by
    have hS := hl.2.2.2
    change ∀ᶠ t in late a.I, _ at hS
    rw [hI] at hS
    obtain ⟨t₀, ht₀⟩ : v.I.Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
    filter_upwards [hS, N25_6Fin.late_mem ht₀] with t h0 ht
    obtain ⟨⟨ζ, hζ, h1⟩, -⟩ := h0
    have h2 : ζ + q - z = posAt V γ t := by
      have : Ray.atPoint V 0 γ t = posAt V γ t := by
        show (Ray.atClock (around V 0) γ t).η t + 0 = _
        rw [around_zero, add_zero]; rfl
      rw [← this, ← h1]; rfl
    have hne : posAt V γ t ≠ 0 := h2 ▸ Complex.slitPlane_ne_zero (colr_slit hr hζ)
    have hexp : ∀ i : ℤ, Complex.exp (deck i (Ray.logPath V γ t)) = posAt V γ t := fun i => by
      unfold deck
      rw [Complex.exp_add, hw.exp_logPath ht.1 hne]
      have : Complex.exp (fullTurn * i * Complex.I) = 1 := by
        rw [Complex.exp_eq_one_iff]
        exact ⟨i, by unfold fullTurn; push_cast; ring⟩
      rw [this, mul_one]
    have h3 : W.inv (posAt V γ t) = ζ := by
      have h4 : W.inv (posAt V γ t) ∈ halfDisk W.r ∧ W.f (W.inv (posAt V γ t)) = posAt V γ t :=
        Classical.epsilon_spec (p := fun y => y ∈ halfDisk W.r ∧ W.f y = posAt V γ t) ⟨ζ, hζ, h2⟩
      have h5 : W.inv (posAt V γ t) + q - z = ζ + q - z := h4.2.trans h2.symm
      exact add_right_cancel (sub_left_injective h5)
    have h4 : a.pos t = ζ := by
      show W.inv (Complex.exp ((deck j ∘ Ray.logPath (around V 0) γ) t) + 0) = ζ
      rw [around_zero, add_zero, Function.comp_apply, hexp, h3]
    show Complex.exp ((deck 0 ∘ Ray.logPath V γ) t) + z = _
    rw [h4, Function.comp_apply, hexp, ← h2]; ring
  -- the angles
  have harg : ∀ s t, a.arg s t = v.arg s t + j * fullTurn := fun s t => by
    show logSecants {t | Ray.live (around V 0) γ t} (deck j ∘ Ray.logPath (around V 0) γ) s t +
      expTurn ((deck j ∘ Ray.logPath (around V 0) γ) s) ((deck j ∘ Ray.logPath (around V 0) γ) t) - 0 =
        logSecants {t | Ray.live V γ t} (deck 0 ∘ Ray.logPath V γ) s t +
          expTurn ((deck 0 ∘ Ray.logPath V γ) s) ((deck 0 ∘ Ray.logPath V γ) t) + j * fullTurn
    rw [around_zero, logSecants_deck _ _ j 0, Function.comp_apply, Function.comp_apply, expTurn_deck, Function.comp_apply,
      Function.comp_apply]
    ring
  obtain ⟨J, ⟨h1, h2⟩, h3⟩ := hd
  rw [hI] at h1 h2
  refine ⟨J - j, ⟨?_, ?_⟩, ?_⟩
  · have h4 := h1.add_const (q : ℂ)
    rw [← Complex.ofReal_add] at h4
    exact h4.congr' (hpos.mono fun t ht => ht.symm)
  · filter_upwards [h2, hpos] with u ⟨h4, h5⟩ h6
    refine ⟨?_, ?_⟩
    · rw [h6]
      have : 0 < (a.pos u).im := h4
      show 0 < (a.pos u + q).im
      simpa using this
    · have h7 := h5.sub_const (j * fullTurn)
      have e : ((x + q : ℝ) : ℂ) - v.pos u = x - a.pos u := by rw [h6]; push_cast; ring
      rw [e]
      convert h7 using 2
      · rw [harg]; ring
      · push_cast; ring
  · rw [h3]
    show -0 * chi k - j * (Seed.flow k 0 0).r + J * period k + _ - (b.value q + θ * chi k) =
      -θ * chi k - (0 : ℤ) * (Seed.flow k 0 0).r + ((J - j : ℤ) : ℝ) * period k + _ - b.value q
    rw [N25_6Fin.flow_r hk]
    push_cast; ring

/-! ### The number of turns -/

/-- **The bounds fix the number of turns.** `T` is the period, `c` the cumulative, `n` the unknown number of turns. -/
theorem gap_arith {l l' T av c D : ℝ} {n : ℤ} (hl : 0 < l) (h2 : 2 * l ≤ T) (h3 : T + 4 * l' = 4 * l) (hav : av * l' = T / 2)
    (hl' : 0 < l') (h2' : 2 ≤ av) (h4 : -(T / 2) < D) (h5 : D < 2 * l - T / 2) (hc : -2 < c) (hc' : c < av) :
    (D = -c * l' + n * T → D = -c * l') ∧
      (D = (2 + c) * l' + n * T → (c < 0 ∨ av - 2 < c) ∧ D = (2 + c) * l' - if c < 0 then 0 else T) := by
  have e1 : c * l' < T / 2 := by rw [← hav]; exact mul_lt_mul_of_pos_right hc' hl'
  have e2 : -2 * l' < c * l' := mul_lt_mul_of_pos_right hc hl'
  have hT : 0 < T := by linarith
  constructor
  · intro h
    have v1 : (n : ℝ) * T < 1 * T := by linarith
    have v2 : (-1 : ℝ) * T < n * T := by linarith
    have v3 : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right v1 hT.le
    have v4 : -1 < n := by exact_mod_cast lt_of_mul_lt_mul_right v2 hT.le
    have : n = 0 := by omega
    rw [h, this]; simp
  · intro h
    have v1 : (n : ℝ) * T < 1 * T := by linarith
    have v2 : (-2 : ℝ) * T < n * T := by linarith
    have v3 : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right v1 hT.le
    have v4 : -2 < n := by exact_mod_cast lt_of_mul_lt_mul_right v2 hT.le
    rcases (show n = 0 ∨ n = -1 by omega) with h0 | h0
    · rw [h0] at h
      have hc0 : c < 0 := by
        by_contra hn
        have := mul_nonneg (not_lt.1 hn) hl'.le
        push_cast at h; linarith
      rw [ite_eq_left hc0, h]
      exact ⟨Or.inl hc0, by push_cast; ring⟩
    · rw [h0] at h
      push_cast at h
      have hc0 : av - 2 < c := by
        have : av * l' < (2 + c) * l' := by rw [hav]; linarith
        linarith [lt_of_mul_lt_mul_right this hl'.le]
      have hc1 : ¬ c < 0 := by linarith
      rw [ite_eq_right hc1, h]
      exact ⟨Or.inr hc0, by ring⟩

end IGBlueprint.Lib.N43_3Fin
