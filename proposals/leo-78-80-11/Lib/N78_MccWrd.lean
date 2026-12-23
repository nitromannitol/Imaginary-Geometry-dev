import IGBlueprint.Lib.N78_MccTie
import IGBlueprint.Lib.N78_MrlDat
import IGBlueprint.Lib.N78_MshWrd
import IGBlueprint.Lib.N78_MofEnd

/-!
# Node 78.1, `CatchContStep`: the word of the continuation on the free side

`free_word`: on the side of the chosen corner the word of the continuation and the word of the field have the same one height `h₀`, `|h₀| < lam q`, and no mark; and the
continuation returns to this side at once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {q A B : ℝ} {z : ℂ}

theorem adj_marks {y : ℝ} (hy : y ≠ 0) : y ∉ (Word.adjacent A B).marks := by
  have e1 : ∀ i, (Word.adjacent A B).xL i = 0 := fun i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
    rw [hi]; rfl
  have e2 : ∀ i, (Word.adjacent A B).xR i = 0 := fun i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
    rw [hi]; rfl
  intro h
  have h : y ∈ InteractingSLE.forceJumpSet (Word.adjacent A B).xL (Word.adjacent A B).xR := h
  simp only [InteractingSLE.forceJumpSet, e1, e2, mem_union, mem_insert_iff, mem_range, mem_singleton_iff] at h
  aesop

/-- The heights of the field on one side. -/
theorem free_adj (hw : (Word.adjacent A B).legal) (σ : Side) : ∃ h₀ : ℝ, Free q (Word.adjacent A B) σ h₀ ∧
    h₀ = σ.sign * lam q * (1 + (match σ with | .left => A | .right => B)) := by
  refine ⟨_, fun y hy => ?_, rfl⟩
  have hy0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hy; exact lt_irrefl _ hy
  have h1 := adj_marks (A := A) (B := B) hy0
  refine ⟨h1, ?_⟩
  rw [N14_1.heights_of_unmarked_cum hw.1 q h1, N15_2.cum_adj A B .left (abs_nonneg _), N15_2.cum_adj A B .right (abs_nonneg _)]
  cases σ
  · have hy : 0 < (-1 : ℝ) * y := hy
    rw [ite_eq_left (show y < 0 by linarith)]
    show -lam q * (1 + A) = (-1 : ℝ) * lam q * (1 + A)
    ring
  · have hy : 0 < (1 : ℝ) * y := hy
    rw [ite_eq_right (not_lt.2 (show 0 ≤ y by linarith))]
    show lam q * (1 + B) = (1 : ℝ) * lam q * (1 + B)
    ring

/-- The real points of the free side go to the free side of the landing point. -/
theorem side_out {L : Curve} {x p : ℝ} {e : Side → ℝ} (S : Slit L z x e p) (σ : Side) {t : ℝ} (ht : 0 < σ.sign * t) :
    0 < σ.sign * ((N59_2Fin.hf L ((t + e σ : ℝ) : ℂ)).re - x) ∧ (t + e σ < e .left ∨ e .right < t + e σ) := by
  cases σ
  · have ht : 0 < (-1 : ℝ) * t := ht
    have h1 : t + e .left < e .left := by linarith
    have h2 := S.re_out.1 h1
    exact ⟨show 0 < (-1 : ℝ) * _ by linarith, .inl h1⟩
  · have ht : 0 < (1 : ℝ) * t := ht
    have h1 : e .right < t + e .right := by linarith
    have h2 := S.re_out.2 h1
    exact ⟨show 0 < (1 : ℝ) * _ by linarith, .inr h1⟩

/-- **The word on the free side.** -/
theorem free_word (hq : flowing q) (hw : (Word.adjacent A B).legal) {h : HField}
    (S : Slit (arr q (Word.adjacent A B) z h).stem z (arr q (Word.adjacent A B) z h).x (arr q (Word.adjacent A B) z h).port (arr q (Word.adjacent A B) z h).seam)
    (hj : (arr q (Word.adjacent A B) z h).jumpLaw) (hG : Goes (arr q (Word.adjacent A B) z h)) :
    ∃ h₀ : ℝ, Free q (Word.adjacent A B) (arr q (Word.adjacent A B) z h).chosen h₀ ∧
      Free q (contWord q (Word.adjacent A B) z h) (arr q (Word.adjacent A B) z h).chosen h₀ ∧ |h₀| < lam q ∧
      (contWord q (Word.adjacent A B) z h).cum (arr q (Word.adjacent A B) z h).chosen 0 < avoid q := by
  set w := Word.adjacent A B with hwd
  set a := arr q w z h with ha
  have hl := N62_7Fin.lam_pos hq
  have hP : period q = (4 - q) * lam q := N78_Mof.period_lam hq.1
  have hv : a.slitData.valid := N62_7Fin.slit_valid S (N7_1H.stepsOf_valid q w)
  have hwin := hj.2.2.1
  obtain ⟨hreg, ht, hx⟩ := hG
  obtain ⟨h₀, hF, hval⟩ := free_adj (q := q) hw a.chosen
  have hc : a.c = h₀ := by
    show (N7_1H.stepsOf q w).value a.x + 0 * chi q = _
    rw [zero_mul, add_zero]; exact (hF a.x hx).2
  -- the points of the free side
  have hside : ∀ t : ℝ, 0 < a.chosen.sign * t → N78_Mrl.Free q w z h t ∧ 0 < a.chosen.sign * N78_Mrl.ovr q w z h t := fun t ht => by
    obtain ⟨h1, h2⟩ := side_out S a.chosen ht
    refine ⟨h2, ?_⟩
    have h3 : 0 < a.chosen.sign * (N78_Mrl.ovr q w z h t - a.x) := h1
    linarith [hx, mul_sub a.chosen.sign (N78_Mrl.ovr q w z h t) a.x]
  have hF' : Free q (contWord q w z h) a.chosen h₀ := fun t ht => by
    obtain ⟨h1, h2⟩ := hside t ht
    obtain ⟨h3, h4⟩ := hF _ h2
    obtain ⟨η, hη, v, k1, k2⟩ := N78_Mrl.word_data hq S h1 (by rw [← N7_1H.coe_marksF] at h3; exact h3)
    obtain ⟨-, -, k3, k4⟩ := k1 t (by simpa using hη)
    have k5 : (N7_1H.stepsOf q w).value (N78_Mrl.ovr q w z h t) = v := k2 _ (by simpa using hη)
    exact ⟨k3, by rw [k4, ← k5]; exact h4⟩
  have hslit : ∀ t : ℝ, 0 < a.chosen.sign * t → a.slitData.value (t + cor q w z h) = h₀ := fun t ht => by
    obtain ⟨h1, h2⟩ := hside t ht
    exact (N78_Mrl.slit_value S h1).trans (hF _ h2).2
  refine ⟨h₀, hF, hF', ?_⟩
  have hcum : ∀ C : ℝ, (contWord q w z h).cum a.chosen 0 = C → a.chosen.sign * lam q * (1 + C) = h₀ := by
    rintro _ rfl
    show a.chosen.sign * lam q * (1 + (a.slitData.word q (cor q w z h) 0).cum a.chosen 0) = h₀
    generalize a.chosen = σ at hslit
    cases σ
    · have h1 := N5_2Fin.cum_left_lim (k := q) hq.1 hv (cor q w z h) 0 (le_refl (0:ℝ))
      obtain ⟨y, ⟨-, h3⟩, h4⟩ := ((N5_2Fin.eventually_limL hv (-0 + cor q w z h)).and self_mem_nhdsWithin).exists
      have h4 : y < -0 + cor q w z h := h4
      have h5 := hslit (y - cor q w z h) (show 0 < (-1 : ℝ) * _ by linarith)
      rw [sub_add_cancel, h3] at h5
      rw [h5, zero_mul, add_zero] at h1
      rw [← h1]; show (-1 : ℝ) * lam q * _ = _; ring
    · have h1 := N5_2Fin.cum_right_lim (k := q) hq.1 hv (cor q w z h) 0 (le_refl (0:ℝ))
      obtain ⟨y, ⟨-, h3⟩, h4⟩ := ((N5_2Fin.eventually_limR hv (0 + cor q w z h)).and self_mem_nhdsWithin).exists
      have h4 : 0 + cor q w z h < y := h4
      have h5 := hslit (y - cor q w z h) (show 0 < (1 : ℝ) * _ by linarith)
      rw [sub_add_cancel, h3] at h5
      rw [h5, zero_mul, add_zero] at h1
      rw [← h1]; show (1 : ℝ) * lam q * _ = _; ring
  have hcum := hcum _ rfl
  unfold avoid
  have h3 : a.k = q := rfl
  have hleg := hw.2 a.chosen 0 le_rfl
  rw [hwd, N15_2.cum_adj A B a.chosen le_rfl] at hleg
  by_cases hi : a.index ≤ 0
  · have hch : a.chosen = .right := ite_eq_left hi
    have h0 : a.index = 0 := by
      have : a.turns = (-a.index).toNat := ite_eq_left hi
      omega
    have h1 := (hwin .right).2
    rw [h0] at h1
    have h2 : genuineJump a.k a.c 0 .right = 1 * (a.c - arriveHeight q 0 .right) := rfl
    have hr1 : arriveHeight q 0 .right = -lam q := by
      show -lam q + ((0:ℤ):ℝ) * period q = _
      simp
    rw [h2, hr1, h3, hc, hP] at h1
    rw [hch] at hval hleg hcum ⊢
    have hval : h₀ = (1 : ℝ) * lam q * (1 + B) := hval
    have hleg : -2 < B := hleg
    have hcum : (1 : ℝ) * lam q * (1 + _) = h₀ := hcum
    refine ⟨abs_lt.2 ⟨by nlinarith, by nlinarith [hq.2]⟩, ?_⟩
    by_contra h4
    nlinarith [not_lt.1 h4]
  · have hch : a.chosen = .left := ite_eq_right hi
    have h0 : a.index = 1 := by
      have : a.turns = (a.index - 1).toNat := ite_eq_right hi
      omega
    have h1 := (hwin .left).2
    rw [h0] at h1
    have h2 : genuineJump a.k a.c 1 .left = (-1) * (a.c - arriveHeight q 1 .left) := rfl
    have hr2 : arriveHeight q 1 .left = lam q := by
      show lam q - period q + ((1:ℤ):ℝ) * period q = _
      simp
    rw [h2, hr2, h3, hc, hP] at h1
    rw [hch] at hval hleg hcum ⊢
    have hval : h₀ = (-1 : ℝ) * lam q * (1 + A) := hval
    have hleg : -2 < A := hleg
    have hcum : (-1 : ℝ) * lam q * (1 + _) = h₀ := hcum
    refine ⟨abs_lt.2 ⟨by nlinarith [hq.2], by nlinarith⟩, ?_⟩
    by_contra h4
    nlinarith [not_lt.1 h4]

end IGBlueprint.Lib.N78_Mcc
