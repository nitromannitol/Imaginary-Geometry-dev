import IGBlueprint.Lib.N48_2FinIvl
import IGBlueprint.HydroCuts

/-!
# Node 48.2: the word of the two new banks

`mean_core`: a harmonic function with logarithmic growth, the outer values `± v`, and on `(L,R)` the values of the plain word read through a
conformal map `b`, is the mean of `twoNewBanks K L R W n`. The point `W` is the point at which `b` changes its sign.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (vanish ivt chartBound_add chartBound_smul chartBound_bdd shift_mem ivt_mem)

theorem valid_banks (K L R W : ℝ) (n : ℤ) : (twoNewBanks K L R W n).valid := by
  intro y hy
  have hy' : y ≠ L ∧ y ≠ W ∧ y ≠ R := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hy (by simp [twoNewBanks])
  have key : ∀ c : ℝ, y ≠ c → ∀ᶠ z in 𝓝 y, (z < c ↔ y < c) ∧ (c < z ↔ c < y) := fun c hc => by
    rcases lt_or_gt_of_ne hc with h | h
    · filter_upwards [gt_mem_nhds h] with z hz
      exact ⟨iff_of_true hz h, iff_of_false (not_lt.2 (le_of_lt hz)) (not_lt.2 h.le)⟩
    · filter_upwards [lt_mem_nhds h] with z hz
      exact ⟨iff_of_false (not_lt.2 (le_of_lt hz)) (not_lt.2 h.le), iff_of_true hz h⟩
  filter_upwards [key L hy'.1, key W hy'.2.1, key R hy'.2.2] with z h1 h2 h3
  simp only [twoNewBanks, h1.1, h2.1, h3.2]

theorem I_H : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp

/-- Two arguments of one derivative differ by a multiple of the full turn. -/
theorem lift_turn {b : ℂ → ℂ} {α a : ℂ → ℝ} (h : Lift H b α) (h' : Lift H b a) : ∃ m : ℤ, ∀ w ∈ H, α w = a w + m * (2 * π) := by
  obtain ⟨m, hm⟩ := N27_1Fin.argOf_diff (h.2 _ I_H) (h'.2 _ I_H)
  refine ⟨m, fun w hw => ?_⟩
  have h1 := N7_3Fin.lift_diff (convex_halfSpace_im_gt 0).isPreconnected h h' hw I_H
  unfold fullTurn at hm
  linarith

theorem mean_core {K L R : ℝ} (hLR : L ≤ R) {u : ℂ → ℝ} (hu : Harmonic H u)
    (hg : ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ chartBound (fun w => u (w + x)) r) (hgi : ∃ r : ℝ, 0 < r ∧ chartBound (u ∘ ivt) r)
    {b : ℂ → ℂ} {α : ℂ → ℝ} (hα : Lift H b α) (hb : Along b (Ioo L R)) (i : ℤ)
    (hl : ∀ x < L, Tendsto u (𝓝[H] (x : ℂ)) (𝓝 ((1 + crit K) * lam K)))
    (hr : ∀ x > R, Tendsto u (𝓝[H] (x : ℂ)) (𝓝 (-((1 + crit K) * lam K))))
    (hm : ∀ x ∈ Ioo L R, ∀ y : ℝ, y ≠ 0 → Tendsto b (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) →
      Tendsto (fun z => u z + chi (dual K) * α z) (𝓝[H] (x : ℂ)) (𝓝 ((if y < 0 then lam K else -lam K) + i * period (dual K)))) :
    ∃ (W : ℝ) (n : ℤ), W ∈ Icc L R ∧ (∀ z ∈ H, u z = (twoNewBanks K L R W n).mean z) ∧
      ∀ x ∈ Ioo L R, ∀ y : ℝ, Tendsto b (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) → (x < W → y < 0) ∧ (W < x → 0 < y) := by
  classical
  obtain ⟨p, a, ha, hpc, hpm, hp⟩ := exists_ivl hb
  obtain ⟨m, hma⟩ := lift_turn hα ha
  have hnb : ∀ x : ℝ, (𝓝[H] (x : ℂ)).NeBot := fun x => N43_5Fin.Two.neBot x
  -- the point at which the sign changes
  obtain ⟨W, hW, hW1, hW2⟩ : ∃ W ∈ Icc L R, (∀ x ∈ Ioo L R, x < W → p x < 0) ∧ ∀ x ∈ Ioo L R, W < x → 0 < p x := by
    let A : Set ℝ := insert L {x | x ∈ Ioo L R ∧ p x < 0}
    have hAb : BddAbove A := ⟨R, by rintro x (rfl | hx); exacts [hLR, hx.1.2.le]⟩
    have hAn : A.Nonempty := ⟨L, mem_insert _ _⟩
    refine ⟨sSup A, ⟨le_csSup hAb (mem_insert _ _), csSup_le hAn (by rintro x (rfl | hx); exacts [hLR, hx.1.2.le])⟩, fun x hx h => ?_, fun x hx h => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hAn h
      rcases hy with rfl | hy
      · exact absurd hxy (not_lt.2 hx.1.le)
      · exact (hpm hx hy.1 hxy).trans hy.2
    · obtain ⟨y, h1, h2⟩ := exists_between h
      have hyI : y ∈ Ioo L R := ⟨(le_csSup hAb (mem_insert _ _)).trans_lt h1, h2.trans hx.2⟩
      have h3 : 0 ≤ p y := by
        by_contra hn
        exact absurd (le_csSup hAb (mem_insert_of_mem _ ⟨hyI, not_le.1 hn⟩)) (not_le.2 h1)
      exact h3.trans_lt (hpm hyI hx h2)
  refine ⟨W, i - m, hW, ?_, fun x hx y hy => ?_⟩
  swap
  · have := hnb x
    have h1 : (y : ℂ) = p x := tendsto_nhds_unique (hy.mono_right nhdsWithin_le_nhds) ((hp x hx).1.mono_right nhdsWithin_le_nhds)
    rw [Complex.ofReal_injective h1]
    exact ⟨hW1 x hx, hW2 x hx⟩
  set d := twoNewBanks K L R W (i - m) with hd
  obtain ⟨s1, ⟨C, hC⟩, s2⟩ := N25_6Fin.mean_spec (valid_banks K L R W (i - m))
  have key := vanish (D := fun z => u z - d.mean z) (E := {L, W, R}) (fun z hz => (hu z hz).sub (s1 z hz)) (by simp)
    (fun x hx => ?_) (fun x => ?_) ?_
  · exact fun z hz => sub_eq_zero.1 (key z hz)
  · -- the boundary values
    have hx' : x ≠ L ∧ x ≠ W ∧ x ≠ R := ⟨fun h => hx (by simp [h]), fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩
    have h2 := s2 x (fun h => by
      have : x ∈ ({L, W, R} : Finset ℝ) := h
      simp [hx'.1, hx'.2.1, hx'.2.2] at this)
    suffices h1 : Tendsto u (𝓝[H] (x : ℂ)) (𝓝 (d.value x)) by rw [← sub_self (d.value x)]; exact h1.sub h2
    rcases lt_or_gt_of_ne hx'.1 with h | h
    · have e : d.value x = (1 + crit K) * lam K := by simp [hd, twoNewBanks, h]
      rw [e]; exact hl x h
    rcases lt_or_gt_of_ne hx'.2.2 with h' | h'
    swap
    · have e : d.value x = -((1 + crit K) * lam K) := by simp [hd, twoNewBanks, not_lt.2 h.le, h']
      rw [e]; exact hr x h'
    have hxI : x ∈ Ioo L R := ⟨h, h'⟩
    have hp0 : p x ≠ 0 := by
      rcases lt_or_gt_of_ne hx'.2.1 with h3 | h3
      · exact (hW1 x hxI h3).ne
      · exact (hW2 x hxI h3).ne'
    have hsgn : p x < 0 ↔ x < W := ⟨fun h3 => by
      by_contra h4
      exact absurd (hW2 x hxI (lt_of_le_of_ne (not_lt.1 h4) (Ne.symm hx'.2.1))) (not_lt.2 h3.le), hW1 x hxI⟩
    have h3 := hm x hxI (p x) hp0 (hp x hxI).1
    have h4 : Tendsto (fun z => chi (dual K) * α z) (𝓝[H] (x : ℂ)) (𝓝 (chi (dual K) * (0 + m * (2 * π)))) := by
      refine (((hp x hxI).2.add_const (m * (2 * π))).const_mul (chi (dual K))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hma z hz]
    have h5 := h3.sub h4
    simp only [add_sub_cancel_right] at h5
    have e : d.value x = (if p x < 0 then lam K else -lam K) + i * period (dual K) - chi (dual K) * (0 + m * (2 * π)) := by
      simp only [hd, twoNewBanks, not_lt.2 h.le, not_lt.2 h'.le, hsgn, ite_false, period]
      push_cast; ring
    rw [e]; exact h5
  · obtain ⟨r, hr0, h1⟩ := hg x
    have h2 := chartBound_add h1 (chartBound_smul (chartBound_bdd (f := fun w => d.mean (w + x)) (r := r) (C := C)
      fun z hz => hC _ (shift_mem hz x)) (-1))
    refine ⟨r, hr0, ?_⟩
    convert h2 using 2 with w
    ring
  · obtain ⟨r, hr0, h1⟩ := hgi
    have h2 := chartBound_add h1 (chartBound_smul (chartBound_bdd (f := d.mean ∘ ivt) (r := r) (C := C)
      fun z hz => hC _ (ivt_mem hz)) (-1))
    refine ⟨r, hr0, ?_⟩
    convert h2 using 2 with w
    simp only [comp_apply]; ring

end IGBlueprint.Lib.N48_2Fin
