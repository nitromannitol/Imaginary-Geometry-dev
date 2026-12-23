import IGBlueprint.Lib.N72_2FinFoV
import IGBlueprint.Lib.N72_2FinFoW
import IGBlueprint.Lib.N72_2FinWrd
import IGBlueprint.Lib.N55_1FinDefs
import IGBlueprint.Lib.N7_3FinWall

/-!
# Node 72.2, FollowStep: the marks and the constant of a cone profile

`gap_iff`, `sum_le`, `sum_ge`: the marks and the partial sums of the marked word. `Tie p e o`: the opening `o` belongs to the profile and to
the pole at the angle `e`. `tie_const`: the constant of the change of mean.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

open IGBlueprint.Lib.N33_1FinDet

variable {p : ConeProfile}

/-! ### The marks of the profile -/

theorem marked_turn (i : (markedWord p).Idx) : (markedWord p).offset i = 0 := by
  have h : ∀ d ∈ (markedWord p).data, d.2.2 = 0 := fun d hd => by
    rcases marked_mem hd with rfl | hd | rfl
    · rfl
    · simp only [ConeProfile.circular, List.mem_append, List.mem_map, List.mem_singleton, List.mem_reverse] at hd
      rcases hd with (⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩ <;> rfl
    · rfl
  unfold CircleWord.offset CircleWord.turns
  rw [h _ (List.get_mem _ _)]; simp

theorem marked_gap (i : (markedWord p).Idx) : (markedWord p).gap i = (markedWord p).v i := by
  unfold CircleWord.gap; rw [marked_turn]; show _ + 0 - 0 = _; ring

theorem gap_iff {a : ℝ} (ha : a ∈ Ioo 0 (2 * Real.pi)) : (∃ i, (markedWord p).gap i = a) ↔ circleMark p a := by
  constructor
  · rintro ⟨i, hi⟩
    rw [marked_gap] at hi
    have h1 := List.get_mem (markedWord p).data i
    have h2 : ((markedWord p).data.get i).1 = a := hi
    rcases marked_mem h1 with h | h | h
    · rw [h] at h2; exact absurd h2 ha.1.ne
    · simp only [ConeProfile.circular, List.mem_append, List.mem_map, List.mem_singleton, List.mem_reverse] at h
      rcases h with (⟨x, hx, h⟩ | h) | ⟨x, hx, h⟩
      · rw [← h] at h2
        exact Or.inr (Or.inl ⟨x.2, by rw [N61_1.atSide_right, ← h2]; exact hx⟩)
      · rw [h] at h2; exact Or.inl h2.symm
      · rw [← h] at h2
        refine Or.inr (Or.inr ⟨x.2, ?_⟩)
        rw [N61_1.atSide_left, ← h2]
        simpa using hx
    · rw [h] at h2; exact absurd h2 ha.2.ne'
  · intro h
    have key : ∃ d ∈ (markedWord p).data, d.1 = a := by
      simp only [markedWord, ConeProfile.circular, List.mem_append, List.mem_map, List.mem_singleton, List.mem_reverse]
      rcases h with h | ⟨b, h⟩ | ⟨b, h⟩
      · exact ⟨_, Or.inl (Or.inr (Or.inl (Or.inr rfl))), h.symm⟩
      · rw [N61_1.atSide_right] at h
        exact ⟨(a, b, 0), Or.inl (Or.inr (Or.inl (Or.inl ⟨_, h, rfl⟩))), rfl⟩
      · rw [N61_1.atSide_left] at h
        exact ⟨(fullTurn + (a - fullTurn), b, 0), Or.inl (Or.inr (Or.inr ⟨_, h, rfl⟩)), by ring⟩
    obtain ⟨d, hd, hda⟩ := key
    obtain ⟨i, hi⟩ := List.get_of_mem hd
    exact ⟨i, by rw [marked_gap]; show ((markedWord p).data.get i).1 = a; rw [hi, hda]⟩

theorem sum_le (hp : p.good) {a : ℝ} (hm : ¬circleMark p a) :
    (∑ i : (markedWord p).Idx, if (markedWord p).gap i ≤ a then (markedWord p).ρ i else 0) = p.clockwiseSum a := by
  have hc : a ≠ p.closing := fun h => hm (Or.inl h)
  rw [marked_sum p fun y => y ≤ a, ConeProfile.clockwiseSum]
  by_cases h : a < p.closing
  · rw [ite_eq_left h, ite_eq_right (not_le.2 h), pSum_none (l := p.word.atSide .left) fun x hx h1 => by linarith [(left_site hp hx).2],
      add_zero, add_zero, N61_1.cum_eq]
    refine pSum_congr (l := p.word.atSide .right) (P := fun y => y ≤ a) (Q := fun y => |y| ≤ a) fun x hx => ?_
    show x.1 ≤ a ↔ |x.1| ≤ a
    rw [abs_of_nonneg (right_site hp hx).1]
  · have h' : p.closing ≤ a := not_lt.1 h
    rw [ite_eq_right h, ite_eq_left h', pSum_congr (l := p.word.atSide .right) (P := fun y => y ≤ a) (Q := fun _ => True)
      fun x hx => iff_true_intro ((right_site hp hx).2.le.trans h'), pSum_true]
    have h1 := pSum_add_not (p.word.atSide .left) fun y => 2 * Real.pi + y ≤ a
    have h2 : pSum (p.word.atSide .left) (fun y => ¬2 * Real.pi + y ≤ a) = p.word.cum .left (fullTurn - a) := by
      rw [N61_1.cum_eq]
      refine pSum_congr (l := p.word.atSide .left) (P := fun y => ¬2 * Real.pi + y ≤ a) (Q := fun y => |y| ≤ fullTurn - a) fun x hx => ?_
      show ¬2 * Real.pi + x.1 ≤ a ↔ |x.1| ≤ fullTurn - a
      rw [abs_of_nonpos (left_site hp hx).1, not_le]
      unfold fullTurn
      constructor
      · intro h3; linarith
      · intro h3
        refine lt_of_le_of_ne (by linarith) fun h4 => hm (Or.inr (Or.inr ⟨x.2, ?_⟩))
        rw [show a - fullTurn = x.1 by unfold fullTurn; linarith]
        exact hx
    rw [pSum_true, h2] at h1
    linarith

theorem sum_ge (hp : p.good) {a : ℝ} (ha : a ∈ Ioo 0 (2 * Real.pi)) (hm : ¬circleMark p a) :
    (∑ i : (markedWord p).Idx, if a ≤ (markedWord p).gap i then (markedWord p).ρ i else 0) = p.c - p.clockwiseSum a := by
  have h1 : (∑ i : (markedWord p).Idx, if a ≤ (markedWord p).gap i then (markedWord p).ρ i else 0) +
      (∑ i : (markedWord p).Idx, if (markedWord p).gap i ≤ a then (markedWord p).ρ i else 0) = p.c := by
    rw [← marked_total p, CircleWord.total, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy ((markedWord p).gap i) a with h | h | h
    · rw [ite_eq_right (not_le.2 h), ite_eq_left h.le, zero_add]
    · exact absurd ((gap_iff ha).1 ⟨i, h⟩) hm
    · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h), add_zero]
  rw [sum_le hp hm] at h1
  linarith

/-! ### The frame of a wide opening -/

/-- What ties an opening to the profile: the word, and the angle of the pole. -/
structure Tie (p : ConeProfile) (e : ℝ) (o : Wop) : Prop where
  geo : Geo o
  word : o.a = markedWord p
  mem : e ∈ Ioo 0 (2 * Real.pi)
  pole : cis e = o.poleImage
  mark : ¬circleMark p e

section Tie

variable {e : ℝ} {o : Wop}

theorem cis_inj {x y : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) (hy : y ∈ Icc 0 (2 * Real.pi)) (h : cis x = cis y) : x = y := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : (x : ℂ) = y + n * (2 * Real.pi) := by
    have : ((x : ℂ) - (y + n * (2 * Real.pi))) * Complex.I = 0 := by linear_combination hn
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right Complex.I_ne_zero)
  have h2 : x = y + n * (2 * Real.pi) := by exact_mod_cast h1
  have hpi := Real.pi_pos
  have h3 : n < 1 := by
    by_contra hc
    have : (1 : ℝ) ≤ n := by exact_mod_cast not_lt.1 hc
    nlinarith [hx.2, hy.1]
  have h4 : -1 < n := by
    by_contra hc
    have : (n : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hc
    nlinarith [hx.1, hy.2]
  have : n = 0 := by omega
  rw [h2, this]; simp

theorem tie_marks (hp : p.good) {e : ℝ} (he : e ∈ Ioo 0 (2 * Real.pi)) (hm : ¬circleMark p e) (i : (markedWord p).Idx) :
    cis ((markedWord p).v i) ≠ cis e := fun h => by
  rw [← marked_gap] at h
  exact hm ((gap_iff he).1 ⟨i, (cis_inj he ((marked_ordered hp).2 i) h.symm).symm⟩)

theorem tie_pivot (T : Tie p e o) : o.pivot = e := by
  have h := pivot_spec o.toOpening T.geo.z_pos
  rw [th0, T.word] at h
  have h2 := h.2
  rw [show (markedWord p).w + o.pivot = o.pivot by show 0 + _ = _; ring, ← T.pole] at h2
  exact (cis_inj T.mem ⟨h.1.1.le, h.1.2.le⟩ h2.symm).symm

/-- **The constant.** -/
theorem tie_const (hp : p.good) (T : Tie p e o) : calC o p.K p.C 0 = -(2 * Real.pi * chi p.K) := by
  have hz := T.geo.z_pos
  have hz0 := z_ne hz
  have hK : 0 < p.K := by linarith [hp.1]
  have h1 : o.z / conj o.z = cis (-e) := by
    have h2 : cis (-e) = (o.poleImage)⁻¹ := by
      rw [← T.pole]; unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h2]
    unfold Opening.poleImage
    rw [T.word, show cis (markedWord p).w = 1 by show cis 0 = 1; simp [cis], one_mul, inv_div]
    rfl
  have h2 : (1 - o.z / conj o.z).arg = Real.pi / 2 - e / 2 := by
    have h3 : 1 - o.z / conj o.z = ((2 * Real.sin (e / 2) : ℝ) : ℂ) * (Complex.cos ((Real.pi / 2 - e / 2 : ℝ) : ℂ) + Complex.sin ((Real.pi / 2 - e / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [h1, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      unfold cis
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      have h4 : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
        rw [show e = 2 * (e / 2) by ring, Real.cos_two_mul, show 2 * (e / 2) / 2 = e / 2 by ring]
        linarith [Real.sin_sq_add_cos_sq (e / 2)]
      have h5 : Real.sin e = 2 * Real.sin (e / 2) * Real.cos (e / 2) := by
        rw [show e = 2 * (e / 2) by ring, Real.sin_two_mul, show 2 * (e / 2) / 2 = e / 2 by ring]
      rw [h4, h5]
      push_cast
      ring
    rw [h3]
    exact Complex.arg_mul_cos_add_sin_mul_I (by
      have := Real.sin_pos_of_pos_of_lt_pi (x := e / 2) (by linarith [T.mem.1]) (by linarith [T.mem.2])
      positivity) ⟨by linarith [T.mem.2, Real.pi_pos], by linarith [T.mem.1, Real.pi_pos]⟩
  have h3 : th0 o.toOpening = e := by
    rw [th0, tie_pivot T, T.word]; show 0 + e = e; ring
  have h4 : ∑ i, o.a.ρ i * o.a.offset i = 0 := by
    rw [T.word]; exact Finset.sum_eq_zero fun i _ => by rw [marked_turn, mul_zero]
  have h5 : ∑ i, o.a.ρ i = p.c := by rw [T.word]; exact marked_total p
  have h6 : o.a.w = 0 := by rw [T.word]; rfl
  have hs := Real.sqrt_pos.2 hK
  have h8 : period (dual p.K) = -(2 * Real.pi * chi p.K) := by
    have h9 := N55_1Fin.period_dual hp.1
    have h10 : chi p.K = 2 / Real.sqrt p.K - Real.sqrt p.K / 2 := rfl
    have h11 : Real.sqrt p.K * Real.sqrt p.K = p.K := Real.mul_self_sqrt hK.le
    rw [N7_3Fin.lam_eq] at h9
    have h12 : period (dual p.K) = 2 * ((p.K / 2 - 2) * (Real.pi / Real.sqrt p.K)) := by linarith
    rw [h12, h10]
    field_simp
    linear_combination (-1 : ℝ) * h11
  unfold calC
  rw [h2, h3, h4, h5, h6, ConeProfile.C, h8, N7_3Fin.lam_eq]
  field_simp
  ring

end Tie

end IGBlueprint.Lib.N72_2Fin.Fo
