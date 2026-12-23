import IGBlueprint.Lib.N40_4FinDefs
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N28_2P9LowAux
import IGBlueprint.Lib.N7_3FinTurnB
import IGBlueprint.Lib.N27_5FinAsmB

/-!
# Node 40.4: the words in a gap

`wordStep : WordStep`. In a gap the word at the angle `θ` has all its marks at the origin, and its cumulatives are those of
`gapWeights`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint

theorem flowing_of (K : ℝ) (p : Seed) (hp : p.sector K) : flowing p.q := by
  have h4 : 4 < K := hp.1
  have h : p.q = 16 / K := hp.2.1
  refine ⟨by rw [h]; positivity, ?_⟩
  rw [h, div_lt_iff₀ (by linarith)]; linarith

theorem heights_valid (k : ℝ) : (gapHeights k).valid := by
  intro y hy
  have h0 : y ≠ 0 := fun h => hy (Finset.mem_singleton.2 h)
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [Iio_mem_nhds h] with z hz
    simp only [gapHeights, ite_eq_left h, ite_eq_left (show z < 0 from hz)]
  · filter_upwards [Ioi_mem_nhds h] with z hz
    simp only [gapHeights, ite_eq_right h.not_gt, ite_eq_right (show ¬ z < 0 from (show (0:ℝ) < z from hz).not_gt)]

/-- The marks of the word are at the origin. -/
theorem sites_zero {k θ : ℝ} {e : Side} {x : ℝ} (hx : x ∈ ((gapHeights k).word k 0 θ).sites e) : x = 0 := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨i, hi⟩ := List.get_of_mem hb
  cases e
  · have h1 : x ∈ range ((gapHeights k).word k 0 θ).xL := ⟨i, congrArg Prod.fst hi⟩
    rw [N5_2Fin.range_xL] at h1
    rcases h1 with h | h
    · exact h
    · have := h.2.2
      rw [add_zero] at this
      exact Finset.mem_singleton.1 this
  · have h1 : x ∈ range ((gapHeights k).word k 0 θ).xR := ⟨i, congrArg Prod.fst hi⟩
    rw [N5_2Fin.range_xR] at h1
    rcases h1 with h | h
    · exact h
    · have := h.2.2
      rw [add_zero] at this
      exact Finset.mem_singleton.1 this

theorem cum_const {w : Word} {e : Side} (h : ∀ x ∈ w.sites e, x = 0) {v : ℝ} (hv : 0 ≤ v) : w.cum e v = w.cum e 1 := by
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : ((w.atSide e).get i).1 = 0 := h _ ⟨((w.atSide e).get i).2, List.get_mem _ _⟩
  rw [h0, abs_zero, ite_eq_left hv, ite_eq_left zero_le_one]

/-- The cumulatives of the word. -/
theorem cum_gap {k θ : ℝ} (hk : flowing k) (e : Side) {v : ℝ} (hv : 0 ≤ v) :
    ((gapHeights k).word k 0 θ).cum e v =
      e.select ((3 * π / 2 - θ) * chi k / lam k - 2) ((θ - π / 2) * chi k / lam k - 2) := by
  have hl : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have h1 := N7_3Fin.lp_lam hk.1
  rw [cum_const (fun x hx => sites_zero hx) hv]
  have hs : e.sign ∈ e.ray := by cases e <;> simp [Side.ray, Side.sign]
  have ha : |e.sign| = 1 := by cases e <;> simp [Side.sign]
  have hne : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  have hm : e.sign ∉ ((gapHeights k).word k 0 θ).marks := by
    rw [N7_1H.mem_marks]
    rintro (h | ⟨i, h, h'⟩ | ⟨i, h, h'⟩)
    · exact hne h
    · exact hne (h'.symm.trans (sites_zero (e := .left) (k := k) (θ := θ) ⟨i.2, h⟩))
    · exact hne (h'.symm.trans (sites_zero (e := .right) (k := k) (θ := θ) ⟨i.2, h⟩))
  have h2 := N42_1Fin.cum_heights hk.1 (N5_2.word_ordered (gapHeights k) k 0 θ) hs hm
  rw [ha] at h2
  rw [h2, N5_2Fin.heights_value hk.1 (heights_valid k) 0 θ hne (by
    rw [add_zero]; exact fun h => hne (Finset.mem_singleton.1 h))]
  cases e
  · show -1 + -1 * ((if (-1 : ℝ) + 0 < 0 then lp k else -lp k) - π * chi k + θ * chi k) / lam k = _
    rw [ite_eq_left (by norm_num)]
    show _ = (3 * π / 2 - θ) * chi k / lam k - 2
    field_simp
    linear_combination (-1 : ℝ) * h1
  · show -1 + 1 * ((if (1 : ℝ) + 0 < 0 then lp k else -lp k) - π * chi k + θ * chi k) / lam k = _
    rw [ite_eq_right (by norm_num)]
    show _ = (θ - π / 2) * chi k / lam k - 2
    field_simp
    linear_combination (-1 : ℝ) * h1

/-- Both cumulatives are above `-2`. -/
theorem gap_legal {k θ : ℝ} (hk : flowing k) (hθ : θ ∈ strictAngles) : ((gapHeights k).word k 0 θ).legal := by
  have hl : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have hc : 0 < chi k := N27_5Fin.chi_pos hk
  refine ⟨N5_2.word_ordered _ k 0 θ, fun e r hr => ?_⟩
  rw [cum_gap hk e hr]
  cases e
  · have : 0 < (3 * π / 2 - θ) * chi k / lam k := div_pos (mul_pos (by linarith [hθ.2]) hc) hl
    show -2 < (3 * π / 2 - θ) * chi k / lam k - 2
    linarith
  · have : 0 < (θ - π / 2) * chi k / lam k := div_pos (mul_pos (by linarith [hθ.1]) hc) hl
    show -2 < (θ - π / 2) * chi k / lam k - 2
    linarith

/-- **The words in a gap.** -/
theorem wordStep : WordStep := by
  intro K p hp θ hθ
  have hk := flowing_of K p hp
  refine ⟨N5_2.ready_of_legal (gap_legal hk hθ), fun e v hv => ?_⟩
  rw [cum_gap hk e hv]
  have h1 : ∀ x : ℝ, x = ∑ _i : Fin 1, if |(0 : ℝ)| ≤ v then x else 0 := fun x => by simp [hv]
  cases e
  · exact h1 _
  · exact h1 _

end IGBlueprint.Lib.N40_4Fin
