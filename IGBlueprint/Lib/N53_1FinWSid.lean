import IGBlueprint.Lib.N53_1FinHTai
import IGBlueprint.Lib.N29_13FinExt
import IGBlueprint.Lib.N29_13FinGap
import IGBlueprint.Lib.N29_13FinStr

/-!
# Node 53.1, landing of the arms: the argument of the secants on one side of a line

`f` is a proper line, `x = f s` a point on it and `e` a side. `Sl f s e Λ`: `Λ w` is a continuous argument of `x - w` on the closed
side `e` without `x`, and on the line before `x` it is the normalized argument of the secants. `Sl.far`: along a line `g` on this side
`Λ` is the principal argument far to the left, and half a turn more, with the sign of the side, far to the right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair logSecants_spec connected_turn_constant)
open IGBlueprint.Lib.N27_3Fin (argOf_diff argOf_arg)

variable {f g : ℝ → ℂ} {s : ℝ} {e : Side}

/-- The closed side without the point. -/
def Csd (f : ℝ → ℂ) (s : ℝ) (e : Side) : Set ℂ := closure (sd1 f e) \ {f s}

theorem sign_cases (e : Side) : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]

structure Sl (f : ℝ → ℂ) (s : ℝ) (e : Side) (Λ : ℂ → ℝ) : Prop where
  cont : ContinuousOn Λ (Csd f s e)
  arg : ∀ w ∈ Csd f s e, ArgOf (Λ w) (f s - w)
  left : ∀ u < s, Λ (f u) = logSecants univ f u s

theorem line_mem (hf : ProperLine f) (e : Side) {u : ℝ} (hu : u ≠ s) : f u ∈ Csd f s e :=
  ⟨range_sub hf (pair_sd f e) ⟨u, rfl⟩, fun h => hu (hf.inj h)⟩

theorem not_opp (hf : ProperLine f) {w : ℂ} (h : w ∈ closure (sd1 f e)) : w ∉ sd1 f e.opp := fun h' => by
  obtain ⟨-, ho, hd, -⟩ := (pair_sd f e).props hf
  exact Set.disjoint_left.1 (hd.closure_left ho) h h'

theorem exists_lift0 (hf : ProperLine f) (s : ℝ) (e : Side) : ∃ Λ : ℂ → ℝ, ContinuousOn Λ (Csd f s e) ∧
    ∀ w ∈ Csd f s e, ArgOf (Λ w) (f s - w) := by
  obtain ⟨G, hG⟩ := exists_str hf (pair_sd f e)
  have hGx : (G (f s)).im = 0 := by
    have h1 : f s ∉ sd1 f e ∪ sd1 f e.opp := by
      rw [((pair_sd f e).props hf).2.2.2]; exact fun h => h ⟨s, rfl⟩
    have h2 := (hG (f s)).1
    have h3 := (hG (f s)).2
    rcases lt_trichotomy (G (f s)).im 0 with h | h | h
    · exact absurd (Or.inr (h3.2 h)) h1
    · exact h
    · exact absurd (Or.inl (h2.2 h)) h1
  let c : ℝ → ℝ := fun θ => max 0 (min θ π)
  have hc : Continuous c := by fun_prop
  let y : ℝ × ℝ → ℂ := fun q => G (f s) + Complex.exp ((q.1 : ℂ) + (c q.2 : ℂ) * Complex.I)
  have hy : Continuous y := by fun_prop
  obtain ⟨L, hL, he⟩ := N27_1Fin.exists_lift (D := univ) isOpen_univ convex_univ univ_nonempty (B := fun q => f s - G.symm (y q))
    (continuous_const.sub (G.symm.continuous.comp hy)).continuousOn (fun q _ h => by
      have h1 : y q = G (f s) := by
        have := congrArg G (sub_eq_zero.1 h)
        rw [G.apply_symm_apply] at this
        exact this.symm
      exact Complex.exp_ne_zero _ (left_eq_add.1 h1.symm))
  have hmem : ∀ w ∈ Csd f s e, G w - G (f s) ∈ Cl .left := fun w hw => by
    refine ⟨?_, sub_ne_zero.2 fun h => hw.2 (G.injective h)⟩
    have h1 : ¬ (G w).im < 0 := fun h => not_opp hf hw.1 ((hG w).2.2 h)
    show 0 ≤ -(-1 : ℝ) * _
    rw [Complex.sub_im, hGx]; linarith [not_lt.1 h1]
  have hyw : ∀ w ∈ Csd f s e, y (Real.log ‖G w - G (f s)‖, (G w - G (f s)).arg) = G w := fun w hw => by
    obtain ⟨h1, h2⟩ := hmem w hw
    have h3 : 0 ≤ (G w - G (f s)).arg := Complex.arg_nonneg_iff.2 (by simpa [Side.sign] using h1)
    have h4 : c (G w - G (f s)).arg = (G w - G (f s)).arg := by
      show max 0 (min _ π) = _
      rw [min_eq_left (Complex.arg_le_pi _), max_eq_right h3]
    show G (f s) + Complex.exp (((Real.log ‖G w - G (f s)‖ : ℝ) : ℂ) + (c (G w - G (f s)).arg : ℂ) * Complex.I) = _
    rw [h4]
    have h5 : ((Real.log ‖G w - G (f s)‖ : ℝ) : ℂ) + ((G w - G (f s)).arg : ℂ) * Complex.I = Complex.log (G w - G (f s)) := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
    rw [h5, Complex.exp_log h2]; ring
  refine ⟨fun w => (L (Real.log ‖G w - G (f s)‖, (G w - G (f s)).arg)).im, ?_, fun w hw => ?_⟩
  · refine Complex.continuous_im.comp_continuousOn (hL.comp (ContinuousOn.prodMk ?_ ?_) fun _ _ => mem_univ _)
    · refine ContinuousOn.log ((G.continuous.sub continuous_const).norm.continuousOn) fun w hw => ?_
      exact norm_ne_zero_iff.2 (hmem w hw).2
    · exact (hf_cont .left).comp (G.continuous.sub continuous_const).continuousOn hmem
  · have h1 := N27_1Fin.argOf_im (he (Real.log ‖G w - G (f s)‖, (G w - G (f s)).arg) trivial)
    rw [hyw w hw, G.symm_apply_apply] at h1
    exact h1

/-- **The argument on one side.** -/
theorem exists_sl (hf : ProperLine f) (s : ℝ) (e : Side) : ∃ Λ, Sl f s e Λ := by
  obtain ⟨Λ, h1, h2⟩ := exists_lift0 hf s e
  obtain ⟨⟨a1, a2⟩, -⟩ := logSecants_spec hf
  have hd : ∀ u ∈ Iio s, (u, s) ∈ secantDomain univ := fun u hu => ⟨trivial, trivial, hu⟩
  have hc : ContinuousOn (fun u => Λ (f u) - logSecants univ f u s) (Iio s) :=
    (h1.comp hf.cont.continuousOn fun u hu => line_mem hf e (ne_of_lt hu)).sub
      (a1.comp (f := fun u : ℝ => (u, s)) (by fun_prop) hd)
  have hi : ∀ u ∈ Iio s, ∃ j : ℤ, Λ (f u) - logSecants univ f u s = j * fullTurn := fun u hu =>
    argOf_diff (h2 _ (line_mem hf e (ne_of_lt hu))) (a2 _ (hd u hu))
  obtain ⟨j, hj⟩ := hi (s - 1) (show s - 1 < s by linarith)
  refine ⟨fun w => Λ w - j * fullTurn, h1.sub continuousOn_const, fun w hw => ?_, fun u hu => ?_⟩
  · obtain ⟨h3, h4⟩ := h2 w hw
    refine ⟨h3, h4.trans ?_⟩
    congr 1
    unfold cis fullTurn
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨j, by push_cast; ring⟩
  · have := connected_turn_constant isPreconnected_Iio hc hi hu (show s - 1 ∈ Iio s by show s - 1 < s; linarith)
    rw [hj] at this
    show Λ (f u) - _ = _
    linarith

end IGBlueprint.Lib.N53_1Fin
