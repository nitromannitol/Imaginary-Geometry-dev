import IGBlueprint.Lib.N72_7FinFotDefs
import IGBlueprint.Lib.N72_7FinFsiMis

/-!
# Node 72.7, `SideStep`: the almost sure facts of a candidate

`bare_big`: for the bare word the walk of the side `s` from a tip has a reading at least `avoid k` on the line of the other side.
`Fac`: the facts of a candidate which are used. `fac_ae`: they hold almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (dual_flowing consts outer_value fit_mono side_sub)
open IGBlueprint.Lib.N72_5Fin (Chd WalkTests Full bs bs_valid lp_valid lp_permits lc fr chd_ae)
open IGBlueprint.Lib.N72_2Fin.Ch (slit_ae slit_state slit_path)

variable {K : ℝ} {d : Candidate}

/-- The part of the line which the walk of the side `s` does not touch. -/
def far (d : Candidate) (s : Side) : Set ℝ := {y | s.sign * (y + d.x) < 0 ∨ s.sign * y < 0}

theorem far_open (d : Candidate) (s : Side) : IsOpen (far d s) :=
  (isOpen_lt (continuous_const.mul (continuous_id.add continuous_const)) continuous_const).union
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const)

theorem prof_bare (he : d.e = pole) : d.profile K .bare = (Word.bare).outerSteps K := by
  unfold Candidate.profile; rw [ite_eq_left he]

theorem cum_bare (s : Side) (r : ℝ) : (Word.bare).cum s r = 0 := by cases s <;> rfl

theorem bare_value (hK : 4 < K) {s : Side} {t : ℝ} (ht : t ∈ s.ray) :
    s.sign * ((Word.bare).outerSteps K).value t = (3 * dual K / 4 - 2) * lam (dual K) := by
  obtain ⟨c1, c2, -⟩ := consts hK
  have hm : t ∉ ((Word.bare).outerSteps K).changes := by
    intro h
    simp only [Word.outerSteps, Steps.exchangeBanks, Word.wallData, Word.breaks, Word.bare, Finset.mem_image, Finset.mem_insert] at h
    have h0 : t = 0 ∨ 0 = t := by simpa using h
    exact h0.elim (ray_ne ht) fun h => ray_ne ht h.symm
  rw [outer_value N1_3.ordered_bare ht hm, cum_bare, c1, c2]
  ring

theorem theta_chi (hK : 4 < K) (s : Side) : s.θ * chi (dual K) = -s.sign * ((1 - dual K / 4) * lam (dual K)) := by
  obtain ⟨-, c2, -⟩ := consts hK
  unfold Side.θ
  linear_combination (-s.sign / 2) * c2

/-- **The reading on the line of the other side.** -/
theorem bare_big (hK : 4 < K) (he : d.e = pole) (hd : d.valid K .bare) (s : Side) : Mis.Big (dual K) (bs d K .bare) s.θ (far d s) := by
  intro s' y hy hyJ hyc
  have hc := hd.2.2.2
  rw [prof_bare he] at hc
  obtain ⟨-, -, c3⟩ := consts hK
  have hk := dual_flowing hK
  have hx0 : y + d.x ≠ 0 := fun h => hyc (by
    show y ∈ ((d.profile K .bare).changes.image fun t => t - d.x)
    rw [prof_bare he]
    exact Finset.mem_image.2 ⟨0, Finset.mem_insert_self _ _, by linarith⟩)
  obtain ⟨s₂, h2⟩ := exists_side hx0
  have hv := bare_value hK h2
  have ht := theta_chi hK s
  have e1 : (bs d K .bare).reading (dual K) s.θ s' y = -1 + s'.sign * (((Word.bare).outerSteps K).value (y + d.x) + s.θ * chi (dual K)) / lam (dual K) := by
    show -1 + s'.sign * ((d.profile K .bare).value (y + d.x) + _) / _ = _
    rw [prof_bare he]
  have hy' : 0 < s'.sign * y := hy
  have h2' : 0 < s₂.sign * (y + d.x) := h2
  -- if the two sides differ, then `8 ≤ K`
  have h8 : s' ≠ s₂ → dual K ≤ 2 := fun hne => by
    rcases hc with h0 | ⟨s₃, h3, h4⟩
    · rw [h0, add_zero] at h2; exact absurd (side_unique hy h2) hne
    · have h3' : 0 < s₃.sign * d.x := h3
      have e3 : s₃ = s₂ := by
        cases s' <;> cases s₂ <;> cases s₃ <;> simp only [Side.sign, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at hne hy' h2' h3' ⊢ <;> linarith
      subst e3
      have h5 := h4 (|y + d.x|) ⟨abs_pos.2 hx0, by
        rw [abs_ray h2, abs_ray h3]
        cases s' <;> cases s₃ <;> simp only [Side.sign, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at hne hy' h2' h3' ⊢ <;> linarith⟩
      have e4 : s₃.sign * |y + d.x| = y + d.x := by rw [abs_ray h2]; cases s₃ <;> simp [Side.sign]
      rw [e4] at h5
      have h6 := h5 (fun h => by
        simp only [Word.outerSteps, Steps.exchangeBanks, Word.wallData, Word.breaks, Word.bare, Finset.mem_image, Finset.mem_insert] at h
        have h0 : y + d.x = 0 ∨ 0 = y + d.x := by simpa using h
        exact h0.elim hx0 fun h => hx0 h.symm)
      have e5 : -s₃.sign * π / 2 = s₃.θ := rfl
      unfold Steps.reading at h6
      rw [e5, theta_chi hK s₃] at h6
      have h7 : s₃.sign * (((Word.bare).outerSteps K).value (y + d.x) + -s₃.sign * ((1 - dual K / 4) * lam (dual K))) = (dual K - 3) * lam (dual K) := by
        have := N7_3Fin.sign_sq s₃
        rw [mul_add, hv]
        linear_combination (-(1 - dual K / 4) * lam (dual K)) * this
      rw [h7, mul_div_assoc, div_self c3.ne', mul_one] at h6
      linarith
  have key : ((s' = s₂ ∧ s' ≠ s) ∨ (s' ≠ s₂ ∧ s₂ ≠ s)) ∨ (s' ≠ s₂ ∧ s₂ = s) := by
    have hyJ' : s.sign * (y + d.x) < 0 ∨ s.sign * y < 0 := hyJ
    cases s <;> cases s' <;> cases s₂ <;> simp only [Side.sign, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, and_true, and_false, or_false, or_true, and_self] at hyJ' hy' h2' ⊢ <;>
      rcases hyJ' with h | h <;> linarith
  rw [e1, ht]
  unfold avoid
  have hval : ∀ r : ℝ, s'.sign * (((Word.bare).outerSteps K).value (y + d.x) + -s.sign * ((1 - dual K / 4) * lam (dual K))) = r * lam (dual K) →
      dual K / 2 - 2 ≤ -1 + r → dual K / 2 - 2 ≤ -1 + s'.sign * (((Word.bare).outerSteps K).value (y + d.x) + -s.sign * ((1 - dual K / 4) * lam (dual K))) / lam (dual K) := fun r h1 h2 => by
    rw [h1, mul_div_assoc, div_self c3.ne', mul_one]; exact h2
  rcases key with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
  · subst a
    refine hval (dual K / 2 - 1) ?_ (by linarith)
    rw [mul_add, hv]
    cases s <;> cases s' <;> simp only [Side.sign, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at b ⊢ <;> ring
  · have h9 := h8 a
    refine hval (1 - dual K / 2) ?_ (by linarith)
    cases s <;> cases s' <;> cases s₂ <;> simp only [Side.sign, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at a b hv ⊢ <;> linear_combination (-1 : ℝ) * hv
  · have h9 := h8 a
    refine hval (3 - dual K) ?_ (by linarith)
    cases s <;> cases s' <;> cases s₂ <;> simp only [Side.sign, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at a b hv ⊢ <;> linear_combination (-1 : ℝ) * hv

/-- **The facts of a candidate.** -/
structure Fac (K : ℝ) (S : WalkTests) (g : HField) (d : Candidate) : Prop extends Chd K S .bare g d where
  miss : ∀ s : Side, ∀ x : ℝ, x ≠ 0 → realPt x ∈ (d.walks K .bare g s).trace → (d.slit K .bare g).state.chart (realPt x) ∉ realPt '' far d s
  inc : ∀ s : Side, Inc (lc d K .bare g s).run

theorem fac_ae (h42 : N72_2Fin.Open42_2L) (hK : 4 < K) (he : d.e = pole) (hd : d.valid K .bare) {S : WalkTests} (hS : Full (dual K) S) :
    ∀ᵐ g ∂(Word.bare).field K, d.available K .bare g → Fac K S g d := by
  have hk := dual_flowing hK
  have hleg : N72_2Fin.Ch.Leg d .bare := ⟨⟨N1_3.ordered_bare, fun s r _ => by rw [cum_bare]; norm_num⟩, he⟩
  have h3 := fun s => ae_path hk (bs_valid d K .bare) (lp_valid hd s) (lp_permits hK hleg hd s)
  filter_upwards [chd_ae h42 hK hleg hd hS, slit_ae hK hleg hd (slit_state hK hleg hd), slit_ae hK hleg hd (ae_all_iff.2 fun s => slit_path hK hleg hd s),
    slit_ae hK hleg hd (ae_all_iff.2 h3)] with g h1 h2 h4 h5 ha
  have hc := h1 ha
  refine ⟨hc, fun s x hx hm => ?_, fun s => ?_⟩
  · exact Mis.run_miss hk (bs_valid d K .bare) (far_open d s) (bare_big hK he hd s)
      (fit_mono (h2.live hc.dn).1 fun i hi => List.mem_append_right _ (side_sub s i hi)) (h4 s hc.dn) _ x hx hm
  · have h6 := result_eq hk (lp_valid hd s).2.2 (h5 s)
    show Inc (Outward.result (dual K) (bs d K .bare) (N72_5Fin.lp d s) (N47_2Fin.slitField d K g)).state.past.run
    rw [h6]
    exact ((h5 s).st _).tame.inc

end IGBlueprint.Lib.N72_7Fin.Fot
