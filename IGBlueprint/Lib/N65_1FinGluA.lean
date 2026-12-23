import IGBlueprint.Lib.N65_1FinDefs
import IGBlueprint.Lib.N47_2FinWalWrd

/-!
# Node 65.1, the glue: the cumulatives

`tip_cum`: at a real point `v` which is no mark, the cumulative of the word at a tip with the last angle `σ.θ` is `avoid k + k s / 4`, where `s` is the
cumulative of the counterflow word at `|v|⁻¹` on the other side. `held_cum`: a further turn by the gap `b` adds `b / lam k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (dual_flowing consts)
open IGBlueprint.Lib.N19_1Cor (retS retS_valid cum_of_value)

variable {w : Word} {K v : ℝ} {σ s : Side}

theorem abs_side (h : v ∈ s.ray) : |v| = s.sign * v := by
  have h' : 0 < s.sign * v := h
  cases s <;> simp only [Side.sign] at h' ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem side_abs (h : v ∈ s.ray) : s.sign * |v| = v := by
  rw [abs_side h, ← mul_assoc, N7_3Fin.sign_sq, one_mul]

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]

/-- Near a point which is no mark the cumulative does not change. -/
theorem cum_flat (hw : w.ordered) (hv : v ∈ s.ray) (hm : v ∉ w.marks) : ∀ᶠ r in 𝓝 |v|, w.cum s r = w.cum s |v| := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ r in 𝓝 |v|, (|((w.atSide s).get i).1| ≤ r ↔ |((w.atSide s).get i).1| ≤ |v|) := fun i => by
    have hi : (w.atSide s).get i ∈ w.atSide s := List.get_mem _ _
    set p := (w.atSide s).get i
    have h1 : |p.1| = s.sign * p.1 := by
      cases s with
      | left => rw [abs_of_nonpos (N14_1.left_nonpos hw hi)]; simp [Side.sign]
      | right => rw [abs_of_nonneg (N14_1.right_nonneg hw hi)]; simp [Side.sign]
    have h2 : |p.1| ≠ |v| := fun e => hm (by
      rw [h1, abs_side hv] at e
      have e' : p.1 = v := mul_left_cancel₀ (N7_3Fin.sign_ne s) e
      rw [N7_1H.mem_marks]
      cases s with
      | left => exact .inr (.inl ⟨p, hi, e'⟩)
      | right => exact .inr (.inr ⟨p, hi, e'⟩))
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · filter_upwards [lt_mem_nhds h3] with r hr
      exact ⟨fun _ => h3.le, fun _ => hr.le⟩
    · filter_upwards [gt_mem_nhds h3] with r hr
      exact ⟨fun h => absurd h (not_le.2 hr), fun h => absurd h (not_le.2 h3)⟩
  filter_upwards [eventually_all.2 h] with r hr
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => if_congr (hr i) rfl rfl

/-- **The cumulative at the tip.** -/
theorem tip_cum (hK : 4 < K) {q : Outward} (hw : q.state.w.ordered) (hl : q.state.last = σ.θ) (hv : v ∈ σ.opp.ray) (hm : v ∉ q.state.w.marks) :
    q.state.w.cum σ.opp |v| = avoid (dual K) + dual K * (q.tipWord K).cum σ (|v|⁻¹) / 4 := by
  obtain ⟨c1, c2, c3⟩ := consts hK
  have hk := (dual_flowing hK).1
  have hv0 : 0 < |v| := by rw [abs_side hv]; exact hv
  set c := q.state.w.cum σ.opp |v| with hc
  suffices h : (q.tipWord K).cum σ (|v|⁻¹) = 4 * (2 + c) / dual K - 2 by
    rw [h]; unfold avoid; field_simp; ring
  set b := q.stepMean (dual K) with hb
  have hbv : b.valid := N47_2Fin.tipSteps_valid _ _
  show (b.innerWord K).cum σ _ = _
  rw [N47_2Fin.Wal.inner_eq]
  refine cum_of_value (by linarith) (retS_valid hbv) (by positivity) ?_
  have t1 : Tendsto (fun z : ℝ => z⁻¹) (𝓝[>] (|v|⁻¹)) (𝓝 |v|) := by
    have := (tendsto_inv₀ (inv_ne_zero hv0.ne')).mono_left (nhdsWithin_le_nhds (s := Ioi (|v|⁻¹)))
    rwa [inv_inv] at this
  have h2 : ∀ᶠ r in 𝓝 |v|, σ.opp.sign * r ∉ q.state.w.marks := by
    have h3 : Tendsto (fun r : ℝ => σ.opp.sign * r) (𝓝 |v|) (𝓝 v) := by
      have := (continuous_const_mul σ.opp.sign).tendsto |v|
      rwa [side_abs hv] at this
    exact h3.eventually ((N7_1H.finite_marks _).isClosed.isOpen_compl.mem_nhds hm)
  filter_upwards [t1.eventually (cum_flat hw hv hm), t1.eventually h2, self_mem_nhdsWithin] with z e1 e2 e3 _
  have hz : 0 < z := lt_trans (by positivity) e3
  have hr : σ.opp.sign * z⁻¹ ∈ σ.opp.ray := by
    show 0 < σ.opp.sign * (σ.opp.sign * z⁻¹)
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; positivity
  have h4 := N42_1Fin.heights_cum (k := dual K) hw hr e2
  have h5 : |σ.opp.sign * z⁻¹| = z⁻¹ := by rw [abs_side hr, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  rw [h5, e1, ← hc] at h4
  have h6 : -(σ.sign * z)⁻¹ = σ.opp.sign * z⁻¹ := by
    rw [opp_sign, mul_inv]; cases σ <;> simp [Side.sign]
  have h7 : b.value (-(σ.sign * z)⁻¹) = σ.opp.sign * lam (dual K) * (1 + c) - σ.θ * chi (dual K) := by
    rw [h6, ← h4, ← hl]
    show q.state.w.heights (dual K) _ + -q.state.last * chi (dual K) = _
    ring
  have h8 : (retS K b).value (σ.sign * z) = -b.value (-(σ.sign * z)⁻¹) + σ.sign * (π * chi (dual K)) := by
    rw [← N47_2Fin.Wal.ret_eq]
    show -b.value (-(σ.sign * z)⁻¹) + (if σ.sign * z < 0 then -(π * chi (dual K)) else π * chi (dual K)) = _
    cases σ
    · rw [ite_eq_left (by simp only [Side.sign]; linarith)]; simp only [Side.sign]; ring
    · rw [ite_eq_right (by simp only [Side.sign]; linarith)]; simp only [Side.sign]; ring
  rw [h8, h7, opp_sign]
  have h9 : σ.θ = -σ.sign * π / 2 := by cases σ <;> simp [Side.θ, Side.sign]
  have h10 : InteractingSLE.sleLambda K = dual K / 4 * lam (dual K) := c1
  rw [h9, h10]
  have h11 : σ.sign * (π * chi (dual K)) = σ.sign * ((2 - dual K / 2) * lam (dual K)) := by rw [c2]
  have h12 : dual K ≠ 0 := hk.ne'
  have h13 : -σ.sign * π / 2 * chi (dual K) = -σ.sign * ((2 - dual K / 2) * lam (dual K)) / 2 := by rw [← c2]; ring
  rw [h11, h13]
  field_simp
  ring

/-- **The cumulative after the held turn.** -/
theorem held_cum (hK : 4 < K) {q : SwitchState} (hl : q.last = σ.θ) (b r : ℝ) (hr : 0 ≤ r) :
    (q.turn (dual K) (σ.θ - σ.sign * b / chi (dual K))).cum σ.opp r = b / lam (dual K) + q.w.cum σ.opp r := by
  have hχ : chi (dual K) ≠ 0 := by
    obtain ⟨-, c2, c3⟩ := consts hK
    intro h
    rw [h, mul_zero] at c2
    have := (dual_flowing hK).2
    rcases mul_eq_zero.1 c2.symm with h' | h' <;> linarith
  have hδ : ((σ.θ - σ.sign * b / chi (dual K)) - q.last) * chi (dual K) / lam (dual K) = -σ.sign * (b / lam (dual K)) := by
    rw [hl]; field_simp; ring
  rw [N14_1.cum_list', N14_1.cum_list']
  have h0 : |(0:ℝ)| ≤ r := by simpa using hr
  cases σ
  · show ((((0:ℝ), ((Side.left.θ - Side.left.sign * b / chi (dual K)) - q.last) * chi (dual K) / lam (dual K)) :: q.w.right).map _).sum = _
    rw [hδ, List.map_cons, List.sum_cons, ite_eq_left h0]
    simp only [Side.sign, neg_neg, one_mul]; rfl
  · show ((((0:ℝ), -(((Side.right.θ - Side.right.sign * b / chi (dual K)) - q.last) * chi (dual K) / lam (dual K))) :: q.w.left).map _).sum = _
    rw [hδ, List.map_cons, List.sum_cons, ite_eq_left h0]
    simp only [Side.sign, neg_mul, neg_neg, one_mul]; rfl

end IGBlueprint.Lib.N65_1Fin
