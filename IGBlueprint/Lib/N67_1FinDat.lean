import IGBlueprint.Lib.N67_1FinDefs
import IGBlueprint.Lib.N43_3FinLaw
import IGBlueprint.Lib.N59_1FinTrkCln

/-!
# Node 67.1: the outward data of a word and of its complement

`outer_rel`: the outward data of the complement at `-1/y` are the data of the word at `y`, up to half a period. `clean_changes`: the genuine jumps correspond.
`near_rel`: the readings agree when the two angles differ by half a turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean clean_value clean_valid Near)
open IGBlueprint.Lib.N43_3Fin (value_compl breaks_compl steps_valid zero_mem_breaks)
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {K : ℝ} {w : Word} {y : ℝ} {k φ φ' : ℝ} {σ : Side} {b b' : Steps}

theorem outer_changes (hy : y ≠ 0) : y ∈ (w.outerSteps K).changes ↔ -y⁻¹ ∈ w.breaks := by
  have e : (w.outerSteps K).changes = insert 0 (w.breaks.image fun x => -x⁻¹) := rfl
  rw [e, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨x, hx, rfl⟩)
    · exact absurd h hy
    · rwa [inv_neg, neg_neg, inv_inv]
  · exact fun h => Or.inr ⟨_, h, by rw [inv_neg, neg_neg, inv_inv]⟩

theorem outer_zero : (0 : ℝ) ∈ (w.outerSteps K).changes := Finset.mem_insert_self _ _

theorem outer_compl (hy : y ≠ 0) : -y⁻¹ ∈ ((w.complement K).outerSteps K).changes ↔ y ∈ (w.outerSteps K).changes := by
  rw [outer_changes (neg_ne_zero.2 (inv_ne_zero hy)), outer_changes hy, ← breaks_compl K w (x := -y⁻¹) (neg_ne_zero.2 (inv_ne_zero hy))]

/-- **The outward data across the exchange.** -/
theorem outer_rel (hK : 0 < K) (hw : w.ordered) (hy : y ∉ (w.outerSteps K).changes) :
    ((w.complement K).outerSteps K).value (-y⁻¹) = (w.outerSteps K).value y + (if 0 < y then π else -π) * chi (dual K) := by
  have h0 : y ≠ 0 := fun h => hy (h ▸ outer_zero)
  have h1 : -y⁻¹ ∉ w.breaks := fun h => hy ((outer_changes h0).2 h)
  have h2 := value_compl (x := -y⁻¹) hK hw h1
  have e : -(-y⁻¹)⁻¹ = y := by rw [inv_neg, neg_neg, inv_inv]
  rw [e] at h2
  have e1 : ((w.complement K).outerSteps K).value (-y⁻¹) =
      ((w.complement K).unsigned K).value (-(-y⁻¹)⁻¹) + (if -y⁻¹ < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) := rfl
  have e2 : (w.outerSteps K).value y = (w.unsigned K).value (-y⁻¹) + (if y < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) := rfl
  rw [e1, e, h2, e2]
  unfold period
  rcases h0.lt_or_gt with h | h
  · have h3 : y⁻¹ < 0 := inv_lt_zero.2 h
    have h4 : ¬ -y⁻¹ < 0 := by linarith
    rw [ite_eq_right h4, ite_eq_right h4, ite_eq_left h, ite_eq_right h.not_gt]; ring
  · have h3 : 0 < y⁻¹ := inv_pos.2 h
    have h4 : -y⁻¹ < 0 := by linarith
    rw [ite_eq_left h4, ite_eq_left h4, ite_eq_right h.not_gt, ite_eq_left h]; ring

theorem neg_inv_inv (y : ℝ) : -(-y⁻¹)⁻¹ = y := by rw [inv_neg, neg_neg, inv_inv]

theorem inv_sub {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : -x⁻¹ - -y⁻¹ = (x - y) / (x * y) := by field_simp; ring

theorem ev_off (b : Steps) (σ : Side) (y : ℝ) : ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - y)}] y, x ∉ b.changes := by
  have h1 : ((b.changes : Set ℝ) \ {y})ᶜ ∈ 𝓝 y := ((b.changes.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with x h2 h3 h4
  refine h3 ⟨h4, fun h5 => ?_⟩
  have h6 : 0 < σ.sign * (x - y) := h2
  rw [show x = y from h5, sub_self, mul_zero] at h6; exact lt_irrefl _ h6

theorem same_sign (hy : y ≠ 0) : ∀ᶠ x in 𝓝 y, 0 < x * y := by
  have h1 : ContinuousAt (fun x : ℝ => x * y) y := by fun_prop
  exact h1.eventually (lt_mem_nhds (mul_self_pos.2 hy))

/-- The exchange preserves the two sides of a point. -/
theorem inv_side (σ : Side) (hy : y ≠ 0) : Tendsto (fun x : ℝ => -x⁻¹) (𝓝[{x | 0 < σ.sign * (x - y)}] y) (𝓝[{x | 0 < σ.sign * (x - -y⁻¹)}] (-y⁻¹)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((continuousAt_inv₀ hy).neg).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (same_sign hy)] with x h1 h2
  have h3 : x ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact lt_irrefl _ h2
  show 0 < σ.sign * (-x⁻¹ - -y⁻¹)
  rw [inv_sub h3 hy, ← mul_div_assoc]
  exact div_pos h1 h2

theorem side_left (y : ℝ) : {x : ℝ | 0 < Side.left.sign * (x - y)} = Iio y := by
  ext x; simp only [Side.sign, neg_one_mul, mem_ofPred_eq, mem_Iio]; constructor <;> intro h <;> linarith

theorem side_right (y : ℝ) : {x : ℝ | 0 < Side.right.sign * (x - y)} = Ioi y := by
  ext x; simp only [Side.sign, one_mul, mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith

/-- The one-sided values across the exchange. -/
theorem ev_side (hK : 0 < K) (hw : w.ordered) (hy : y ≠ 0) (σ : Side) {c : ℝ} (h : ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - y)}] y, (w.outerSteps K).value x = c) :
    ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - -y⁻¹)}] (-y⁻¹), ((w.complement K).outerSteps K).value x = c + (if 0 < y then π else -π) * chi (dual K) := by
  have hy' : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy)
  have h1 := inv_side σ hy'
  rw [neg_inv_inv] at h1
  have h2 : ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - y)}] y, x ∉ (w.outerSteps K).changes := by
    exact ev_off _ σ y
  filter_upwards [h1.eventually h, h1.eventually h2, nhdsWithin_le_nhds (same_sign hy')] with x h3 h4 h5
  have hx : x ≠ 0 := fun h => by rw [h, zero_mul] at h5; exact lt_irrefl _ h5
  have h6 := outer_rel hK hw h4
  rw [neg_inv_inv, h3] at h6
  rw [h6]
  have h7 : 0 < -x⁻¹ ↔ 0 < y := by
    rcases hy.lt_or_gt with h | h
    · have g1 : 0 < -y⁻¹ := by have := inv_lt_zero.2 h; linarith
      have g2 : 0 < x := (mul_pos_iff_of_pos_right g1).1 h5
      have := inv_pos.2 g2
      constructor <;> intro <;> linarith
    · have g1 : -y⁻¹ < 0 := by have := inv_pos.2 h; linarith
      have g2 : x < 0 := by nlinarith
      have := inv_lt_zero.2 g2
      constructor <;> intro <;> linarith
  simp only [h7]

/-- **The genuine jumps correspond.** -/
theorem clean_compl (hK : 0 < K) (hw : w.ordered) (hy : y ≠ 0) :
    -y⁻¹ ∈ (clean ((w.complement K).outerSteps K)).changes ↔ y ∈ (clean (w.outerSteps K)).changes := by
  have hv := N47_2Fin.outerSteps_valid K w
  have hv' := N47_2Fin.outerSteps_valid K (w.complement K)
  show _ ∈ jumpSet _ _ ↔ _ ∈ jumpSet _ _
  rw [N47_2Fin.Wal.mem_jump hv, N47_2Fin.Wal.mem_jump hv']
  have h1 := ev_side hK hw hy .left (by rw [side_left]; exact (N5_2Fin.eventually_limL hv y).mono fun _ h => h.2)
  have h2 := ev_side hK hw hy .right (by rw [side_right]; exact (N5_2Fin.eventually_limR hv y).mono fun _ h => h.2)
  rw [side_left] at h1; rw [side_right] at h2
  have e1 : leftLim ((w.complement K).outerSteps K).value (-y⁻¹) = _ := N5_2Fin.limL_eq h1
  have e2 : rightLim ((w.complement K).outerSteps K).value (-y⁻¹) = _ := N5_2Fin.limR_eq h2
  rw [e1, e2]
  exact not_congr ⟨fun h => add_right_cancel h, fun h => congrArg (· + _) h⟩

/-- **The readings agree** when the two angles differ by half a turn. -/
theorem near_rel (hK : 0 < K) (hw : w.ordered) (hy : y ≠ 0) (e : φ - φ' = if 0 < y then π else -π) {P : ℝ → Prop}
    (h : Near (clean (w.outerSteps K)) (dual K) φ σ y P) : Near (clean ((w.complement K).outerSteps K)) (dual K) φ' σ (-y⁻¹) P := by
  have hv := N47_2Fin.outerSteps_valid K w
  have hv' := N47_2Fin.outerSteps_valid K (w.complement K)
  have hy' : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy)
  have h1 := inv_side σ hy'
  rw [neg_inv_inv] at h1
  have key : ∃ c, ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - y)}] y, (w.outerSteps K).value x = c := by
    cases σ
    · rw [side_left]; exact ⟨_, (N5_2Fin.eventually_limL hv y).mono fun _ h => h.2⟩
    · rw [side_right]; exact ⟨_, (N5_2Fin.eventually_limR hv y).mono fun _ h => h.2⟩
  obtain ⟨c, hc⟩ := key
  have h2 := ev_side hK hw hy σ hc
  filter_upwards [h1.eventually h, h2, h1.eventually hc, h1.eventually (ev_off _ σ y), ev_off ((w.complement K).outerSteps K) σ (-y⁻¹)] with x g1 g2 g3 g4 g5
  have e1 : (clean ((w.complement K).outerSteps K)).reading (dual K) φ' σ x = (clean (w.outerSteps K)).reading (dual K) φ σ (-x⁻¹) := by
    show -1 + σ.sign * ((clean _).value x + φ' * chi (dual K)) / lam (dual K) = -1 + σ.sign * ((clean _).value (-x⁻¹) + φ * chi (dual K)) / lam (dual K)
    rw [clean_value hv' g5, clean_value hv g4, g2, g3, ← e]
    congr 2; ring
  rw [e1]; exact g1

end IGBlueprint.Lib.N67_1Fin
