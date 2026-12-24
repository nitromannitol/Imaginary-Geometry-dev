import IGBlueprint.Lib.N63_3FinLnd
import IGBlueprint.Lib.N62_5Fin
import IGBlueprint.Lib.N64_4FinCnd

/-!
# Node 63.3, assembly: the clauses at a fixed target which do not read the bank

`jump_bare`: the jump law. `law_bare`: `returnLaw` (62.5) for the empty word. `idx_bare`: for `6 ≤ K` the integer of the landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {u : ℂ} {s : Side} {g : HField}

theorem bare_range (hK : narrow K) : Word.bare.returnRange K :=
  ⟨N36_2Fin.bare_legal, fun s t _ => by
    rw [N36_2Fin.bare_cum]
    have h1 := hK.1
    have h2 := hK.2
    constructor
    · unfold crit; linarith
    · unfold avoid; linarith⟩

/-- **The jump law at a fixed target.** -/
theorem jump_bare (hK : narrow K) (hu : u ∈ H) (θ : ℝ) : ∀ᵐ g ∂Word.bare.field K,
    (outwardArrival K .bare u θ g).regularHit → (outwardArrival K .bare u θ g).jumpLaw := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have h := N62_1Fin.jumps (θ := θ - π) hk (N47_2Fin.outerSteps_valid K .bare) (N7_1F.J_mem hu)
  rw [← N56_9Fin.out_law K _] at h
  exact ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h

/-- **62.5 for the empty word.** -/
theorem law_bare (hK : narrow K) (hu : u ∈ H) (s : Side) : returnLaw K .bare u (s.θ + π) :=
  N62_5Fin.n62_5 K .bare u _ hK (N36_2Fin.bare_branching hK.1) hu (N64_4Fin.turn_mem s)

/-- The height at the landing point. -/
theorem c_bare (hK : narrow K) {e : Side} (he : 0 < e.sign * (outwardArrival K .bare u (s.θ + π) g).x) :
    (outwardArrival K .bare u (s.θ + π) g).c = e.sign * (lam (dual K) - 3 * period (dual K) / 4) - s.sign * (period (dual K) / 4) := by
  show (Word.bare.outerSteps K).value _ + (s.θ + π - π) * chi (dual K) = _
  rw [out_val hK e he]
  have h3 : π * chi (dual K) = period (dual K) / 2 := by unfold period; ring
  have h4 : (s.θ + π - π) * chi (dual K) = -s.sign * (period (dual K) / 4) := by
    unfold Side.θ; rw [add_sub_cancel_right]; linear_combination -s.sign/2 * h3
  rw [h4]; ring

/-- **The integer of the landing** for `6 ≤ K`. -/
theorem idx_bare (hK : narrow K) (h6 : 6 ≤ K) (hr : (outwardArrival K .bare u (s.θ + π) g).regularHit)
    (hj : (outwardArrival K .bare u (s.θ + π) g).jumpLaw) : (outwardArrival K .bare u (s.θ + π) g).index = s.select 1 0 := by
  obtain ⟨h1, h2, -, -, -, h5⟩ := N64_4Fin.per_facts hK
  replace h5 := h5 h6
  have hx : (outwardArrival K .bare u (s.θ + π) g).x ≠ 0 := fun h => hr.2 (by
    show _ ∈ (Word.bare.outerSteps K).changes
    rw [out_chg, h]; simp)
  obtain ⟨e, he⟩ : ∃ e : Side, 0 < e.sign * (outwardArrival K .bare u (s.θ + π) g).x := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨.left, by show 0 < (-1 : ℝ) * _; linarith⟩
    · exact ⟨.right, by show 0 < (1 : ℝ) * _; linarith⟩
  have hc := c_bare hK he
  obtain ⟨-, -, hw, -⟩ := hj
  have a1 := hw .left
  have a2 := hw .right
  rw [hc] at a1 a2
  have hk : (outwardArrival K .bare u (s.θ + π) g).k = dual K := rfl
  rw [hk] at a1 a2
  generalize (outwardArrival K .bare u (s.θ + π) g).index = n at a1 a2 ⊢
  unfold genuineJump arriveHeight at a1 a2
  generalize period (dual K) = P at *
  generalize lam (dual K) = l at *
  have up : ∀ m : ℤ, (n - m : ℝ) * P < P → n ≤ m := fun m h => by
    have : (n - m : ℝ) < 1 := by by_contra hc; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) h2.le]
    have h' : n - m < 1 := by exact_mod_cast this
    omega
  have dn : ∀ m : ℤ, (m - n : ℝ) * P < P → m ≤ n := fun m h => by
    have : (m - n : ℝ) < 1 := by by_contra hc; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) h2.le]
    have h' : m - n < 1 := by exact_mod_cast this
    omega
  obtain ⟨b1, b2⟩ := a1
  obtain ⟨b3, b4⟩ := a2
  cases s <;> cases e <;> simp only [Side.sign, Side.select, reduceCtorEq, ite_true, ite_false] at b1 b2 b3 b4 ⊢
  · exact le_antisymm (up 1 (by push_cast; linarith)) (dn 1 (by push_cast; linarith))
  · exact le_antisymm (up 1 (by push_cast; linarith)) (dn 1 (by push_cast; linarith))
  · exact le_antisymm (up 0 (by push_cast; linarith)) (dn 0 (by push_cast; linarith))
  · exact le_antisymm (up 0 (by push_cast; linarith)) (dn 0 (by push_cast; linarith))

end IGBlueprint.Lib.N63_3Fin
