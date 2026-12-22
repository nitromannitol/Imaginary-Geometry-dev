import IGBlueprint.Lib.N13_2FinOne
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N62_1Fin
import IGBlueprint.Lib.N63_4FinAsm
import IGBlueprint.Lib.N62_2FinLnd
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N62_2FinIdx
import IGBlueprint.Lib.N62_1FinJmp
import IGBlueprint.Lib.N62_5FinLeg
import IGBlueprint.Lib.N62_7FinAsm
import IGBlueprint.Lib.N62_5Fin
import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N38_3FinLowRun

/-!
# Node 63.4: the landing has positive probability

`positiveStep : PositiveStep`. On `(-2, -1)` the turned outward data are constant, and the integer `-1` satisfies the jump window for
`π/2 ≤ θ < 3π/2`; so node 62.2 applies. `num5`: the numbers at `K = 5`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)

theorem narrow5 : narrow 5 := ⟨by norm_num, by norm_num⟩

theorem flow5 : flowing k5 := N56_9Fin.flowing_dual (by norm_num)

/-- **The numbers at `K = 5`** in the unit `lam 5`. -/
theorem num5 : 0 < lam 5 ∧ lam k5 = lam 5 * (5/4) ∧ period k5 = lam 5 ∧ π * chi k5 = lam 5 / 2 := by
  refine ⟨N62_5Fin.lam_pos' narrow5, N62_5Fin.lam_dual narrow5, ?_, ?_⟩
  · have := N62_5Fin.period_dual narrow5
    show period (dual 5) = _
    rw [this]; ring
  · have := N62_5Fin.pi_chi_dual narrow5
    show π * chi (dual 5) = _
    rw [this]; ring

theorem turn5 (θ : ℝ) : θ * chi k5 = θ/(2*π) * lam 5 := by
  have h := num5.2.2.2
  have hp := Real.pi_pos.ne'
  have : chi k5 = lam 5 / 2 / π := by rw [eq_div_iff hp]; linarith
  rw [this]; field_simp

theorem bare_marks {x : ℝ} (hx : x ≠ 0) : x ∉ Word.bare.marks := by
  rintro (h | ⟨i, _⟩ | ⟨i, _⟩)
  · exact hx h
  · exact i.elim0
  · exact i.elim0

theorem out_changes {y : ℝ} (hy : y ≠ 0) : y ∉ (Word.bare.outerSteps 5).changes := by
  show y ∉ insert 0 (Word.bare.breaks.image fun x => -x⁻¹)
  simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
  refine ⟨hy, fun x hx he => bare_marks (x := x) ?_ ?_⟩
  · rintro rfl; exact hy (by simpa using he.symm)
  · rw [N8_2Fin.breaks_eq] at hx
    rw [← N7_1H.coe_marksF]; exact hx

/-- The turned outward data. -/
theorem out5 (θ : ℝ) {y : ℝ} (hy : y ≠ 0) : (Word.bare.outerSteps 5).value y + (θ-π) * chi k5 =
    if y < 0 then (θ/(2*π) - 1) * lam 5 else θ/(2*π) * lam 5 := by
  have h0 := num5.2.2.2
  have h1 := turn5 θ
  have hv : (Word.bare.outerSteps 5).value y =
      -Word.bare.heights 5 (-y⁻¹) + (if y < 0 then -(-π * chi (dual 5)) else -π * chi (dual 5)) := rfl
  have e : dual 5 = k5 := rfl
  rw [hv, e, N14_1.heights_of_unmarked_cum N13_2Fin.bare_ordered 5 (bare_marks (neg_ne_zero.2 (inv_ne_zero hy))),
    N36_2Fin.bare_cum, N36_2Fin.bare_cum]
  rcases lt_or_gt_of_ne hy with h | h
  · have h3 : 0 < -y⁻¹ := neg_pos.2 (inv_lt_zero.2 h)
    rw [ite_eq_right (not_lt.2 h3.le), ite_eq_left h, ite_eq_left h]
    linarith
  · have h3 : -y⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 h)
    rw [ite_eq_left h3, ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le)]
    linarith

/-- The window at the integer `-1`. -/
theorem window {θ : ℝ} (hθ : θ ∈ Ico (π/2) (3*π/2)) : jumpWindow k5 ((θ/(2*π) - 1) * lam 5) (-1) := by
  obtain ⟨h1, h2⟩ := frac_mem hθ
  obtain ⟨a1, a2, a3, -⟩ := num5
  intro s
  unfold genuineJump arriveHeight
  rw [a2, a3]
  cases s <;> simp only [Side.sign, Side.select] <;> push_cast <;> constructor <;> nlinarith

theorem seedI : -(Complex.I)⁻¹ = Complex.I := by simp

/-- **The event has positive probability.** -/
theorem positiveStep : PositiveStep := by
  intro θ hθ
  set b := Word.bare.outerSteps 5 with hb
  have hbv : b.valid := N47_2Fin.outerSteps_valid 5 _
  have hz : -(Complex.I)⁻¹ ∈ H := by rw [seedI]; exact (by simp : 0 < Complex.I.im)
  set Ar : HField → Arrival := fun h => ⟨k5, θ-π, b, -(Complex.I)⁻¹, h⟩ with hA
  have hd : Disjoint (Ioo (-2:ℝ) (-1)) (b.changes : Set ℝ) := Set.disjoint_left.2 fun x hx =>
    out_changes (by linarith [hx.2])
  have hL := N62_2Fin.landStep k5 (θ-π) b (-(Complex.I)⁻¹) (-2) (-1) _ (-1) flow5 hbv hz (by norm_num) hd
    (fun x hx => (out5 θ (by linarith [hx.2])).trans (ite_eq_left (by linarith [hx.2]))) (window hθ)
  have h1 : ∀ᵐ h ∂b.law, (Ar h).regularHit → (Ar h).jumpLaw := N62_1Fin.jumps flow5 hbv hz
  have hpos : b.law {h | Hit (Ar h)} ≠ 0 := by
    refine fun h0 => hL (measure_mono_null_ae ?_ h0)
    filter_upwards [h1, N62_2Fin.endStep k5 (θ-π) b _ flow5 hbv hz, N62_2Fin.indexStep k5 (θ-π) b _ flow5 hbv hz]
      with h a1 a2 a3
    rintro ⟨x, hx, hj⟩
    obtain ⟨b1, b2⟩ := a2 x hj.1
    have hreg : (Ar h).regularHit := ⟨b1, by
      rw [b2]; exact fun hc => (disjoint_left.1 hd hx) (by exact_mod_cast hc)⟩
    have hj' := a1 hreg
    have hm := hj'.1
    have hjx : (N62_2Fin.pas (Ar h)).terminalIndex (Ar h).x (-1) := by rw [b2]; exact hj
    exact ⟨hreg, hj', by rw [b2]; exact hx, a3 _ _ hm hjx⟩
  refine pos_iff_ne_zero.2 fun h0 => hpos ?_
  have hP : IsProbabilityMeasure (Word.bare.field 5) := N7_1F.isProb_word 5 _
  have hS : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h2 : ∀ᵐ g ∂Word.bare.field 5, ¬ Hit (Ar (centeredOut k5 g)) := measure_eq_zero_iff_ae_notMem.1 h0
  have h3 := N38_3Fin.ae_transfer (N56_9Fin.meas_out k5) (q := fun h => ¬ Hit (Ar h)) h2
  rw [show (Word.bare.field 5).map (centeredOut k5) = b.law from N56_9Fin.out_law 5 _] at h3
  exact measure_eq_zero_iff_ae_notMem.2 h3

/-- **The slit data.** -/
theorem knownStep : KnownStep := by
  intro θ
  have hz : -(Complex.I)⁻¹ ∈ H := by rw [seedI]; exact (by simp : 0 < Complex.I.im)
  have h := N62_5Fin.known_ae (θ := θ-π) N62_1Fin.statement N62_5Fin.seamStep narrow5 (N47_2Fin.outerSteps_valid 5 Word.bare) hz
  rw [← N56_9Fin.out_law 5 Word.bare] at h
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h] with g hg hr
  exact (hg hr).slit

end IGBlueprint.Lib.N63_4Fin
