import IGBlueprint.Lib.N69_2FinOwn
import IGBlueprint.Lib.N67_1FinBrk
import IGBlueprint.Lib.N64_3FinRoot

/-!
# Node 69.2: the first landing of the lower ray is regular

`low_unmarked`: the lower ray does not land at a point where the data jump. At such a point the test of 25.6 would hold with some branch `n`; since the
heights are in the window of the branching words, both `n < 1/2` and `n > 0` follow. **`low_hit`**: if the ray does not end at the pole, then the landing is
regular and the slit is known.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Lands closeStep)
open IGBlueprint.Lib.N43_3Fin (Test25 ae_test valid_height)
open IGBlueprint.Lib.N62_5Fin (known_ae seamStep)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The test of 25.6 fails for heights in the window. -/
theorem test_false {k hL hR : ℝ} (hk : flowing k) (h1 : hL < lam k) (h2 : -lam k - period k / 2 < hR) (n : ℤ) : ¬ Test25 k hL hR n := by
  rintro ⟨t1, t2⟩
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have hP := N43_3Fin.period_dual k hk.1
  have h4 : 0 < 4 - k := by linarith [hk.2]
  have e1 : chi k * (n * fullTurn) = n * period k := by unfold period fullTurn; ring
  have e2 : chi k * (n * fullTurn - fullTurn) = (n - 1) * period k := by unfold period fullTurn; ring
  rw [e2] at t1; rw [e1] at t2
  unfold avoid at t1 t2
  have t1' : k / 2 - 1 ≤ -(hR - (n - 1) * period k) / lam k := by linarith
  have t2' : k / 2 - 1 ≤ (hL - n * period k) / lam k := by linarith
  rw [le_div_iff₀ hl] at t1' t2'
  rw [hP] at t1' t2' h2
  have a1 : (n : ℝ) * ((4 - k) * lam k) < (1 / 2) * ((4 - k) * lam k) := by nlinarith
  have a2 : (0 : ℝ) * ((4 - k) * lam k) < n * ((4 - k) * lam k) := by nlinarith
  have hp : 0 < (4 - k) * lam k := mul_pos h4 hl
  have b1 := lt_of_mul_lt_mul_right a1 hp.le
  have b2 := lt_of_mul_lt_mul_right a2 hp.le
  have c1 : (0 : ℤ) < n := by exact_mod_cast b2
  have c2 : (1 : ℝ) ≤ n := by exact_mod_cast c1
  linarith

/-- The lower ray does not land at a jump of the data. -/
theorem low_unmarked (R : N43_2Fin.R25.Repaired25_6) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    ∀ x ∈ (w.outerSteps K).changes, ¬ Lands (dual K) (Side.right.θ + π - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) (realPt x) := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hv := N47_2Fin.outerSteps_valid K w
  refine (ae_ball_iff (w.outerSteps K).changes.countable_toSet).2 fun x _ => ?_
  have h0 := ae_test (θ := Side.right.θ + π - π) R hk hv (N62_7Fin.seed_mem hu) x
  rw [← N56_9Fin.out_law K w] at h0
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h0] with g h1 h2
  obtain ⟨-, n, hn⟩ := h1 h2
  set c := (Side.right.θ + π - π) * chi (dual K) with hc
  have hvc := valid_height hv c
  have e : c = Side.right.θ * chi (dual K) := by rw [hc]; ring
  obtain ⟨y₁, ⟨a1, a2⟩, a3, -⟩ := ((N5_2Fin.eventually_limL hvc x).and (N5_2Fin.eventually_limL hv x)).exists
  obtain ⟨y₂, ⟨b1, b2⟩, b3, -⟩ := ((N5_2Fin.eventually_limR hvc x).and (N5_2Fin.eventually_limR hv x)).exists
  have v1 := gen_br hK hw a3
  have v2 := gen_br hK hw b3
  rw [← e] at v1 v2
  refine test_false hk ?_ ?_ n hn
  · rw [← a2]; exact v1.2
  · rw [← b2]; exact v2.1

/-- **The first landing of the lower ray is regular.** -/
theorem low_hit (R : N43_2Fin.R25.Repaired25_6) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    (low K w u g).stem.openTrace ⊆ half ∧ (low K w u g).stem.trace ⊆ closure half ∧
      ((low K w u g).stem.finish ≠ pole → (low K w u g).regularHit ∧ N62_5Fin.Known (low K w u g)) := by
  have hz := N62_7Fin.seed_mem hu
  have hkn := known_ae N62_1Fin.statement seamStep (θ := Side.right.θ+π-π) hK (N47_2Fin.outerSteps_valid K w) hz
  rw [← N56_9Fin.out_law K w] at hkn
  filter_upwards [low_unmarked R hK hw hu, N64_3Fin.parent_ae w (Side.right.θ+π) hK hu,
    ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hkn] with g h1 h2 h3
  have ho := N64_3Fin.stem_open hz h2
  obtain ⟨hP, q, hq, hl⟩ := h2
  obtain ⟨c1, c2, c3, -⟩ := closeStep (-u⁻¹) _ q hz hP.1 hq hl
  have hq2 : (low K w u g).stem.finish = q := c2
  refine ⟨ho, c3, fun hp => ?_⟩
  obtain ⟨r, rfl⟩ := (N17_2Far.frontier_half_cases hq).resolve_left fun e => hp (hq2.trans e)
  have hx : (low K w u g).x = r := by
    show (value (low K w u g).stem.finish).re = r
    rw [hq2]; rfl
  have hr : (low K w u g).regularHit := ⟨⟨c1, ho, by rw [hx]; exact hq2⟩, fun h => h1 r (by rw [← hx]; exact h) hl⟩
  exact ⟨hr, h3 hr⟩

end IGBlueprint.Lib.N69_2Fin
