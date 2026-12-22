import IGBlueprint.Lib.N54_3FinDefs

/-!
# Node 54.3: the walls meet with positive probability

`extreme_step`: step 1, from the steps of 54.2 on one ray. `hits_step`: step 2. The translate of the lower wall by `M` turns
is the translate by `M - 1` turns of the ray of angle `π/2 + r / σ`, which is slightly larger than `3π/2`. So the step `Over`
of 54.2 applies to the upper wall and this ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N54_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N54_2Fin (Meet Folds ae_shift folds_all over_step first_step zero_one_step under_step height_step)

variable {p : Seed}

/-- **Step 1.** -/
theorem extreme_step (hF : Fits p) : Extreme p := by
  obtain ⟨hp, hk, h1, h2, -⟩ := hF
  have hr := r_pos hp
  intro m hm
  have hB : 1 < 2 * lp p.q / p.r := (one_lt_div hr).2 h2
  have hM : 1 < sourceMax p.q p.r := Nat.lt_ceil.2 (by rw [Nat.cast_one]; exact hB)
  have hm1 : 1 ≤ m := by omega
  refine ⟨hm1, ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h3 : ((n + 1 : ℕ) : ℝ) < 2 * lp p.q / p.r := Nat.lt_ceil.1 (show n + 1 < sourceMax p.q p.r by omega)
    push_cast at h3 ⊢
    exact folds_all hp hk (first_step hp hk h2) (zero_one_step hp hk) (over_step hp hk) (under_step hp hk) n
      ((lt_div_iff₀ hr).1 h3)
  · filter_upwards [height_step hp hk] with e he hf
    have h3 := he (m + 1) (by omega) hf
    have h4 : 2 * lp p.q / p.r ≤ sourceMax p.q p.r := Nat.le_ceil _
    rw [hm, div_le_iff₀ hr] at h4
    push_cast at h3 h4
    exact absurd h3 (not_lt.2 h4)

/-- **Step 2.** -/
theorem hits_step (hF : Fits p) : Hits p := by
  obtain ⟨hp, hk, h1, h2, h3⟩ := id hF
  have hr := r_pos hp
  have hσ := σ_pos hp hk
  intro Φ S F
  obtain ⟨m, hm⟩ : ∃ m, sourceMax p.q p.r = m + 1 := ⟨sourceMax p.q p.r - 1, by
    have : 0 < sourceMax p.q p.r := Nat.ceil_pos.2 (div_pos (hr.trans h2) hr)
    omega⟩
  obtain ⟨hm1, h4, h5⟩ := extreme_step hF m hm
  have e1 : (π/2 + p.r / p.σ - 3*π/2) * p.σ = p.r - π * p.σ := by field_simp; ring
  have h6 : π < p.r / p.σ := (lt_div_iff₀ hσ).2 h1
  have hπ := Real.pi_pos
  rw [hm] at h3 ⊢
  push_cast at h3
  refine fun hcon => over_step hp hk Φ S F (3*π/2) (π/2 + p.r / p.σ) ⟨by linarith, by linarith⟩ m (by omega)
    (by rw [e1]; push_cast; linarith) h4 h5 ?_
  filter_upwards [hcon, ae_shift hp hk F (π/2)] with h a b
  rw [b, add_comm]
  exact_mod_cast a

end IGBlueprint.Lib.N54_3Fin
