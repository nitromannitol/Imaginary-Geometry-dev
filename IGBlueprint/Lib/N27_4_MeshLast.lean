import IGBlueprint.Lib.N27_4LandingAngle

/-!
# Node 27.4: the argument at the last sample from a mesh of samples (card 30)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem mesh_last {a : ℝ → ℝ} {d : ℕ → ℕ → ℂ}
    (hc : ContinuousOn a (Icc 0 1))
    (h : ∀ N : ℕ, ∀ m ≤ N + 1,
      ArgOf (a (((m : ℝ) + 1) / ((N : ℝ) + 2))) (d N m)) :
    a 0 + (limUnder atTop fun N : ℕ =>
      (d N 0 * cis (-a 0)).arg +
        ∑ m ∈ Finset.range (N + 1), (d N (m + 1) / d N m).arg) = a 1 := by
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) Real.pi Real.pi_pos
  have harg : ∀ z : ℂ, z ≠ 0 → ArgOf z.arg z := fun z hz =>
    ⟨hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  have hnorm : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I x
  have hcis : ∀ x : ℝ, ArgOf x (cis x) := fun x =>
    ⟨Complex.exp_ne_zero _, by rw [hnorm, Complex.ofReal_one, one_mul]⟩
  have hev : ∀ᶠ N : ℕ in atTop, (d N 0 * cis (-a 0)).arg +
      ∑ m ∈ Finset.range (N + 1), (d N (m + 1) / d N m).arg = a 1 - a 0 := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hstep : 1 / ((N : ℝ) + 2) < δ := by
      have h0 : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      have h1 : 1 / δ < (N : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hδ] at h1
      rw [div_lt_iff₀ hpos]
      linarith
    let t : ℕ → ℝ := fun i => (i : ℝ) / ((N : ℝ) + 2)
    have ht : ∀ i : ℕ, i ≤ N + 2 → t i ∈ Icc (0 : ℝ) 1 := fun i hi =>
      ⟨by positivity, (div_le_one hpos).2 (by exact_mod_cast hi)⟩
    have hclose : ∀ i : ℕ, i + 1 ≤ N + 2 → |a (t (i + 1)) - a (t i)| < Real.pi := fun i hi => by
      have hd : dist (t (i + 1)) (t i) < δ := by
        have hsub : t (i + 1) - t i = 1 / ((N : ℝ) + 2) := by
          simp only [t]; push_cast; ring
        rw [Real.dist_eq, hsub, abs_of_pos (by positivity)]; exact hstep
      simpa [Real.dist_eq] using hδ_uc (t (i + 1)) (ht _ hi) (t i) (ht _ (by omega)) hd
    have hd' : ∀ m ≤ N + 1, ArgOf (a (t (m + 1))) (d N m) := fun m hm => by
      simpa only [t, Nat.cast_add, Nat.cast_one] using h N m hm
    have ht0 : t 0 = 0 := by simp [t]
    have htN : t (N + 2) = 1 := by
      simp only [t]; push_cast; exact div_self hpos.ne'
    have hexact : ∀ (z : ℂ) (Δ : ℝ), ArgOf Δ z → |Δ| < Real.pi → z.arg = Δ := by
      intro z Δ hz hΔ
      refine N27_4LandingAngle.argOf_eq_of_abs (harg z hz.1) hz ?_
      have h1 : |z.arg - Δ| ≤ |z.arg| + |Δ| := abs_sub _ _
      have h2 := Complex.abs_arg_le_pi z
      linarith
    have hfirst : (d N 0 * cis (-a 0)).arg = a (t 1) - a (t 0) := by
      have hmul : d N 0 * cis (-a 0) = d N 0 / cis (a 0) := by
        have : cis (-a 0) = (cis (a 0))⁻¹ := by
          unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [this, div_eq_mul_inv]
      rw [ht0, hmul]
      refine hexact _ _ (N27_4LandingAngle.argOf_div (hd' 0 (by omega)) (hcis (a 0))) ?_
      have := hclose 0 (by omega)
      rwa [ht0] at this
    have hterm : ∀ m ∈ Finset.range (N + 1),
        (d N (m + 1) / d N m).arg = a (t (m + 1 + 1)) - a (t (m + 1)) := fun m hm => by
      have hm' : m < N + 1 := Finset.mem_range.1 hm
      exact hexact _ _ (N27_4LandingAngle.argOf_div (hd' (m + 1) (by omega)) (hd' m (by omega)))
        (hclose (m + 1) (by omega))
    have hsum : ∑ m ∈ Finset.range (N + 1), (a (t (m + 1 + 1)) - a (t (m + 1))) =
        a (t (N + 1 + 1)) - a (t (0 + 1)) :=
      Finset.sum_range_sub (fun i : ℕ => a (t (i + 1))) (N + 1)
    rw [hfirst, Finset.sum_congr rfl hterm, hsum]
    have hN2 : N + 1 + 1 = N + 2 := rfl
    have h01 : (0 : ℕ) + 1 = 1 := rfl
    rw [hN2, htN, h01, ht0]
    ring
  rw [(tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limUnder_eq]
  ring

end IGBlueprint.Lib.N27_4
