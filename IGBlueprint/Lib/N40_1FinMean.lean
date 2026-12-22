import IGBlueprint.Lib.N40_1FinHist
import IGBlueprint.Lib.N4_1KernelLaw
import IGBlueprint.Lib.N4_1Kernel

/-!
# Node 40.1: the tested means of two near evolutions

* `pairing_le`: a sum of block averages of `g` against increments of `∫ θ` is at most
  `√(∫ g²) √(∫ θ²)`;
* `sums_sub_le`: on a sample where the two evolutions have the same history up to `t`, the
  predictable sums of the Poisson kernel at `t` differ by at most `√(G(φ,φ)) √e`;
* `lim_sub_le`: the same bound for their limits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_2Avg IGBlueprint.Lib.N4_1Parts
open InteractingSLE.Girsanov (girsanovProcess drift quadInt)
open IGBlueprint.Lib.N2_2Integrand (goodSet filt)

theorem mesh_len (n i : ℕ) : grid n (i + 1) - grid n i = mesh n := by
  rw [grid_succ]; ring

theorem pairing_le {g θ : ℝ → ℝ} {G e t : ℝ} (ht : 0 ≤ t)
    (hg : MemLp g 2 (volume.restrict (Ioi 0))) (hG : ∫ u in Ioi 0, g u ^ 2 ≤ G)
    (h1 : ∀ s : ℝ, IntervalIntegrable θ volume 0 s)
    (h2 : ∀ s : ℝ, IntervalIntegrable (fun u => θ u ^ 2) volume 0 s)
    (he : ∀ s : ℝ, 0 ≤ s → ∫ u in (0 : ℝ)..s, θ u ^ 2 ≤ e) (n : ℕ) :
    |∑ i ∈ Finset.range ((n + 1) ^ 2), avgB n g i *
      ∫ u in (min t (grid n i))..(min t (grid n (i + 1))), θ u| ≤ √G * √e := by
  have hδ := mesh_pos n
  set M := (n + 1) ^ 2
  set c : ℕ → ℝ := fun i => ∫ u in (min t (grid n i))..(min t (grid n (i + 1))), θ u with hc
  set d : ℕ → ℝ := fun i => ∫ u in (min t (grid n i))..(min t (grid n (i + 1))), θ u ^ 2 with hd
  have hm : ∀ i, 0 ≤ min t (grid n i) := fun i => le_min ht (grid_nonneg n i)
  have hle : ∀ i, min t (grid n i) ≤ min t (grid n (i + 1)) := fun i =>
    min_le_min_left _ (grid_mono n (Nat.le_succ i))
  have hii : ∀ a b : ℝ, IntervalIntegrable θ volume a b := fun a b => (h1 a).symm.trans (h1 b)
  have hii2 : ∀ a b : ℝ, IntervalIntegrable (fun u => θ u ^ 2) volume a b := fun a b =>
    (h2 a).symm.trans (h2 b)
  have hlen : ∀ i, min t (grid n (i + 1)) - min t (grid n i) ≤ mesh n := fun i => by
    have h := mesh_len n i
    rcases le_total t (grid n i) with h3 | h3
    · rw [min_eq_left h3, min_eq_left (h3.trans (grid_mono n (Nat.le_succ i)))]; linarith
    · rw [min_eq_right h3]
      linarith [min_le_right t (grid n (i + 1))]
  have hd0 : ∀ i, 0 ≤ d i := fun i => intervalIntegral.integral_nonneg (hle i) fun _ _ => sq_nonneg _
  have hcd : ∀ i, c i ^ 2 ≤ mesh n * d i := fun i =>
    (sq_intervalIntegral_le (hle i) (hii _ _) (hii2 _ _)).trans
      (mul_le_mul_of_nonneg_right (hlen i) (hd0 i))
  have hsd : ∑ i ∈ Finset.range M, d i ≤ e := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun u => θ u ^ 2)
      (a := fun i => min t (grid n i)) (n := M) fun k _ => hii2 _ _
    rw [show (∑ i ∈ Finset.range M, d i) = _ from this, grid_zero, min_eq_right ht]
    exact he _ (hm M)
  have hsa : ∑ i ∈ Finset.range M, avgB n g i ^ 2 * mesh n ≤ G := by
    have h := integral_stepF_sq_le n hg
    rw [integral_stepF_sq] at h
    exact h.trans hG
  have hG0 : 0 ≤ G := (integral_nonneg fun u => sq_nonneg _).trans hG
  have he0 : 0 ≤ e := by simpa using he 0 le_rfl
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun i => avgB n g i * √(mesh n))
    (fun i => c i / √(mesh n))
  have hsq : √(mesh n) ^ 2 = mesh n := Real.sq_sqrt hδ.le
  have hs0 : √(mesh n) ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
  have e1 : ∀ i, avgB n g i * √(mesh n) * (c i / √(mesh n)) = avgB n g i * c i := fun i => by
    field_simp
  have e2 : ∀ i, (avgB n g i * √(mesh n)) ^ 2 = avgB n g i ^ 2 * mesh n := fun i => by
    rw [mul_pow, hsq]
  have e3 : ∀ i, (c i / √(mesh n)) ^ 2 ≤ d i := fun i => by
    rw [div_pow, hsq, div_le_iff₀ hδ, mul_comm]; exact hcd i
  simp only [e1, e2] at hcs
  have h3 : (∑ i ∈ Finset.range M, avgB n g i * c i) ^ 2 ≤ G * e :=
    hcs.trans (mul_le_mul hsa ((Finset.sum_le_sum fun i _ => e3 i).trans hsd)
      (Finset.sum_nonneg fun i _ => sq_nonneg _) hG0)
  rw [← Real.sqrt_mul hG0]
  exact Real.abs_le_sqrt h3

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem coe_grid (n i : ℕ) : ((((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal : ℝ≥0) : ℝ) = grid n i :=
  Real.coe_toNNReal _ (grid_nonneg n i)

theorem min_grid (t : ℝ≥0) (n i : ℕ) :
    (min (t : ℝ≥0∞) (((((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞))).toNNReal =
      min t ((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal := by
  rw [← ENNReal.coe_min, ENNReal.toNNReal_coe]

theorem coe_min_grid (t : ℝ≥0) (n i : ℕ) :
    ((min t ((i : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal : ℝ≥0) : ℝ) = min (t : ℝ) (grid n i) := by
  rw [NNReal.coe_min, coe_grid]

/-- **The predictable sums of two samples with the same history.** -/
theorem sums_sub_le {p p' : Ω → ℝ≥0 → ℝ} {B θ : ℝ≥0 → Ω → ℝ} {τ τ' : Ω → ℝ≥0∞} {ω : Ω}
    {t : ℝ≥0} (hτ : τ ω = t) (hτ' : τ' ω = t) (hp : ∀ s ≤ t, p' ω s = p ω s) {g : ℝ → ℝ}
    (hpg : ∀ u : ℝ, 0 ≤ u → p ω u.toNNReal = g u) {G e : ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioi 0))) (hG : ∫ u in Ioi 0, g u ^ 2 ≤ G)
    (h1 : ∀ s : ℝ, IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω) volume 0 s)
    (h2 : ∀ s : ℝ, IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 s)
    (he : ∀ s : ℝ≥0, quadInt θ s ω ≤ e) (n : ℕ) :
    |predictableSum p' (girsanovProcess B θ) τ' n ω - predictableSum p B τ n ω| ≤ √G * √e := by
  refine le_trans (le_of_eq ?_) (pairing_le t.coe_nonneg hg hG h1 h2
    (fun s hs => by have := he s.toNNReal; rwa [quadInt, Real.coe_toNNReal _ hs] at this) n)
  congr 1
  unfold predictableSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hτ, hτ', min_grid]
  have hd : ∀ j : ℕ, girsanovProcess B θ (min t ((j : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal) ω =
      B (min t ((j : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal) ω +
        ∫ u in (0 : ℝ)..(min (t : ℝ) (grid n j)), θ u.toNNReal ω := fun j => by
    show _ + drift θ _ ω = _
    rw [drift, coe_min_grid]
  have hsub : (∫ u in (0 : ℝ)..(min (t : ℝ) (grid n (i + 1))), θ u.toNNReal ω) -
      ∫ u in (0 : ℝ)..(min (t : ℝ) (grid n i)), θ u.toNNReal ω =
        ∫ u in (min (t : ℝ) (grid n i))..(min (t : ℝ) (grid n (i + 1))), θ u.toNNReal ω :=
    intervalIntegral.integral_interval_sub_left (h1 _) (h1 _)
  rw [hd, hd, ← hsub]
  have hav : ∀ (P : Ω → ℝ≥0 → ℝ), (∀ s ≤ t, P ω s = p ω s) → grid n i ≤ t →
      (∫ u in ((((i - 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹))..((i : ℝ) * ((n : ℝ) + 1)⁻¹),
        P ω u.toNNReal) / ((n : ℝ) + 1)⁻¹ = avgB n g i := fun P hP hi => by
    unfold avgB
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    have h3 : (((i - 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹) ≤ (i : ℝ) * ((n : ℝ) + 1)⁻¹ :=
      grid_mono n (Nat.sub_le i 1)
    rw [uIcc_of_le h3] at hu
    have hu0 : 0 ≤ u := (grid_nonneg n (i - 1)).trans hu.1
    show P ω u.toNNReal = g u
    rw [hP _ (Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hi)), hpg u hu0]
  rcases le_total (grid n i) t with hi | hi
  · rw [hav p' hp hi, hav p (fun _ _ => rfl) hi]
    ring
  · have e1 : ∀ j, i ≤ j → min t ((j : ℝ) * ((n : ℝ) + 1)⁻¹).toNNReal = t := fun j hj =>
      min_eq_left (by
        rw [← NNReal.coe_le_coe, coe_grid]
        exact hi.trans (grid_mono n hj))
    have e2 : ∀ j, i ≤ j → min (t : ℝ) (grid n j) = t := fun j hj =>
      min_eq_left (hi.trans (grid_mono n hj))
    rw [e1 i le_rfl, e1 (i + 1) (Nat.le_succ i), e2 i le_rfl, e2 (i + 1) (Nat.le_succ i)]
    ring

end IGBlueprint.Lib.N40_1Fin
