import IGBlueprint.Lib.N24_1FinTime
import IGBlueprint.Lib.N24_1FinCrv
import IGBlueprint.Lib.N23_1SmallCaps

/-!
# Node 24.2: a uniform opening at every legal word

`exists_opening`: every legal word carries a valid opening with target `x₀ + i`, `x₀ ∈ [0, 1]`, and
radius `1/16`. `lt_time`: on a time interval of length less than `1/65536` on which the driver
oscillates by at most `1/128`, every such opening is still inside its half disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

/-- The openings used here. -/
structure Std (o : Opening) : Prop where
  valid : o.valid
  re : o.z.re ∈ Icc (0 : ℝ) 1
  im : o.z.im = 1
  R : o.R = 1 / 16

theorem marks_finite (w : Word) : w.marks.Finite := by
  unfold Word.marks InteractingSLE.forceJumpSet
  exact Set.toFinite _

theorem exists_opening {a : CircleWord} (ha : a.legal) : ∃ o : Opening, o.a = a ∧ Std o := by
  set P : ℝ → ℂ := fun x => cis a.w * star ((x : ℂ) + Complex.I) / ((x : ℂ) + Complex.I) with hP
  have hne : ∀ x : ℝ, (x : ℂ) + Complex.I ≠ 0 := fun x h => by
    have := congrArg Complex.im h; simp at this
  have hs : ∀ x : ℝ, star ((x : ℂ) + Complex.I) = (x : ℂ) - Complex.I := fun x => by
    simp [Complex.ext_iff]
  have hinj : InjOn P (Icc 0 1) := by
    intro x _ y _ h
    simp only [hP, hs] at h
    rw [div_eq_div_iff (hne x) (hne y), mul_assoc, mul_assoc] at h
    have h1 := mul_left_cancel₀ (N24_5.cis_ne_zero a.w) h
    have h2 := congrArg Complex.im h1
    simp at h2
    linarith
  have hfin : (Icc (0 : ℝ) 1 ∩ P ⁻¹' range fun i : a.Idx => cis (a.v i)).Finite :=
    Set.Finite.of_finite_image ((finite_range fun i : a.Idx => cis (a.v i)).subset (by
      rintro _ ⟨x, ⟨-, h⟩, rfl⟩; exact h)) (hinj.mono inter_subset_left)
  obtain ⟨x₀, hx₀, hx₁⟩ := (Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finite hfin
  set o₀ : Opening := ⟨a, (x₀ : ℂ) + Complex.I, 1 / 16, 0⟩ with ho₀
  have hI : (Ioo (3 / 32 : ℝ) (1 / 8)).Infinite := Ioo_infinite (by norm_num)
  obtain ⟨x, hx, hxm⟩ := hI.exists_notMem_finite (marks_finite o₀.word)
  refine ⟨⟨a, (x₀ : ℂ) + Complex.I, 1 / 16, x⟩, rfl, ⟨ha, by norm_num, ?_, fun i h => ?_, ?_, hxm⟩, ?_, ?_, rfl⟩
  · simp; norm_num
  · exact hx₁ ⟨hx₀, i, h⟩
  · have h0 : 0 < x := lt_trans (by norm_num) hx.1
    rw [abs_of_pos h0]
    constructor
    · refine lt_of_eq_of_lt ?_ hx.1; norm_num
    · refine lt_of_lt_of_eq hx.2 ?_; norm_num
  · simpa using hx₀
  · simp

variable {o : Opening} {r : Radial}

/-- The chart is small near the base point. -/
theorem norm_inv_lt (h : Std o) {v : ℂ} (hv : dist v (cis o.a.w) < 1 / 32) : ‖o.inv v‖ < 1 / 16 := by
  have him : 0 < o.z.im := by rw [h.im]; norm_num
  have hz0 : o.z ≠ 0 := fun h0 => by rw [h0] at him; simp at him
  have hns : ‖star o.z‖ = ‖o.z‖ := by rw [norm_star]
  have hz : ‖o.z‖ ≤ 3 / 2 := by
    have h1 : ‖o.z‖ ^ 2 = o.z.re ^ 2 + o.z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h.im] at h1
    nlinarith [h.re.1, h.re.2, norm_nonneg o.z]
  have hPm : o.poleImage * o.z = cis o.a.w * star o.z := by
    unfold Opening.poleImage; exact div_mul_cancel₀ _ hz0
  have hd : 2 = ‖cis o.a.w - o.poleImage‖ * ‖o.z‖ := by
    rw [← norm_mul, sub_mul, hPm, ← mul_sub, norm_mul, norm_cis, one_mul]
    have : o.z - star o.z = 2 * Complex.I := by
      apply Complex.ext
      · simp
      · simp [h.im]; norm_num
    rw [this, norm_mul, Complex.norm_I]; norm_num
  have hd' : 4 / 3 ≤ ‖cis o.a.w - o.poleImage‖ := by
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg o.z, norm_nonneg (cis o.a.w - o.poleImage)]
  rw [dist_eq_norm] at hv
  have hvP : 1 ≤ ‖v - o.poleImage‖ := by
    have h1 : cis o.a.w - o.poleImage = (v - o.poleImage) - (v - cis o.a.w) := by ring
    have h2 := norm_sub_le (v - o.poleImage) (v - cis o.a.w)
    rw [← h1] at h2
    linarith
  have hnum : v * star o.z - o.poleImage * o.z = (v - cis o.a.w) * star o.z := by rw [hPm]; ring
  unfold Opening.inv
  rw [hnum, norm_div, norm_mul, hns, div_lt_iff₀ (by linarith)]
  nlinarith [norm_nonneg (v - cis o.a.w), norm_nonneg o.z]

/-- **Uniform room inside the opening.** -/
theorem lt_time (h : Std o) (hr : Reg o r) {t : ℝ≥0} (ht : (t : ℝ) < 1 / 65536)
    (hw : ∀ u ≤ t, |r.W u - r.W 0| ≤ 1 / 128) : t < o.time r := by
  have hg := geo_of_valid h.valid
  obtain ⟨-, -, h2, -⟩ := hr.exit_spec hg.z_big hg.R_pos
  by_contra hc
  push Not at hc
  have key : dist (radialTip r.W (o.time r)) (cis (r.W 0)) < 1 / 32 := by
    refine N23_1.radialTip_small_cap (hr.gen _) (by norm_num) ?_ fun u hu => ?_
    · have : ((o.time r : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast hc
      norm_num at *; linarith
    · have hu' : u.toNNReal ≤ t := by
        refine le_trans (Real.toNNReal_le_iff_le_coe.2 hu.2) hc
      refine ((dist_eq_norm _ _).trans_le (N20_1T.norm_cis_sub_le _ _)).trans ((hw _ hu').trans (by norm_num))
  rw [hr.zero] at key
  have h3 := norm_inv_lt h key
  rw [h2, h.R] at h3
  exact lt_irrefl _ h3

end IGBlueprint.Lib.N24_2Fin
