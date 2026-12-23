import IGBlueprint.Lib.N79_1Clo
import IGBlueprint.Lib.N79_1PosOpnPts

/-!
# Node 79.1, `CutLocal`: the parts of `NearStep`

`RayStep`: a ray of the strip runs along rays which start close to each of its points, in windows as small as one likes.
`ChangeStep`: a line of the edge in a smaller half disc is the line of the larger one, up to the exit. With `CoverStep` (part 1 of
`OpeningStep`) these give `NearStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Pos (capOut CoverStep time_in part_subarc)
open IGBlueprint.Lib.N79_1PosSta (edgeWord)

/-- **Part: rays.** For one ray of the strip and almost every field: near each time of each simple piece of it, the piece runs along a ray
with rational data whose discs are in a given small disc. Rays of one line merge. -/
def RayStep : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → ∀ (j : Bool) (c z : ℂ) (δ η ε : ℝ),
  z ∈ ball c δ → δ < η → η < ε → 2 * ε < π → ball c ε ⊆ I.openStrip →
    ∀ᵐ h ∂I.gaussian p, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      ((I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h).part u v).Simple → ∀ τ ∈ Ioo (0:ℝ) 1, ∀ r : ℝ, 0 < r →
        ∃ (c' z' : ℂ) (δ' η' ε' : ℚ) (a b : ℝ), ratPoint c' ∧ ratPoint z' ∧ δ' < η' ∧ η' < ε' ∧ 2 * (ε':ℝ) < π ∧ z' ∈ ball c' (δ':ℝ) ∧
          ball c' (ε':ℝ) ⊆ I.openStrip ∧
          ball c' (ε':ℝ) ⊆ ball (value (((I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h).part u v).run τ)) r ∧
          0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧
          (((I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h).part u v).part a b).subarc
            (I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h)

/-- **Part: change of the half disc.** The line from the height `y` in a smaller half disc is the line of the larger one, stopped at its exit
from the smaller one. -/
def ChangeStep : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → ∀ (j : Bool) (c ε c' ε' y : ℝ), 0 < ε →
  2 * ε < min π I.modulus → 0 < ε' → |c' - c| + ε' ≤ ε → |y - c'| < ε' → (edgeWord p I j c ε y).ready →
    (edgeWord p I j c' ε' y).ready ∧ ∀ᵐ h ∂I.gaussian p, (I.edgeLine p j c ε y h).Simple ∧
      (I.edgeLine p j c ε y h).run 0 = pt (y * Complex.I) ∧
      I.edgeLine p j c' ε' y h = (I.edgeLine p j c ε y h).through (capOut c' ε')

/-! ### Curves -/

/-- Stopped at a larger set, a curve is a piece of the same curve stopped at a smaller set. -/
theorem through_subarc (L : Curve) {S S' : Set Sph} (h : S' ⊆ S) : (L.through S).subarc (L.through S') := by
  have h0 := N37_3.firstTime_mem L S
  have h1 := N37_3.firstTime_mem L S'
  have h2 : L.firstTime S ≤ L.firstTime S' :=
    csInf_le_csInf (N37_3.firstTime_bdd L S) (insert_nonempty _ _) (insert_subset_insert fun t ht => ⟨ht.1, h ht.2⟩)
  refine N63_1Fin.subarc_of_prefix ?_
  rcases h1.1.eq_or_lt with h3 | h3
  · have h4 : L.firstTime S = L.firstTime S' := le_antisymm h2 (h3 ▸ h0.1)
    unfold Curve.through
    rw [h4]
    exact ⟨1, unitInterval.one_mem, N1_1.part_zero_one _⟩
  · refine ⟨L.firstTime S / L.firstTime S', ⟨div_nonneg h0.1 h1.1, (div_le_one h3).2 h2⟩, ?_⟩
    unfold Curve.through
    rw [N50_2Fin.TailE.part_part L h1 ⟨le_rfl, zero_le_one⟩ ⟨div_nonneg h0.1 h1.1, (div_le_one h3).2 h2⟩, mul_zero, mul_div_cancel₀ _ h3.ne']

/-- A curve which stays off a set up to a time is stopped at the set not before that time. -/
theorem le_firstTime {L : Curve} {S : Set Sph} {s : ℝ} (hs : s ≤ 1) (h : ∀ u ∈ Ico (0:ℝ) s, L.run u ∉ S) : s ≤ L.firstTime S := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro u (rfl | hu)
  · exact hs
  · by_contra h1
    exact h u ⟨hu.1.1, not_le.1 h1⟩ hu.2

theorem capOut_sub {y y' r r' : ℝ} (h : |y' - y| + r' ≤ r) : capOut y r ⊆ capOut y' r' := by
  refine compl_subset_compl.2 (image_mono fun w hw => ⟨hw.1, ?_⟩)
  have h1 : ‖w - y * Complex.I‖ ≤ ‖w - y' * Complex.I‖ + ‖((y' - y : ℝ) : ℂ) * Complex.I‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; push_cast; ring
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [hw.2]

/-- A piece around a time, with the ends inside given bounds. -/
theorem trim {A R : Curve} {t a b : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (ha : a < t) (hb : t < b) (h : (A.part a b).subarc R) :
    ∃ a' b' : ℝ, 0 < a' ∧ a' < t ∧ t < b' ∧ b' < 1 ∧ (A.part a' b').subarc R := by
  refine ⟨max a (t / 2), min b ((t + 1) / 2), lt_max_of_lt_right (by linarith [ht.1]), max_lt ha (by linarith [ht.1]),
    lt_min hb (by linarith [ht.2]), (min_le_right _ _).trans_lt (by linarith [ht.2]), ?_⟩
  refine N63_1Fin.subarc_trans (part_subarc A (le_max_left _ _) ?_ (min_le_left _ _) (ha.trans hb)) h
  exact (max_lt ha (by linarith [ht.1])).le.trans (lt_min hb (by linarith [ht.2])).le

/-- A small rational half disc about a height, inside a larger one. -/
theorem small_disc {c ε y₀ r : ℝ} (h : |y₀ - c| < ε) (hr : 0 < r) : ∃ c' ε' : ℚ, (0:ℝ) < ε' ∧ (ε':ℝ) ≤ ε / 2 ∧ |(c':ℝ) - c| + ε' ≤ ε ∧
    |y₀ - c'| + ε' / 2 < ε' ∧ (ε':ℝ) + |(c':ℝ) - y₀| < r := by
  set ρ := min (r / 2) ((ε - |y₀ - c|) / 2) with hρ
  have h0 : 0 < ρ := lt_min (by linarith) (by linarith)
  have h1 : ρ ≤ r / 2 := min_le_left _ _
  have h2 : ρ ≤ (ε - |y₀ - c|) / 2 := min_le_right _ _
  obtain ⟨c', c1, c2⟩ := exists_rat_btwn (show y₀ - ρ / 8 < y₀ + ρ / 8 by linarith)
  obtain ⟨ε', e1, e2⟩ := exists_rat_btwn (show ρ / 2 < ρ by linarith)
  have h3 : |(c':ℝ) - y₀| < ρ / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h4 : |y₀ - c'| < ρ / 8 := by rwa [abs_sub_comm]
  have h5 := abs_sub_le (c':ℝ) y₀ c
  have h6 := abs_nonneg (y₀ - c)
  exact ⟨c', ε', by linarith, by linarith, by linarith, by linarith, by linarith⟩

end IGBlueprint.Lib.N79_1Clo
