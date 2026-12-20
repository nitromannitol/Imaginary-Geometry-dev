import IGBlueprint.Lib.N29_4InitialCollider
import IGBlueprint.Lib.N29_4JacobiAlgebra

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Sec7.PocketTraversal

/-- The zero-site group contributes its cumulative mass times the
common support-end gap density. -/
theorem augmented_zero_density_split (w : Word) (s : Side) (e : ℝ)
    (g : Fin ((w.atSide s).length+1) → ℝ)
    (hg : ∀ i, augX w s i = 0 → g i = g 0) :
    (∑ i, augRho w s e i*g i) = (s.sign*e+w.cum s 0)*g 0+
      ∑ i, if augX w s i = 0 then 0 else augRho w s e i*g i := by
  have hmass := initial_collider_sum (w := w) s e (augX w s) 0
    (fun i hi => hi.trans (show augX w s 0 = 0 from rfl).symm) (fun _ hi => hi)
  simp only [show augX w s 0 = 0 from rfl,ite_true] at hmass
  rw [Finset.sum_filter] at hmass
  rw [←hmass,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : augX w s i = 0
  · simp [hi,hg i hi]
  · simp [hi]

/-- A uniform small-driver bound keeps every nonzero mark a fixed
strict distance from the driver. -/
theorem remote_left_gap {Ω : Type} {W : ℝ≥0 → Ω → ℝ} (hWc : ∀ x, Continuous (W · x))
    (hW0 : ∀ x, W 0 x = 0) {w : Word} (hw : w.legal) {δ : ℝ} (hδ : 0 < δ)
    {x : Ω} {t : ℝ≥0} {i : Fin (w.left.length+1)}
    (hsite : 2*δ ≤ |augX w .left i|) (hbound : |W t x| ≤ δ) :
    δ ≤ W t x-geomLW W (fun _ => augX w .left) i t x := by
  have hs : augX w .left i ≤ 0 := by simpa [Side.sign] using augX_side hw .left i
  have hh := antitone_geomLW hWc (fun _ => augX w .left) x i (zero_le (a := t))
  change geomLW W (fun _ => augX w .left) i t x ≤ geomLW W (fun _ => augX w .left) i 0 x at hh
  rw [geomLW_zero (xL := fun _ => augX w .left) hWc hW0 hs] at hh
  rw [abs_of_nonpos hs] at hsite
  linarith [(abs_le.mp hbound).1]

theorem remote_right_gap {Ω : Type} {W : ℝ≥0 → Ω → ℝ} (hWc : ∀ x, Continuous (W · x))
    (hW0 : ∀ x, W 0 x = 0) {w : Word} (hw : w.legal) {δ : ℝ} (hδ : 0 < δ)
    {x : Ω} {t : ℝ≥0} {j : Fin (w.right.length+1)}
    (hsite : 2*δ ≤ |augX w .right j|) (hbound : |W t x| ≤ δ) :
    δ ≤ geomRW W (fun _ => augX w .right) j t x-W t x := by
  have hs : 0 ≤ augX w .right j := by simpa [Side.sign] using augX_side hw .right j
  have hh := monotone_geomRW hWc (fun _ => augX w .right) x j (zero_le (a := t))
  change geomRW W (fun _ => augX w .right) j 0 x ≤ geomRW W (fun _ => augX w .right) j t x at hh
  rw [geomRW_zero (xR := fun _ => augX w .right) hWc hW0 hs] at hh
  rw [abs_of_nonneg hs] at hsite
  linarith [(abs_le.mp hbound).2]

/-- A separated site's contribution to the remote drift is bounded by
its absolute weight divided by the common separation. -/
theorem remote_term_bound {δ a r : ℝ} (hδ : 0 < δ) (ha : δ ≤ |a|) :
    |r*(2/a)| ≤ |r| *(2/δ) := by
  rw [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hδ ha) (abs_nonneg _)

end IGBlueprint.Lib.N29_4
