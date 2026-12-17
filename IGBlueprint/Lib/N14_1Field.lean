import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N37_3CM
import InteractingSLE.Impl.ForceBoundaryData

/-!
# Node 14.1: the field of the right marginal word is the shifted field of the left one

IG.tex 6735-6740: the right path is the flow line of `h - 2λ`, where `h` is the field of the left
marginal word `w.more 0 2`. This needs the field law of `w.more 2 0` to be the law of `h - 2λ`:

* `marks_more`: the two marginal words have the same marks;
* `mean_more`: their means differ by `2λ` on `ℍ` (uniqueness of bounded harmonic extensions,
  `diffBy_more`);
* `gffLaw_sub_const`: subtracting a constant from the mean shifts the field law;
* `field_more`: `(w.more 2 0).field k = ((w.more 0 2).field k).map (shift · (-(2λ)))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

theorem xL_more (w : Word) (a b a' b' : ℝ) : (w.more a b).xL = (w.more a' b').xL := by
  funext i
  obtain ⟨i, hi⟩ := i
  cases i <;> rfl

theorem xR_more (w : Word) (a b a' b' : ℝ) : (w.more a b).xR = (w.more a' b').xR := by
  funext i
  obtain ⟨i, hi⟩ := i
  cases i <;> rfl

/-- The marks of `w.more a b` do not depend on the increments. -/
theorem marks_more (w : Word) (a b a' b' : ℝ) : (w.more a b).marks = (w.more a' b').marks := by
  unfold Word.marks
  rw [xL_more w a b a' b', xR_more w a b a' b']
  rfl

/-- **The means of the two marginal words differ by `2λ` on `ℍ`.** -/
theorem mean_more (k : ℝ) (w : Word) :
    EqOn ((w.more 2 0).mean k) (fun z => (w.more 0 2).mean k z - 2 * lam k) QuantumZipper.H := by
  have h1 : InteractingSLE.IsBoundedHarmonicExtension (fun x => (w.more 0 2).heights k x - 2 * lam k)
      (w.more 0 2).marks (fun z => (w.more 0 2).mean k z - 2 * lam k) := by
    obtain ⟨hh, ⟨C, hC⟩, hl⟩ := N37_3.mean_spec k (w.more 0 2)
    refine ⟨fun z hz => (hh z hz).sub (InnerProductSpace.harmonicAt_const _),
      ⟨C + |2 * lam k|, fun z hz => ?_⟩, fun x hx => (hl x hx).sub_const _⟩
    calc |(w.more 0 2).mean k z - 2 * lam k| ≤ |(w.more 0 2).mean k z| + |2 * lam k| :=
          abs_sub _ _
      _ ≤ C + |2 * lam k| := by linarith [hC z hz]
  have h2 : InteractingSLE.IsBoundedHarmonicExtension ((w.more 2 0).heights k) (w.more 2 0).marks
      (fun z => (w.more 0 2).mean k z - 2 * lam k) := by
    refine ⟨h1.1, h1.2.1, fun x hx => ?_⟩
    have hx' : x ∉ (w.more 0 2).marks := by rwa [marks_more w 0 2 2 0]
    have e : (w.more 2 0).heights k x = (w.more 0 2).heights k x - 2 * lam k := by
      have := diffBy_more k w x (by rw [marks_more w 0 2 2 0, Set.union_self]; exact hx)
      linarith
    rw [e]
    exact h1.2.2 x hx'
  exact InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (((Set.finite_range _).union (Set.finite_range _)).insert 0) h2
    (N37_3.mean_spec k (w.more 2 0))

/-- **Subtracting a constant from the mean shifts the field law.** -/
theorem gffLaw_sub_const {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (c : ℝ) :
    gffLaw hWin (fun z => m z - c) = (gffLaw hWin m).map (fun T => shift T (-c)) := by
  have hc : LocallyIntegrableOn (fun _ : ℂ => -c) (points hWin) := locallyIntegrableOn_const _
  have hmc : LocallyIntegrableOn (fun z => m z - c) (points hWin) := by
    have e : (fun z => m z - c) = m + fun _ => -c := by
      funext z; simp [sub_eq_add_neg]
    rw [e]
    exact hm.add hc
  have hreg : regular hWin (fun z => m z - c) = regular hWin m + regular hWin (fun _ => -c) :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply hmc, ContinuousLinearMap.add_apply, N25_2.regular_apply hm,
        N25_2.regular_apply hc, ← integral_add]
      · congr 1; funext z; ring
      · exact N37_3.integrable_mul_test_of_loc hm φ
      · exact N37_3.integrable_mul_test_of_loc hc φ
  have hs : Measurable fun T : HField => shift T (-c) := N25_2.measurable_add_fld _
  rw [N37_3.gffLaw_eq_map_add hmc, N37_3.gffLaw_eq_map_add hm, hreg,
    Measure.map_map hs (N25_2.measurable_add_fld _)]
  congr 1
  funext T
  simp only [Function.comp_apply, shift]
  abel

/-- **The field of the right marginal word is the field of the left one shifted by `-2λ`.** -/
theorem field_more (k : ℝ) (w : Word) :
    (w.more 2 0).field k = ((w.more 0 2).field k).map (fun T => shift T (-(2 * lam k))) := by
  unfold Word.field
  rw [← gffLaw_sub_const (N37_3.locInt_mean k _) (2 * lam k)]
  have e : ∀ φ : HTest, ∫ x, (w.more 2 0).mean k x * φ x =
      ∫ x, (fun z => (w.more 0 2).mean k z - 2 * lam k) x * φ x := fun φ => by
    congr 1
    funext x
    by_cases hx : x ∈ points hWin
    · rw [mean_more k w hx]
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (φ.tsupport_subset hm)
      rw [this, mul_zero, mul_zero]
  unfold gffLaw GFF
  simp_rw [e]

end IGBlueprint.Lib.N14_1
