import IGBlueprint.Lib.N62_4HeldProbe
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N7_1Heights
import InteractingSLE.Spec.Exist.StagedLawData

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N62_4
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- The real boundary height sufficiently far on either original side
is its terminal cumulative, with the exact physical sign. -/
theorem far_height {k : ℝ} {w : Word} (hw : w.ordered) {s : Side} {y : ℝ}
    (hy : y∈s.ray) (hf : Far w s y) (hm : y∉w.marks) :
    w.heights k y=s.sign*lam k*(1+w.total s) := by
  rw [N14_1.heights_of_unmarked_cum hw k hm]
  cases s with
  | left =>
    have h : y<0 := by simpa [Side.ray,Side.sign] using hy
    rw [if_pos h,far_cum_total hf]
    simp [Side.sign]
  | right =>
    have h : 0<y := by simpa [Side.ray,Side.sign] using hy
    rw [if_neg (not_lt_of_ge h.le),far_cum_total hf]
    simp [Side.sign]

/-- The two incident readings of a genuine far probe are legal at all
far physical real points. The opposite original bank need only have
cumulative strictly above the threshold. -/
theorem far_probe_safe {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {s : Side} {v y : ℝ} (hv : v∈s.ray) (hy : y≠0) (hf : ∀ t, y∈t.ray → Far w t y)
    (hm : y∉w.marks) (hg : w.total s∈Ioo (-2) 0) (hm' : -2<w.total s.opp) :
    (y≤v → leftLim (w.heights k) y<lam k) ∧
      (v≤y → -lam k<rightLim (w.heights k) y) := by
  have hvalid := N7_1H.stepsOf_valid k w
  have hmark : y∉(N7_1H.stepsOf k w).changes := by
    change y∉N7_1H.marksF w
    simpa only [←Finset.mem_coe,N7_1H.coe_marksF] using hm
  have hL := Exist.StagedLaw.leftLim_eq_of_notMem hvalid hmark
  have hR := Exist.StagedLaw.rightLim_eq_of_notMem hvalid hmark
  change leftLim (w.heights k) y=w.heights k y at hL
  change rightLim (w.heights k) y=w.heights k y at hR
  rw [hL,hR]
  have hlam := Sec4.sleLambda_pos hk
  rcases lt_or_gt_of_ne hy with hy|hy
  · have hyr : y∈Side.left.ray := by simpa [Side.ray,Side.sign] using hy
    rw [far_height hw hyr (hf _ hyr) hm]
    simp only [Side.sign,neg_mul,one_mul]
    cases s with
    | left => constructor <;> intro _ <;> nlinarith [hg.1,hg.2]
    | right =>
      simp only [Side.opp] at hm'
      have hv' : 0<v := by simpa [Side.ray,Side.sign] using hv
      exact ⟨fun _ => by simpa [Side.opp] using (show -lam k*(1+w.total Side.left)<lam k by nlinarith [hm']),
        fun h => (not_le_of_gt (hy.trans hv') h).elim⟩
  · have hyr : y∈Side.right.ray := by simpa [Side.ray,Side.sign] using hy
    rw [far_height hw hyr (hf _ hyr) hm]
    simp only [Side.sign,one_mul]
    cases s with
    | right => constructor <;> intro _ <;> nlinarith [hg.1,hg.2]
    | left =>
      simp only [Side.opp] at hm'
      have hv' : v<0 := by simpa [Side.ray,Side.sign] using hv
      exact ⟨fun h => (not_le_of_gt (hv'.trans hy) h).elim,
        fun _ => by simpa [Side.opp] using (show -lam k<lam k*(1+w.total Side.right) by nlinarith [hm'])⟩

end IGBlueprint.Lib.N62_4
