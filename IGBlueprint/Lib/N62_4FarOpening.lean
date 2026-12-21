import IGBlueprint.Lib.N62_4FarReady
import IGBlueprint.Lib.N62_4ProbeGraph

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N5_2 InteractingSLE.PiecewiseConstantBoundaryData

/-- At every far centered real point, including the common opening,
the actual cumulative depends only on the original terminal total and
the two physical signs. -/
theorem far_probe_cum {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {s r : Side} {x z : ℝ} (hz : 0≤r.sign*z) (hy : z+x∈s.ray)
    (hf : Far w s (z+x)) (hm : z+x∉w.marks) :
    (N42_1RootCode.root k w x).cum r |z|=r.sign*s.sign*(1+w.total s)-1 := by
  let b := N7_1H.stepsOf k w
  have hb := N7_1H.stepsOf_valid k w
  have hmark : z+x∉b.changes := by
    change z+x∉N7_1H.marksF w
    simpa only [←Finset.mem_coe,N7_1H.coe_marksF] using hm
  have hL := Exist.StagedLaw.leftLim_eq_of_notMem hb hmark
  have hR := Exist.StagedLaw.rightLim_eq_of_notMem hb hmark
  change leftLim b.value (z+x)=w.heights k (z+x) at hL
  change rightLim b.value (z+x)=w.heights k (z+x) at hR
  have hlam := Sec4.sleLambda_pos hk
  have hheight := far_height (k:=k) hw hy hf hm
  rw [N42_1RootCode.root_eq_steps hw]
  cases r with
  | left =>
    have hz' : z≤0 := by simpa [Side.sign] using hz
    rw [left_cum_height hk hb _ _ (abs_nonneg z),abs_of_nonpos hz',sub_neg_eq_add,add_comm x z,
      zero_mul,add_zero,hL,hheight]
    unfold Sec4.cumWeightLeft
    simp only [Side.sign,neg_mul,one_mul]
    field_simp
  | right =>
    have hz' : 0≤z := by simpa [Side.sign] using hz
    rw [right_cum_height hk hb _ _ (abs_nonneg z),abs_of_nonneg hz',add_comm x z,
      zero_mul,add_zero,hR,hheight]
    unfold Sec4.cumWeightRight
    simp only [Side.sign,one_mul]
    field_simp

/-- A nonzero centered point whose physical location avoids the original
finite marks is absent from the actual rerooted word's separated marks. -/
theorem far_probe_unmarked {k : ℝ} {w : Word} (hw : w.ordered)
    {x z : ℝ} (hz : z≠0) (hm : z+x∉w.marks) :
    z∉(N42_1RootCode.root k w x).marks := by
  rw [N42_1RootCode.root_eq_steps hw,marks_flowWord]
  rintro (h|h)
  · exact hz h
  · have hx : z+x∈(N7_1H.stepsOf k w).changes := Finset.filter_subset _ _ h
    change z+x∈N7_1H.marksF w at hx
    exact hm (by simpa only [←Finset.mem_coe,N7_1H.coe_marksF] using hx)

end IGBlueprint.Lib.N62_4
