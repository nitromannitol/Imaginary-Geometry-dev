import IGBlueprint.Lib.N21_1DiskRestartParamConv
import IGBlueprint.Lib.N21_1PairCutWord

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- The full terminal predictable sum on the fixed-length parameter space. -/
def diskParamPredRead (N : ℕ) (q b : ℝ) (φ : DiskTest) (n : ℕ) (p : ParamWord N×Radial) : ℝ :=
  diskPredReadAt (paramWord N p.1) q b φ n (encodeRadial p.2,p.2.life)

theorem measurable_diskParamPredRead (N : ℕ) (q b : ℝ) (φ : DiskTest) (n : ℕ) : Measurable (diskParamPredRead N q b φ n) := by
  let f (p : ParamWord N × Radial) : (ParamWord N × RadialCode) × ℝ≥0∞ := ((p.1,encodeRadial p.2),p.2.life)
  have hf : Measurable f :=
    (measurable_fst.prodMk (measurable_encodeRadial.comp measurable_snd)).prodMk
      (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd)
  have hm := (measurable_paramDiskPredReadAt (N := N) q b φ n).comp hf
  exact hm

theorem diskParamPredRead_cut (a : CircleWord) (r : Radial) (s : ℝ≥0) (q b : ℝ) (φ : DiskTest) (n : ℕ) :
    diskParamPredRead a.data.length q b φ n (readParamWord a.data.length (r.atCut a s),r.rest s)=
      diskPredRead (r.atCut a s) q b Radial.life φ n (encodeRadial (r.rest s)) := by
  change diskPredRead (paramWord a.data.length (readParamWord a.data.length (r.atCut a s))) q b Radial.life φ n (encodeRadial (r.rest s))=_
  exact congrArg (fun c => diskPredRead c q b Radial.life φ n (encodeRadial (r.rest s))) (paramWord_read _ (cutWord_length r a s))

end IGBlueprint.Lib.N21_1Pair
