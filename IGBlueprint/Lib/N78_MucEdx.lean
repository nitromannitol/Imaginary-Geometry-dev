import IGBlueprint.Lib.N78_MhgEdg
import IGBlueprint.Lib.N78_MucExt
import IGBlueprint.Lib.N78_KmeVal

/-!
# Node 78.1: `edgeExt` and the mean of a word are jointly measurable

`edx E m w` is `edgeExt` read from the code `E` of the edge angle. `mean_meas`: `Word.mean` at a measurable word and a measurable point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped IGBlueprint.Lib.N78_Mhg
open IGBlueprint.Lib.N78_Mhg (Edg Rdg)

namespace IGBlueprint.Lib.N78_Muc

variable {Ω : Type*} [MeasurableSpace Ω]

def edx (E : Edg) (m : ℝ) (w : ℂ) : ℝ := w.im + ∫ u : ℝ, InteractingSLE.poissonKernelH (-Complex.I * (w - (m : ℂ))) u * (E u - u)

theorem edx_eq {I : AnnularCut} {E : Edg} (h : Rdg I E) (w : ℂ) : edx E I.modulus w = I.edgeExt w := by
  unfold edx AnnularCut.edgeExt
  congr 1
  refine integral_congr_ae (.of_forall fun u => ?_)
  show _ * (E u - u) = _
  rw [h u]

theorem edx_meas {E : Ω → Edg} (hE : Measurable E) {m : Ω → ℝ} (hm : Measurable m) {w : Ω → ℂ} (hw : Measurable w) :
    Measurable fun ω => edx (E ω) (m ω) (w ω) := by
  have hev : Measurable fun x : Ω × ℝ => E x.1 x.2 :=
    (continuous_eval (F := Edg)).measurable.comp ((hE.comp measurable_fst).prodMk measurable_snd)
  have hz : Measurable fun x : Ω × ℝ => -Complex.I * (w x.1 - (m x.1 : ℂ)) :=
    ((hw.comp measurable_fst).sub (Complex.measurable_ofReal.comp (hm.comp measurable_fst))).const_mul _
  have hK : Measurable fun x : Ω × ℝ => InteractingSLE.poissonKernelH (-Complex.I * (w x.1 - (m x.1 : ℂ))) x.2 := by
    unfold InteractingSLE.poissonKernelH
    fun_prop
  have h1 : StronglyMeasurable fun x : Ω × ℝ => InteractingSLE.poissonKernelH (-Complex.I * (w x.1 - (m x.1 : ℂ))) x.2 * (E x.1 x.2 - x.2) :=
    (hK.mul (hev.sub measurable_snd)).stronglyMeasurable
  exact (Complex.measurable_im.comp hw).add (h1.integral_prod_right' (ν := volume)).measurable

theorem mean_meas (q : ℝ) {w : Ω → Word} (hw : Measurable w) {z : Ω → ℂ} (hz : Measurable z) (hH : ∀ ω, z ω ∈ QuantumZipper.H) :
    Measurable fun ω => (w ω).mean q (z ω) := by
  have e : (fun ω => (w ω).mean q (z ω)) = fun ω => N78_Kme.expl q (w ω) (fun i => (((w ω).atSide .left).getD i (0, 0)).1)
      (fun i => (((w ω).atSide .right).getD i (0, 0)).1) (z ω) := funext fun ω => N78_Kme.mean_eq q (w ω) (hH ω)
  rw [e]
  exact N78_Kme.meas_expl q hw (fun i => measurable_fst.comp ((N42_1WordReads.measurable_getD .left i).comp hw))
    (fun i => measurable_fst.comp ((N42_1WordReads.measurable_getD .right i).comp hw)) hz

end IGBlueprint.Lib.N78_Muc
