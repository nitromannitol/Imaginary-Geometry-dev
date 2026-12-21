import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N4_1Stage

/-! The closed stopped stage has a countable Borel code including the
actual trace. This also covers zero-length stopped stages whose record
keeps the original force labels. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1StageCode

open N2_3 InteractingSLE.Sec2.Assembly

/-- Driver, both families of forces, closed lifetime, and real and
imaginary trace coordinates. -/
abbrev Code := StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode

theorem standardBorelSpace_code : StandardBorelSpace Code := by
  letI := standardBorelSpace_stageCode
  letI : StandardBorelSpace InteractingSLE.Sec2.Assembly.PCode := StandardBorelSpace.pi_countable
  infer_instance

def encode (a : Stage) : Code := (code a,enc (Complex.re ∘ a.η),enc (Complex.im ∘ a.η))

theorem measurable_encode : Measurable encode :=
  measurable_code.prodMk ((measurable_enc_comp fun t => Complex.continuous_re.measurable.comp
    (PathMeasurable.measurable_eta_at t)).prodMk (measurable_enc_comp fun t =>
      Complex.continuous_im.measurable.comp (PathMeasurable.measurable_eta_at t)))

/-- A total decoder, continuous on every code in all the time coordinates. -/
def decode (c : Code) : Stage := ⟨decodeDrive c.1,fun t => (regC c.2.1 t:ℂ)+(regC c.2.2 t:ℂ)*Complex.I⟩

theorem continuous_decode (c : Code) : Continuous (decode c).W ∧
    (∀ s i, Continuous ((decode c).V s i)) ∧ Continuous (decode c).η := by
  refine ⟨continuous_regC _,fun s i => continuous_regC _,?_⟩
  exact (Complex.continuous_ofReal.comp (continuous_regC _)).add
    ((Complex.continuous_ofReal.comp (continuous_regC _)).mul continuous_const)

theorem measurable_decode : Measurable decode := by
  have hm : Measurable fun c : Code => (decode c).η := by
    refine measurable_pi_iff.2 fun t => ?_
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_pi_apply t).comp (measurable_regC.comp measurable_snd.fst))).add
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply t).comp (measurable_regC.comp measurable_snd.snd))).mul_const _)
  have he : (fun c : Code => decide (Continuous (decode c).η)) = fun _ => true := by
    funext c
    exact decide_eq_true (continuous_decode c).2.2
  have hfl : Measurable fun c : Code => decide (Continuous (decode c).η) := by rw [he]; exact measurable_const
  apply StageLaw.measurable_of_comap
  exact (measurable_decodeDrive.comp measurable_fst).prodMk (hm.prodMk hfl)

/-- The code retains the actual complete stage on every continuous
sample, with no need for a positive lifetime or generated-path predicate. -/
theorem decode_encode {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (hη : Continuous a.η) : decode (encode a) = a := by
  have hD := decodeDrive_code ⟨hW,hV⟩
  have het : (decode (encode a)).η = a.η := by
    funext t
    change (regC (enc (Complex.re ∘ a.η)) t:ℂ)+(regC (enc (Complex.im ∘ a.η)) t:ℂ)*Complex.I = a.η t
    rw [regC_enc (Complex.continuous_re.comp hη),regC_enc (Complex.continuous_im.comp hη)]
    exact Complex.re_add_im _
  exact N2_3.stage_ext hD het

end IGBlueprint.Lib.N42_1StageCode

#print axioms IGBlueprint.Lib.N42_1StageCode.measurable_encode
#print axioms IGBlueprint.Lib.N42_1StageCode.measurable_decode
#print axioms IGBlueprint.Lib.N42_1StageCode.decode_encode
