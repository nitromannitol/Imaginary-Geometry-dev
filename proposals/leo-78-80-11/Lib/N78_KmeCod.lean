import IGBlueprint.Lib.N78_KmvUnq
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N79_1Standard

/-!
# Node 78.1, `FlowMeasStmt`: a standard Borel code of stages with their trace

`Cod` carries the code of the drive (`N2_3Code`) and the dyadic codes of the two coordinates of the trace, so that `dcd` returns every
stage with continuous paths, with no condition on its trace.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Kme

open IGBlueprint IGBlueprint.Lib.N2_3 InteractingSLE.Sec2.Assembly

abbrev Cod : Type := StageCode × (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ)

theorem standard_cod : StandardBorelSpace Cod := by
  have := standardBorelSpace_stageCode
  have : StandardBorelSpace (ℕ → ℕ → ℝ) := StandardBorelSpace.pi_countable
  infer_instance

/-- The trace of a code. -/
def trc (c : Cod) (t : ℝ≥0) : ℂ := (regC c.2.1 t : ℂ) + (regC c.2.2 t : ℂ) * Complex.I

/-- The stage of a code. -/
def dcd (c : Cod) : Stage := { toDrive := decodeDrive c.1, η := trc c }

/-- The code of a stage. -/
def cod (a : Stage) : Cod := (code a, enc (fun t => (a.η t).re), enc fun t => (a.η t).im)

theorem cont_W (c : Cod) : Continuous (dcd c).W := continuous_regC _
theorem cont_V (c : Cod) (s : Side) (i : ℕ) : Continuous ((dcd c).V s i) := continuous_regC _
theorem cont_eta (c : Cod) : Continuous (dcd c).η :=
  (Complex.continuous_ofReal.comp (continuous_regC _)).add ((Complex.continuous_ofReal.comp (continuous_regC _)).mul continuous_const)

theorem meas_W (t : ℝ≥0) : Measurable fun c : Cod => (dcd c).W t :=
  (measurable_pi_apply t).comp (measurable_decodeDrive_W.comp measurable_fst)
theorem meas_V (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable fun c : Cod => (dcd c).V s i t :=
  (measurable_pi_apply t).comp (measurable_regC.comp ((measurable_sideC s i).comp measurable_fst))
theorem meas_life : Measurable fun c : Cod => (dcd c).life := measurable_fst.comp measurable_fst

theorem meas_trc : Measurable trc := by
  refine measurable_pi_iff.2 fun t => ?_
  have h1 : Measurable fun c : Cod => regC c.2.1 t := (measurable_pi_apply t).comp (measurable_regC.comp (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun c : Cod => regC c.2.2 t := (measurable_pi_apply t).comp (measurable_regC.comp (measurable_snd.comp measurable_snd))
  exact (Complex.measurable_ofReal.comp h1).add ((Complex.measurable_ofReal.comp h2).mul_const _)

theorem meas_eta (t : ℝ≥0) : Measurable fun c : Cod => (dcd c).η t := (measurable_pi_apply t).comp meas_trc

theorem meas_dcd : Measurable dcd := by
  have hfl : Measurable fun c : Cod => decide (Continuous (dcd c).η) := by
    have e : (fun c : Cod => decide (Continuous (dcd c).η)) = fun _ => true := funext fun c => decide_eq_true (cont_eta c)
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap ((measurable_decodeDrive.comp measurable_fst).prodMk (meas_trc.prodMk hfl))

theorem dcd_cod {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) (hη : Continuous a.η) : dcd (cod a) = a := by
  refine stage_ext (decodeDrive_code ⟨hW, hV⟩) ?_
  funext t
  show ((regC (enc fun t => (a.η t).re) t : ℝ) : ℂ) + ((regC (enc fun t => (a.η t).im) t : ℝ) : ℂ) * Complex.I = a.η t
  rw [regC_enc (f := fun t => (a.η t).re) (Complex.continuous_re.comp hη), regC_enc (f := fun t => (a.η t).im) (Complex.continuous_im.comp hη)]
  exact Complex.re_add_im _

theorem meas_cod_dcd : Measurable fun c : Cod => cod (dcd c) :=
  (measurable_code.comp meas_dcd).prodMk ((measurable_enc_comp fun t => Complex.measurable_re.comp (meas_eta t)).prodMk
    (measurable_enc_comp fun t => Complex.measurable_im.comp (meas_eta t)))

/-- Words are a standard Borel space. -/
theorem standard_word : StandardBorelSpace Word := by
  have h : Measurable fun w : Word => (w.left, w.right) := comap_measurable _
  refine N79_1Std.standard_of_equiv (β := Marks × Marks)
    { toFun := fun w => (w.left, w.right), invFun := fun p => ⟨p.1, p.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      measurable_toFun := h, measurable_invFun := ?_ }
  exact StageLaw.measurable_of_comap measurable_id

end IGBlueprint.Lib.N78_Kme
