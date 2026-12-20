import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.RMkStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

/-- The stopped Brownian code is jointly measurable in path and clock. -/
theorem measurable_stopAngleCode_eval :
    Measurable (fun p : PCode × ℝ≥0 => stopAngleCode p.2 p.1) :=
  IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval fun s =>
    measurable_decodeAngle_eval.comp (measurable_fst.prodMk (measurable_snd.min measurable_const)))

theorem measurable_stopRadialCode_eval :
    Measurable (fun p : RadialCode × ℝ≥0 => stopRadialCode p.2 p.1) := by
  exact (measurable_stopAngleCode_eval.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    ((Measurable.of_eval fun i => measurable_stopAngleCode_eval.comp
      (((measurable_pi_apply i).comp (measurable_fst.snd.fst : Measurable (fun p : RadialCode × ℝ≥0 => p.1.2.1))).prodMk measurable_snd)).prodMk
      (Measurable.ite (measurableSet_le measurable_fst.snd.snd (measurable_coe_nnreal_ennreal.comp measurable_snd))
        measurable_fst.snd.snd measurable_const))

/-- The restarted Brownian code with its initial value subtracted. -/
def restAngleCode (t : ℝ≥0) (c : PCode) : PCode :=
  enc fun s => decodeAngle c (t+s)-decodeAngle c t

theorem measurable_restAngleCode_eval :
    Measurable (fun p : PCode × ℝ≥0 => restAngleCode p.2 p.1) :=
  IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval fun s =>
    (measurable_decodeAngle_eval.comp (measurable_fst.prodMk (measurable_snd.add_const s))).sub measurable_decodeAngle_eval)

/-- Both the shifted driver and every shifted lifted mark are jointly
continuous in their time variable and jointly measurable in the code
and shift. The original lifetime is translated exactly. -/
theorem measurable_restRadial_eval :
    Measurable (fun p : RadialCode × ℝ≥0 => (decodeRadial p.1).rest p.2) := by
  apply measurable_comap_iff.2
  have hcont (p : RadialCode × ℝ≥0) :
      Continuous ((decodeRadial p.1).rest p.2).W ∧
        ∀ i, Continuous (((decodeRadial p.1).rest p.2).V i) :=
    ⟨(continuous_decodeAngle p.1.1).comp (continuous_const.add continuous_id),
      fun i => (continuous_decodeAngle (p.1.2.1 i)).comp (continuous_const.add continuous_id)⟩
  have he (p : RadialCode × ℝ≥0) : decide (Continuous ((decodeRadial p.1).rest p.2).W ∧
      ∀ i, Continuous (((decodeRadial p.1).rest p.2).V i))=true := decide_eq_true (hcont p)
  change Measurable (fun p : RadialCode × ℝ≥0 =>
    (((decodeRadial p.1).rest p.2).W,((decodeRadial p.1).rest p.2).V,((decodeRadial p.1).rest p.2).life,
      decide (Continuous ((decodeRadial p.1).rest p.2).W ∧ ∀ i, Continuous (((decodeRadial p.1).rest p.2).V i))))
  simp only [he]
  exact (Measurable.of_eval fun s => measurable_decodeRadial_W.comp
    (measurable_fst.prodMk (measurable_snd.add_const s))).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun s => (measurable_decodeRadial_V i).comp
      (measurable_fst.prodMk (measurable_snd.add_const s))).prodMk
      ((measurable_fst.snd.snd.sub (measurable_coe_nnreal_ennreal.comp measurable_snd)).prodMk measurable_const))

/-- The fixed labelled word equipped with its current raw angles is
jointly measurable at arbitrary finite clocks. -/
theorem measurable_cutWord_eval (a : CircleWord) :
    Measurable (fun p : RadialCode × ℝ≥0 => (decodeRadial p.1).atCut a p.2) := by
  apply measurable_comap_iff.2
  have hl : Measurable (fun p : RadialCode × ℝ≥0 =>
      List.ofFn fun i : a.Idx => ((decodeRadial p.1).V i.val p.2,a.ρ i,a.turns i)) := by
    apply measurable_comap_iff.2
    apply Measurable.of_eval
    intro n
    change Measurable (fun p : RadialCode × ℝ≥0 =>
      (List.ofFn fun i : a.Idx => ((decodeRadial p.1).V i.val p.2,a.ρ i,a.turns i))[n]?)
    by_cases h : n < a.data.length
    · simp only [List.getElem?_ofFn,h,dif_pos]
      exact IGBlueprint.Lib.RMk.measurable_some' ((measurable_decodeRadial_V n).prodMk measurable_const)
    · simp only [List.getElem?_ofFn,h,dif_neg]
      exact measurable_const
  exact measurable_decodeRadial_W.prodMk hl

/-- The frozen history tuple and current cut word both have a jointly
measurable reading on continuous codes. -/
theorem measurable_record_eval (a : CircleWord) :
    Measurable (fun p : RadialCode × ℝ≥0 => (decodeRadial p.1).record a p.2) := by
  have hP : Measurable (fun p : RadialCode × ℝ≥0 => (decodeRadial p.1).past p.2) := by
    have he : (fun p : RadialCode × ℝ≥0 => (decodeRadial p.1).past p.2)=fun p =>
        ((decodeRadial (stopRadialCode p.2 p.1)).W,(decodeRadial (stopRadialCode p.2 p.1)).V,
          (decodeRadial (stopRadialCode p.2 p.1)).life) := funext fun p => past_of_stopRadialCode p.1 p.2
    rw [he]
    exact ((measurable_decodeAngle.comp measurable_fst).prodMk
      ((Measurable.of_eval fun i => measurable_decodeAngle.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
        measurable_snd.snd)).comp measurable_stopRadialCode_eval
  exact measurable_snd.prodMk (hP.prodMk (measurable_cutWord_eval a))

end IGBlueprint.Lib.N21_1Pair
