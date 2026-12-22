import IGBlueprint.Lib.N21_2LogRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

private theorem measurable_liftInc_comp {β : Type} [MeasurableSpace β] {P : β→ℝ→ℂ}
    (hP : Measurable P) : Measurable (fun b=>liftInc (P b) 0 1) := by
  have hPP : Measurable (fun (b : β) (t : ℝ)=>(P b t,(0:ℂ))) :=
    Measurable.of_eval fun t=>((measurable_pi_apply t).comp hP).prodMk measurable_const
  have e : (fun b=>liftInc (P b) 0 1)=(fun y : ℝ→ℂ × ℂ=>liftInc (fun s=>(y s).1) 0 1)∘
      (fun (b : β) (t : ℝ)=>(P b t,(0:ℂ))) := by
    funext b
    simp only [Function.comp_apply]
  rw [e]
  exact (measurable_liftInc 0 1).comp hPP

private theorem log_record_eq {L G : ℂ→ℂ} (hL : ContinuousOn L D) (hL0 : L 0=0)
    (he : ∀ z∈D,Complex.exp (L z)=G z) {w : ℂ} (hw : w∈D) :
    (Real.log ‖G w‖:ℂ)+(liftInc (fun t : ℝ=>G (max 0 (min t 1) • w)/
      (‖G (max 0 (min t 1) • w)‖:ℂ)) 0 1:ℂ)*Complex.I=L w := by
  have hq (t : ℝ) : max 0 (min t 1) • w∈D := by
    change max 0 (min t 1) • w∈ball (0:ℂ) 1
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le (by norm_num) (min_le_right _ _))).trans_lt
      (mem_ball_zero_iff.1 hw)
  have hqc : Continuous (fun t : ℝ=>max 0 (min t 1) • w) :=
    (continuous_const.max (continuous_id.min continuous_const)).smul continuous_const
  have hPl : (fun t : ℝ=>G (max 0 (min t 1) • w)/(‖G (max 0 (min t 1) • w)‖:ℂ))=
      fun t=>cis (L (max 0 (min t 1) • w)).im := by
    funext t
    rw [←he _ (hq t),Complex.norm_exp]
    unfold cis
    have hE : Complex.exp (L (max 0 (min t 1) • w))=
        Complex.exp ((L (max 0 (min t 1) • w)).re:ℂ)*
        Complex.exp ((L (max 0 (min t 1) • w)).im*Complex.I) := by
      rw [←Complex.exp_add,Complex.re_add_im]
    rw [hE,←Complex.ofReal_exp]
    field_simp [Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne']
  have hV : Continuous (fun t : ℝ=>(L (max 0 (min t 1) • w)).im) :=
    Complex.continuous_im.comp (hL.comp_continuous hqc hq)
  have hinc : liftInc (fun t : ℝ=>cis (L (max 0 (min t 1) • w)).im) 0 1=(L w).im := by
    rw [liftInc_eq hV 0 (by norm_num : 0≤(1:ℝ))]
    simp [hL0]
  rw [hPl,hinc,←he w hw,Complex.norm_exp,Real.log_exp,Complex.re_add_im]

/-- A jointly Borel logarithm reader from a complex exponential
record. It agrees with every continuous logarithm normalized at
zero on the disk, even when the record is only known to be valid
on a subset of the input parameter space. -/
theorem exists_normalized_log_reader {Ω : Type} [MeasurableSpace Ω]
    {F : (Prod Ω ℂ)→ℂ} (hF : Measurable F) :
    ∃ R : (Prod Ω ℂ)→ℂ,Measurable R ∧
      ∀ (ω : Ω) (L : ℂ→ℂ),ContinuousOn L D→L 0=0→
        (∀ z∈D,Complex.exp (L z)=F (ω,z))→∀ w∈D,R (ω,w)=L w := by
  have hPm : Measurable (fun (b : Ω × ℂ) (t : ℝ)=>F (b.1,max 0 (min t 1) • b.2)/
      (‖F (b.1,max 0 (min t 1) • b.2)‖:ℂ)) := by
    refine measurable_pi_iff.2 fun t=>?_
    have hqm : Measurable (fun b : Ω × ℂ=>max 0 (min t 1) • b.2) :=
      measurable_snd.const_smul (max 0 (min t 1) : ℝ)
    have h : Measurable (fun b : Ω × ℂ=>F (b.1,max 0 (min t 1) • b.2)) :=
      hF.comp (measurable_fst.prodMk hqm)
    exact h.div (Complex.continuous_ofReal.measurable.comp h.norm)
  have hIm := measurable_liftInc_comp hPm
  refine ⟨_,(Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hF.norm)).add
      ((Complex.continuous_ofReal.measurable.comp hIm).mul_const Complex.I),?_⟩
  intro ω L hL hL0 he w hw
  exact log_record_eq (G:=fun z=>F (ω,z)) hL hL0 he hw

end IGBlueprint.Lib.N24_3
