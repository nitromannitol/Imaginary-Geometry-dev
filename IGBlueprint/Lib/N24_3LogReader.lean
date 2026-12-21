import IGBlueprint.Lib.N21_2LogRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

set_option maxHeartbeats 1000000 in
/-- A jointly Borel logarithm reader from a complex exponential
record. It agrees with every continuous logarithm normalized at
zero on the disk, even when the record is only known to be valid
on a subset of the input parameter space. -/
theorem exists_normalized_log_reader {Ω : Type} [MeasurableSpace Ω]
    {F : (Prod Ω ℂ)→ℂ} (hF : Measurable F) :
    ∃ R : (Prod Ω ℂ)→ℂ,Measurable R ∧
      ∀ (ω : Ω) (L : ℂ→ℂ),ContinuousOn L D→L 0=0→
        (∀ z∈D,Complex.exp (L z)=F (ω,z))→∀ w∈D,R (ω,w)=L w := by
  let q := fun w : ℂ=>fun t : ℝ=>max 0 (min t 1) • w
  let P := fun b : (Prod Ω ℂ)=>fun t : ℝ=>
    F (b.1,q b.2 t)/(‖F (b.1,q b.2 t)‖:ℂ)
  have hq (w : ℂ) (hw : w∈D) (t : ℝ) : q w t∈D := by
    change max 0 (min t 1) • w∈ball (0:ℂ) 1
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le (by norm_num) (min_le_right _ _))).trans_lt
      (mem_ball_zero_iff.1 hw)
  have hPm : Measurable P := by
    apply Measurable.of_eval
    intro t
    have hqm : Measurable (fun b : (Prod Ω ℂ)=>q b.2 t) :=
      (continuous_const_smul (max 0 (min t 1)) :
        Continuous (fun z : ℂ=>max 0 (min t 1) • z)).measurable.comp measurable_snd
    have h : Measurable (fun b : (Prod Ω ℂ)=>F (b.1,q b.2 t)) := hF.comp (measurable_fst.prodMk hqm)
    exact h.div (Complex.continuous_ofReal.measurable.comp h.norm)
  let PP := fun b : (Prod Ω ℂ)=>fun t : ℝ=>(P b t,(0:ℂ))
  have hPP : Measurable PP := Measurable.of_eval fun t=>
    ((measurable_pi_apply t).comp hPm).prodMk measurable_const
  let R := fun b : (Prod Ω ℂ)=>(Real.log ‖F b‖:ℂ)+(liftInc (P b) 0 1:ℂ)*Complex.I
  have hIm : Measurable (fun b : (Prod Ω ℂ)=>liftInc (P b) 0 1) :=
    (measurable_liftInc 0 1).comp hPP
  have hRm : Measurable R :=
    (Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hF.norm)).add
      ((Complex.continuous_ofReal.measurable.comp hIm).mul_const _)
  refine ⟨R,hRm,?_⟩
  intro ω L hL hL0 he w hw
  have hqc : Continuous (q w) := (continuous_const.max (continuous_id.min continuous_const)).smul continuous_const
  have hPl : P (ω,w)=fun t=>cis (L (q w t)).im := by
    funext t
    change F (ω,q w t)/(‖F (ω,q w t)‖:ℂ)=_
    rw [←he _ (hq w hw t),Complex.norm_exp]
    unfold cis
    have hE : Complex.exp (L (q w t))=Complex.exp ((L (q w t)).re:ℂ)*
        Complex.exp ((L (q w t)).im*Complex.I) := by
      rw [←Complex.exp_add,Complex.re_add_im]
    rw [hE,←Complex.ofReal_exp]
    field_simp [Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne']
  have hV : Continuous (fun t=>(L (q w t)).im) :=
    Complex.continuous_im.comp (hL.comp_continuous hqc (hq w hw))
  have hinc : liftInc (P (ω,w)) 0 1=(L w).im := by
    rw [hPl,liftInc_eq hV 0 (by norm_num : 0≤(1:ℝ))]
    simp [q,hL0]
  dsimp only [R]
  rw [hinc,←he w hw,Complex.norm_exp,Real.log_exp,Complex.re_add_im]

end IGBlueprint.Lib.N24_3
