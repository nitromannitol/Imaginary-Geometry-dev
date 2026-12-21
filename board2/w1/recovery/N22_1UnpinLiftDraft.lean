import IGBlueprint.Lib.N21_2Anchor
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- Counting all period translates of a section gives the same absolute
intensity as counting the translates of any other measurable lift. -/
theorem sum_lift_translates {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {r : ℝ} (hr : 0<r) {φ : Test U} (hφ : mass φ=1)
    {F : Ω→Fld U} (hF : Measurable F) :
    Measure.sum (fun n : ℤ=>(P.map (reduceField r ∘ F)).map
      (fun h=>shift (anchorLift hr hφ h) ((n:ℝ)*r))) =
      Measure.sum (fun n : ℤ=>P.map (fun x=>shift (F x) ((n:ℝ)*r))) := by
  have hm : Measurable (reduceField r ∘ F) := (show Measurable (reduceField (U:=U) r) from fun _ h=>h).comp hF
  have hL := measurable_anchorLift hr hφ
  have hs (n : ℤ) : Measurable (fun g : Fld U=>shift g ((n:ℝ)*r)) := by
    apply measurable_distOn_iff.2
    intro ψ
    simp only [shift_apply_window]
    exact (measurable_distOn_apply ψ).add_const _
  have hG (n : ℤ) : Measurable (fun x=>shift (anchorField r φ (F x)) ((n:ℝ)*r)) :=
    (hs n).comp ((measurable_anchorField r φ).comp hF)
  have hR (n : ℤ) : Measurable (fun x=>shift (F x) ((n:ℝ)*r)) := (hs n).comp hF
  ext S hS
  rw [Measure.sum_apply _ hS,Measure.sum_apply _ hS]
  have hLG (n : ℤ) : ((P.map (reduceField r ∘ F)).map (fun h=>shift (anchorLift hr hφ h) ((n:ℝ)*r))) S=
      P ((fun x=>shift (anchorField r φ (F x)) ((n:ℝ)*r)) ⁻¹' S) := by
    have hM : Measurable (fun h : ModField U r=>shift (anchorLift hr hφ h) ((n:ℝ)*r)) := (hs n).comp hL
    rw [Measure.map_map hM hm]
    exact Measure.map_apply (hG n) hS
  have hRG (n : ℤ) : (P.map (fun x=>shift (F x) ((n:ℝ)*r))) S=P ((fun x=>shift (F x) ((n:ℝ)*r)) ⁻¹' S) :=
    Measure.map_apply (hR n) hS
  simp only [hLG,hRG]
  have hInd {g : Ω→Fld U} (hg : Measurable g) :
      P (g ⁻¹' S)=∫⁻ x,(g ⁻¹' S).indicator (fun _=>1) x∂P := by
    rw [lintegral_indicator (hg hS),lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  simp_rw [show ∀ n : ℤ,P ((fun x=>shift (anchorField r φ (F x)) ((n:ℝ)*r)) ⁻¹' S)=∫⁻ x,((fun x=>shift (anchorField r φ (F x)) ((n:ℝ)*r)) ⁻¹' S).indicator (fun _=>1) x∂P from fun n=>hInd (hG n),
    show ∀ n : ℤ,P ((fun x=>shift (F x) ((n:ℝ)*r)) ⁻¹' S)=∫⁻ x,((fun x=>shift (F x) ((n:ℝ)*r)) ⁻¹' S).indicator (fun _=>1) x∂P from fun n=>hInd (hR n)]
  rw [←lintegral_tsum (fun n=>(measurable_const.indicator (hG n hS)).aemeasurable),
    ←lintegral_tsum (fun n=>(measurable_const.indicator (hR n hS)).aemeasurable)]
  apply lintegral_congr
  intro x
  let k : ℤ := -⌊F x φ/r⌋
  have he (n : ℤ) : shift (anchorField r φ (F x)) ((n:ℝ)*r)=shift (F x) (((k+n:ℤ):ℝ)*r) := by
    change shift (shift (F x) ((k:ℝ)*r)) ((n:ℝ)*r)=_
    rw [shift_shift_window]
    push_cast
    ring_nf
  have hp (n : ℤ) : ((fun x=>shift (anchorField r φ (F x)) ((n:ℝ)*r)) ⁻¹' S).indicator (fun _=> (1:ℝ≥0∞)) x=
      ((fun x=>shift (F x) (((k+n:ℤ):ℝ)*r)) ⁻¹' S).indicator (fun _=> (1:ℝ≥0∞)) x := by
    by_cases h : shift (F x) (((k+n:ℤ):ℝ)*r)∈S
    · rw [indicator_of_mem (by show shift (anchorField r φ (F x)) ((n:ℝ)*r)∈S; rwa [he]),indicator_of_mem (show x∈(fun x=>shift (F x) (((k+n:ℤ):ℝ)*r)) ⁻¹' S from h)]
    · rw [indicator_of_notMem (by show shift (anchorField r φ (F x)) ((n:ℝ)*r)∉S; rwa [he]),indicator_of_notMem (show x∉(fun x=>shift (F x) (((k+n:ℤ):ℝ)*r)) ⁻¹' S from h)]
  simp_rw [hp]
  exact (Equiv.addLeft k).tsum_eq (fun n : ℤ=>((fun x=>shift (F x) ((n:ℝ)*r)) ⁻¹' S).indicator (fun _=>(1:ℝ≥0∞)) x)

end IGBlueprint.Lib.N22_1
