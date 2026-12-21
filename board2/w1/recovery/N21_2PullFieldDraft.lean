import IGBlueprint.Lib.N21_2LogRead
import IGBlueprint.Lib.N4_6FieldRandom

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]

/-- Pull back the actual absolute disk field to a fixed physical
window in every surviving exterior of the measurable generated family. -/
theorem measurable_exterior_pull {e : Ω→PlaneRay} (he : Measurable e) (hg : ∀ ω,(e ω).generated)
    (p : Seed) (s : ℝ) (V : Window) (hV : ∀ ω,points V⊆(e ω).exterior s) :
    Measurable (fun x : Ω × DiskField=>pullAdd V ((e x.1).jCoord s) ((e x.1).chartTerm p s) x.2) := by
  have hf (ω : Ω) := ((hg ω s).2.2.2 s le_rfl).2.1.1
  obtain ⟨I,hIm,hI,hIset⟩ := exists_measurable_recipInverse he hg s
  have hJ (ω : Ω) (z : ℂ) (hz : z∈points V) : (I (ω,z⁻¹):ℂ)=(e ω).jCoord s z := by
    have hz' := hV ω hz
    have hw := jCoord_mem (hf ω) hz'
    have heq := recipChart_eq (hf ω) hw
    rw [chart_jCoord (hf ω) hz'] at heq
    have hh := hI ω ⟨(e ω).jCoord s z,hw.1⟩
    change I (ω,recipChart ((e ω).inv s) ((e ω).jCoord s z))=⟨_,hw.1⟩ at hh
    rw [heq] at hh
    exact congrArg Subtype.val hh
  let G (ω : Ω) (w : ℂ) := if w∈(puncDisc:Set ℂ) then (recipChart ((e ω).inv s) w)⁻¹ else 0
  have hGm (w : ℂ) : Measurable (fun ω=>G ω w) := by
    by_cases hw : w∈(puncDisc:Set ℂ)
    · simp only [G,hw,if_true]
      exact (measurable_recipChart_of_generated he hg s hw.1).inv
    · simp only [G,hw,if_false]
      exact measurable_const
  have hG_eq (ω : Ω) {w : ℂ} (hw : w∈(puncDisc:Set ℂ)) :
      G ω w=chart ((e ω).inv s) w := by
    change (if w∈(puncDisc:Set ℂ) then (recipChart ((e ω).inv s) w)⁻¹ else 0)=_
    rw [if_pos hw,recipChart_eq (hf ω) hw,inv_inv]
  let B (ω : Ω) (z : ℂ) : ℝ :=
    p.a*(extQ (e ω) s (I (ω,z⁻¹))).im-p.σ*(extL (e ω) s (I (ω,z⁻¹))).im+
      p.b*(extQ (e ω) s (I (ω,z⁻¹))).re+p.b*s-π*p.σ
  have hQm : Measurable (fun x : Ω × D=>extQ (e x.1) s x.2) := by
    letI : LocallyCompactSpace D := isOpen_ball.locallyCompactSpace
    let f (ω : Ω) : C(D,ℂ) := ⟨fun w=>extQ (e ω) s w,continuousOn_iff_continuous_restrict.1
      (differentiableOn_extDisc (hf ω) (extLog_Q_spec (hf ω)).1 (extLog_Q_spec (hf ω)).2.1).continuousOn⟩
    have hm : Measurable f := ContinuousMap.measurable_iff_eval.2 fun w=>measurable_extQ_of_generated he hg s w.2
    exact continuous_eval.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hLm : Measurable (fun x : Ω × D=>extL (e x.1) s x.2) := by
    letI : LocallyCompactSpace D := isOpen_ball.locallyCompactSpace
    let f (ω : Ω) : C(D,ℂ) := ⟨fun w=>extL (e ω) s w,continuousOn_iff_continuous_restrict.1
      (differentiableOn_extDisc (hf ω) (extLog_L_spec (hf ω)).1 (extLog_L_spec (hf ω)).2.1).continuousOn⟩
    have hm : Measurable f := ContinuousMap.measurable_iff_eval.2 fun w=>measurable_extL_of_generated he hg s w.2
    exact continuous_eval.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hBm : Measurable (fun x : Ω × ℂ=>B x.1 x.2) := by
    have hj : Measurable (fun x : Ω × ℂ=>(x.1,I (x.1,x.2⁻¹))) :=
      measurable_fst.prodMk (hIm.comp (measurable_fst.prodMk measurable_snd.inv))
    have hQ := hQm.comp hj
    have hL := hLm.comp hj
    exact ((((Complex.measurable_im.comp hQ).const_mul p.a).sub ((Complex.measurable_im.comp hL).const_mul p.σ)).add
      ((Complex.measurable_re.comp hQ).const_mul p.b)).add_const _ |>.sub_const _
  have hBeq (ω : Ω) : EqOn (B ω) ((e ω).chartTerm p s) (points V) := by
    intro z hz
    have hw := jCoord_mem (hf ω) (hV ω hz)
    simp only [B,hJ ω z hz,extQ,extL,extDisc_of_ne _ hw.2,chart_jCoord (hf ω) (hV ω hz),PlaneRay.chartTerm]
  have hBc (ω : Ω) : ContinuousOn (B ω) (points V) := by
    apply ContinuousOn.congr _ (hBeq ω)
    have hQ := ((extLog_Q_spec (hf ω)).1.continuousOn).mono (hV ω)
    have hL := ((extLog_L_spec (hf ω)).1.continuousOn).mono (hV ω)
    unfold PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  have hm (ω : Ω) : MapsTo ((e ω).jCoord s) (points V) (points dWin) := by
    intro z hz
    have h := jCoord_mem (hf ω) (hV ω hz)
    change _∈interior (ball (0:ℂ) 1)
    rw [isOpen_ball.interior_eq]
    exact h.1
  have hi (ω : Ω) : InjOn ((e ω).jCoord s) (points V) := by
    intro x hx y hy hh
    rw [← chart_jCoord (hf ω) (hV ω hx),← chart_jCoord (hf ω) (hV ω hy),hh]
  have hd (ω : Ω) : DifferentiableOn ℂ ((e ω).jCoord s) (points V) :=
    (differentiableOn_jCoord (hf ω)).mono (hV ω)
  have hleft (ω : Ω) (z : ℂ) (hz : z∈points V) :
      G ω ((e ω).jCoord s z)=z := by
    rw [hG_eq ω (jCoord_mem (hf ω) (hV ω hz)),chart_jCoord (hf ω) (hV ω hz)]
  have hdom (w : ℂ) : MeasurableSet {ω | w∈(e ω).jCoord s '' points V} := by
    by_cases hw : w∈(puncDisc:Set ℂ)
    · have hE : {ω | w∈(e ω).jCoord s '' points V}={ω | G ω w∈points V} := by
        ext ω
        constructor
        · rintro ⟨z,hz,rfl⟩
          change G ω ((e ω).jCoord s z)∈points V
          rwa [hleft ω z hz]
        · intro h
          exact ⟨G ω w,h,by rw [hG_eq ω hw,jCoord_chart (hf ω) hw]⟩
      rw [hE]
      exact hGm w V.isOpen.measurableSet
    · have hE : {ω | w∈(e ω).jCoord s '' points V}=∅ := by
        ext ω
        simp only [mem_empty_iff_false,iff_false]
        rintro ⟨z,hz,rfl⟩
        exact hw (jCoord_mem (hf ω) (hV ω hz))
      rw [hE]
      exact MeasurableSet.empty
  have hM := N4_6FieldRandom.measurable_pullAdd_family hd hi hm hBc hleft hdom hGm hBm
  have hEq : (fun x : Ω × DiskField=>pullAdd V ((e x.1).jCoord s) ((e x.1).chartTerm p s) x.2) =
      fun x=>pullAdd V ((e x.1).jCoord s) (B x.1) x.2 := by
    funext x
    have hInt (φ : Test V) : (∫ z,B x.1 z*φ z)=∫ z,(e x.1).chartTerm p s z*φ z := by
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by
        change B x.1 z*φ z=(e x.1).chartTerm p s z*φ z
        by_cases hz : z∈points V
        · rw [hBeq x.1 hz]
        · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (φ.tsupport_subset h)),mul_zero,mul_zero]
    unfold pullAdd
    congr 1
    funext k
    apply propext
    simp only [PullAdd,hInt]
  rw [hEq]
  exact hM

end IGBlueprint.Lib.N21_2
