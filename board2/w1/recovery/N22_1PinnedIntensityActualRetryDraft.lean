import IGBlueprint.Lib.N22_1UnpinnedLaw
import IGBlueprint.Lib.N22_1PinnedPlaneSplit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N25_2 LQGMetric

/-- Pinning by an arbitrary actual unit test preserves the whole-plane
mean-zero field law, and taking all independent real translates
restores the same absolute intensity. -/
theorem pinned_intensity_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) (α : PlaneTest) (hα : mass α=1) :
    let g := fun ω=>shift (h ω) (-h ω α)
    (∀ ω,g ω α=0) ∧ IsWholePlaneGFF g P ∧
      (P.prod volume).map (fun x=>shift (g x.1) x.2)=(P.prod volume).map (model 1 h) := by
  intro g
  have hg : Measurable g := by
    apply measurable_distOn_iff.2
    intro φ
    change Measurable (fun ω=>shift (h ω) (-h ω α) φ)
    simp_rw [shift_apply_window]
    exact ((measurable_distOn_apply φ).comp hh.measurable).add
      (((measurable_distOn_apply α).comp hh.measurable).neg.mul_const _)
  have hg0 (φ : TestC0) (ω : Ω) : g ω φ.1=h ω φ.1 := by
    change shift (h ω) (-h ω α) φ.1=_
    rw [shift_apply_window,show mass φ.1=0 from φ.2,mul_zero,add_zero]
  have hgG : IsWholePlaneGFF g P := by
    refine ⟨hg,?_,?_,?_⟩
    · rw [show (fun (φ : TestC0) ω=>g ω φ.1)=(fun φ ω=>h ω φ.1) from funext fun φ=>funext fun ω=>hg0 φ ω]
      exact hh.gaussian
    · intro φ
      simp_rw [hg0];exact hh.centered φ
    · intro φ ψ
      simp_rw [hg0];exact hh.covariance_eq φ ψ
  refine ⟨fun ω=>?_,hgG,?_⟩
  · change shift (h ω) (-h ω α) α=0
    rw [shift_apply_window,hα,mul_one,add_neg_cancel]
  · have he : (fun x : Ω×ℝ=>shift (g x.1) x.2)=model 1 g := by
      funext x
      apply field_ext
      intro φ
      simp only [shift_apply_window,model,GFFInv.addConst_apply,one_mul]
      change (g x.1) φ+x.2*(∫ z,φ z)=(g x.1) φ+(∫ z,φ z)*x.2
      ring
    rw [he,←unpinned_eq_model hgG one_pos hα,←unpinned_eq_model hh one_pos hα]

end IGBlueprint.Lib.N22_1
