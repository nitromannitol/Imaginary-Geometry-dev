import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N27_5GroundedBank

/-! Physical transport of an actual harmonic representative. A
literal pullback of the original grounded distribution represents
the composed harmonic function on its surviving physical window,
including the prescribed constant insertion. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology
open scoped Classical
open LQGMetric

namespace IGBlueprint.Lib.N27_5RepresentedPull

/-- On a surviving subwindow the exact physical pullback represents
the composed harmonic function with the same additive correction.
This uses actual restricted tests, hence only the already known
representative on the source survivor is needed. -/
theorem represents_pull_const {U V A B : Window} {F : ℂ→ℂ} {m : ℂ→ℝ} {M : Fld U}
    (hAV : A≤V) (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hMap : MapsTo F (points V) (points U)) (hB : MapsTo F (points A) (points B))
    (hm : Harmonic (points B) m) (hM : Represents M (points B) m) (c : ℝ) :
    Harmonic (points A) (fun z=>m (F z)+c) ∧
      Represents (pullAdd V F (fun _=>c) M) (points A) (fun z=>m (F z)+c) := by
  have hDA : DifferentiableOn ℂ F (points A) := hd.mono hAV
  have hH := harmonicOnNhd_comp_holo B.isOpen A.isOpen hm hDA hB
  have hG : Harmonic (points A) (fun z=>m (F z)+c) := by
    intro z hz
    exact (hH z hz).add (InnerProductSpace.harmonicAt_const c)
  refine ⟨hG,?_⟩
  intro φ hφ
  let ψ : Test A := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  have hψ : asTest V ψ=φ := by ext z;rw [asTest_apply_of_le hAV];rfl
  have hRestr := N21_2.restrictField_pullAdd hAV hd hi hMap (continuousOn_const : ContinuousOn (fun _ : ℂ=>c) (points V)) M
  have hEval := congrArg (fun h : Fld A=>h ψ) hRestr
  rw [N2_3R.restrictField_apply hAV,hψ] at hEval
  obtain ⟨P,hSupport,hRule,hInt,_⟩ := N4_6FieldCompose.pullAdd_rule hDA (hi.mono hAV)
    (hMap.mono_left hAV) (continuousOn_const : ContinuousOn (fun _ : ℂ=>c) (points A))
  have hPB : tsupport (P ψ : ℂ→ℝ)⊆points B := (hSupport ψ).trans (image_subset_iff.2 hB)
  have hI : Integrable (fun z=>m (F z)*ψ z) := N4_6FieldCompose.integrable_mul_test
    ((N22_1.continuousOn_of_harmonic hm).comp hDA.continuousOn hB) ψ
  have hIc : Integrable (fun z=>c*ψ z) := (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _
  rw [hEval,hRule,hM _ hPB,hInt]
  change (∫ z,m (F z)*ψ z)+(∫ z,c*ψ z)=∫ z,(m (F z)+c)*ψ z
  rw [←integral_add hI hIc]
  congr 1
  funext z
  ring

end IGBlueprint.Lib.N27_5RepresentedPull

#print axioms IGBlueprint.Lib.N27_5RepresentedPull.represents_pull_const
