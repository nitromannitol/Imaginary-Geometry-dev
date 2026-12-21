import IGBlueprint.Lib.N28_2MaximalLocalRead
import IGBlueprint.Lib.N28_2HelperSample
import IGBlueprint.Lib.N22_1ExteriorGivenCollar

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N25_2 N21_2 N20_0

/-- Recenter a shifted field which has been read on a physical
smaller window: this recovers its exact centered restriction. -/
theorem moveField_center_back {V O : Window} (hV : V≠⊤) (hO : O≠⊤) (hOV : O≤V)
    (z : ℂ) (c : ℝ) (h : Fld (around V z)) :
    moveField (around O z) z c (moveField O (-z) (-c) h)=restrictField (around O z) h := by
  have hWO : around O z≤around V z := by
    intro w hw
    have h := around_translate_back hO z hw
    have h' := (around_translate_bij hV z).2.mapsTo (hOV h)
    simpa only [add_sub_cancel_right] using h'
  have hF := around_translate_bij hV z
  have hG := around_translate_back hO z
  unfold moveField
  rw [show (fun w : ℂ=>w+ -z)=(fun w=>w-z) from funext fun _=>sub_eq_add_neg _ _,
    N4_6FieldCompose.pullAdd_comp (hF.1.mono hOV) (hF.2.injOn.mono hOV) (hF.2.mapsTo.mono_left hOV)
      continuousOn_const (differentiable_id.add_const z).differentiableOn
      (fun _ _ _ _ he=>add_right_cancel he) hG continuousOn_const]
  rw [show (fun w : ℂ=>w-z) ∘ (fun w=>w+z)=id from funext fun _=>add_sub_cancel_right _ _]
  simp only [neg_add_cancel]
  exact N21_2.pullAdd_id_restrict hWO h

/-- The inverse of the physical translation read is measurable on
all test evaluations, including its fixed angle adjustment. -/
theorem measurable_moveField_center {O : Window} (hO : O≠⊤) (z : ℂ) (c : ℝ) :
    Measurable (moveField (around O z) z c : Fld O→Fld (around O z)) := by
  obtain ⟨F,_,hF,_,_⟩ := N4_6FieldCompose.pullAdd_rule
    (differentiable_id.add_const z).differentiableOn
    (fun _ _ _ _ he=>add_right_cancel he) (around_translate_back hO z)
    (continuousOn_const (c:=c))
  apply LQGMetric.measurable_distOn_iff.2
  intro φ
  simp only [moveField,hF]
  exact (LQGMetric.measurable_distOn_apply _).add_const _

/-- The conditional compact-exit read for the full helper can be
expressed in the original physical field coordinates, with exactly
the prescribed constant angle adjustment. -/
theorem centered_retained_kernel_factor {V O : Window} {Y : Type*} [MeasurableSpace Y] (hV : V≠⊤) (hO : O≠⊤) (hOV : O≤V)
    (z : ℂ) (c : ℝ) {p : Seed} {m : ℂ→ℝ}
    (F : MaxPair (around V z)→Y)
    (K : Kernel (Fld (around O z)) Y) [IsMarkovKernel K]
    (hK : Given (maximal p (around V z) m) (fun x=>restrictDist (around O z) x.2)
      F K) :
    ∃ L : Kernel (Fld O) Y,∃ _ : IsMarkovKernel L,
      Given (maximal p (around V z) m) (fun x=>moveField O (-z) (-c) x.2)
        F L ∧ ∀ g : Fld (around V z), L (moveField O (-z) (-c) g)=K (restrictDist (around O z) g) := by
  have hPhys : Measurable (moveField O (-z) (-c) : Fld (around O z)→Fld O) := by
    rw [show (moveField O (-z) (-c) : Fld (around O z)→Fld O)=fun g=>
        SupercriticalConformalCovariance.ZBConformal.distPullback (around_translate_bij hO z)
          (g-regular (around O z) (fun _=>c)) from funext (moveField_translate_formula hO z c)]
    exact (SupercriticalConformalCovariance.ZBConformal.measurable_distPullback _).comp (measurable_sub_fld _)
  have hBack := measurable_moveField_center hO z c
  let L := K.comap (moveField (around O z) z c) hBack
  letI : IsMarkovKernel L := inferInstance
  have hInv (g : Fld (around O z)) : moveField (around O z) z c (moveField O (-z) (-c) g)=g := by
    simpa [N21_2.restrictField_self] using moveField_center_back hO hO le_rfl z c g
  have hFactor : (L : Fld O→Measure Y)∘moveField O (-z) (-c)=K := by
    funext g
    rw [Function.comp_apply,Kernel.comap_apply,hInv]
  have hGiven := given_factor_observation ((measurable_restrictDist (around O z)).comp measurable_snd)
    (moveField O (-z) (-c)) hPhys L.measurable (fun _=>inferInstance) (hFactor.symm ▸ hK)
  have hRead (g : Fld (around V z)) :
      moveField O (-z) (-c) (restrictDist (around O z) g)=moveField O (-z) (-c) g := by
    have hWO : around O z≤around V z := by
      intro w hw
      have h := (around_translate_bij hV z).2.mapsTo (hOV (around_translate_back hO z hw))
      simpa only [add_sub_cancel_right] using h
    rw [←restrictField_eq hWO,←N21_2.pullAdd_id_restrict hWO]
    unfold moveField
    rw [N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hWO continuousOn_const
      (differentiable_id.add_const (-z)).differentiableOn (fun _ _ _ _ he=>add_right_cancel he)
      (by simpa only [sub_eq_add_neg] using (around_translate_bij hO z).2.mapsTo) continuousOn_const]
    simp [Function.id_comp]

  refine ⟨L,inferInstance,RMk.given_congr hGiven (ae_of_all _ fun x=>hRead x.2) EventuallyEq.rfl,?_⟩
  intro g
  rw [←hRead g]
  exact congrFun hFactor (restrictDist (around O z) g)

/-- Retain the physical-coordinate observation without the factor identity. -/
theorem centered_retained_kernel_read {V O : Window} {Y : Type*} [MeasurableSpace Y]
    (hV : V≠⊤) (hO : O≠⊤) (hOV : O≤V) (z : ℂ) (c : ℝ)
    {p : Seed} {m : ℂ→ℝ} (F : MaxPair (around V z)→Y)
    (K : Kernel (Fld (around O z)) Y) [IsMarkovKernel K]
    (hK : Given (maximal p (around V z) m) (fun x=>restrictDist (around O z) x.2) F K) :
    ∃ L : Kernel (Fld O) Y,∃ _ : IsMarkovKernel L,
      Given (maximal p (around V z) m) (fun x=>moveField O (-z) (-c) x.2) F L := by
  obtain ⟨L,hL,hGiven,_⟩ := centered_retained_kernel_factor hV hO hOV z c F K hK
  exact ⟨L,hL,hGiven⟩

theorem centered_local_kernel_read {V O B : Window} (hV : V≠⊤) (hO : O≠⊤) (hOV : O≤V)
    (z : ℂ) (c : ℝ) {p : Seed} {m : ℂ→ℝ}
    (K : Kernel (Fld (around O z)) PlaneCode) [IsMarkovKernel K]
    (hK : Given (maximal p (around V z) m) (fun x=>restrictDist (around O z) x.2)
      (fun x=>encodePlane (Ray.stop (around V z) B x.1)) K) :
    ∃ L : Kernel (Fld O) PlaneCode,∃ _ : IsMarkovKernel L,
      Given (maximal p (around V z) m) (fun x=>moveField O (-z) (-c) x.2)
        (fun x=>encodePlane (Ray.stop (around V z) B x.1)) L := by
  exact centered_retained_kernel_read hV hO hOV z c (fun x=>encodePlane (Ray.stop (around V z) B x.1)) K hK

end IGBlueprint.Lib.N28_2
