import IGBlueprint.Lib.N42_1FieldUpdate
import IGBlueprint.Lib.N42_1ActiveDomain
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_1CorrA
import InteractingSLE.Foundations.Complex.DerivLog

/-! Every genuine finite local read is an affine conformal pullback.
The additive term is harmonic for the canonical Loewner logarithm and
remains harmonic under actual composition. -/

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory QuantumZipper InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ChartAffine

open N4_6FieldCompose N42_1ActiveDomain

/-- Canonical derivative correction, on the full live normalized
half-plane, including the finite time zero. -/
theorem flow_affine {a : Stage} (hW : Continuous a.W) (h0 : a.W 0=0)
    (k : ℝ) (T : ℝ≥0) :
    DifferentiableOn ℂ (a.unzip T) H ∧ InjOn (a.unzip T) H ∧ MapsTo (a.unzip T) H H ∧
      Harmonic H (fun z=>chi k*N37_3.logTerm a.toDrive.realDriver T z) := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hd := RS.differentiableOn_fwdMapInv hWc hW0 T.coe_nonneg
  have hinv : LeftInvOn (fwdMap W T) (fwdMapInv W T) H := fun z hz=>RS.fwdMap_fwdMapInv hWc hW0 T.coe_nonneg hz
  have hL := isDerivLog_fwdMap hWc T.coe_nonneg
  have hm : MapsTo (fwdMapInv W T) H (H\fwdHull W T) := fun z hz=>RS.fwdMapInv_mem_compl_fwdHull hWc hW0 T.coe_nonneg hz
  have hh : DifferentiableOn ℂ (logDerivFwd W T ∘ fwdMapInv W T) H := hL.1.comp hd hm
  refine ⟨hd,hinv.injOn,fun z hz=>(hm hz).1,?_⟩
  intro z hz
  simpa only [smul_eq_mul] using ((hh.analyticAt (isOpen_H.mem_nhds hz)).harmonicAt_im.const_smul (c:=chi k))

/-- Affine harmonic pullbacks compose along the same physical chart.
The previous correction is evaluated at the new inverse coordinate. -/
theorem compose_harmonic {f : ℂ→ℂ} {α β : ℂ→ℝ} (hf : DifferentiableOn ℂ f H)
    (hm : MapsTo f H H) (hα : Harmonic H α) (hβ : Harmonic H β) :
    Harmonic H (fun z=>α (f z)+β z) := by
  intro z hz
  exact (QuantumZipper.Thm18Asm.LWFar.pocket_harmonicAt_comp
    (hf.analyticAt (isOpen_H.mem_nhds hz)) (hα _ (hm hz))).add (hβ z hz)

/-- An added angle is the same affine correction with a constant added. -/
theorem shift_pullAdd {f : ℂ→ℂ} {α : ℂ→ℝ} (hf : DifferentiableOn ℂ f H)
    (hi : InjOn f H) (hm : MapsTo f H H) (ha : ContinuousOn α H) (d : ℝ) (g : HField) :
    shift (pullAdd hWin f α g) d=pullAdd hWin f (fun z=>α z+d) g := by
  obtain ⟨P,hPs,hP,hPi,hPj⟩ := pullAdd_rule (U:=hWin) (V:=hWin) hf hi hm ha
  obtain ⟨Q,hQs,hQ,hQi,hQj⟩ := pullAdd_rule (U:=hWin) (V:=hWin) hf hi hm (ha.add continuousOn_const : ContinuousOn (fun z=>α z+d) H)
  have hPQ (φ : HTest) : P φ=Q φ := by
    ext z
    by_cases hz : z∈f '' H
    · obtain ⟨w,hw,rfl⟩ := hz
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 (CA.deriv_ne_zero_of_injOn isOpen_H hf hi hw)))
        ((hPj φ w hw).trans (hQj φ w hw).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hPs φ h)),image_eq_zero_of_notMem_tsupport (fun h=>hz (hQs φ h))]
  apply N25_2.fld_ext
  intro φ
  rw [N21_2.shift_apply_window,hP,hQ,hPQ]
  unfold mass
  have hI : Integrable (fun z=>α z*φ z) := integrable_mul_test ha φ
  have hId : Integrable (fun z=>d*φ z) := integrable_mul_test continuousOn_const φ
  simp_rw [add_mul]
  rw [integral_add hI hId,integral_const_mul]
  ring

end IGBlueprint.Lib.N42_1ChartAffine

#print axioms IGBlueprint.Lib.N42_1ChartAffine.flow_affine
#print axioms IGBlueprint.Lib.N42_1ChartAffine.compose_harmonic
#print axioms IGBlueprint.Lib.N42_1ChartAffine.shift_pullAdd
