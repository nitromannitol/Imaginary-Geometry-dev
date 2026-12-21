import InteractingSLE.Frozen.Spec.IsGeneratingTrace
import InteractingSLE.Foundations.Loewner.TraceClose

/-! At a finite positive continuation threshold or cap exit,
the continuous stopped trace fills the actual hull at the closed
horizon. This includes any pocket completed at the last contact. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem closed_generating_hull {T : ℝ≥0} (hT : 0<T) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (hw0 : w 0=0) {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace w T η) :
    fwdHull (fun t : ℝ => w t.toNNReal) T=fillH (η '' Icc 0 T) := by
  let W := fun r : ℝ => w r.toNNReal
  let γ := fun r : ℝ => η r.toNNReal
  have hηc : ContinuousOn η (Icc 0 T) := hη.2.1.mono (fun _ ht => ENNReal.coe_le_coe.2 ht.2)
  have hγc : ContinuousOn γ (Icc 0 (T:ℝ)) := hηc.comp continuous_real_toNNReal.continuousOn
    (fun t ht => ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩)
  have hIm (r : ℝ) (hr : 0≤r) : γ '' Icc 0 r=η '' Icc 0 r.toNNReal := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.toNNReal,⟨bot_le,Real.toNNReal_le_toNNReal hu.2⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(u:ℝ),⟨u.coe_nonneg,?_⟩,by simp [γ]⟩
      rw [← Real.coe_toNNReal _ hr]
      exact NNReal.coe_le_coe.2 hu.2
  have htrace : IsLoewnerTraceLT W T γ := by
    refine ⟨by simpa [γ] using hη.1,hγc.mono Ico_subset_Icc_self,?_⟩
    intro r hr hrT
    have hrT' : (r.toNNReal:ℝ≥0∞)<T :=
      ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe hr).2 hrT)
    have hfill := hη.2.2 r.toNNReal hrT'
    have hcompact := isCompact_Icc.image_of_continuousOn (hηc.mono (Icc_subset_Icc_right (ENNReal.coe_lt_coe.1 hrT').le))
    have heq := (fillH_eq_iff_isFilling_of_isClosed hcompact.isBounded hcompact.isClosed
      (fun z hz => hz.1)).1 hfill
    rw [hIm r hr]
    rw [Real.coe_toNNReal _ hr] at heq
    exact heq
  have heq := TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT htrace
    (hw.comp continuous_real_toNNReal) (by simpa [W] using hw0) (NNReal.coe_pos.2 hT) hγc
  rw [hIm T T.coe_nonneg,Real.toNNReal_coe] at heq
  exact heq

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.closed_generating_hull
