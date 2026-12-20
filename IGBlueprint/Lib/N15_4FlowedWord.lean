import IGBlueprint.Lib.N4_6ForwardMarks
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N5_2PocketField
import InteractingSLE.Spec.Supplement.Q3KernelWord

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE N5_2 N15_1M N4_6ForwardMarks
open QuantumZipper (H fwdMapInv fwdHull)
open InteractingSLE.Exist.StagedLaw

/-- At every untouched real bank point, the actual restarted word of the
stopped stage has the initial word's height at the inverse image, away
from the finite force marks on the two charts. -/
theorem flowed_word_read {a : Stage} {w : Word} {k : ℝ} {B : ℝ≥0→ℝ}
    (hw : w.ordered) (hW : Continuous a.W) (hW0 : a.W 0=0)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (a.toDrive.left w) (a.toDrive.right w) B a.life)
    {t : ℝ≥0} (ht : 0<t) (htL : (t:ℝ≥0∞)<a.life)
    {V : ℝ→ℝ} {γ : ℝ→ℂ} (hV : Continuous V) (hV0 : V 0=0) (hγ : IsLoewnerTrace V γ)
    (he : EqOn V a.toDrive.realDriver (Icc 0 (t:ℝ))) :
    ∀ q : ℝ,q∉(a.reword w t).marks → extendFrom H (fwdMapInv V t) (q:ℂ)∉closure (fwdHull V t) →
      (extendFrom H (fwdMapInv V t) (q:ℂ)).re∉w.marks →
      (a.reword w t).heights k q=w.heights k (extendFrom H (fwdMapInv V t) (q:ℂ)).re := by
  let v := a.reword w t
  let S := (wordSteps k v).changes
  let S₀ := (wordSteps k w).changes
  have hW' : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hVt : V t=a.W t := by simpa [Drive.realDriver] using he ⟨t.coe_nonneg,le_rfl⟩
  obtain ⟨hR,hL⟩ := force_images_actual hW hp htL
  have eL (i : Fin w.left.length) : markPosL V t (w.xL i)=a.toDrive.left w i t-a.W t := by
    rw [Sec5.CrossCond.Gen.markPosL_eq_rightImg_of_nonpos hV hV0 t.coe_nonneg (hw.2.1 i),hVt,hL]
    rw [Sec7.Lemma71B.rightImg_congr hW'.neg t.coe_nonneg (fun r hr=>congrArg Neg.neg (he hr))]
  have eR (j : Fin w.right.length) : markPos V t (w.xR j)=a.toDrive.right w j t-a.W t := by
    rw [Sec5.CrossCond.Gen.markPos_eq_rightImg_of_nonneg hV hV0 t.coe_nonneg (hw.2.2.2 j),hVt,hR]
    rw [Sec7.Lemma71B.rightImg_congr hW' t.coe_nonneg he]
  have hSL (i : Fin w.left.length) : markPosL V t (w.xL i)∈S := by
    change markPosL V t (w.xL i)∈((wordSteps k v).changes:Set ℝ)
    rw [wordSteps_marks,eL]
    exact Or.inr (Or.inl ⟨Fin.cast length_left_rw.symm i,by simp only [v,xL_rw,Fin.cast_cast,Fin.cast_eq_self]⟩)
  have hSR (j : Fin w.right.length) : markPos V t (w.xR j)∈S := by
    change markPos V t (w.xR j)∈((wordSteps k v).changes:Set ℝ)
    rw [wordSteps_marks,eR]
    exact Or.inr (Or.inr ⟨Fin.cast length_right_rw.symm j,by simp only [v,xR_rw,Fin.cast_cast,Fin.cast_eq_self]⟩)
  have hS0L (i : Fin w.left.length) : w.xL i∈S₀ := by
    change w.xL i∈((wordSteps k w).changes:Set ℝ)
    rw [wordSteps_marks]; exact Or.inr (Or.inl ⟨i,rfl⟩)
  have h0S : (0:ℝ)∈S := by
    change (0:ℝ)∈((wordSteps k v).changes:Set ℝ)
    rw [wordSteps_marks]; exact Or.inl rfl
  have h := Supp8.Q3Kernel.isFlowedWord_forceBoundaryData_markPos hγ hV hV0 (show 0<(t:ℝ) from ht)
    k w.ρL w.ρR hw.2.1 hw.2.2.2 h0S hSL hSR hS0L
  have hdata : v.heights k=forceBoundaryData k w.ρL w.ρR
      (fun i=>markPosL V t (w.xL i)) (fun j=>markPos V t (w.xR j)) := by
    funext y
    simp_rw [eL,eR]
    exact InteractingSLE.Restart.RetAux79.forceBoundaryData_eq_of_cast length_left_rw length_right_rw
      (fun i=>ρL_rw i) (fun j=>ρR_rw j) (fun i=>xL_rw i) (fun j=>xR_rw j) y
  intro q hq hqK hq0
  have hqS : q∉S := by simpa only [S,←Finset.mem_coe,wordSteps_marks] using hq
  have hqS0 : (extendFrom H (fwdMapInv V t) (q:ℂ)).re∉S₀ := by
    simpa only [S₀,←Finset.mem_coe,wordSteps_marks] using hq0
  rw [hdata]
  exact h q hqS hqK hqS0

end IGBlueprint.Lib.N15_4
