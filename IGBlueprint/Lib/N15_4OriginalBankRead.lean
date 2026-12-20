import IGBlueprint.Lib.N15_4FlowedWord
import IGBlueprint.Lib.N5_2PocketBoundaryRead
import InteractingSLE.Spec.Exist.StagedLaw2State

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData
open QuantumZipper (H fwdMapInv fwdHull)

/-- A stopped chart's untouched left bank reads the original physical
boundary profile, with only a finite set of excluded positions. The
exception set includes the transported original jump candidates. -/
theorem original_bank_read {a : Stage} {k x : ℝ} (hk : 0<k) {D : Steps} (hD : D.valid)
    {B : ℝ≥0→ℝ} (hW : Continuous a.W) (hW0 : a.W 0=0)
    (hp : IsIntegratedSLEPath k (D.word k x 0).xL (D.word k x 0).xR (D.word k x 0).ρL (D.word k x 0).ρR a.W
      (a.toDrive.left (D.word k x 0)) (a.toDrive.right (D.word k x 0)) B a.life)
    {t : ℝ≥0} (ht : 0<t) (htL : (t:ℝ≥0∞)<a.life)
    {V : ℝ→ℝ} {γ : ℝ→ℂ} (hV : Continuous V) (hV0 : V 0=0) (hγ : IsLoewnerTrace V γ)
    (he : EqOn V a.toDrive.realDriver (Icc 0 (t:ℝ)))
    {U : Set ℝ} {f : ℝ→ℝ} (hfi : InjOn f U)
    (hF : ∀ q∈U,extendFrom H (fwdMapInv V t) (q:ℂ)=((f q-x:ℝ):ℂ))
    (hneg : ∀ q∈U,f q<x)
    (hclear : ∀ q∈U,((f q-x:ℝ):ℂ)∉closure (fwdHull V t)) :
    ∃ S : Set ℝ,S.Finite ∧ ∀ q∈U,q∉S →
      (wordSteps k (a.reword (D.word k x 0) t)).value q=D.value (f q) := by
  let w := D.word k x 0
  let v := a.reword w t
  let S := v.marks ∪ (U ∩ f ⁻¹' (D.changes:Set ℝ))
  have hfinite : (U ∩ f ⁻¹' (D.changes:Set ℝ)).Finite := by
    let F : U→ℝ := fun q=>f q
    have hi : Function.Injective F := fun q q' h=>Subtype.ext (hfi q.property q'.property h)
    have h := D.changes.finite_toSet.preimage (f := F) hi.injOn
    have h' := h.image (Subtype.val : U→ℝ)
    convert h' using 1
    ext q
    constructor
    · rintro ⟨hq,hqD⟩; exact ⟨⟨q,hq⟩,hqD,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩
  refine ⟨S,?_,?_⟩
  · exact (by simpa [wordSteps_marks] using (wordSteps k v).changes.finite_toSet : v.marks.Finite).union hfinite
  intro q hq hn
  have hqv : q∉v.marks := fun h=>hn (Or.inl h)
  have hfD : f q∉D.changes := fun h=>hn (Or.inr ⟨hq,h⟩)
  have hqneg : f q-x<0 := sub_neg.mpr (hneg q hq)
  have hm : f q-x∉w.marks := by
    intro h
    rw [marks_flowWord,sub_add_cancel] at h
    rcases h with he|he
    · exact hqneg.ne he
    · exact hfD (Finset.mem_filter.mp (show f q∈D.changes.filter _ from he)).1
  have h := flowed_word_read (word_ordered D k x 0) hW hW0 hp ht htL hV hV0 hγ he q hqv
    (by rw [hF q hq]; exact hclear q hq) (by rw [hF q hq,Complex.ofReal_re]; exact hm)
  rw [hF q hq,Complex.ofReal_re] at h
  change v.heights k q=D.value (f q)
  rw [h,word_height_left_limit hk hD x 0 hqneg hm,show x+(f q-x)=f q by ring,zero_mul,add_zero]
  exact Exist.StagedLaw.leftLim_eq_of_notMem hD hfD

end IGBlueprint.Lib.N15_4
