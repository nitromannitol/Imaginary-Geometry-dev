import IGBlueprint.Lib.N3_2ActualBankCover
import InteractingSLE.Spec.Sec7.Lemma71MMeas
import InteractingSLE.Spec.Sec7.PocketUnionPtLaw

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LocalSets Coupling
open Sec7.PocketCoupling Sec7.PocketAdapt Sec7.PocketTraversal

/-- The actual relative active complement is a hitting-measurable
record of the retained physical history. The compact-avoidance
criterion is proved in the actual relative prefix filtration on
its initial event and then transported back to the whole space. -/
theorem relative_active_compl_measurable {Ω : Type*} {mΩ 𝓦 : MeasurableSpace Ω}
    {A : Set Ω} (hA : MeasurableSet[𝓦] A) {γ : Ω→ℝ→ℂ}
    (hγ : ∀ ω∈A,IsDrivenCurve (γ ω)) (hpre : ∀ q,locPrefixSigma 𝓦 A γ q≤mΩ)
    {c : Ω→Chart} (hc : ∀ ω,(c ω).IsConformal)
    (hCm : ∀ z r,MeasurableSet[𝓦] {ω|closedBall z r⊆(c ω).dom})
    (hF : ∀ z,Measurable[𝓦] ({ω|z∈(c ω).dom}.indicator fun ω=>(c ω).1 z))
    (q : ℝ≥0) :
    Measurable[locPrefixSigma 𝓦 A γ q,hittingSigma] (fun ω=>QuantumZipper.H\activeDom A γ c q ω) := by
  letI : MeasurableSpace Ω := mΩ
  let 𝓔 := MeasurableSpace.comap (Subtype.val : A→Ω) 𝓦
  let γ' : A→ℝ→ℂ := fun ω=>γ ω
  have hW : 𝓦≤mΩ := le_sup_left.trans (hpre 0)
  have h𝓔 : 𝓔≤(inferInstance : MeasurableSpace A) := MeasurableSpace.comap_mono hW
  have hm (r : ℝ≥0) (n : ℕ) (k : ℤ×ℤ) : MeasurableSet (prefixEvent γ' r n k) := by
    have hgen : MeasurableSet[locPrefixSigma 𝓦 A γ r] (A∩prefixEvent γ r n k) :=
      le_sup_right _ (MeasurableSpace.measurableSet_generateFrom ⟨r,le_rfl,n,k,rfl⟩)
    have h := (hpre r _ hgen).preimage measurable_subtype_coe
    convert h using 1
    ext ω; simp [prefixEvent,γ',ω.2]
  let 𝓕 := prefixFilt 𝓔 h𝓔 γ' hm
  have ha := adaptedBefore_segDriver_of_isDrivenCurve (fun ω : A=>hγ ω ω.2)
    (isPrefixAdapted_prefixFilt h𝓔 hm)
  have hCompact {Q : Set ℂ} (hQ : IsCompact Q) :
      MeasurableSet[locPrefixSigma 𝓦 A γ q] {ω|ω∈A ∧ (q:ℝ≥0∞)<capLife (γ ω) ∧
        Q⊆(c ω).2.1 '' (QuantumZipper.H\fwdHull (fun u : ℝ=>segDriver (γ ω) u.toNNReal) q)} := by
    have hsub := Sec7.Lemma71M.measurableSet_lt_subset_image ha
      (fun ω : A=>(hγ ω ω.2).segDriver_spec.2.1) q (show 𝓔≤𝓕 q from le_sup_left)
      (C:=fun ω : A=>(c ω).dom) (c:=fun ω : A=>c ω)
      (fun ω=>(c ω).dom.isOpen) (fun z r=>by exact (hCm z r).preimage (Measurable.of_comap_le le_rfl))
      (fun ω=>hc ω) (fun _=>rfl) (fun z=>by
        have h := (hF z).comp (Measurable.of_comap_le le_rfl : Measurable[𝓔,𝓦] (Subtype.val : A→Ω))
        exact h) hQ
    have hd : 𝓕 q=MeasurableSpace.comap (Subtype.val : A→Ω) (locPrefixSigma 𝓦 A γ q) :=
      (comap_locPrefixSigma 𝓦 A γ q).symm
    rw [hd] at hsub
    letI : MeasurableSpace Ω := locPrefixSigma 𝓦 A γ q
    have hAm : MeasurableSet A := le_sup_left _ hA
    have hImg := hAm.subtype_image hsub
    convert hImg using 1
    ext ω;constructor
    · rintro ⟨hAω,hl,hQω⟩
      exact ⟨⟨ω,hAω⟩,⟨hl,hQω⟩,rfl⟩
    · rintro ⟨ω',hω',rfl⟩
      exact ⟨ω'.2,hω'⟩
  apply Sec5.Aux61ULoc.measurable_hitting_of_avoid
  intro U hU hUH
  by_cases hEmpty : U=∅
  · simp [hEmpty]
  let live := {ω|ω∈A ∧ (q:ℝ≥0∞)<capLife (γ ω)}
  have hlive : MeasurableSet[locPrefixSigma 𝓦 A γ q] live := Sec7.PocketUnionPt.measurableSet_live A γ q
  have hEq : {ω|Disjoint (QuantumZipper.H\activeDom A γ c q ω) U}=
      live∩⋂ F ∈ {F : Finset (ℚ×ℚ×ℚ)|ballsK F⊆U},
        {ω|ω∈A ∧ (q:ℝ≥0∞)<capLife (γ ω) ∧ ballsK F⊆
          (c ω).2.1 '' (QuantumZipper.H\fwdHull (fun u : ℝ=>segDriver (γ ω) u.toNNReal) q)} := by
    ext ω
    constructor
    · intro hd
      have hsub : U⊆activeDom A γ c q ω := fun z hz=>by
        by_contra hn;exact Set.disjoint_left.1 hd ⟨hUH hz,hn⟩ hz
      have hl : ω∈live := by
        obtain ⟨z,hz⟩:=nonempty_iff_ne_empty.2 hEmpty
        exact ⟨(hsub hz).1,(hsub hz).2.1⟩
      refine ⟨hl,?_⟩
      simp only [mem_iInter,mem_setOf_eq]
      intro F hF'
      refine ⟨hl.1,hl.2,?_⟩
      rw [←activeDom_eq hl.1 hl.2]
      exact hF'.trans hsub
    · rintro ⟨hl,ha⟩
      apply Set.disjoint_left.2
      intro z hz hzU
      obtain ⟨F,hzF,hFU⟩:=exists_rationalBalls (isCompact_singleton (x:=z)) hU (singleton_subset_iff.2 hzU)
      have hF' := (mem_iInter.1 (mem_iInter.1 ha F) hFU).2.2
      have hzK := hF' (ballsU_subset_ballsK F (hzF (mem_singleton z)))
      exact hz.2 (by rw [activeDom_eq hl.1 hl.2];exact hzK)
  rw [hEq]
  exact hlive.inter (MeasurableSet.biInter (Set.to_countable _) fun F _=>hCompact (isCompact_ballsK F))

end IGBlueprint.Lib.N3_2
