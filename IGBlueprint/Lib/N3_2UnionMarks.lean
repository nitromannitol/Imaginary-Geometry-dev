import IGBlueprint.Lib.N3_2UnionLocal
import InteractingSLE.Spec.Restart.RetPlumbProofFilled
import InteractingSLE.Spec.Supplement.GW2RdLocCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Sec7 InteractingSLE.Restart
open InteractingSLE.Restart.RetAux79 InteractingSLE.Sec7.Lemma76F
open InteractingSLE.Supp9B InteractingSLE.LocalSets LQGMetric QuantumZipper

/-- Determination of the retained history by the actual centered field,
using the cap readers and the field-determined lifetime records. -/
theorem retSigma76_le_ae_field {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {D : Steps} (hD : D.valid)
    {f : Ω→HField} (hG : IsGFFWithBoundaryData P f D.value D.changes)
    {x₁ x₂ θ₁ θ₂ : ℝ} {L R : Ω→ℝ≥0→ℂ} {ζL ζR : Ω→ℝ≥0∞}
    (hL : IsFlowLine k D.value D.changes x₁ θ₁ P f L ζL)
    (hR : IsFlowLine k D.value D.changes x₂ θ₂ P f R ζR)
    (u₀ : ℂ→ℝ) (u r : ℝ≥0) :
    retSigma76 P L R ζL ζR u r ≤
      aeSigma (MeasurableSpace.comap (WholeField.centredField f u₀) inferInstance) P := by
  let m := capR u r
  obtain ⟨Lc,_,_,_,_,hLa,hLd,hLl⟩ := exists_capped_version AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL u₀ m
  obtain ⟨Rc,_,_,_,_,hRa,hRd,hRl⟩ := exists_capped_version AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hR u₀ m
  let ℋ := MeasurableSpace.comap (WholeField.centredField f u₀) inferInstance
  have hdet {β : Type} [MeasurableSpace β] {X : Ω→β}
      (h : ∃ F : HField→β,Measurable F ∧ X=ᵐ[P] F ∘ WholeField.centredField f u₀) :
      Measurable[aeSigma ℋ P] X := by
    obtain ⟨F,hFm,hF⟩ := h
    exact WholeField.measurable_aeSigma_of_ae_eq' (hFm.comp (comap_measurable _)) hF
  have hcapL (t : ℝ≥0) : Measurable[aeSigma ℋ P] (fun ω=>Lc ω t) := hdet (hLd t)
  have hcapR (t : ℝ≥0) : Measurable[aeSigma ℋ P] (fun ω=>Rc ω t) := hdet (hRd t)
  have hlifeL : Measurable[aeSigma ℋ P] (fun ω=>cutLife (ζL ω) m) := hdet hLl
  have hlifeR : Measurable[aeSigma ℋ P] (fun ω=>cutLife (ζR ω) m) := hdet hRl
  have hm := @measurable_cstHist Ω (aeSigma ℋ P) Lc Rc
    (fun ω=>cutLife (ζL ω) m) (fun ω=>cutLife (ζR ω) m) hcapL hcapR hlifeL hlifeR u r
  exact (retSigma76_le_aeSigma_cstHist (mΩ:=mΩ) hLa hRa).trans (StagedEntrance.aeSigma_le_aeSigma (mΩ:=mΩ) hm.comap_le)

/-- The stopped raw union of two continuous capped versions is measurable
in the retained histories themselves (only values before the two cutoffs
are needed). -/
theorem cstUnion_measurable_retSigma76 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {L R Lc Rc : Ω→ℝ≥0→ℂ} {ζL ζR : Ω→ℝ≥0∞} {u r : ℝ≥0}
    (hcL : ∀ ω,Continuous (Lc ω)) (hcR : ∀ ω,Continuous (Rc ω))
    (hmL : ∀ t,Measurable fun ω=>Lc ω t) (hmR : ∀ t,Measurable fun ω=>Rc ω t)
    (haL : ∀ᵐ ω ∂P,∀ t,Lc ω t=L ω (capTime (capR u r) (ζL ω) t))
    (haR : ∀ᵐ ω ∂P,∀ t,Rc ω t=R ω (capTime (capR u r) (ζR ω) t)) :
    Measurable[retSigma76 P L R ζL ζR u r,hittingSigma] (cstUnion Lc Rc u r) := by
  let Ls : Ω→ℝ≥0→ℂ := fun ω t=>Lc ω (min t u)
  let Rs : Ω→ℝ≥0→ℂ := fun ω t=>Rc ω (min t r)
  have he : cstUnion Lc Rc u r=cstUnion Ls Rs u r := by
    funext ω
    rw [cstUnion_eq,cstUnion_eq]
    congr 2
    · apply image_congr; intro t ht; exact congrArg (Lc ω) (min_eq_left ht.2).symm
    · apply image_congr; intro t ht; exact congrArg (Rc ω) (min_eq_left ht.2).symm
  rw [he]
  exact @measurable_cstUnion Ω (retSigma76 P L R ζL ζR u r) Ls Rs
    (fun ω=>(hcL ω).comp (continuous_id.min continuous_const))
    (fun ω=>(hcR ω).comp (continuous_id.min continuous_const))
    (fun t=>measurable_capped_left_retSigma76 (ηc:=Lc) hcL hmL haL (min_le_right t u))
    (fun t=>measurable_capped_right_retSigma76 (ηc:=Rc) hcR hmR haR (min_le_right t r)) u r

/-- The full holder and a prefix of the other path are history-avoidance
local with the entire holder history retained, by monotone closure of
finite marked stopping lines. -/
theorem actual_full_holder_union_marked {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {D : Steps} (hD : D.valid)
    {f : Ω→HField} (hG : IsGFFWithBoundaryData P f D.value D.changes)
    {x₁ x₂ θ₁ θ₂ : ℝ} {L R : Ω→ℝ≥0→ℂ} {ζL ζR : Ω→ℝ≥0∞}
    (hL : IsFlowLine k D.value D.changes x₁ θ₁ P f L ζL)
    (hR : IsFlowLine k D.value D.changes x₂ θ₂ P f R ζR)
    (hTop : ∀ᵐ ω ∂P,ζL ω=⊤ ∧ ζR ω=⊤)
    (hProper : ∀ᵐ ω ∂P,IsProperCurve (L ω) ∧ IsProperCurve (R ω))
    {u₀ : ℂ→ℝ} (hu₀ : IsBoundedHarmonicExtension D.value D.changes u₀) (r : ℝ≥0) :
    WholeField.IsHistoryAvoidanceLocal (⨆ n : ℕ,retSigma76 P L R ζL ζR n r)
      (fun ω=>(range (L ω) ∪ R ω '' Icc 0 r) ∩ H) (WholeField.centredField f u₀) P := by
  classical
  have hv (n : ℕ) := exists_cstUnion_local_retSigma76 AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL hR hu₀ n r
  choose Lc Rc hLc hRc hLcm hRcm hLa hRa hloc using hv
  let A : ℕ→Ω→Set ℂ := fun n=>cstUnion (Lc n) (Rc n) n r
  let ℳ : ℕ→MeasurableSpace Ω := fun n=>retSigma76 P L R ζL ζR n r
  have hAm (n : ℕ) : Measurable[ℳ n,hittingSigma] (A n) :=
    cstUnion_measurable_retSigma76 (hLc n) (hRc n) (hLcm n) (hRcm n) (hLa n) (hRa n)
  have hℳd (n : ℕ) := retSigma76_le_ae_field hk hD hG hL hR u₀ n r
  have hℳmono : Monotone ℳ := fun a b hab=>retSigma76_mono P L R ζL ζR (by exact_mod_cast hab) le_rfl
  have hAeq : ∀ᵐ ω ∂P,∀ n : ℕ,A n ω=(L ω '' Icc 0 n ∪ R ω '' Icc 0 r) ∩ H := by
    filter_upwards [hTop,ae_all_iff.2 hLa,ae_all_iff.2 hRa] with ω htop hl hr n
    rw [show A n ω=cstUnion (Lc n) (Rc n) n r ω from rfl,cstUnion_eq]
    congr 2
    · apply image_congr; intro t ht; rw [hl n t,capTime_of_le]
      rw [htop.1,top_inf_eq]
      exact_mod_cast ht.2.trans (lt_capR_left n r).le
    · apply image_congr; intro t ht; rw [hr n t,capTime_of_le]
      rw [htop.2,top_inf_eq]
      have hcap : r ≤ capR n r := by
        unfold capR
        calc
          r ≤ r+(n:ℝ≥0) := le_self_add
          _ = (n:ℝ≥0)+r := add_comm _ _
          _ ≤ (n:ℝ≥0)+r+1 := le_self_add
      exact_mod_cast ht.2.trans hcap
  have hAmono : ∀ᵐ ω ∂P,Monotone fun n=>A n ω := by
    filter_upwards [hAeq] with ω hω a b hab
    change A a ω⊆A b ω
    rw [hω a,hω b]
    exact inter_subset_inter_left _ (union_subset_union (image_mono (Icc_subset_Icc_right (show (a:ℝ≥0)≤b by exact_mod_cast hab))) Subset.rfl)
  have hfield := (isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hG hu₀).measurable
  have hbot : (⊥ : MeasurableSpace Ω)≤aeSigma (MeasurableSpace.comap (WholeField.centredField f u₀) inferInstance) P := bot_le
  have hempty : WholeField.IsHistoryAvoidanceLocal (⊥ : MeasurableSpace Ω) (fun _=>(∅ : Set ℂ)) (WholeField.centredField f u₀) P :=
    Theorem14.WalkLaw.isHistoryAvoidanceLocal_empty_of_trivial hfield (fun F hF=>MeasurableSpace.measurableSet_bot_iff.1 hF)
  have h := Theorem14.GW2Rd.isHistoryAvoidanceLocal_union_relClosure_iUnion hfield
    (show Measurable[⊥,hittingSigma] (fun _ : Ω=>(∅ : Set ℂ)) from measurable_const)
    hbot hempty hℳmono hAm hℳd hloc hAmono
  simp only [bot_sup_eq,empty_union] at h
  apply h.congr_set
  filter_upwards [hAeq,hProper] with ω hω hp
  have hu : (⋃ n : ℕ,A n ω)=(range (L ω) ∪ R ω '' Icc 0 r)∩H := by
    simp_rw [hω]
    ext z
    constructor
    · intro hz; obtain ⟨n,hn⟩ := mem_iUnion.1 hz
      exact ⟨hn.1.elim (fun h=>Or.inl (image_subset_range _ _ h)) Or.inr,hn.2⟩
    · rintro ⟨hz,hH⟩
      rcases hz with ⟨t,rfl⟩|hz
      · obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
        exact mem_iUnion.2 ⟨n,⟨Or.inl ⟨t,⟨zero_le,by exact_mod_cast hn⟩,rfl⟩,hH⟩⟩
      · exact mem_iUnion.2 ⟨0,⟨Or.inr hz,hH⟩⟩
  rw [hu]
  have hclosed : IsClosed (range (L ω) ∪ R ω '' Icc 0 r) :=
    (Theorem14.SB.Lf.isClosedEmbedding_of_isProperCurve hp.1).isClosed_range.union
      (isCompact_Icc.image hp.2.1).isClosed
  unfold relClosureH
  apply Subset.antisymm
  · intro z hz
    exact ⟨closure_minimal (fun _ h=>h.1.1 : ((range (L ω) ∪ R ω '' Icc 0 r)∩H)∩H ⊆ _) hclosed hz.2,hz.1⟩
  · intro z hz
    exact ⟨hz.2,subset_closure ⟨hz,hz.2⟩⟩

end IGBlueprint.Lib.N3_2
