import IGBlueprint.Lib.N3_2ActualNoArc
import InteractingSLE.Spec.AuditFix.BoundaryContactInputs
import InteractingSLE.Spec.Sec7.Lemma76FAssembly
import InteractingSLE.Spec.Restart.FlowStopIdentCMIConvYClosure
import InteractingSLE.Spec.Supplement.SB4RTrTopo

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Sec7 InteractingSLE.Restart
open InteractingSLE.Supp9B InteractingSLE.LocalSets LQGMetric QuantumZipper

/-- The full physical holder and any deterministic available prefix of the
other actual flow line form a local set of the centered common field. The
holder is obtained as an increasing limit of capped ordinary prefixes. -/
theorem actual_full_holder_union_local {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {D : Steps} (hD : D.valid)
    {f : Ω→HField} (hG : IsGFFWithBoundaryData P f D.value D.changes)
    {x₁ x₂ θ₁ θ₂ : ℝ} {L R : Ω→ℝ≥0→ℂ} {ζL ζR : Ω→ℝ≥0∞}
    (hL : IsFlowLine k D.value D.changes x₁ θ₁ P f L ζL)
    (hR : IsFlowLine k D.value D.changes x₂ θ₂ P f R ζR)
    (hTop : ∀ᵐ ω ∂P,ζL ω=⊤ ∧ ζR ω=⊤)
    (hProper : ∀ᵐ ω ∂P,IsProperCurve (L ω) ∧ IsProperCurve (R ω))
    {u₀ : ℂ→ℝ} (hu₀ : IsBoundedHarmonicExtension D.value D.changes u₀) (r : ℝ≥0) :
    IsLocalSet (fun ω=>(range (L ω) ∪ R ω '' Icc 0 r) ∩ H)
      (WholeField.centredField f u₀) P := by
  classical
  let m : ℕ→ℝ≥0 := fun n=>max n r
  have hv (n : ℕ) := exists_capped_version AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL u₀ (m n)
  have hw (n : ℕ) := exists_capped_version AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hR u₀ (m n)
  choose Lc hLc hLcm hLc0 hLcf hLca hLcd hLcl using hv
  choose Rc hRc hRcm hRc0 hRcf hRca hRcd hRcl using hw
  let A : ℕ→Ω→Set ℂ := fun n=>Lemma76F.cstUnion (Lc n) (Rc n) n r
  have hAm (n : ℕ) : Measurable[_,hittingSigma] (A n) :=
    Lemma76F.measurable_cstUnion (hLc n) (hRc n) (hLcm n) (hRcm n) n r
  have hloc (n : ℕ) : IsLocalSet (A n) (WholeField.centredField f u₀) P :=
    Lemma76F.isLocalSet_cstUnion_of_isFlowLine AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL hR hu₀
      (m n) n r (hLca n) (hRca n)
  have hAeq : ∀ᵐ ω ∂P,∀ n : ℕ,A n ω=(L ω '' Icc 0 n ∪ R ω '' Icc 0 r) ∩ H := by
    filter_upwards [hTop,ae_all_iff.2 hLca,ae_all_iff.2 hRca] with ω htop hl hr n
    rw [show A n ω=Lemma76F.cstUnion (Lc n) (Rc n) n r ω from rfl,Lemma76F.cstUnion_eq]
    congr 2
    · apply image_congr
      intro t ht
      rw [hl n t,capTime_of_le]
      rw [htop.1,top_inf_eq]
      exact_mod_cast ht.2.trans (le_max_left (n:ℝ≥0) r)
    · apply image_congr
      intro t ht
      rw [hr n t,capTime_of_le]
      rw [htop.2,top_inf_eq]
      exact_mod_cast ht.2.trans (le_max_right (n:ℝ≥0) r)
  have hmono : ∀ᵐ ω ∂P,Monotone fun n=>A n ω := by
    filter_upwards [hAeq] with ω hω a b hab
    change A a ω ⊆ A b ω
    rw [hω a,hω b]
    exact inter_subset_inter_left _ (union_subset_union (image_mono (Icc_subset_Icc_right (show (a:ℝ≥0)≤b by exact_mod_cast hab))) Subset.rfl)
  have hzero := isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hG hu₀
  have hloc' := FlowStopIdentCMI.isLocalSet_relClosure_iUnion hzero hAm hmono hloc
  apply IsLocalSet.congr_ae hloc'
  filter_upwards [hAeq,hProper] with ω hω hp
  have hu : (⋃ n : ℕ,A n ω)=(range (L ω) ∪ R ω '' Icc 0 r)∩H := by
    simp_rw [hω]
    ext z
    constructor
    · rintro hz
      obtain ⟨n,hn⟩ := mem_iUnion.1 hz
      exact ⟨hn.1.elim (fun h=>Or.inl (image_subset_range _ _ h)) Or.inr,hn.2⟩
    · rintro ⟨hz,hH⟩
      rcases hz with ⟨t,rfl⟩|hz
      · obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
        exact mem_iUnion.2 ⟨n,⟨Or.inl ⟨t,⟨zero_le,by exact_mod_cast hn⟩,rfl⟩,hH⟩⟩
      · exact mem_iUnion.2 ⟨0,⟨Or.inr hz,hH⟩⟩
  symm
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
