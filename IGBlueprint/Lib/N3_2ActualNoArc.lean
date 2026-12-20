import IGBlueprint.Lib.N3_2ActualOrder
import InteractingSLE.Spec.AuditFix.StrongCross
import InteractingSLE.Spec.Supplement.S10B712D
import InteractingSLE.Spec.Sec7.Lemma71IPlanar

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B

/-- A compact available arc of one proper path that belongs to the other
is already contained in a finite prefix of the other. -/
theorem compact_arc_in_prefix {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    {s t : ℝ≥0} (h : L '' Ioo s t⊆range R) :
    ∃ u : ℝ≥0,L '' Ioo s t⊆R '' Icc 0 u := by
  by_cases hst : s<t
  · obtain ⟨v,hv,hmax⟩ := (isCompact_Icc (a:=s) (b:=t)).exists_isMaxOn
      ⟨s,left_mem_Icc.2 hst.le⟩ (continuous_norm.comp hL.1).continuousOn
    let C := ‖L v‖
    have hC {q : ℝ≥0} (hq : q∈Icc s t) : ‖L q‖≤C := hmax hq
    obtain ⟨u,hu⟩ := eventually_atTop.1 (hR.2.2.2.eventually (eventually_gt_atTop C))
    refine ⟨u,?_⟩
    rintro z ⟨q,hq,rfl⟩
    obtain ⟨w,he⟩ := h ⟨q,hq,rfl⟩
    have hw : w≤u := by
      by_contra! hn
      apply (hu w hn.le).not_ge
      rw [he]
      exact hC (Ioo_subset_Icc_self hq)
    exact ⟨w,⟨zero_le,hw⟩,he⟩
  · refine ⟨0,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (hst (hv.1.trans hv.2)).elim

/-- The full proper curves have no common open arc as soon as every
ordered finite pair of prefixes satisfies the W0b exclusion. -/
theorem no_common_arcs_of_prefixes {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (h : ∀ u t : ℝ≥0,¬Supp9.HasCommonOpenSubarc R u L t) :
    Sec7.Lemma71I.NoCommonArc R L ∧ Sec7.Lemma71I.NoCommonArc L R := by
  refine ⟨?_,?_⟩
  · intro a b ha hab
    by_contra! hn
    have ha0 : 0≤(a:ℝ) := by exact_mod_cast ha.le
    have hb0 : 0≤(b:ℝ) := by exact_mod_cast (ha.trans hab).le
    let s := (a:ℝ).toNNReal
    let t := (b:ℝ).toNNReal
    have hs : (s:ℝ)=a := Real.coe_toNNReal _ ha0
    have ht : (t:ℝ)=b := Real.coe_toNNReal _ hb0
    have hst : s<t := by exact_mod_cast (show (s:ℝ)<t by rw [hs,ht]; exact_mod_cast hab)
    have hsub : R '' Ioo s t⊆range L := by
      rintro _ ⟨u,hu,rfl⟩
      exact hn u (hs ▸ (show (s:ℝ)≤u from hu.1.le)) (ht ▸ (show (u:ℝ)≤t from hu.2.le))
    obtain ⟨u,hu⟩ := compact_arc_in_prefix hR hL hsub
    exact h t u ⟨s,t,hst,le_rfl,hu⟩
  · intro a b ha hab
    by_contra! hn
    have ha0 : 0≤(a:ℝ) := by exact_mod_cast ha.le
    have hb0 : 0≤(b:ℝ) := by exact_mod_cast (ha.trans hab).le
    let s := (a:ℝ).toNNReal
    let t := (b:ℝ).toNNReal
    have hs : (s:ℝ)=a := Real.coe_toNNReal _ ha0
    have ht : (t:ℝ)=b := Real.coe_toNNReal _ hb0
    have hst : s<t := by exact_mod_cast (show (s:ℝ)<t by rw [hs,ht]; exact_mod_cast hab)
    have hsub : L '' Ioo s t⊆range R := by
      rintro _ ⟨u,hu,rfl⟩
      exact hn u (hs ▸ (show (s:ℝ)≤u from hu.1.le)) (ht ▸ (show (u:ℝ)≤t from hu.2.le))
    obtain ⟨u,hu⟩ := compact_arc_in_prefix hL hR hsub
    exact h u t (Supp10.exists_firstArc_of_secondArc hR.1.continuousOn hR.2.1.injOn
      hL.1.continuousOn hL.2.1.injOn hst le_rfl hu)

/-- Actual ordered adjacent lines share no arc in either parametrization,
even when there are real contacts. -/
theorem ae_actual_no_common_arc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k θ : ℝ} (hk : flowing k) (hθ : θ<0) {D : Steps} (hD : D.valid)
    {H : Ω→HField} (hG : IsGFFWithBoundaryData P H D.value D.changes)
    {L R : Ω→ℝ≥0→ℂ} {ζL ζR : Ω→ℝ≥0∞}
    (hL : IsFlowLine k D.value D.changes 0 0 P H L ζL)
    (hR : IsFlowLine k D.value D.changes 0 θ P H R ζR)
    (hTop : ∀ᵐ ω ∂P,ζL ω=⊤ ∧ ζR ω=⊤)
    (hProper : ∀ᵐ ω ∂P,IsProperCurve (L ω) ∧ IsProperCurve (R ω))
    (hOrd : ∀ᵐ ω ∂P,∀ u t : ℝ≥0,HasOrderedProperCompletions (R ω) u (L ω) t) :
    ∀ᵐ ω ∂P,Sec7.Lemma71I.NoCommonArc (R ω) (L ω) ∧ Sec7.Lemma71I.NoCommonArc (L ω) (R ω) := by
  have hW := AuditFix.Cross.w0bStatement_zero_closed k hk.1 hk.2 D.value D.changes hD 0 0 θ 0 le_rfl hθ P H hG R L ζR ζL hR hL
  filter_upwards [hW,hTop,hProper,hOrd] with ω hW hTop hProper hOrd
  apply no_common_arcs_of_prefixes hProper.1 hProper.2
  intro u t
  apply hW u t
  · rw [hTop.2]; exact ENNReal.coe_lt_top
  · rw [hTop.1]; exact ENNReal.coe_lt_top
  · exact hOrd u t

end IGBlueprint.Lib.N3_2
