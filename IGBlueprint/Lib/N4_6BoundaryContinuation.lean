import IGBlueprint.Lib.N4_6LandingCompare
import IGBlueprint.Lib.N4_6MatchedLanding
import IGBlueprint.Lib.N4_6ProperTail

/-! The second clause of 4.6, conditional only on the local launch graph
of 4.1. A limit contact is handled by restarting at a common genuine
landing end slightly before the prescribed contact and retaining both
compact observed futures past that contact. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6BoundaryContinuation

open IGBlueprint IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6ReceiverSample IGBlueprint.Lib.N4_6LandingCompare
open IGBlueprint.Lib.N4_6MatchedLanding IGBlueprint.Lib.N4_6RationalWindow
open IGBlueprint.Lib.N4_6PhysicalRun IGBlueprint.Lib.N4_6ProperTail
open IGBlueprint.Lib.N4_6CommonPrefix IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_8

/-- The deterministic continuation conclusion on the two full-measure
bank sample carriers. -/
theorem agreesPast_of_samples {C : Cap} (hC : C.valid) {A B : BankView} {k v : ℝ} {s : Side}
    (hv : -2 < v) (hA : A.good C v s) (hB : B.good C v s)
    (hangle : ∀ x ∈ Ioo C.l C.r, ∃ l, Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l))
    (D : ∀ i : DiskIndex C, DiskCharts C A i) (D' : ∀ i : DiskIndex C, DiskCharts C B i)
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1))
    (S : ∀ i : ChartIndex C, ReceiverCharts C B B.w i (D' i.1))
    (G : ReferenceGraphs)
    {a b : Stage} {h h' : HField}
    (hsa : BankSample R G k v s a h) (hsb : BankSample S G k v s b h')
    (hfield : A.read C k h = B.read C k h') :
    BankView.agreesPast C A B a.path b.path := by
  have hsa' := hsa
  have hsb' := hsb
  obtain ⟨ha,hWa,ha0,hla,hSimpleA,-⟩ := hsa'
  obtain ⟨hb,hWb,hb0,hlb,hSimpleB,-⟩ := hsb'
  intro x hx u t r q hc hd he
  obtain ⟨O,hO,hxO,hland⟩ := exists_matched_landing_with_tail hC hA hB hx ha hb hWa hWb
    ha0 hb0 hla hlb hSimpleA hSimpleB hc hd he
  obtain ⟨j,hj,hxj,hjO,hVeq,hbase,-⟩ := exists_rational_window hC hx hO hxO
  let i : WindowIndex C := ⟨j,hj,fun z hz => (hVeq.symm ▸ hz).1⟩
  obtain ⟨y,hy,hyj,a₀,b₀,ha₀,hb₀,hAt,hBq,htu,htv,hpast,hobsA,hobsB⟩ :=
    hland (rationalNeighborhood j) (rationalNeighborhood_open j) hxj
  have htraceA : a.path.trace ⊆ closure half := by
    rw [path_eq_raw (good_of_generated ha)]
    exact N3_2.trace_raw ha
  have htraceB : b.path.trace ⊆ closure half := by
    rw [path_eq_raw (good_of_generated hb)]
    exact N3_2.trace_raw hb
  obtain ⟨d,htd,hd1,hdobs⟩ := exists_continuation_in_open hC hA hx htraceA hc (rationalNeighborhood_open j) hxj
  obtain ⟨e,hqe,he1,heobs⟩ := exists_continuation_in_open hC hB hx htraceB hd (rationalNeighborhood_open j) hxj
  have hAobs (τ : ℝ) (hτ : τ ∈ Icc (cl a a₀) d) : a.path.run τ ∈ A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ) ∈ rationalNeighborhood j := by
    rcases le_or_gt τ t with hh | hh
    · have h := hobsA τ ⟨hτ.1,hh⟩
      exact ⟨h.1,h.2.1.2⟩
    · have h := hdobs τ ⟨hh.le,hτ.2⟩
      exact ⟨h.1,h.2.1⟩
  have hBobs (τ : ℝ) (hτ : τ ∈ Icc (cl b b₀) e) : b.path.run τ ∈ B.neighborhood C ∧
      InverseOn B.f (closure (onSphere C.inside)) (b.path.run τ) ∈ rationalNeighborhood j := by
    rcases le_or_gt τ q with hh | hh
    · have h := hobsB τ ⟨hτ.1,hh⟩
      exact ⟨h.1,h.2.1.2⟩
    · have h := heobs τ ⟨hh.le,hτ.2⟩
      exact ⟨h.1,h.2.1⟩
  obtain ⟨d',hd',e',he',hdIn,heIn,hpiece⟩ := compare_landing_pieces hC hv hA hB hangle D D' R S G hsa hsb hfield hy i hyj.2
    hVeq hbase ha₀ hb₀ hAt hBq (fun z hz => hpast z ⟨hjO hz.1,hz.2⟩)
    (htu.trans_lt htd) hd1 (htv.trans_lt hqe) he1 hAobs hBobs
  have htd' := htd.trans_le hd'.1
  have hqe' := hqe.trans_le he'.1
  have hca : InjOn a.path.run (Ico (cl a a₀) d') :=
    (injOn_run_before_end ha hWa ha0 hla hSimpleA).mono (show Ico (cl a a₀) d' ⊆ Ico (0 : ℝ) 1 from fun z hz => ⟨(cl_mem a a₀).1.trans hz.1,hz.2.trans_le hd'.2⟩)
  have hcb : InjOn b.path.run (Ico (cl b b₀) e') :=
    (injOn_run_before_end hb hWb hb0 hlb hSimpleB).mono (show Ico (cl b b₀) e' ⊆ Ico (0 : ℝ) 1 from fun z hz => ⟨(cl_mem b b₀).1.trans hz.1,hz.2.trans_le he'.2⟩)
  have htail := equal_tail_after_proper_contact hC hA hB hx (cl_mem a a₀).1 htu htd' hd'.2
    (cl_mem b b₀).1 htv hqe' he'.2 hdIn heIn hca hcb hc.2.2.2.1 hd.2.2.2.1 hpiece
  exact ⟨d',e',htd',hd'.2,hqe',he'.2,
    (image_mono (Icc_subset_Icc_left htu)).trans hdIn,(image_mono (Icc_subset_Icc_left htv)).trans heIn,htail⟩

/-- The exact second clause of 4.6 on any joint law with the specified
absolutely continuous paired marginals. -/
theorem clause_two {k : ℝ} (hk : ordinary k) (h41 : Launch41 k) (s : Side) {v : ℝ} (hv : -2 < v) :
    ∀ (C : Cap) (A B : BankView), C.valid → A.good C v s → B.good C v s →
      (∀ x ∈ Ioo C.l C.r, ∃ l,
        Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l)) →
      ∀ J : Measure ((Curve × HField) × (Curve × HField)), IsProbabilityMeasure J →
        J.map Prod.fst ≪ paired k A.w → J.map Prod.snd ≪ paired k B.w →
        ∀ᵐ p ∂J, A.read C k p.1.2 = B.read C k p.2.2 →
          BankView.agreesPast C A B p.1.1 p.2.1 := by
  intro C A B hC hA hB hangle J hJ hJA hJB
  let D (i : DiskIndex C) := Classical.choice (exists_disk_charts hC hA i)
  let D' (i : DiskIndex C) := Classical.choice (exists_disk_charts hC hB i)
  let R (i : ChartIndex C) := Classical.choice (exists_receiver_charts hC hA A.w i (D i.1))
  let S (i : ChartIndex C) := Classical.choice (exists_receiver_charts hC hB B.w i (D' i.1))
  obtain ⟨G,hGm,hG⟩ := exists_receiver_graphs hk.1 hv h41 s
  have hsa := ae_of_ae_map measurable_fst.aemeasurable (hJA.ae_le (ae_receiver_sample hk hA R G hGm hG))
  have hsb := ae_of_ae_map measurable_snd.aemeasurable (hJB.ae_le (ae_receiver_sample hk hB S G hGm hG))
  filter_upwards [hsa,hsb] with p hp hp' hfield
  obtain ⟨a,ha,hsa⟩ := hp
  obtain ⟨b,hb,hsb⟩ := hp'
  rw [← ha,← hb]
  exact agreesPast_of_samples hC hv hA hB hangle D D' R S G hsa hsb hfield

end IGBlueprint.Lib.N4_6BoundaryContinuation
