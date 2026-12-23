import IGBlueprint.Lib.N49_2FinTgrPhy

/-!
# Node 49.2, step `PhysR`: the assembly

`sparse_of`: a curve with dense single visits is sparse. `physR`: the step. The image `X` determines the curve `G` (`map_inj`, `rec_inj`), the
area clock determines `X` (`area_inj`), and the curve `G` determines the field (`rooted`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (Grows clockStep readStep)
open IGBlueprint.Lib.N33_1FinDet (mem_multiple)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans)
open IGBlueprint.Lib.N49_1Fin (openH)

local notation "I" => unitInterval

theorem sparse_of {c : Curve} (ht : c.trace = closure half) (h0 : volume (points hWin ∩ pt ⁻¹' c.multiple) = 0) {z : SeedList}
    (hz : inHalf z) (hd : c.denseVisits z) : N36_2Fin.Sparse c := by
  constructor
  · rw [ae_restrict_iff' openH.measurableSet]
    refine measure_mono_null (fun v hv => ?_) h0
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hv
    obtain ⟨hvH, hn⟩ := hv
    refine ⟨hvH, ?_⟩
    by_contra hm
    have h1 : pt v ∈ c.trace := ht ▸ subset_closure ⟨v, hvH, rfl⟩
    obtain ⟨t, htI, e⟩ := h1
    refine hn ⟨t, ⟨htI, e⟩, fun s hs => ?_⟩
    by_contra hst
    exact hm (mem_multiple.2 ⟨s, hs.1, t, htI, hst, hs.2, e⟩)
  · refine hd.2.trans (closure_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨z i, hz.1.1 ⟨i, rfl⟩, N36_2Fin.times_of_once (hd.1 i)⟩

/-- **The step `PhysR`.** -/
theorem physR : PhysR := by
  rintro K s hK G ⟨hG, hR, -, -, hS, hD, hL, -⟩ U f hb hf
  set P := s.rootLaw K
  have hP : IsProbabilityMeasure P := by
    obtain ⟨h1, h2⟩ := (hL 0).1
    have h3 : IsProbabilityMeasure ((s.rootWord K).field K) := N7_1F.isProb_word K _
    refine ⟨?_⟩
    rw [← h3.measure_univ, ← h2, Measure.map_apply_of_aemeasurable h1 MeasurableSet.univ, preimage_univ]
  have hc : ContinuousOn f (closure half) := hf.2
  have hU : f '' half = onSphere U := hf.1.2.2.1.image_eq
  have hne : (points U).Nonempty := by
    obtain ⟨z, z', hz', -⟩ := hf.1.2.1.2.nonempty
    exact ⟨z', hz'⟩
  have htr : ∀ᵐ h ∂P, (G h).trace = closure half := hS.mono fun h hh => hh.2
  have hon : ∀ v ∈ H, ∀ᵐ h ∂P, Once (G h) v := fun v hv => by
    obtain ⟨z, hz, m, rfl⟩ := N44_1Fin.list_through hv
    exact (hD z hz).mono fun h hh => hh.1 m
  obtain ⟨z, hz, -⟩ := N44_1Fin.list_through (v := Complex.I) (by show 0 < Complex.I.im; simp)
  have hmu := N36_2Fin.Phy.ae_once hG hon
  have hsp : ∀ᵐ h ∂P, N36_2Fin.Sparse (G h) := by
    filter_upwards [htr, hmu, hD z hz] with h h1 h2 h3 using sparse_of h1 h2 hz h3
  have hgr : ∀ᵐ h ∂P, Grows U ((G h).map f) := by
    filter_upwards [htr, hmu, hD z hz] with h h1 h2 h3 using grows_ext hf h1.subset (N36_2Fin.Phy.grows_of h1 h2 hz h3)
  have hcl : ∀ᵐ h ∂P, ((G h).map f).trace = closure (onSphere U) := htr.mono fun h h1 => by
    rw [N19_2.trace_map_eq h1.subset hc, h1, ← hU, N36_2Fin.Phy.closure_map hc Subset.rfl]
  -- the image determines the curve
  obtain ⟨g₀, hg₀, hge₀⟩ := id hR.2
  have hSG : ∀ᵐ c ∂P.map G, c.trace = closure half ∧ N36_2Fin.Sparse c :=
    N36_2Fin.Phy.ae_map_inv hG.aemeasurable hg₀ hge₀ (p := fun c => c.trace = closure half ∧ N36_2Fin.Sparse c) (htr.and hsp)
  have hFm : AEMeasurable (fun c : Curve => c.map f) (P.map G) :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact hc (hSG.mono fun c h => h.1.subset)
  have hXm : AEMeasurable (fun h => (G h).map f) P := hFm.comp_measurable hG
  have hXG : Recovers P (fun h => (G h).map f) G := by
    obtain ⟨g, hg, hge⟩ := rec_inj hG.aemeasurable hFm hSG fun a ha b hb e => map_inj ha.1 ha.2 hb.1 hb.2 hf e
    exact ⟨hXm, g, hg, hge⟩
  have hXi : Recovers P (fun h => (G h).map f) id := Recovers.trans hXG hR
  have hiX : Recovers P id fun h => (G h).map f := by
    obtain ⟨F, hF, hFe⟩ := id hXm
    exact ⟨aemeasurable_id, F, hF, hFe.mono fun h hh => hh.symm⟩
  -- the area clock determines the image
  obtain ⟨g₁, hg₁, hge₁⟩ := id hXi.2
  have hSX : ∀ᵐ c ∂P.map fun h => (G h).map f, onSphere U ⊆ c.trace ∧ Grows U c :=
    N36_2Fin.Phy.ae_map_inv hXm hg₁ hge₁ (p := fun c => onSphere U ⊆ c.trace ∧ Grows U c) (by
      filter_upwards [hcl, hgr] with h h1 h2 using ⟨h1.symm ▸ subset_closure, h2⟩)
  have hRm := readStep U hb hne _ hSX
  have hAm : AEMeasurable (areaPath U ∘ fun h => (G h).map f) P := hRm.comp_aemeasurable hXm
  have hAX : Recovers P (areaPath U ∘ fun h => (G h).map f) fun h => (G h).map f := by
    set e : ℕ → ℝ := TopologicalSpace.denseSeq ℝ
    have he : Measurable fun (a : ℝ → Sph) (n : ℕ) => a (e n) := measurable_pi_iff.2 fun n => measurable_pi_apply _
    have := sep_seq
    obtain ⟨g, hg, hge⟩ := rec_inj (F := fun (c : Curve) (n : ℕ) => areaPath U c (e n)) hXm (he.comp_aemeasurable hRm) hSX
      (area_inj hb hne (TopologicalSpace.denseRange_denseSeq ℝ))
    exact ⟨hAm, fun a => g fun n => a (e n), hg.comp he, hge⟩
  refine ⟨hAm, ?_, Recovers.trans hAX hXG, hXi, fun a ha => ?_, fun v hv => ?_⟩
  · filter_upwards [hcl, hgr, hS] with h h1 h2 h3
    refine ⟨⟨?_, ?_, h1.subset⟩, h1, clockStep U hb hne _ (h1.symm ▸ subset_closure) h2, h2.1⟩
    · rw [N6_4Fin.start_map_on h3.2.subset hc, h3.1.1]
    · rw [N6_4Fin.finish_map_on h3.2.subset hc, h3.1.2.1]
  · obtain ⟨hBm, B, hB, hBe⟩ := field_ext hf (dual K) ha
    have h9 : Recovers P id (fieldIn U f a (dual K)) := ⟨aemeasurable_id, _, hBm, ae_of_all _ fun _ => rfl⟩
    have h10 : Recovers P (fieldIn U f a (dual K)) id := ⟨hBm.aemeasurable, B, hB, ae_of_all _ fun x => hBe x⟩
    exact ⟨Recovers.trans hXi h9, Recovers.trans h10 hiX⟩
  · filter_upwards [(hL 0).2 v hv, htr] with h h1 h2
    refine ⟨h1, fun hi => ?_⟩
    rw [← hU]
    exact N36_2Fin.Phy.projects_map hc hi h2.subset h1

end IGBlueprint.Lib.N49_2Fin
