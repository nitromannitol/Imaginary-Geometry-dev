import IGBlueprint.Lib.N11_4LrcDsg

/-! # Node 11.4: the middle comparison from its design, for junctions with room

`middleTrimAtL_of_design`: the proof is that of `middleTrimAtS_of_design` (`N11_4TrimRoot`). Copy made by a script. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

theorem middleTrimAtL_of_design {κ : Shape} (h : TrimDesignL κ) : MiddleTrimAtL κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  obtain ⟨N, B, δ, H, hB, hδ, alt, core, gate, S, keep, place, core₀, gate₀, into, out, g, E, T,
    halt, haltf, hphi, hpic, hinto, hout, hgm, hEm, hTm, hx, hloc⟩ :=
      h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  have hJ₀ := hE.ok₀
  have hJ₁ := hE.ok₁
  have hF := (box_valid hJ₁ hκ₁).1
  refine ⟨N, B, δ, H, hB, hδ,
    fun x => midCmp alt core gate S keep (trim J₀ J₁ κ x) x.d (core₀ x) (gate₀ x), alt, place,
    fun z => (alt z).f ∘ core z, fun z i w => (alt z).f (gate z i w),
    halt, haltf, hphi, hpic, fun k hk => ?_, fun x ok hsim => ?_, hloc⟩
  · have hs := N7_3Base.sampler_sampleStage
    have hw : Measurable fun z => (alt z).w :=
      ((comap_measurable fun d : ChordData => (d.w, d.f)).comp halt).fst
    let K : Kernel ((ℝ × ℝ) × Key) Curve :=
      ⟨fun z => N7_4.chordalCode k hk.1 (alt z).w,
        (N7_4.measurable_chordalCode hk.1 hs).comp hw⟩
    have : IsMarkovKernel K := ⟨fun z => N7_4.isProbabilityMeasure_chordalCode hk.1 hs (alt z).w⟩
    have hrd : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => (p.1, midRead J₁ κ p) :=
      measurable_fst.prodMk (measurable_midRead J₁ κ hF)
    refine ⟨((Kernel.id ×ₖ K).restrict hTm).map g, fun p => into (p.1, midRead J₁ κ p), out,
      midKept J₀ J₁ κ E, inferInstance, hinto.comp hrd, hout,
      (measurableSet_midTest hJ₀ hJ₁ hκ₀ hκ₁).inter (hrd hEm), fun x ok hsim => ?_⟩
    intro z
    obtain ⟨hgT, hv, hplace, -, -, -, hphys, harc, hback, hwide, hRm, hcm, hae⟩ := hx x ok hsim
    set C := midCmp alt core gate S keep z x.d (core₀ x) (gate₀ x) with hC
    have hgz : Measurable fun c => g (z, c) := hgm.comp measurable_prodMk_left
    have hBm : MeasurableSet {c | (z, c) ∈ T} := measurable_prodMk_left hTm
    have hready : (C.A true).d.w.ready := (hv.2.2.2.1 true).1.1
    have hkm : MeasurableSet C.keep := hv.2.1
    have law : C.law k true =
        ((chordal k (C.A true).d.w).restrict {c | (z, c) ∈ T}).map (fun c => g (z, c)) := by
      have e1 : (C.A true).read C.S = fun c => g (z, c) := funext fun c => (hgT c).1.symm
      have e2 : (fun c => g (z, c)) ⁻¹' C.keep ∩ {c | (C.A true).confined C.S c} =
          {c | (z, c) ∈ T} := by
        ext c
        show g (z, c) ∈ C.keep ∧ (C.A true).confined C.S c ↔ (z, c) ∈ T
        rw [(hgT c).1, (hgT c).2, and_comm]
      unfold Comparison.law Partition.records
      rw [e1, Measure.restrict_map hgz hkm, Measure.restrict_restrict (hgz hkm), e2]
    set R := (C.A false).read C.S with hR
    set B₀' : Set Curve := R ⁻¹' C.keep ∩ {c | (C.A false).confined C.S c} with hB₀
    have hB₀m : MeasurableSet B₀' := (hRm hkm).inter hcm
    have law₀ : C.law k false = ((chordal k x.d.w).restrict B₀').map R := by
      unfold Comparison.law Partition.records
      rw [Measure.restrict_map hRm hkm, Measure.restrict_restrict (hRm hkm)]
      rfl
    refine ⟨?_, ?_, fun m hm => ?_, hphys, fun m hm => ?_, ?_, fun m c hm hpre => ?_⟩
    · rw [law, Kernel.map_apply _ hgm, Kernel.restrict_apply, Kernel.prod_apply,
        Kernel.id_apply, Measure.dirac_prod, Measure.restrict_map measurable_prodMk_left hTm,
        Measure.map_map hgm measurable_prodMk_left]
      have e3 : K z = chordal k (C.A true).d.w :=
        N7_4.chordalCode_eq hk hs hready
      rw [e3]
      rfl
    · have hcont : ContinuousOn x.d.f (closure half) := ok.good.2.1.2
      have htr : ∀ᵐ c ∂chordal k x.d.w, c.trace ⊆ closure half :=
        (N7_4Fin.ae_start hk.1 ok.good.1.1).mono fun c hc => hc.1
      have hφ := N17_2Chart.aemeasurable_map N6_4Fin.cpt_half hcont htr
      have hψ : Measurable fun m => into (z, midRead J₁ κ (z, m)) :=
        (hinto.comp hrd).comp measurable_prodMk_left
      have hAm : MeasurableSet {m | (z, m) ∈ midKept J₀ J₁ κ E} :=
        measurable_prodMk_left ((measurableSet_midTest hJ₀ hJ₁ hκ₀ hκ₁).inter (hrd hEm))
      have hlaw : x.d.law k = (chordal k x.d.w).map (hφ.mk _) :=
        Measure.map_congr hφ.ae_eq_mk
      have hset : B₀' =ᵐ[chordal k x.d.w]
          (hφ.mk _ ⁻¹' {m | (z, m) ∈ midKept J₀ J₁ κ E} : Set Curve) := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [hae k hk, hφ.ae_eq_mk] with c hc he
        show R c ∈ C.keep ∧ (C.A false).confined C.S c ↔ (z, hφ.mk _ c) ∈ midKept J₀ J₁ κ E
        rw [← he, and_comm]
        exact hc.1
      rw [law₀, hlaw, Measure.restrict_map hφ.measurable_mk hAm,
        Measure.map_map hψ hφ.measurable_mk, ← Measure.restrict_congr_set hset]
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem hB₀m, ae_restrict_of_ae (hae k hk),
        ae_restrict_of_ae hφ.ae_eq_mk] with c hc h1 h2
      show R c = into (z, midRead J₁ κ (z, hφ.mk _ c))
      rw [← h2]
      exact h1.2 hc.2 hc.1
    · have h1 : midRead J₁ κ (z, m) = m := midRead_arc hF hm
      have h2 : (z, m) ∈ E := (harc m hm).1
      refine ⟨⟨midGood_trim (midTest_of_arc hF ok.region hm), ?_⟩, ?_⟩
      · show (z, midRead J₁ κ (z, m)) ∈ E
        rw [h1]
        exact h2
      · show out (z, into (z, midRead J₁ κ (z, m))) = m
        rw [h1]
        exact hback m h2
    · show (out (z, into (z, midRead J₁ κ (z, m)))).Prefix m
      rw [hback _ hm.2]
      exact midRead_initial J₁ κ z m
    · filter_upwards [midRead_ae_arc hJ₀ hJ₁ hκ₀ hκ₁ hk ok.good ok.goal ok.region ok.off_flanks]
        with m h1 hm
      show x.Arc J₀ J₁ κ (out (z, into (z, midRead J₁ κ (z, m))))
      rw [hback _ hm.2]
      exact h1 (hwide _ hm.2 hm.1)
    · have h1 : midRead J₁ κ (z, c) = m := midRead_of_prefix hF hm hpre
      have h2 : midRead J₁ κ (z, m) = m := midRead_arc hF hm
      have h3 : midGood J₀ J₁ κ z (midRead J₁ κ (z, m)) := midGood_trim (midTest_of_arc hF ok.region hm)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show midGood J₀ J₁ κ z (midRead J₁ κ (z, c))
        rw [h1, ← h2]
        exact h3
      · show (z, midRead J₁ κ (z, c)) ∈ E
        rw [h1]
        exact (harc m hm).1
      · show into (z, midRead J₁ κ (z, c)) = into (z, midRead J₁ κ (z, m))
        rw [h1, h2]
  · obtain ⟨-, hv, hplace, hpl, hlev, hcom, -, harc, -⟩ := hx x ok hsim
    exact ⟨hv, rfl, rfl, hplace, hpl, hlev, hcom, fun m hm t => (harc m hm).2 t⟩

end IGBlueprint.Lib.N11_4Lrc
