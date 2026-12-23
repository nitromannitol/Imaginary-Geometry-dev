import IGBlueprint.Lib.ExtYuLine

/-!
# The law of a driven curve read along a physical clock

`law_of_line`: a random driven curve `γ` is revealed along a physical time `t` up to the curve time `U t`,
and at every dyadic physical time the field has, given the history `Y t`, the conditional characteristic
functional of the coupling with the word at the revealed part of `γ`. Then the path of the driver of `γ` has
the chordal law of the word, and it is independent of every event decided before the curve starts.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (H fwdHull)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C
open InteractingSLE.Coupling InteractingSLE.Restart.DomainMarkov InteractingSLE.Restart.DomainMarkov.K2
open InteractingSLE.Restart.DomainMarkov.Aux79

section CapPast

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The events at capacity time `q`, along a physical filtration and an adapted clock. -/
def capPast (𝓖 : Filtration ℝ≥0 mΩ) (Cl : ℝ≥0 → Ω → ℝ≥0∞)
    (hCl : ∀ (q : ℝ≥0) t, MeasurableSet[𝓖 t] {ω | (q : ℝ≥0∞) < Cl t ω}) : Filtration ℝ≥0 mΩ where
  seq q :=
    { MeasurableSet' := fun D => MeasurableSet D ∧ ∀ t, MeasurableSet[𝓖 t] (D ∩ {ω | (q : ℝ≥0∞) < Cl t ω})
      measurableSet_empty := ⟨MeasurableSet.empty, fun t => by
        rw [empty_inter]; exact @MeasurableSet.empty Ω (𝓖 t)⟩
      measurableSet_compl := fun D hD => ⟨hD.1.compl, fun t => by
        have e : Dᶜ ∩ {ω | (q : ℝ≥0∞) < Cl t ω} =
            {ω | (q : ℝ≥0∞) < Cl t ω} \ (D ∩ {ω | (q : ℝ≥0∞) < Cl t ω}) := by
          ext ω; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
        rw [e]
        exact (hCl q t).diff (hD.2 t)⟩
      measurableSet_iUnion := fun f hf => ⟨MeasurableSet.iUnion fun i => (hf i).1, fun t => by
        rw [iUnion_inter]
        exact MeasurableSet.iUnion fun i => (hf i).2 t⟩ }
  mono' q q' hqq' D hD := ⟨hD.1, fun t => by
    have e : D ∩ {ω | (q' : ℝ≥0∞) < Cl t ω} =
        (D ∩ {ω | (q : ℝ≥0∞) < Cl t ω}) ∩ {ω | (q' : ℝ≥0∞) < Cl t ω} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨h.1, (ENNReal.coe_le_coe.2 hqq').trans_lt h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [e]
    exact (hD.2 t).inter (hCl q' t)⟩
  le' _ _ hD := hD.1

end CapPast

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type} [mS : MeasurableSpace S] [StandardBorelSpace S] {Y : ℝ≥0 → Ω → S} {nL nR : ℕ}

omit [StandardBorelSpace Ω] in
/-- The safe law passes to the measure conditioned on an event of the time-zero past. -/
theorem hasSafeLaw_cond {κ : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {𝓗 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {X : Ω → DistOn upperHalfPlaneOpens} (h : HasSafeLaw κ ρL ρR P 𝓗 univ ζ W VL VR X) {D : Set Ω}
    (hD : MeasurableSet[𝓗 0] D) : HasSafeLaw κ ρL ρR (P[|D]) 𝓗 univ ζ W VL VR X := by
  intro ψ q A hA hAs
  have hDm := 𝓗.le 0 _ hD
  have hAm := 𝓗.le q _ hA
  have hAD : MeasurableSet[𝓗 q] (A ∩ D) := hA.inter (𝓗.mono (zero_le (a := q)) _ hD)
  have hac : ∀ᵐ ω ∂P, ω ∈ A ∩ D → ω ∈ (univ : Set Ω) ∧ ω ∈ avoidSet W ζ ψ q := by
    rw [ProbabilityTheory.cond] at hAs
    have h1 : ∀ᵐ ω ∂(P.restrict D), ω ∈ A → ω ∈ (univ : Set Ω) ∧ ω ∈ avoidSet W ζ ψ q := by
      exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top P D))).1 hAs
    filter_upwards [(ae_restrict_iff' hDm).1 h1] with ω hω hωA
    exact hω hωA.2 hωA.1
  have key := h ψ q (A ∩ D) hAD hac
  simp only [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict hAm]
  rw [key]

/-- **The law of a driven curve read along a physical clock.** -/
theorem law_of_line (hYm : ∀ t, Measurable (Y t))
    (hY : ∀ s t, s ≤ t → ∃ r : S → S, Measurable r ∧ Y s = r ∘ Y t) {k : ℝ} (hk : 0 < k)
    {ρL : Fin (nL + 1) → ℝ} {ρR : Fin (nR + 1) → ℝ}
    (hsL : ∀ m : Fin (nL + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρL i)
    (hsR : ∀ m : Fin (nR + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρR i)
    {xL : Fin (nL + 1) → ℝ} {xR : Fin (nR + 1) → ℝ} (hL0 : xL 0 = 0) (hR0 : xR 0 = 0)
    (hxL : Antitone xL) (hxR : Monotone xR)
    {γ : Ω → ℝ → ℂ} (hγ : ∀ ω, IsDrivenCurve (γ ω))
    (hunb : ∀ ω (M : ℝ), ∃ u, 0 ≤ u ∧ γ ω u ∈ H ∧ M < ‖γ ω u‖)
    (hγm : ∀ u, 0 ≤ u → Measurable fun ω => γ ω u)
    {U : ℝ≥0 → Ω → ℝ≥0∞} (hUm : ∀ t, Measurable (U t))
    (hU : ∀ ω, Continuous (fun t => U t ω) ∧ Monotone (fun t => U t ω) ∧ U 0 ω = 0 ∧
      Tendsto (fun t => U t ω) atTop (𝓝 ⊤))
    {G : Set Ω} (hG : MeasurableSet G) (hG0 : P Gᶜ = 0)
    (hdep : ∀ t, ∀ ω ∈ G, ∀ ω' ∈ G, Y t ω = Y t ω' → U t ω = U t ω' ∧ AgreeTo (γ ω) (γ ω') (U t ω))
    {X : Ω → DistOn upperHalfPlaneOpens} (hX : ∀ ψ : TestOn upperHalfPlaneOpens, Measurable fun ω => X ω ψ)
    (hint : ∀ φ : TestOn upperHalfPlaneOpens, Integrable (fun ω => X ω φ) P)
    (hline : ∀ (ψ : TestOn upperHalfPlaneOpens) (n j : ℕ), ∃ Φ : Ω → ℂ, AEStronglyMeasurable Φ P ∧
      (∀ A, MeasurableSet[MeasurableSpace.comap (Y (dyT n j)) mS] A →
        ∫ ω in A, Complex.exp (Complex.I * (X ω ψ : ℂ)) ∂P = ∫ ω in A, Φ ω ∂P) ∧
      ∀ᵐ ω ∂P, U (dyT n j) ω ≠ ⊤ → Disjoint (tsupport ψ) (fillH (γ ω '' Icc 0 (U (dyT n j) ω).toReal)) →
        Φ ω = cfAt k (fun t ω => segDriver (γ ω) t) (bheProc k ρL ρR (fun t ω => segDriver (γ ω) t)
          (geomLW (fun t ω => segDriver (γ ω) t) fun _ => xL)
          (geomRW (fun t ω => segDriver (γ ω) t) fun _ => xR)) ψ 1
          (fun ω => (clockE (γ ω) (U (dyT n j) ω)).toNNReal) ω)
    {D : Set Ω} (hD : MeasurableSet D)
    (hDdep : ∀ t, ∀ ω ∈ G, ∀ ω' ∈ G, Y t ω = Y t ω' → 0 < U t ω → ω ∈ D → ω' ∈ D) (hD0 : P D ≠ 0) :
    (∀ᵐ ω ∂(P[|D]), capLife (γ ω) = ⊤) ∧
      AEMeasurable (fun ω => FlowLineLaw.drvPath (segDriver (γ ω)) ⊤) (P[|D]) ∧
      chordal k (FlowLineLaw.wordOf xL xR ρL ρR) =
        (P[|D]).map fun ω => FlowLineLaw.drvPath (segDriver (γ ω)) ⊤ := by
  classical
  have hQ : IsProbabilityMeasure (P[|D]) := cond_isProbabilityMeasure hD0
  set W : ℝ≥0 → Ω → ℝ := fun t ω => segDriver (γ ω) t with hW
  set VL := geomLW W fun _ => xL
  set VR := geomRW W fun _ => xR
  set ζ : Ω → ℝ≥0∞ := fun ω => capLife (γ ω)
  set Cl : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => clockE (γ ω) (U t ω) with hCldef
  set 𝓖 := past P Y hY
  have hClm : ∀ t, Measurable (Cl t) := fun t => by
    have h1 : Measurable (Function.uncurry fun (u : ℝ≥0∞) (ω : Ω) => clockE (γ ω) u) := by
      refine measurable_uncurry_of_continuous_of_measurable (fun ω => clockE_continuous (hγ ω)) fun u => ?_
      rcases eq_or_ne u ⊤ with rfl | hu
      · simp only [clockE_top]; exact PocketMeas.measurable_capLife hγ hγm
      · simp only [clockE_of_ne hu]
        exact ENNReal.measurable_ofReal.comp (PocketMeas.measurable_capClock hγ hγm ENNReal.toReal_nonneg)
    exact h1.comp ((hUm t).prodMk measurable_id)
  have hsat : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet A →
      (∀ ω ∈ G, ∀ ω' ∈ G, Y t ω = Y t ω' → ω ∈ A → ω' ∈ A) → MeasurableSet[𝓖 t] A := fun t A hA h =>
    measurableSet_pastSigma_of_dep (hYm t) hG hG0 hA h
  have hCleq : ∀ t, ∀ ω ∈ G, ∀ ω' ∈ G, Y t ω = Y t ω' → Cl t ω = Cl t ω' := fun t ω h ω' h' e => by
    obtain ⟨h1, h2⟩ := hdep t ω h ω' h' e
    simp only [hCldef, ← h1]
    exact h2.clockE_eq
  have hCl : ∀ (q : ℝ≥0) t, MeasurableSet[𝓖 t] {ω | (q : ℝ≥0∞) < Cl t ω} := fun q t =>
    hsat t _ (measurableSet_lt measurable_const (hClm t)) fun ω h ω' h' e hω => by
      simp only [mem_ofPred_eq] at hω ⊢
      rwa [← hCleq t ω h ω' h' e]
  set 𝓗 := capPast 𝓖 Cl hCl
  have hpre : IsPrefixAdapted 𝓗 γ := fun r n j => by
    have hm := PocketMeas.measurableSet_prefixEvent hγ hγm r n j
    refine ⟨hm, fun t => hsat t _ (hm.inter (measurableSet_lt measurable_const (hClm t))) ?_⟩
    rintro ω h ω' h' e ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨hu, ha⟩ := hdep t ω h ω' h' e
    have h3' : (r : ℝ≥0∞) < Cl t ω' := by rw [← hCleq t ω h ω' h' e]; exact h3
    obtain ⟨hi, hle⟩ := ha.capInv_eq (hγ ω) (hγ ω') h3
    refine ⟨⟨h3'.trans_le ((clockE_mono (hγ ω') le_top).trans clockE_top.le), ?_⟩, h3'⟩
    rw [hi, ← ha.image_eq hle]
    exact h2
  have hWa : AdaptedBefore 𝓗 ζ W := adaptedBefore_segDriver_of_isDrivenCurve hγ hpre
  have hxLm : Measurable[𝓗 0] fun _ : Ω => xL := @measurable_const _ _ _ (𝓗 0) _
  have hxRm : Measurable[𝓗 0] fun _ : Ω => xR := @measurable_const _ _ _ (𝓗 0) _
  have hVLa : ∀ i, AdaptedBefore 𝓗 ζ (VL i) := 
    PocketPhaseMeans.adaptedBefore_geomLW (fun ω => (hγ ω).segDriver_spec.2.1) hWa hxLm
  have hVRa : ∀ i, AdaptedBefore 𝓗 ζ (VR i) := 
    PocketPhaseMeans.adaptedBefore_geomRW (fun ω => (hγ ω).segDriver_spec.2.1) hWa hxRm
  have hregω : ∀ ω, IsForceReg W VL VR ζ ω := PocketCoupling.isForceReg_segDriver hγ (fun _ => xL) fun _ => xR
  have hweak : ∀ ω, IsWeakPath (W · ω) (fun i t => VL i t ω) (fun j t => VR j t ω) (ζ ω) := fun ω =>
    ⟨(hregω ω).1, (hregω ω).2.1, (hregω ω).2.2.1, (hregω ω).2.2.2.1,
      fun t ht => ((hregω ω).2.2.2.2 t ht).1, fun t ht => ((hregω ω).2.2.2.2 t ht).2⟩
  have havm : ∀ (ψ : TestOn upperHalfPlaneOpens) (q : ℝ≥0), MeasurableSet (avoidSet W ζ ψ q) := fun ψ q => by
    have e : avoidSet W ζ ψ q = safeU W ζ univ ψ q :=
      Subset.antisymm (fun ω hω => mem_safeU_of_mem_avoidSet hweak ψ (mem_univ ω) hω)
        (safeU_subset_avoidSet_of_weak hweak univ ψ q)
    rw [e]
    exact 𝓗.le q _ (measurableSet_safeU hweak hWa (@MeasurableSet.univ _ (𝓗 0)) ψ q)
  have hlt : ∀ t ω, Cl t ω < ζ ω ↔ U t ω ≠ ⊤ := fun t ω => clockE_lt_iff (hγ ω)
  have hS : ∀ (ψ : TestOn upperHalfPlaneOpens) t, MeasurableSet[𝓖 t] (lineOK Cl W ζ (tsupport ψ) t) := by
    intro ψ t
    refine hsat t _ ?_ ?_
    · have e : lineOK Cl W ζ (tsupport ψ) t =
          ⋃ q : ℚ, {ω | Cl t ω < (Real.toNNReal q : ℝ≥0)} ∩ avoidSet W ζ ψ (Real.toNNReal q) := by
        ext ω
        simp only [lineOK, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        constructor
        · rintro ⟨h1, h2⟩
          have hne : Cl t ω ≠ ⊤ := (h1.trans_le le_top).ne
          obtain ⟨δ, hδ, hδζ, hδd⟩ := exists_pos_disjoint_fwdHull_rpath' (w := (W · ω)) (hregω ω).2.1
            (s := (Cl t ω).toNNReal) (by rwa [ENNReal.coe_toNNReal hne]) ψ.hasCompactSupport.isCompact
            (tsupport_subset_H ψ) h2
          obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 (lt_add_of_pos_right (Cl t ω).toNNReal hδ)
          refine ⟨q, ?_, (ENNReal.coe_le_coe.2 hq2.le).trans_lt hδζ, hδd _ hq2.le⟩
          rw [← ENNReal.coe_toNNReal hne]
          exact ENNReal.coe_lt_coe.2 hq1
        · rintro ⟨q, h1, h2, h3⟩
          refine ⟨h1.trans h2, h3.mono_right (WangWu.fwdHull_mono ?_)⟩
          have hne : Cl t ω ≠ ⊤ := (h1.trans_le le_top).ne
          rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_lt_coe] at h1
          exact_mod_cast h1.le
      rw [e]
      exact MeasurableSet.iUnion fun q => (measurableSet_lt (hClm t) measurable_const).inter (havm ψ _)
    · rintro ω h ω' h' e ⟨h1, h2⟩
      obtain ⟨hu, ha⟩ := hdep t ω h ω' h' e
      have hne := (hlt t ω).1 h1
      have hne' : U t ω' ≠ ⊤ := hu ▸ hne
      refine ⟨(hlt t ω').2 hne', ?_⟩
      have h3 := fwdHull_clockE (hγ ω) hne
      have h4 := fwdHull_clockE (hγ ω') hne'
      change Disjoint _ (fwdHull (fun r : ℝ => segDriver (γ ω') r.toNNReal) (clockE (γ ω') (U t ω')).toNNReal)
      rw [h4, ← hu, ← ha.image_eq (by rw [ENNReal.ofReal_toReal hne]), ← h3]
      exact h2
  have hsafe : HasSafeLaw k ρL ρR P 𝓗 univ ζ W VL VR X := by
    refine hasSafeLaw_of_dyadic (𝓖 := 𝓖) (Cl := Cl) hX (Eventually.of_forall fun ω => ?_) (fun q A hA => hA.2)
      hS fun ψ n j => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hU ω
      refine ⟨(clockE_continuous (hγ ω)).comp h1, (clockE_mono (hγ ω)).comp h2, ?_, fun q hq => ?_, hregω ω⟩
      · simp only [hCldef, h3]; exact clockE_zero (hγ ω)
      · have h5 := ((clockE_continuous (hγ ω)).tendsto ⊤).comp h4
        rw [clockE_top] at h5
        exact (h5.eventually_const_lt hq).exists
    · obtain ⟨Φ, hΦm, hΦi, hΦe⟩ := hline ψ n j
      refine ⟨Φ, hΦm, fun A hA => ?_, ?_⟩
      · obtain ⟨-, B, hB, he⟩ := hA
        rw [setIntegral_congr_set he, setIntegral_congr_set he]
        exact hΦi _ ⟨B, hB, rfl⟩
      · filter_upwards [hΦe] with ω h1 hω
        have hne := (hlt _ ω).1 hω.1
        refine h1 hne ?_
        have h3 := fwdHull_clockE (hγ ω) hne
        rw [← h3]
        exact hω.2
  have hD𝓗 : MeasurableSet[𝓗 0] D := ⟨hD, fun t => hsat t _
    (hD.inter (measurableSet_lt measurable_const (hClm t))) fun ω h ω' h' e hω => by
      refine ⟨hDdep t ω h ω' h' e ?_ hω.1, ?_⟩
      · refine pos_iff_ne_zero.2 fun h0 => ?_
        have h1 : ((0 : ℝ≥0) : ℝ≥0∞) < clockE (γ ω) (U t ω) := hω.2
        rw [h0, clockE_zero (hγ ω)] at h1
        exact lt_irrefl _ h1
      · change _ < Cl t ω'
        rw [← hCleq t ω h ω' h' e]; exact hω.2⟩
  have hsafeQ := hasSafeLaw_cond hsafe hD𝓗
  have hcf := isCouplingCharFun_of_hasSafeLaw X hX hsafeQ (Eventually.of_forall hregω)
    (Eventually.of_forall fun ω h => absurd (mem_univ ω) h) hWa hVLa hVRa
  refine law_of_charFun hk hsL hsR hL0 hR0 hxL hxR
    (fun s hs h0 => Ito.measurableSet_usualAugmentation_of_null hs h0 0) hγ hunb
    (fun r n j => Ito.le_usualAugmentation _ _ r _ (hpre r n j)) (fun φ => ?_) hcf
  exact ((hint φ).restrict).smul_measure (ENNReal.inv_ne_top.2 hD0)

end IGBlueprint.Lib.ExtYu
