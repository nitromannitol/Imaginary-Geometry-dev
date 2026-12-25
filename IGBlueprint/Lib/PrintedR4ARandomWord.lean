import InteractingSLE.Spec.Sec2.Assembly2Girs
import InteractingSLE.Spec.Sec2.CriticalLifetime
import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Spec.Sec7.ContinuityProb3Coding

/-!
# Solutions from a random word at a stopping time

For an `𝓕_T`-measurable word which is almost surely good, the maximal solution driven by the path
restarted at `T` solves the equations of `SLE_κ(ρ)` from that word, has a positive lifetime, and
has a limit in the threshold set at a finite lifetime, and has a generating trace. With `T = 0` this is a random word known at
time `0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec7.RandRestart
open QuantumZipper.StrongMarkov

namespace IGBlueprint.PrintedIV

universe u

variable {nL nR : ℕ} {a : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

variable (a ρL ρR) in
/-- The Borel condition on a word and the code of a path from which the claims follow. -/
def NiceSolution : Set (MWord nL nR × (ℝ≥0 → ℝ)) :=
  {p | GoodWord ρL ρR p.1 →
    0 < cζ (maxCode a ρL ρR p.1 (enc p.2)) ∧
    (∀ N : ℕ, (maxCode a ρL ρR p.1 (enc p.2)).2 ∉ BadSet ρL ρR N) ∧
    (cζ (maxCode a ρL ρR p.1 (enc p.2)) < ⊤ → Conv (maxCode a ρL ρR p.1 (enc p.2)))}

theorem measurableSet_niceSolution :
    MeasurableSet (NiceSolution (nL := nL) (nR := nR) a ρL ρR) := by
  have hc : Measurable fun p : MWord nL nR × (ℝ≥0 → ℝ) => maxCode a ρL ρR p.1 (enc p.2) := by
    have h := (measurable_maxCode (a := a) (ρL := ρL) (ρR := ρR)).comp
      (f := fun p : MWord nL nR × (ℝ≥0 → ℝ) => (p.1, enc p.2))
      (measurable_fst.prodMk (measurable_enc.comp measurable_snd))
    simpa only [Function.comp_def] using h
  have hz := measurable_cζ.comp hc
  have h1 : MeasurableSet {p : MWord nL nR × (ℝ≥0 → ℝ) | GoodWord ρL ρR p.1} :=
    measurableSet_goodWord.preimage measurable_fst
  have h2 : MeasurableSet {p : MWord nL nR × (ℝ≥0 → ℝ) |
      0 < cζ (maxCode a ρL ρR p.1 (enc p.2))} := measurableSet_lt measurable_const hz
  have h3 : MeasurableSet {p : MWord nL nR × (ℝ≥0 → ℝ) |
      ∀ N : ℕ, (maxCode a ρL ρR p.1 (enc p.2)).2 ∉ BadSet ρL ρR N} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun N =>
      ((measurableSet_badSet N).preimage (measurable_snd.comp hc)).compl
  have h4 : MeasurableSet {p : MWord nL nR × (ℝ≥0 → ℝ) |
      Conv (maxCode a ρL ρR p.1 (enc p.2))} :=
    measurableSet_setOfPred.2 (measurable_conv.comp hc)
  have h5 : MeasurableSet {p : MWord nL nR × (ℝ≥0 → ℝ) |
      cζ (maxCode a ρL ρR p.1 (enc p.2)) < ⊤} := measurableSet_lt hz measurable_const
  have e : NiceSolution (nL := nL) (nR := nR) a ρL ρR =
      {p | GoodWord ρL ρR p.1}ᶜ ∪ ({p | 0 < cζ (maxCode a ρL ρR p.1 (enc p.2))} ∩
        ({p | ∀ N : ℕ, (maxCode a ρL ρR p.1 (enc p.2)).2 ∉ BadSet ρL ρR N} ∩
          ({p | cζ (maxCode a ρL ρR p.1 (enc p.2)) < ⊤}ᶜ ∪
            {p | Conv (maxCode a ρL ρR p.1 (enc p.2))}))) := by
    ext p
    simp only [NiceSolution, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff,
      imp_iff_not_or]
  rw [e]
  exact h1.compl.union (h2.inter (h3.inter (h5.compl.union h4)))

/-- For one good word the condition holds along almost every path. -/
theorem ae_niceSolution_word (ha : 0 < a) [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω)) (s : MWord nL nR) :
    ∀ᵐ ω ∂P, (s, fun t => B t ω) ∈ NiceSolution a ρL ρR := by
  by_cases hs : GoodWord ρL ρR s
  swap
  · exact ae_of_all _ fun ω h => absurd h hs
  have hBm : Measurable fun ω (t : ℝ≥0) => B t ω :=
    measurable_pi_iff.2 fun t => (hB.2.1 t).mono (𝓕.le t) le_rfl
  have hpos : HasPosLife a ρL ρR P B := hasPosLife ha hB.1.toIsPreBrownianReal hBm
  have hbad : ∀ᵐ ω ∂P, ∀ N : ℕ, (codeProc a ρL ρR s B ω).2 ∉ BadSet ρL ρR N := by
    rw [ae_all_iff]
    exact fun N => measure_eq_zero_iff_ae_notMem.1 (measure_badSet_eq_zero hpos hs hB hBc N)
  have hev := isIntegratedSLEEvolution_codeProc hpos hs hB hBc
  filter_upwards [hpos s hs, hbad, hev.ae_tendsto_threshold ha] with ω h0 hN hth
  intro _
  have hz : cζ (codeProc a ρL ρR s B ω) = lifeProc a ρL ρR s B ω :=
    congrArg (fun q => q.2.2)
      (maxCode_mem (a := a) (ρL := ρL) (ρR := ρR) hs.1 (uc_enc_of_continuous (hBc ω))).2
  change 0 < cζ (codeProc a ρL ρR s B ω) ∧
    (∀ N : ℕ, (codeProc a ρL ρR s B ω).2 ∉ BadSet ρL ρR N) ∧
    (cζ (codeProc a ρL ρR s B ω) < ⊤ → Conv (codeProc a ρL ρR s B ω))
  have h0' : 0 < cζ (codeProc a ρL ρR s B ω) := by rw [hz]; exact h0
  refine ⟨h0', hN, fun hfin => ?_⟩
  set T := (cζ (codeProc a ρL ρR s B ω)).toNNReal with hTdef
  have hT : (T : ℝ≥0∞) = cζ (codeProc a ρL ρR s B ω) := ENNReal.coe_toNNReal hfin.ne
  have hT0 : 0 < T := by
    have : (0 : ℝ≥0∞) < T := by rw [hT]; exact h0'
    exact_mod_cast this
  obtain ⟨w₀, vL₀, vR₀, ht, -⟩ := hth T hT0 (hT.trans hz)
  exact (conv_of_tendsto hT0 hT (q := (w₀, vL₀, vR₀)) ht).1

/-- **The solution from a random word at a stopping time.** -/
theorem ae_solution_random_word (ha : 0 < a) [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω)) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) {p : Ω → MWord nL nR}
    (hp : Measurable[hT.measurableSpace] p) (hgood : ∀ᵐ ω ∂P, GoodWord ρL ρR (p ω)) :
    ∀ᵐ ω ∂P,
      IsIntegratedSLEPath a (p ω).1 (p ω).2 ρL ρR
          (cw (maxCode a ρL ρR (p ω) (enc (smPath B T ω))))
          (cvL (maxCode a ρL ρR (p ω) (enc (smPath B T ω))))
          (cvR (maxCode a ρL ρR (p ω) (enc (smPath B T ω)))) (smPath B T ω)
          (lifeMax a ρL ρR (p ω) (enc (smPath B T ω))) ∧
        0 < lifeMax a ρL ρR (p ω) (enc (smPath B T ω)) ∧
        ∀ T' : ℝ≥0, 0 < T' → (T' : ℝ≥0∞) = lifeMax a ρL ρR (p ω) (enc (smPath B T ω)) →
          ∃ q : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ),
            Tendsto (stateAt (maxCode a ρL ρR (p ω) (enc (smPath B T ω)))) (𝓝[<] T') (𝓝 q) ∧
              ForceWord.ThresholdCondition ρL ρR q.1 q.2.1 q.2.2 := by
  have h := ae_mem_of_strongMarkov hB hBc hT hp (measurableSet_niceSolution (a := a) (ρL := ρL)
    (ρR := ρR)) (ae_niceSolution_word ha hB hBc)
  filter_upwards [h, hgood] with ω hS hg
  set g : ℝ≥0 → ℝ := smPath B T ω with hgdef
  have hgc : Continuous g := ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨h0, hN, hconvfin⟩ := hS hg
  change 0 < cζ (maxCode a ρL ρR (p ω) (enc g)) at h0
  change ∀ N : ℕ, (maxCode a ρL ρR (p ω) (enc g)).2 ∉ BadSet ρL ρR N at hN
  change cζ (maxCode a ρL ρR (p ω) (enc g)) < ⊤ → Conv (maxCode a ρL ρR (p ω) (enc g))
    at hconvfin
  have hmem := maxCode_mem (a := a) (ρL := ρL) (ρR := ρR) hg.1 (uc_enc_of_continuous hgc)
  set x := maxCode a ρL ρR (p ω) (enc g) with hx
  have hproj := hmem.2
  simp only [lProj, Prod.mk.injEq] at hproj
  obtain ⟨hw, hb, hz⟩ := hproj
  have hthr : ∀ (_ : 0 < cζ x) (_ : cζ x < ⊤) (_ : Conv x),
      ForceWord.ThresholdCondition ρL ρR (limW x) (limVL x) (limVR x) := by
    intro h1 h2 hc
    by_contra hthr
    obtain ⟨N, hN'⟩ := ENNReal.exists_nat_gt h2.ne
    exact hN N ⟨h1, hN', hc, hthr⟩
  have key := isIntegratedSLEPath_of_lRel hmem.1 (fun h => absurd h h0.ne') hthr
  have hwL : wordL x = (p ω).1 := congrArg Prod.fst hw
  have hwR : wordR x = (p ω).2 := congrArg Prod.snd hw
  have hcb : cb x = g := by
    unfold cb
    rw [hb, dec_enc_of_continuous hgc]
  rw [hwL, hwR, hcb, hz] at key
  refine ⟨key, hz ▸ h0, fun T' hT0 hT' => ?_⟩
  have hT'' : (T' : ℝ≥0∞) = cζ x := hT'.trans hz.symm
  have hfin : cζ x < ⊤ := by rw [← hT'']; exact ENNReal.coe_lt_top
  have hc := hconvfin hfin
  exact ⟨limState x, tendsto_of_conv hmem.1.1.continuousOn_stateAt hT'' hc,
    hthr h0 hfin hc⟩

variable (a ρL ρR) in
/-- The driver and the lifetime of the solution from a good word lie in the Borel trace set. -/
def TraceSolution : Set (MWord nL nR × (ℝ≥0 → ℝ)) :=
  {p | GoodWord ρL ρR p.1 →
    (cw (maxCode a ρL ρR p.1 (enc p.2)), cζ (maxCode a ρL ρR p.1 (enc p.2))) ∈ traceSet}

theorem measurableSet_traceSolution :
    MeasurableSet (TraceSolution (nL := nL) (nR := nR) a ρL ρR) := by
  have hc : Measurable fun p : MWord nL nR × (ℝ≥0 → ℝ) => maxCode a ρL ρR p.1 (enc p.2) := by
    have h := (measurable_maxCode (a := a) (ρL := ρL) (ρR := ρR)).comp
      (f := fun p : MWord nL nR × (ℝ≥0 → ℝ) => (p.1, enc p.2))
      (measurable_fst.prodMk (measurable_enc.comp measurable_snd))
    simpa only [Function.comp_def] using h
  have hw : Measurable fun p : MWord nL nR × (ℝ≥0 → ℝ) => cw (maxCode a ρL ρR p.1 (enc p.2)) := by
    refine measurable_pi_iff.2 fun t => ?_
    have h := (measurable_cw_real (nL := nL) (nR := nR)).comp
      (f := fun p : MWord nL nR × (ℝ≥0 → ℝ) => (maxCode a ρL ρR p.1 (enc p.2), (t : ℝ)))
      (hc.prodMk measurable_const)
    simpa only [Function.comp_def, Real.toNNReal_coe] using h
  have h1 : MeasurableSet {p : MWord nL nR × (ℝ≥0 → ℝ) | GoodWord ρL ρR p.1} :=
    measurableSet_goodWord.preimage measurable_fst
  have h2 := measurableSet_traceSet.preimage (hw.prodMk (measurable_cζ.comp hc))
  have e : TraceSolution (nL := nL) (nR := nR) a ρL ρR =
      {p | GoodWord ρL ρR p.1}ᶜ ∪ (fun p : MWord nL nR × (ℝ≥0 → ℝ) =>
        (cw (maxCode a ρL ρR p.1 (enc p.2)), cζ (maxCode a ρL ρR p.1 (enc p.2)))) ⁻¹' traceSet := by
    ext p
    simp only [TraceSolution, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage,
      imp_iff_not_or]
  rw [e]
  exact h1.compl.union h2

theorem ae_traceSolution_word {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (ha : 0 < a) [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (s : MWord nL nR) : ∀ᵐ ω ∂P, (s, fun t => B t ω) ∈ TraceSolution a ρL ρR := by
  by_cases hs : GoodWord ρL ρR s
  swap
  · exact ae_of_all _ fun ω h => absurd h hs
  have hBm : Measurable fun ω (t : ℝ≥0) => B t ω :=
    measurable_pi_iff.2 fun t => (hB.2.1 t).mono (𝓕.le t) le_rfl
  have hpos : HasPosLife a ρL ρR P B := hasPosLife ha hB.1.toIsPreBrownianReal hBm
  have hev := isIntegratedSLEEvolution_codeProc hpos hs hB hBc
  filter_upwards [ae_isIntegratedSLEPath_codeProc hpos hs hB hBc, hev.ae_tendsto_threshold ha,
    InteractingSLE.Seal.Final.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace (ha := ha)
      (hF := hs.2.1) (hE := hev)] with ω hpath hth htr
  intro _
  have hz : cζ (codeProc a ρL ρR s B ω) = lifeProc a ρL ρR s B ω :=
    congrArg (fun q => q.2.2)
      (maxCode_mem (a := a) (ρL := ρL) (ρR := ρR) hs.1 (uc_enc_of_continuous (hBc ω))).2
  change (cw (codeProc a ρL ρR s B ω), cζ (codeProc a ρL ρR s B ω)) ∈ traceSet
  rw [hz]
  obtain ⟨hw0, -, -, hwc, -⟩ := hpath
  refine (mem_traceSet_iff hwc hw0 fun h0 hfin => ?_).2 htr.2
  set T := (lifeProc a ρL ρR s B ω).toNNReal with hTdef
  have hT : (T : ℝ≥0∞) = lifeProc a ρL ρR s B ω := ENNReal.coe_toNNReal hfin.ne
  have hT0 : 0 < T := by
    have : (0 : ℝ≥0∞) < T := by rw [hT]; exact h0
    exact_mod_cast this
  obtain ⟨w₀, vL₀, vR₀, ht, -⟩ := hth T hT0 hT
  exact ⟨w₀, ht.fst_nhds⟩

/-- **The solution from a random word has a generating trace**, which goes to infinity when the
lifetime is infinite. -/
theorem ae_trace_random_word {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (ha : 0 < a) [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) {p : Ω → MWord nL nR}
    (hp : Measurable[hT.measurableSpace] p) (hgood : ∀ᵐ ω ∂P, GoodWord ρL ρR (p ω)) :
    ∀ᵐ ω ∂P, TraceEvent (cw (maxCode a ρL ρR (p ω) (enc (smPath B T ω))))
      (lifeMax a ρL ρR (p ω) (enc (smPath B T ω))) := by
  have h := ae_mem_of_strongMarkov hB hBc hT hp (measurableSet_traceSolution (a := a) (ρL := ρL)
    (ρR := ρR)) (ae_traceSolution_word ha hB hBc)
  filter_upwards [h, hgood, ae_solution_random_word ha hB hBc hT hp hgood] with ω hS hg hsol
  obtain ⟨hpath, -, hlim⟩ := hsol
  have hgc : Continuous (smPath B T ω) :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hz : cζ (maxCode a ρL ρR (p ω) (enc (smPath B T ω)))
      = lifeMax a ρL ρR (p ω) (enc (smPath B T ω)) :=
    congrArg (fun q => q.2.2)
      (maxCode_mem (a := a) (ρL := ρL) (ρR := ρR) hg.1 (uc_enc_of_continuous hgc)).2
  have hm := hS hg
  change (cw (maxCode a ρL ρR (p ω) (enc (smPath B T ω))),
    cζ (maxCode a ρL ρR (p ω) (enc (smPath B T ω)))) ∈ traceSet at hm
  rw [hz] at hm
  obtain ⟨hw0, -, -, hwc, -⟩ := hpath
  refine (mem_traceSet_iff hwc hw0 fun h0 hfin => ?_).1 hm
  set T' := (lifeMax a ρL ρR (p ω) (enc (smPath B T ω))).toNNReal with hTdef
  have hT' : (T' : ℝ≥0∞) = lifeMax a ρL ρR (p ω) (enc (smPath B T ω)) :=
    ENNReal.coe_toNNReal hfin.ne
  have hT0 : 0 < T' := by
    have : (0 : ℝ≥0∞) < T' := by rw [hT']; exact h0
    exact_mod_cast this
  obtain ⟨q, ht, -⟩ := hlim T' hT0 hT'
  exact ⟨q.1, ht.fst_nhds⟩

end IGBlueprint.PrintedIV

