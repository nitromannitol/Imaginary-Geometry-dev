import IGBlueprint.Lib.N18_1FinChrFacts
import IGBlueprint.Lib.N18_1FinChrLim
import IGBlueprint.Lib.N5_3FinChar

/-!
# Node 18.1: the field given the critical path

`char_of_mean` repeats the character computation of `N5_3FinChar` for any positive parameter and any
ready word whose negative weights sum to more than minus two on each side, once the means of
almost every stage converge at the closing times (`MeanConv`). The mean is the Borel mean `meanObs` of
the stage read off the path. With `MeanLimit` it gives the step `CritChar` (`critChar`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5K
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZW IGBlueprint.Lib.N4_5MeanObserve

/-- The paths that avoid a finite union of balls in the half-plane form a measurable event. -/
theorem measurableSet_cover (s : Finset (ℚ × ℚ × ℚ)) :
    MeasurableSet {c : Curve | ob s ⊆ (offTr c : Set ℂ)} := by
  by_cases hs : ob s ⊆ QuantumZipper.H
  · have e : {c : Curve | ob s ⊆ (offTr c : Set ℂ)} =
        {c : Curve | (c.finiteTrace ∩ ob s).Nonempty}ᶜ := by
      ext c
      simp only [mem_ofPred_eq, mem_compl_iff]
      refine ⟨fun h ⟨z, hz, hzs⟩ => (h hzs).2 hz, fun h z hz => ⟨hs hz, fun hc => h ⟨z, hc, hz⟩⟩⟩
    rw [e]
    exact (measurableSet_meet (isOpen_ob s)).compl
  · rw [show {c : Curve | ob s ⊆ (offTr c : Set ℂ)} = ∅ from
      eq_empty_of_forall_notMem fun c hc => hs (Subset.trans hc (offTr_sub_H c))]
    exact MeasurableSet.empty

section

variable {k : ℝ} {w : Word} {G : Curve → Stage}

/-- The Borel mean of the stage read by `G`. -/
def lineMean (k : ℝ) (w : Word) (G : Curve → Stage) (c : Curve) (z : ℂ) : ℝ :=
  meanObs k w (z, G c)

theorem measurable_lineMean (hG : Measurable G) :
    Measurable fun x : ℂ × Curve => lineMean k w G x.2 x.1 :=
  (measurable_meanObs k w).comp (measurable_fst.prodMk (hG.comp measurable_snd))

/-- The joint law of path and field is a probability measure. -/
theorem isProb_paired (hk : 0 < k) (hw : w.ordered) : IsProbabilityMeasure (paired k w) := by
  obtain ⟨e, X, h, ⟨-, ⟨F, B, hSC⟩, -⟩, hXh, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists
  have : IsProbabilityMeasure e.law := hSC.1
  have : IsProbabilityMeasure (coupled k w) :=
    hlaw ▸ (Measure.isProbabilityMeasure_map_iff hXh).2 this
  exact (Measure.isProbabilityMeasure_map_iff (aem_pair hk hw)).2 this

/-- **The Gaussian characters of the field given the path**, at the countable family of tests. -/
theorem char_countable (hk : 0 < k) (hw : w.ready) (hL : -2 < ∑ i, min (w.ρL i) 0)
    (hR : -2 < ∑ i, min (w.ρR i) 0) (hM : ∀ᵐ a ∂stageLaw k w, MeanConv k w a)
    (hGm : Measurable G) (hGa : ∀ᵐ a ∂stageLaw k w, G a.path = a) [IsFiniteMeasure (paired k w)] :
    ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ s j, ob s ⊆ (offTr c : Set ℂ) →
      ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂(paired k w).condKernel c =
        gCF (offTr c) (lineMean k w G c) (ψt s j) := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk w hw.1).1.exists
  have : IsProbabilityMeasure e.law := hSC.1
  have hhm : Measurable h := hSC.2.1.2.1
  have hXlaw := N4_5ZN.map_stageLaw hk hw.1 hSC hXm hfg
  have hfX := ae_of_ae_map hXm.aemeasurable (hXlaw.symm ▸ ae_fine hk hw.1 hL hR)
  have hMX := ae_of_ae_map hXm.aemeasurable (hXlaw.symm ▸ hM)
  have hGX := ae_of_ae_map hXm.aemeasurable (hXlaw.symm ▸ hGa)
  obtain ⟨-, r, hann, hstop⟩ := n2_2 k w hk hw.1 e.law F X B h hSC
  obtain ⟨R, hRs, hRae⟩ := hann hw
  have hS := runMax_stop hRs
  have hmono := runMax_le_succ R
  have hSl : ∀ n, ∀ᵐ ω ∂e.law, runMax R n ω < (X ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂e.law, Tendsto (fun n => runMax R n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω hω
    rw [show (fun n => runMax R n ω) = fun n => R n ω from funext (runMax_eq hω.1)]
    exact hω.2.2
  have hA : ∀ n, ∃ Mn : e.space → HField, GreenGiven e.law (hS n).measurableSpace h Mn
      fun ω => offAt (X ω) (runMax R n ω) := fun n => by
    obtain ⟨-, -, -, Mn, hG, -⟩ := hstop (runMax R n) (hS n) (hSl n)
    exact ⟨Mn, hG⟩
  choose Mn hG using hA
  obtain ⟨Z, hZA, hZe⟩ :=
    N4_5N.exists_path_measurable hSC hXm hfg r (runMax R) hS hmono hSl hSt
  have hle : (⨆ n, (hS n).measurableSpace) ≤ e.sigma :=
    iSup_le fun n => (hS n).measurableSpace_le
  have hZm : Measurable Z := hZA.mono hle le_rfl
  have hPair : e.law.map (fun ω => (Z ω, h ω)) = paired k w := by
    have ha := aem_pair hk hw.1
    rw [← hlaw] at ha
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable ha (hXm.prodMk hhm).aemeasurable]
    apply Measure.map_congr
    filter_upwards [hZe] with ω hω
    simp only [Function.comp_apply, hω]
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun j => ?_
  let Φ := ψt s j
  have hm : Measurable fun c => ∫ z, lineMean k w G c z * Φ z :=
    InteractingSLE.Coupling.measurable_integral_param ((measurable_lineMean hGm).mul
      (Φ.continuous.measurable.comp measurable_fst))
  have hg : Measurable fun c => gCF (offTr c) (lineMean k w G c) Φ := by
    simp only [gCF_eq]
    exact continuous_charGaussian.measurable.comp
      (hm.prodMk (N4_5M.measurable_cov_offTr Φ Φ))
  have hgi : Integrable ((fun c => gCF (offTr c) (lineMean k w G c) Φ) ∘ Z) e.law :=
    Integrable.of_bound (hg.comp hZm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_gCF_le (offTr_sub (Z ω)) (lineMean k w G (Z ω)) Φ)
  have hf : Measurable fun u : HField => cis (u Φ) := by
    convert measurable_cexp Φ using 1
    funext u
    simp [cis, mul_comm]
  have hfi : Integrable ((fun u : HField => cis (u Φ)) ∘ h) e.law :=
    Integrable.of_bound (hf.comp hhm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_cis_le (h ω Φ))
  have hmean := mean_union hk hw hSC (hfX.mono fun _ h => h.1) hMX r hS hmono hSl hSt Φ
    (tsupport_ψt s j)
  have hchar := condChar_end hSC hfg r hS hmono hSl hSt hG Φ
  have hkern := ae_condKernel_on hle hZA hhm hPair (measurableSet_cover s).nullMeasurableSet hf hfi
    hg hgi (by
      filter_upwards [hmean, hchar, hZe, hGX] with ω hmω hcω he hGω hcov
      have hcov' : ob s ⊆ (offTr (X ω).path : Set ℂ) := by rw [← he]; exact hcov
      have hG' : G (Z ω) = X ω := by rw [he]; exact hGω
      refine hcω.trans ?_
      rw [hmω hcov', gCF_eq, he]
      unfold lineMean
      rw [hGω])
  filter_upwards [hkern] with c hc hsub
  simpa only [cis, mul_comm] using hc hsub

/-- **The field given the path of a stage whose means converge.** -/
theorem char_of_mean (hk : 0 < k) (hw : w.ready) (hL : -2 < ∑ i, min (w.ρL i) 0)
    (hR : -2 < ∑ i, min (w.ρR i) 0) (hM : ∀ᵐ a ∂stageLaw k w, MeanConv k w a) :
    ∃ M : Curve → ℂ → ℝ, Measurable (fun x : ℂ × Curve => M x.2 x.1) ∧
      (∀ᵐ a ∂stageLaw k w, ∀ z ∈ offTr a.path,
        Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 (M a.path z))) ∧
      ∀ᵐ c ∂chordal k w, LocallyIntegrableOn (M c) (offTr c) ∧
        ∀ [IsFiniteMeasure (paired k w)] (Φ : HTest), tsupport (Φ : ℂ → ℝ) ⊆ offTr c →
          ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired k w).condKernel c =
            gCF (offTr c) (M c) Φ := by
  obtain ⟨G, hGm, hGa, hmap, hpath⟩ := exists_line_reader hk hw.1 hL hR
  have hf := ae_fine hk hw.1 hL hR
  have := isProb_paired hk hw.1
  have hc := char_countable hk hw hL hR hM hGm hGa
  rw [N4_5ZT.paired_fst hk hw.1] at hc
  refine ⟨lineMean k w G, measurable_lineMean hGm, ?_, ?_⟩
  · filter_upwards [hf, hM, hGa] with a ha hMa hG z hz
    unfold lineMean
    rw [hG]
    exact hMa.tendsto ha.1 hz
  · filter_upwards [hc, hpath, ae_of_ae_map hGm.aemeasurable (hmap.symm ▸ hf),
      ae_of_ae_map hGm.aemeasurable (hmap.symm ▸ hM)] with c h1 h2 h3 h4
    have hcont : ContinuousOn (lineMean k w G c) (offTr c) := by
      have h := h4.continuousOn h3.1
      rw [h2] at h
      exact h
    have hloc : LocallyIntegrableOn (lineMean k w G c) (offTr c) :=
      hcont.locallyIntegrableOn (offTr c).isOpen.measurableSet
    exact ⟨hloc, fun Φ hΦ => N5_3Fin.char_all (U := offTr c) (W := offTr c) (offTr_sub c) le_rfl
      hloc h1 Φ hΦ⟩

end

theorem legal_cw (K : ℝ) (hK : narrow K) : (cw K).legal := by
  refine ⟨ordered_cw K, fun s r hr => ?_⟩
  have h : (cw K).cum s r = crit K := by
    cases s
    · show (∑ i : Fin 1, if |(0 : ℝ)| ≤ r then crit K else 0) = crit K
      simp [hr]
    · show (∑ i : Fin 1, if |(0 : ℝ)| ≤ r then crit K else 0) = crit K
      simp [hr]
  rw [h]
  unfold crit
  linarith [hK.1]

/-- **The step `CritChar`.** -/
theorem critChar : CritChar := fun K hK hM =>
  char_of_mean (by linarith [hK.1]) (N5_2.ready_of_legal (legal_cw K hK)) (sum_neg K hK)
    (sum_neg' K hK) hM

end IGBlueprint.Lib.N18_1Fin
