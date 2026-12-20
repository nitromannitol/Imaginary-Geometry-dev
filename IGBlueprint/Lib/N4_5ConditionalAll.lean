import IGBlueprint.Lib.N4_5KernelUnion
import IGBlueprint.Lib.N4_5ObservableMean

/-! The conditional field law on all eligible pockets of every ordinary ready word. The
conditional Gaussian characters are observed at the end of the driving filtration. The mean
is identified on the eligible union by the compact-set transfer and the countable smooth cuts. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ConditionalAll

open IGBlueprint IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_5ZS
open IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5J
open IGBlueprint.Lib.N4_5KernelMean IGBlueprint.Lib.N4_5KernelUnion
open InteractingSLE.Certify2426

/-- The full C2 clause of Section 4.5, for every ordinary ready word. -/
theorem C2 {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  have : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have : IsProbabilityMeasure e.law := hSC.1
  have hhm := hSC.2.1.2.1
  obtain ⟨-, r, hann, hstop⟩ := n2_2 k w hk.1 hw.1 e.law F X B h hSC
  obtain ⟨R, hR, hRae⟩ := hann hw
  let S := runMax R
  have hS := runMax_stop hR
  have hmono := runMax_le_succ R
  have hSl : ∀ n, ∀ᵐ ω ∂e.law, S n ω < (X ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂e.law, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω hω
    have he : (fun n => S n ω) = fun n => R n ω := funext (runMax_eq hω.1)
    rw [he]
    exact hω.2.2
  have hA : ∀ n, ∃ Mn : e.space → HField, GreenGiven e.law (hS n).measurableSpace h Mn
      fun ω => offAt (X ω) (S n ω) := fun n => by
    obtain ⟨-, -, -, Mn, hG, -⟩ := hstop (S n) (hS n) (hSl n)
    exact ⟨Mn, hG⟩
  choose Mn hG using hA
  obtain ⟨Z, hZA, hZe⟩ := N4_5N.exists_path_measurable hSC hXm hfg r S hS hmono hSl hSt
  have hle : (⨆ n, (hS n).measurableSpace) ≤ e.sigma := iSup_le fun n => (hS n).measurableSpace_le
  have hZm : Measurable Z := hZA.mono hle le_rfl
  have hPair : e.law.map (fun ω => (Z ω, h ω)) = paired k w := by
    have ha := aem_pair hk.1 hw.1
    rw [← hlaw] at ha
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable ha (hXm.prodMk hhm).aemeasurable]
    apply Measure.map_congr
    filter_upwards [hZe] with ω hω
    simp only [Function.comp_apply, hω]
  have hZlaw : e.law.map Z = (paired k w).map Prod.fst := by
    rw [← hPair, Measure.map_map measurable_fst (hZm.prodMk hhm)]
    rfl
  obtain ⟨M, -, hM, -⟩ := N4_5ObservableMean.exists_observable_mean hk hw
  have hMp := hM.mono fun _ ha => ha.2
  obtain ⟨G, hGm, hGmap, hGa⟩ := N4_5ObservableMean.exists_stage_reader hk hw
  rw [← N4_5ZT.paired_fst hk.1 hw.1] at hGa
  have hGsample := ae_of_ae_map hZm.aemeasurable (hZlaw.symm ▸ hGa)
  have hXlaw := N4_5ZN.map_stageLaw hk.1 hw.1 hSC hXm hfg
  have hsimple := n2_8 k w hk hw
  rw [← hXlaw] at hsimple
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B) ⟨hSC.1, hSC.2.1.1⟩
  have hGZ : X =ᵐ[e.law] G ∘ Z := by
    filter_upwards [hGsample, hfg, hSC.2.1.1.2.2.2.2, ae_of_ae_map hXm.aemeasurable hsimple,
      htr, hZe, hSl 0] with ω hGω hfgω hinit hs htr he hpos
    obtain ⟨hp, hf, hg, hsG, hW0, htrG, hl⟩ := hGω
    have he' : (X ω).path = (G (Z ω)).path := he.symm.trans hp.symm
    have hlife := (N4_5CapacityRead.life_eta_eq_of_path_eq hfgω.2 hg hs.1 hsG.1 hfgω.1.1 hf.1
      hinit.1 hW0 he').1
    have hposG : (0 : ℝ≥0∞) < (G (Z ω)).life := hlife ▸ (bot_le.trans_lt hpos)
    have hregX : N2_3.Regular w (X ω) := ⟨hfgω.1, hfgω.2, hinit.1, hinit.2.1, hinit.2.2.1⟩
    have hregG : N2_3.Regular w (G (Z ω)) := by
      refine ⟨hf, hg, hW0, ?_, ?_⟩
      · intro i
        obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).1 i
        exact (heq ⟨le_rfl, le_rfl⟩).trans (IsLeftForceImage.apply_zero hv)
      · intro j
        obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).2 j
        exact (heq ⟨le_rfl, le_rfl⟩).trans (IsRightForceImage.apply_zero hv)
    exact N4_5CapacityRead.stage_eq_of_path_eq hregX hregG hs hsG htr.2 htrG he'
  have hmean (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ p : Pocket,
      p.eligible w c → tsupport Φ ⊆ points p.dom → kernelMean k w Φ c = ∫ z, M c z * Φ z := by
    refine mean_of_compacts M Φ fun s hΦ hH hc ⟨z, hz⟩ => ?_
    exact ae_kernel_mean_conn hk hw hSC hXm hfg r hS hmono hSl hSt hZA hZe hPair hGm hGZ hGa
      M hMp Φ (isCompact_Kc s) hc hH hz hΦ
  have hint (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst,
      Integrable (fun u : HField => u Φ) ((paired k w).condKernel c) := by
    have hm : Measurable (fun p : Curve × HField => p.2 Φ) :=
      (LQGMetric.measurable_distOn_apply Φ).comp measurable_snd
    have hi : Integrable (fun p : Curve × HField => p.2 Φ) (paired k w) := by
      rw [← hPair, integrable_map_measure hm.aestronglyMeasurable (hZm.prodMk hhm).aemeasurable]
      exact N4_5T.integrable_eval hSC Φ
    exact hi.condKernel_ae
  have hchar (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst,
      ∫ u, cis (u Φ) ∂(paired k w).condKernel c =
        charGaussian (kernelMean k w Φ c) (QuantumZipper.zeroGFFTestCov (offTr c) Φ Φ) := by
    let f : HField → ℂ := fun u => cis (u Φ)
    have hf : Measurable f := by
      convert measurable_cexp Φ using 1
      funext u
      simp [f, cis, mul_comm]
    have hfi : Integrable (f ∘ h) e.law := Integrable.of_bound (hf.comp hhm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_cis_le (h ω Φ))
    have hi := N4_5T.integrable_eval hSC Φ
    have hce := N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hfi
    have hJ := (N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hi).trans
      (condExp_kernelMean hZm hhm hPair Φ hi)
    have hK := condExp_ae_eq_integral_condDistrib hZm hhm.aemeasurable hf.stronglyMeasurable hfi
    have hKD (μ ν : Measure (Curve × HField)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (e : μ = ν) : μ.condKernel = ν.condKernel := by subst ν; rfl
    have heK : condDistrib h Z e.law = (paired k w).condKernel := by
      rw [condDistrib]
      exact hKD _ _ hPair
    rw [heK] at hK
    have hχ := condChar_end hSC hfg r hS hmono hSl hSt hG Φ
    rw [← hZlaw]
    refine (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun
      (hf.stronglyMeasurable.integral_kernel (κ := (paired k w).condKernel)).measurable
      (continuous_charGaussian.measurable.comp ((measurable_kernelMean Φ).prodMk
        (N4_5M.measurable_cov_offTr Φ Φ))))).2 ?_
    filter_upwards [hce.trans hK, hχ, hJ, hZe] with ω h1 h2 h3 he
    exact h1.symm.trans (h2.trans (by rw [h3, ← he]; rfl))
  refine C2_of_pocketChar M hM (ae_all_iff.2 fun s => ae_all_iff.2 fun j => ?_)
  let Φ := ψt s j
  have hm := mean_of_pocket_cuts M Φ (tsupport_ψt s j) (hM.mono fun _ h => h.1)
    (fun t => hint (cut Φ t)) (fun t => hmean (cut Φ t))
  filter_upwards [hchar Φ, hm] with c hc hm hcov
  rw [gCF_eq, ← hm hcov]
  simpa only [cis, mul_comm] using hc

end IGBlueprint.Lib.N4_5ConditionalAll
