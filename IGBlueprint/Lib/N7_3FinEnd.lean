import IGBlueprint.Lib.N7_3FinRegion

/-!
# Node 7.3: the field law in all surviving regions, and the transfer to the stage

`region_law`: one disintegration of the field given the completed path, together with a reading `G`
of the stage from the path, such that almost surely the field in *every* surviving region of the
stage is a zero-boundary field around the limit of the stage means. `given_of_reader` turns a law
known for this disintegration into a conditional law given the stage.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZS
open IGBlueprint.Lib.N4_5MeanAtTime IGBlueprint.Lib.N4_5KernelMean
open InteractingSLE.Certify2426
open LQGMetric (IsZBGFFProcess)

local notation "BallCode" => ℚ × ℚ × ℚ

/-- The regularity of a stage of the word `w`. -/
structure Facts (w : Word) (a : Stage) : Prop where
  frozen : a.toDrive.frozen w
  gen : a.generated
  simple : N2_8.SimpleStage a
  zero : a.W 0 = 0
  trans : a.toDrive.transports w

/-- **The field in every surviving region, given the completed path.** -/
theorem region_law {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∃ (G : Curve → Stage) (K : Curve → Measure HField), Measurable G ∧
      Given (paired k w) Prod.fst Prod.snd K ∧
      (paired k w).map (fun p => (G p.1, p.2)) = coupled k w ∧
      ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).path = c ∧ Facts w (G c) ∧
        ∀ (D : Window) (m : ℂ → ℝ), EndMean k w (G c) D m →
          IsZBGFFProcess D (offProc D m) (K c) := by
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
  obtain ⟨G, hGm, hGX⟩ := N4_5EndChord.exists_stage_of_chord hk hw hSC hXm hfg
  have hGZ : X =ᵐ[e.law] G ∘ Z := by
    filter_upwards [hGX, hZe] with ω h1 h2
    rw [Function.comp_apply, h2, ← h1]
  have hGmap : ((paired k w).map Prod.fst).map G = stageLaw k w := by
    rw [← hZlaw, Measure.map_map hGm hZm, ← N4_5ZN.map_stageLaw hk.1 hw.1 hSC hXm hfg]
    exact Measure.map_congr hGZ.symm
  have hGF : ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).path = c ∧ Facts w (G c) := by
    have h1 := ae_of_ae_map hGm.aemeasurable
      (hGmap.symm ▸ N4_5StageFacts.ae_stageFacts hk hw hSC hXm hfg)
    have h2 : ∀ᵐ c ∂(paired k w).map Prod.fst, Curve.ofRaw (PathMeasurable.raw (G c)) = c := by
      rw [← hZlaw]
      refine (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun
        (PathMeasurable.measurable_path'.comp hGm) measurable_id)).2 ?_
      filter_upwards [hGZ, hfg, hZe] with ω he hf hz
      change X ω = G (Z ω) at he
      change Curve.ofRaw (PathMeasurable.raw (G (Z ω))) = Z ω
      rw [← he, hz, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hf.2)]
    filter_upwards [h1, h2] with c hc hp
    exact ⟨(PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hc.2.1)).trans hp,
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩⟩
  have hGc : ∀ᵐ c ∂(paired k w).map Prod.fst, Continuous (G c).W := hGF.mono fun c hc => hc.2.frozen.1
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
  have hmean : ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ (s : Finset BallCode)
      (j : InteractingSLE.Restart.RatComb) (t : Finset BallCode) (q : BallCode),
      tsupport (ψt s j) ⊆ Kc t → Kc t ⊆ H → IsPreconnected (Kc t) → ctr q ∈ Kc t →
      Kc t ⊆ (offTr c : Set ℂ) → N4_5ClosingMean.closing (G c) (ctr q) = (G c).life →
      ∃ s' : ℕ → ℝ≥0, (∀ n, (s' n : ℝ≥0∞) < (G c).life) ∧
        Tendsto (fun n => (s' n : ℝ≥0∞)) atTop (𝓝 (G c).life) ∧
        Tendsto (fun n => pairAtTime k w (ψt s j) (G c, s' n)) atTop
          (𝓝 (kernelMean k w (ψt s j) c)) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun j => ae_all_iff.2 fun t => ae_all_iff.2 fun q => ?_
    by_cases hs : tsupport (ψt s j) ⊆ Kc t ∧ Kc t ⊆ H ∧ IsPreconnected (Kc t) ∧ ctr q ∈ Kc t
    · filter_upwards [ae_kernel_mean_end hk hw hSC hXm hfg r hS hmono hSl hSt hZA hZe hPair hGm hGZ
        hGc (ψt s j) (isCompact_Kc t) hs.2.2.1 hs.2.1 hs.2.2.2 hs.1] with c hc _ _ _ _ using hc
    · exact ae_of_all _ fun c h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hs
  refine ⟨G, (paired k w).condKernel, hGm, given_condKernel, ?_, ?_⟩
  · have hm : Measurable fun p : Curve × HField => (G p.1, p.2) :=
      (hGm.comp measurable_fst).prodMk measurable_snd
    rw [← hPair, Measure.map_map hm (hZm.prodMk hhm), ← hlaw]
    apply Measure.map_congr
    filter_upwards [hGZ] with ω hω
    change X ω = G (Z ω) at hω
    simp only [Function.comp_apply, ← hω]
  filter_upwards [hGF, hmean, ae_all_iff.2 fun s => ae_all_iff.2 fun j => hchar (ψt s j)]
    with c hc hm hχ
  refine ⟨hc.1, hc.2, fun D m hD => ?_⟩
  have hsub : (D : Set ℂ) ⊆ offTr c := by have := hD.sub; rwa [hc.1] at this
  have hsplit : IsOpen ((offTr c : Set ℂ) \ D) := by have := hD.split; rwa [hc.1] at this
  refine zbgff_of_char (offTr_sub c) hsub hsplit
    (hD.cont.locallyIntegrableOn D.isOpen.measurableSet) fun s j hsD => ?_
  have hψ := (tsupport_ψt s j).trans hsD
  rw [gCF_eq]
  have hkm : kernelMean k w (ψt s j) c = ∫ z, m z * ψt s j z := by
    by_cases hne : (D : Set ℂ).Nonempty
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨t, hKt, htD, htc, hzt⟩ := exists_Kc D.isOpen hD.conn hz
        (ψt s j).hasCompactSupport hψ
      -- a rational centre of the cover
      obtain ⟨q, hq⟩ : ∃ q : BallCode, ctr q ∈ Kc t := by
        obtain ⟨q, hqt, hzq⟩ := mem_iUnion₂.1 hzt
        refine ⟨q, mem_iUnion₂.2 ⟨q, hqt, ?_⟩⟩
        exact Metric.mem_closedBall_self (dist_nonneg.trans hzq)
      have hqD := htD hq
      have hcl := closing_of_alive (offTr_sub c (hsub hqD)) fun u hu h' =>
        Set.disjoint_left.1 (hD.alive u hu) hqD h'
      obtain ⟨s', h1, h2, h3⟩ := hm s j t q hKt (htD.trans (hsub.trans fun z hz => offTr_sub c hz))
        htc hq (htD.trans hsub) hcl
      exact kernelMean_region hc.2.frozen hc.2.trans hc.2.zero hD (ψt s j) hψ h1 h2 h3
    · have h0 : ∀ z, ψt s j z = 0 := fun z => by
        by_contra hz
        exact hne ⟨z, hψ (subset_tsupport _ hz)⟩
      have h1 : ψt s j = 0 := by ext z; exact h0 z
      simp only [kernelMean, h1, map_zero, integral_zero]
      simp
  rw [← hkm]
  have := hχ s j
  simpa only [cis, mul_comm] using this

end IGBlueprint.Lib.N7_3Fin
