import IGBlueprint.Lib.N4_5ObservableMean
import IGBlueprint.Lib.N4_5ZX
import IGBlueprint.Lib.N5_2Ready

/-! The conditional law of the field given a legal chord: pocket fields, and Gaussian characters
at every test supported off the chord. The first proof repeats the character computation of
`N4_5ZX.C2_of_observations`, which does not export the characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZU IGBlueprint.Lib.N4_5ZW

theorem char_of_observations {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    (M : Curve → ℂ → ℝ)
    (hM : ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (Vs w c) ∧
      ∀ p : Pocket, p.eligible w c → PointMean k w p (M c))
    (hm : ∀ s j, Measurable fun c => ∫ z, M c z * ψt s j z)
    (hE : ∀ s, NullMeasurableSet {c : Curve | ob s ⊆ Vs w c} ((paired k w).map Prod.fst))
    [IsFiniteMeasure (paired k w)] :
    ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ s k', ob s ⊆ Vs w c →
      ∫ u, Complex.exp (Complex.I * (u (ψt s k') : ℂ)) ∂(paired k w).condKernel c =
        gCF (offTr c) (M c) (ψt s k') := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have : IsProbabilityMeasure e.law := hSC.1
  have hhm : Measurable h := hSC.2.1.2.1
  obtain ⟨-, r, hann, hstop⟩ := n2_2 k w hk.1 hw.1 e.law F X B h hSC
  obtain ⟨R, hR, hRae⟩ := hann hw
  have hS := runMax_stop hR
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
  have hMZ : ∀ᵐ ω ∂e.law, LocallyIntegrableOn (M (Z ω)) (Vs w (Z ω)) ∧
      ∀ p : Pocket, p.eligible w (Z ω) → PointMean k w p (M (Z ω)) :=
    ae_of_ae_map hZm.aemeasurable (hZlaw.symm ▸ hM)
  have hMp : ∀ᵐ ω ∂e.law, ∀ p : Pocket, p.eligible w (X ω).path → PointMean k w p (M (Z ω)) := by
    filter_upwards [hZe, hMZ] with ω he hω
    rw [← he]
    exact hω.2
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun j => ?_
  let Φ := ψt s j
  have hg : Measurable fun c => gCF (offTr c) (M c) Φ := by
    simp only [gCF_eq]
    exact continuous_charGaussian.measurable.comp
      ((hm s j).prodMk (N4_5M.measurable_cov_offTr Φ Φ))
  have hgi : Integrable ((fun c => gCF (offTr c) (M c) Φ) ∘ Z) e.law :=
    Integrable.of_bound (hg.comp hZm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_gCF_le (offTr_sub (Z ω)) (M (Z ω)) Φ)
  have hf : Measurable fun u : HField => cis (u Φ) := by
    convert measurable_cexp Φ using 1
    funext u
    simp [cis, mul_comm]
  have hfi : Integrable ((fun u : HField => cis (u Φ)) ∘ h) e.law :=
    Integrable.of_bound (hf.comp hhm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_cis_le (h ω Φ))
  have hmean := mean_end_in_union hk hw hSC hXm hfg r hS hmono hSl hSt hMp Φ (tsupport_ψt s j)
  have hchar := condChar_end hSC hfg r hS hmono hSl hSt hG Φ
  have hkern := ae_condKernel_on hle hZA hhm hPair (hE s) hf hfi hg hgi (by
    filter_upwards [hmean, hchar, hZe, hMZ] with ω hmω hcω he hloc hcov
    have hcov' : ob s ⊆ Vs w (X ω).path := by rwa [← he]
    have hloc' : LocallyIntegrableOn (M (Z ω)) (Vs w (X ω).path) := by
      rw [← he]
      exact hloc.1
    exact hcω.trans (by rw [hmω hcov' hloc', ← he, gCF_eq]))
  filter_upwards [hkern] with c hc hsub
  simpa only [cis, mul_comm] using hc hsub

/-- The characters at the countable family determine the character at every test. -/
theorem char_all {U W : TopologicalSpace.Opens ℂ} (hUH : (U : Set ℂ) ⊆ QuantumZipper.H)
    (hWU : W ≤ U) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m W) {μ : Measure HField}
    [IsFiniteMeasure μ]
    (hchar : ∀ s j, ob s ⊆ W →
      ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂μ = gCF U m (ψt s j))
    (Φ : HTest) (hΦ : tsupport (Φ : ℂ → ℝ) ⊆ W) :
    ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ = gCF U m Φ := by
  obtain ⟨s, hKs, hsW⟩ := exists_ob W.isOpen Φ.hasCompactSupport.isCompact hΦ
  obtain ⟨ν, hνP, hcf, -⟩ := exists_gLaw hUH (locInt_ind hm hsW)
  have hobW : ob s ⊆ W := (ob_sub_Kc s).trans hsW
  have hch : ∀ j, ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂μ =
      ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂ν := fun j => by
    rw [hchar s j hobW, hcf]
    simp only [gCF, integral_ind (tsupport_ψt s j)]
  have h1 := map_eq_of_char s hch (fun _ : Unit => Φ) fun _ z hz => ⟨hKs hz, hUH (hWU (hΦ hz))⟩
  have hE : Measurable fun (u : HField) (_ : Unit) => u Φ :=
    measurable_pi_iff.2 fun _ => LQGMetric.measurable_distOn_apply _
  have hF : Measurable fun x : Unit → ℝ => Complex.exp (Complex.I * (x () : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_pi_apply _)))
  have h2 := congrArg (fun ρ => ∫ x : Unit → ℝ, Complex.exp (Complex.I * (x () : ℂ)) ∂ρ) h1
  simp only [integral_map hE.aemeasurable hF.aestronglyMeasurable] at h2
  rw [h2, hcf]
  simp only [gCF, integral_ind hKs]

/-- **The field given a legal chord.** -/
theorem single_char {k : ℝ} {w : Word} (hk : ordinary k) (hl : w.legal)
    [IsFiniteMeasure (paired k w)] :
    ∃ M : Curve → ℂ → ℝ, Measurable (fun x : ℂ × Curve => M x.2 x.1) ∧
      ∀ᵐ c ∂chordal k w, LocallyIntegrableOn (M c) (offTr c) ∧
        (∀ p : Pocket, p.ofChord c → PointMean k w p (M c)) ∧
        PocketFields k w c ((paired k w).condKernel c) ∧
        ∀ Φ : HTest, tsupport (Φ : ℂ → ℝ) ⊆ offTr c →
          ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired k w).condKernel c =
            gCF (offTr c) (M c) Φ := by
  have hw := N5_2.ready_of_legal hl
  obtain ⟨M, hMm, hM, hm⟩ := N4_5ObservableMean.exists_observable_mean hk hw
  have hc := char_of_observations hk hw M hM (fun s j => hm (ψt s j))
    (N4_5ZT.nullMeasurableSet_cover_legal hk hw hl)
  have hV := ae_Vs_legal hk hw hl
  rw [N4_5ZT.paired_fst hk.1 hw.1] at hM hc
  refine ⟨M, hMm, ?_⟩
  filter_upwards [hM, hc, hV] with c h1 h2 h3
  have hG := zbgff_of_char (U := offTr c) (W := VsO w c) (offTr_sub c) (Vs_sub w c)
    (isOpen_offTr_diff_Vs w c) h1.1 h2
  refine ⟨?_, fun p hp => h1.2 p ⟨hp, Or.inr (Or.inl hl)⟩,
    pocketFields_on (VsO w c) (M c) (fun z hz => offTr_sub c (Vs_sub w c hz))
    (fun p hp => mem_Vs hp) (fun p hp => isOpen_Vs_diff hp) hG
    (fun p hp => pocketMean_of_point hp.1 (h1.2 p hp)), ?_⟩
  · have := h1.1
    rw [h3] at this
    exact this
  · refine char_all (U := offTr c) (W := offTr c) (offTr_sub c) le_rfl ?_ fun s j hs => h2 s j ?_
    · have := h1.1
      rw [h3] at this
      exact this
    · rw [h3]; exact hs

end IGBlueprint.Lib.N5_3Fin
