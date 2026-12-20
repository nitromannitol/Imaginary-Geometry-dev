import IGBlueprint.Lib.N4_5ZU
import IGBlueprint.Lib.N4_5ZW

/-! Assemble the pocket field law from a common observable mean and support events. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ZX

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZU IGBlueprint.Lib.N4_5ZW

/-- Once the means and support events are observable, the stopped Gaussian conditional laws
determine the kernel for every ready word. -/
theorem C2_of_observations {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    (M : Curve → ℂ → ℝ)
    (hM : ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (Vs w c) ∧
      ∀ p : Pocket, p.eligible w c → PointMean k w p (M c))
    (hm : ∀ s j, Measurable fun c => ∫ z, M c z * ψt s j z)
    (hE : ∀ s, NullMeasurableSet {c : Curve | ob s ⊆ Vs w c} ((paired k w).map Prod.fst)) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  have : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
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
  refine C2_of_pocketChar M hM (ae_all_iff.2 fun s => ae_all_iff.2 fun j => ?_)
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

/-- For a legal word, the support-event observation follows from C3. -/
theorem C2_legal_of_observable_mean {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    (hl : w.legal) (M : Curve → ℂ → ℝ)
    (hM : ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (Vs w c) ∧
      ∀ p : Pocket, p.eligible w c → PointMean k w p (M c))
    (hm : ∀ s j, Measurable fun c => ∫ z, M c z * ψt s j z) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) :=
  C2_of_observations hk hw M hM hm (N4_5ZT.nullMeasurableSet_cover_legal hk hw hl)

end IGBlueprint.Lib.N4_5ZX
