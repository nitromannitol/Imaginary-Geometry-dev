import IGBlueprint.Lib.N37_3Select

/-! Build a graph with the stopped conditional kernel by disjointing the cap events. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Cy

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Ed IGBlueprint.Lib.N37_3Kl
open IGBlueprint.Lib.N37_3Gr IGBlueprint.Lib.N37_3Rs IGBlueprint.Lib.N37_3K0

theorem core_of_carries {d : RootData} {v : ℂ → ℝ} (hd : d.valid v)
    (E : Exhaust d.I) {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j))
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z)
    (hdet : Carries d v E w) : N37_3.Core d v := by
  have hp : IsProbabilityMeasure (gffLaw hWin v) :=
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (locInt_of_harmonic hd.2.2.2.2.2.2.1)
  obtain ⟨G, hGm, hc, htr, hW0, href, -, hloc⟩ := exists_graph_ref hd
  obtain ⟨G', hG'm, hG'e⟩ := exists_measurable_glueG hd hGm hc htr hloc E hw hwK
  have hgraph : ∀ᵐ h ∂gffLaw hWin v, d.trace (G' h) := by
    filter_upwards [hG'e, ae_trace_glueG hd hc htr hloc E hw hwK] with h h1 h2
    rw [h1]
    exact h2
  refine ⟨G', hG'm, hgraph, ?_, ?_⟩
  swap
  ·
    intro N hN hNI
    obtain ⟨f, hf, hfe⟩ := ae_edge_glueG hd hc htr hloc E hw hwK hN hNI
    refine ⟨f, hf, ?_⟩
    filter_upwards [hG'e, hfe] with h h1 h2
    rw [h1]
    exact h2
  obtain ⟨Mj, hm⟩ := cap_means hd hw
  obtain ⟨J, heq, hJ⟩ := choose_cap E
  let M := fun a => Mj (J a) a
  have hMp : ∀ a, IsProbabilityMeasure (gffLaw hWin (M a)) := fun a =>
    N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (locInt_of_harmonic (hm (J a) a).1)
  refine kernel_glue_indexed hd hGm hc htr hloc E hw hwK hG'm hG'e (Mj := Mj) (M := M)
    (fun j a ha => congrArg (fun i => Mj i a) (heq j a ha)) hMp ?_ ?_
  · obtain ⟨ψ, b, c, ⟨ns, hns, hψ⟩, hfast, hcap⟩ :=
      N37_3Gd.cap_laws_ref hd E hwK hw hGm hW0 href hc htr
    refine hcap (M := Mj) ?_
    intro j a ha
    have hU : Harmonic H (v - d.word.mean d.k) := fun z hz =>
      (hd.2.2.2.2.2.2.1 z hz).sub (N37_3A.harmonic_mean d.word d.k z hz)
    have hi := hS_chartS hU (hw j).1 (hw j).2.1 a
    exact (law_potF (locInt_meanK d.k d.word) (measurable_integral_meanK d.k d.word)
      d.k (c j) (hw j).1 (hw j).2.1 (hns j) (hψ j) (hfast j)
      (locInt_corr hd (hw j)) ha hi.1 hi.2).trans (hm j a).2.2
  · intro s hsm Q Z hZae
    have hLn : NullMeasurableSet {h | (s h : ℝ≥0∞) < (G' h).life} (gffLaw hWin v) :=
      nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hsm)
        (PathMeasurable.measurable_life.comp hG'm).aemeasurable
    have hboth : ∀ᵐ h ∂Q, AllCont (Z h) ∧ d.carried v (Z h) (Z h).life.toNNReal (M (Z h)) := by
      filter_upwards [ae_restrict_mem₀ hLn, ae_restrict_of_ae hG'e,
        ae_restrict_of_ae (ae_goodEx hd hc htr hloc E hw hwK)] with h hs h1 hg
      change (s h : ℝ≥0∞) < (G' h).life at hs
      dsimp only [Z, M]
      rw [h1] at hs ⊢
      exact selected_carried hdet (Mj := Mj) (fun j a => (hm j a).2.1) hJ
        (b := capG (d := d) (v := v) G w h) (fun j => hc _) hg.2.1 hg.1 hg.2.2 hs
    exact ae_map_continuous_stage hZae (hboth.mono fun _ h => h.1)
      (p := fun a => d.carried v a a.life.toNNReal (M a)) (hboth.mono fun _ h => h.2)

theorem core_of_deterministic
    (h : ∀ (d : RootData) (v : ℂ → ℝ), d.valid v →
      ∀ (E : Exhaust d.I) (w : ℕ → ℂ → ℝ), (∀ j, Cutoff (w j)) →
        (∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) → Carries d v E w)
    (d : RootData) (v : ℂ → ℝ) (hd : d.valid v) : N37_3.Core d v := by
  obtain ⟨E⟩ := N37_3Mu.exists_exhaust hd.2.1 hd.2.2.1 hd.2.2.2.1
  obtain ⟨w, hw, hwK⟩ := exists_cutoffsEx hd E
  exact core_of_carries hd E hw hwK (h d v hd E w hw hwK)

end IGBlueprint.Lib.N37_3Cy
