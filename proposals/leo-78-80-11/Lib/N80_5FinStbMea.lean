import IGBlueprint.Lib.N80_5FinLvl
import IGBlueprint.Lib.N79_1LwcMen
import IGBlueprint.Lib.N79_1LwcWin
import IGBlueprint.Lib.N79_1Lwc
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N40_4FinAsm

/-!
# Node 80.5, `LevelStubs`: the coded field of a random cut

`codeOf`: the coded field in a window, jointly measurable in the window and the field.
`exists_window`: a measurable version of the window under a law of marked cuts.
`version`: the growth to one level as a measurable function of the cut and the coded field.
`restart_code`: growth to a lower level is growth of the grown cut, read through this function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinStb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5

instance : StandardBorelSpace AnnularCut := QMeas.cut_standard

theorem window_std (U : Window) : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _

/-! ### Fibres -/

/-- A property which holds on almost every fibre holds almost surely, when its set is null measurable. -/
theorem ae_mix {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {F : Ω → X} {K : X → Measure Ω}
    (hK : Given P F id K) {Q : Ω → Prop} (hQ : NullMeasurableSet {ω | Q ω} P) (h : ∀ᵐ x ∂P.map F, ∀ᵐ ω ∂K x, Q ω) :
    ∀ᵐ ω ∂P, Q ω := by
  obtain ⟨B, hBsub, hBm, hB⟩ := hQ.compl.exists_measurable_subset_ae_eq
  obtain ⟨hF, -, hKm, -, joint⟩ := hK
  have h0 : P B = 0 := by
    have h1 := joint univ B MeasurableSet.univ hBm
    simp only [mem_univ, true_and, id_eq, preimage_univ, Measure.restrict_univ] at h1
    have h2 : P B = ∫⁻ x, K x B ∂P.map F := by
      have h3 : AEMeasurable (fun x => K x B) (P.map F) := (Measure.measurable_coe hBm).comp_aemeasurable hKm
      rw [lintegral_map' h3 hF]
      exact h1
    rw [h2]
    refine (lintegral_congr_ae (g := fun _ => 0) (h.mono fun y hy => ?_)).trans (by simp)
    exact measure_mono_null hBsub (ae_iff.1 hy)
  rw [ae_iff]
  exact (measure_congr hB).symm.trans h0

theorem gaussian_prob (p : PairParameters) {I : AnnularCut} (hI : I.marked) : IsProbabilityMeasure (I.gaussian p) :=
  N25_2.isProbabilityMeasure_gffLaw (N79_1PosSta.greenian_window hI).2
    ((N79_1PosSta.harmonic_mean p hI).continuousOn.locallyIntegrableOn (I.window.isOpen.measurableSet))

/-! ### The coded field -/

/-- The coded field in the window `W` of a field on `U`. -/
def codeOf (U W : Window) (f : Fld U) : FieldCode := fun j =>
  if (block j.1 : Set ℂ) ⊆ points W then
    (if hj : (block j.1 : Set ℂ) ⊆ U then f (TestFunction.ofSupportedIn hj (denseTest j.1 j.2)) else 0) else 0

theorem codeOf_eq {U W : Window} (h : W ≤ U) (f : Fld U) : codeOf U W f = code W (restrictField W f) := by
  funext j
  by_cases hj : (block j.1 : Set ℂ) ⊆ W
  · have hj' : (block j.1 : Set ℂ) ⊆ U := hj.trans h
    have h1 : (block j.1 : Set ℂ) ⊆ points W := hj
    simp only [codeOf, code, ite_eq_left h1, dite_eq_left hj, dite_eq_left hj']
    rw [N4_7.restrictField_apply h]
    exact congrArg f (DFunLike.ext _ _ fun z => (N4_7.asTest_apply h (TestFunction.ofSupportedIn hj (denseTest j.1 j.2)) z).symm)
  · have h1 : ¬ (block j.1 : Set ℂ) ⊆ points W := hj
    simp only [codeOf, code, ite_eq_right h1, dite_eq_right hj]

theorem measurable_codeOf (U : Window) : Measurable fun q : Window × Fld U => codeOf U q.1 q.2 := by
  refine measurable_pi_iff.2 fun j => Measurable.ite
    (measurable_fst (N79_1Field.measurableSet_subset_window (block j.1).isCompact)) ?_ measurable_const
  by_cases hj : (block j.1 : Set ℂ) ⊆ U
  · simp only [dite_eq_left hj]
    exact (LQGMetric.measurable_distOn_apply _).comp measurable_snd
  · simp only [dite_eq_right hj]
    exact measurable_const

/-- **The window of a random marked cut** has a measurable version. -/
theorem exists_window (p : PairParameters) (ν : Measure AnnularCut) [IsFiniteMeasure ν] (h : ∀ᵐ J ∂ν, J.marked) :
    ∃ W : AnnularCut → Window, Measurable W ∧ ∀ᵐ J ∂ν, W J = J.window := by
  obtain ⟨m, B, hm, hB, hMB⟩ := N79_1Lwc.exists_mean_borel p ν h
  have hW : AEMeasurable (fun I : AnnularCut => I.window) ν := N79_1Lwc.aemeasurable_window hB (hMB.mono fun I h => h.2.1)
  exact ⟨_, hW.measurable_mk, hW.ae_eq_mk.mono fun _ h => h.symm⟩

/-- The coded field of a random cut is almost everywhere measurable. -/
theorem code_ae (p : PairParameters) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {C : Ω → AnnularCut} (hC : AEMeasurable C μ) {U : Window} (hm : ∀ᵐ x ∂μ, (C x).marked ∧ (C x).window ≤ U) {Y : Ω → Fld U}
    (hY : Measurable Y) : AEMeasurable (fun x => code (C x).window (restrictField (C x).window (Y x))) μ := by
  obtain ⟨W, hW, hWe⟩ := exists_window p (μ.map C) (QMeas.cut_ae_of_law hC (P := AnnularCut.marked) (hm.mono fun _ h => h.1))
  have h1 : AEMeasurable (fun x => codeOf U (W (C x)) (Y x)) μ :=
    (measurable_codeOf U).comp_aemeasurable ((hW.comp_aemeasurable hC).prodMk hY.aemeasurable)
  refine h1.congr ?_
  filter_upwards [ae_of_ae_map hC hWe, hm] with x hx hx'
  rw [hx, codeOf_eq hx'.2]

/-! ### The growth to one level -/

/-- A cut to which node 79.1 applies. -/
def Good (p : PairParameters) (I : AnnularCut) : Prop := I.marked ∧ I.separated ∧ I.outer.matched p

/-- `G` reads the growth of `J` to the level `u` from the coded field. -/
def Reads (p : PairParameters) (u : ℝ) (G : AnnularCut × FieldCode → AnnularCut) (J : AnnularCut) : Prop :=
  ∀ᵐ h ∂J.gaussian p, G (J, code J.window h) = J.unselectedGrowth p u h

theorem version {p : PairParameters} (hV : GrowthVersion p) (ν : Measure AnnularCut) [IsFiniteMeasure ν] {u : ℝ} (hu : 0 < u)
    (h : ∀ᵐ J ∂ν, Good p J ∧ u < J.modulus) :
    ∃ G : AnnularCut × FieldCode → AnnularCut, Measurable G ∧ ∀ᵐ J ∂ν, Reads p u G J := by
  have hm : Measurable fun J : AnnularCut => (J, u) := measurable_id.prodMk measurable_const
  obtain ⟨G, hG, hGe⟩ := hV (ν.map fun J => (J, u)) inferInstance
    (N79_1Image.ae_map_of_standard (P := fun z : AnnularCut × ℝ => z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧ z.2 ∈ Ioo 0 z.1.modulus)
      hm.aemeasurable (h.mono fun J hJ => ⟨hJ.1.1, hJ.1.2.1, hJ.1.2.2, hu, hJ.2⟩))
  exact ⟨fun q => G ((q.1, u), q.2), hG.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd), ae_of_ae_map hm.aemeasurable hGe⟩

/-- A cut with a longer stub and the same outer lines has a smaller window. -/
theorem window_le {I J : AnnularCut} (ho : J.outer = I.outer) (hs : I.stub.Prefix J.stub) : J.window ≤ I.window := by
  have htr : I.stub.trace ⊆ J.stub.trace := by
    obtain ⟨t, ht, h⟩ := hs
    rw [← h, N15_1.trace_part J.stub le_rfl ht.1 ht.2]
    exact image_mono (Icc_subset_Icc le_rfl ht.2)
  have hfill : I.fill ⊆ J.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono pole (compl_subset_compl.2 htr))
  have hreg : J.region ⊆ I.region := by
    unfold AnnularCut.region
    rw [ho]
    exact sdiff_subset_sdiff_right hfill
  exact interior_mono (preimage_mono hreg)

/-- **Growth to `r` is growth of the cut grown to `s`**, read through `G`. -/
theorem restart_code {p : PairParameters} (hp : p.good) (h79 : N79_1) {I : AnnularCut} (hI : Good p I) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : s < I.modulus) {G : AnnularCut × FieldCode → AnnularCut} (hG : Measurable G)
    (h : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.separated ∧ Reads p r G J) :
    ∀ᵐ h ∂I.gaussian p, I.unselectedGrowth p r h =
      G (I.unselectedGrowth p s h, code (I.unselectedGrowth p s h).window (restrictField (I.unselectedGrowth p s h).window h)) := by
  have := gaussian_prob p hI.1
  have := window_std I.window
  have : Nonempty AnnularCut := ⟨I⟩
  have h7 := (h79 p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.2
  obtain ⟨⟨hF, hin, hlaw⟩, hres, -⟩ := h7 s ⟨hr.trans hrs, hs⟩
  have hFr := (h7 r ⟨hr, hrs.trans hs⟩).1.1
  obtain ⟨K, hK, hR⟩ := hres.2 r ⟨hr, hrs⟩
  have hlaw' := N40_4Fin.cond_ver hlaw hK
  refine ae_mix hK (nullMeasurableSet_eq_fun hFr (hG.comp_aemeasurable (hF.prodMk (code_ae p (Y := id) hF ?_ measurable_id)))) ?_
  · exact hin.mono fun h ⟨A, _, hc⟩ => ⟨hc.2.1, window_le hc.1 hc.2.2.2.2.1.1⟩
  · filter_upwards [Root79Transport.fiber_given hK, hlaw', hR, h] with J h1 h2 h3 h4
    have h5 : ∀ᵐ h ∂K J, G (J, code J.window (restrictField J.window h)) = J.unselectedGrowth p r (restrictField J.window h) := by
      have h6 := h4.2
      unfold Reads at h6
      rw [← h2.1.2] at h6
      exact ae_of_ae_map h2.1.1 h6
    filter_upwards [h1, h3 h4.1, h5] with x hx h7 h8
    show _ = _
    rw [h7, hx, h8]

end IGBlueprint.Lib.N80_5FinStb
