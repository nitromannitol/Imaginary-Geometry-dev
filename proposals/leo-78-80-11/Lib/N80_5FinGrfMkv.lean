import IGBlueprint.Lib.N80_5FinGrfMka
import IGBlueprint.Lib.N80_5FinGrfChr
import IGBlueprint.Lib.N80_5FinGrfNod
import IGBlueprint.Lib.N80_5FinGrfUg

/-!
# Node 80.5: the Markov clause in the exterior from the level cuts

* `approach_iff`: along approaching cuts a test lies in the exterior at the stop exactly if it lies in the windows from some
  cut on.
* `markovStep`: `MarkovStep p`, by `char_of_levels` for every test and `mean_of_char`.
* `n80_5_of_level_pieces`: node 80.5 from 79.1, 80.1, the two line pieces, `LiftChoice`, `LevelApproachF`, `MeanLimitE`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinGrf

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
  IGBlueprint.Lib.N80_5FinFix
open scoped NNReal ENNReal Real Classical

theorem approach_iff (M : OuterObservation) (e0 : PlaneRay) (t : ℝ) (J : ℕ → AnnularCut) (hJ : Approaches M e0 t J)
    (φ : Test (win (pt ⁻¹' M.region))) :
    tsupport φ ⊆ e0.exterior t ↔ ∀ᶠ n in atTop, tsupport φ ⊆ points (J n).window := by
  refine ⟨fun h => (cov_limit M e0 t J hJ φ h).1, fun h => ?_⟩
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨e, hg, hag, hc, -⟩ := hJ
  obtain ⟨-, -, -, -, hreg, -⟩ := IGBlueprint.QLines.cut_data (hc n).1 hg (hc n).2.2.1
  have htr : e.trace t = e0.trace t := by
    unfold PlaneRay.trace
    exact congrArg (insert 0) (image_congr fun s hs => hag s (mem_Iic.1 hs))
  have hext : e.exterior t = e0.exterior t := by
    unfold PlaneRay.exterior PlaneRay.domain
    rw [htr]
  have h1 : e.trace t ⊆ e.trace (J n).time := insert_subset_insert (image_mono (Iic_subset_Iic.2 (hc n).2.2.2))
  have hmono : e.exterior (J n).time ⊆ e.exterior t := preimage_mono (connectedComponentIn_mono pole
    (compl_subset_compl.2 (image_mono h1)))
  rw [← hext]
  intro z hz
  have h2 : pt z ∈ (J n).region := interior_subset (s := pt ⁻¹' (J n).region) (hn hz)
  rw [hreg] at h2
  exact hmono h2.2

/-- The filled trace of a ray stopped at the exit of `V` is compact in the region. -/
theorem fill_sub {M : OuterObservation} (hM : M.good) {V : Window} (hV : exitWindow V (win (pt ⁻¹' M.region))) {e : PlaneRay}
    (hs : e.stoppedAt V) (ha : e.admissibleTo (e.exitTime V)) {t : ℝ} (ht : t ≤ e.exitTime V) :
    (e.exterior t)ᶜ ⊆ points (win (pt ⁻¹' M.region)) := by
  obtain ⟨K, hK, hVK, hKU, hKc⟩ := exists_hull_region M hM V hV
  have h1 : e.trace t ⊆ K := (N22_1.stopped_trace_subset_closure hV.1 hs ha ht).trans hVK
  exact (compl_subset_comm.1 (N22_1.Ext.compl_subset_exterior hK hKc.isPreconnected h1)).trans hKU

/-- What holds along the histories holds almost surely for the law of the exit pair, measurable or not. -/
theorem ae_law {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {U : Window} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ExitPair U} (hf : AEMeasurable f P) (hgood : ∀ᵐ ω ∂P, (f ω).1 ∈ N22_1Fin.Good)
    {Q : ExitPair U → Prop} (hQ : ∀ᵐ ω ∂P, Q (f ω)) : ∀ᵐ y ∂P.map f, Q y := by
  have hff : ∀ᵐ ω ∂P, f ω = hf.mk f ω := hf.ae_eq_mk
  have hJ : P.map f = P.map (hf.mk f) := Measure.map_congr hff
  have hgJ : ∀ᵐ y ∂P.map f, y.1 ∈ N22_1Fin.Good :=
    (ae_map_iff hf (N22_1Fin.measurableSet_good.preimage measurable_fst)).2 hgood
  have hstd : N22_1Fin.StdAe P :=
    ⟨Ω, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  rw [hJ]
  refine N22_1Fin.ae_map_of_ae' hf.measurable_mk hstd (hJ ▸ N22_1Fin.stdAe_pair hgJ) ?_
  filter_upwards [hQ, hff] with ω h1 h2
  rwa [← h2]

/-- PIECE `MarkovStep`. -/
theorem markovStep (p : PairParameters) : MarkovStep p := by
  intro hS hA hL hM0 hG M hM hm s μ hs R hRe ζ hζ L hL' hRL hfib hT
  have h1 := hG M hM hm s μ hs R hRe ζ hζ L hL' hRL hfib
  have hS1 := hS M hM hm s μ hs R hRe ζ hζ L hL' hRL hfib hT
  have hA1 := hA M hM hm s μ hs R hRe ζ hζ L hL' hRL hfib hT
  have hL1 := hL M hM hm s μ hs R hRe ζ hζ L hL' hRL hfib hT
  have h3 : ∀ᵐ x ∂ R, ∀ n, (x.1 n).window ≤ win (pt ⁻¹' (M.region \ {pt 0})) := by
    obtain ⟨-, -, hae, -⟩ := hRe
    filter_upwards [hae] with x hx n
    refine interior_mono (preimage_mono ?_)
    exact (subset_iUnion (fun k => (x.1 k).region) n).trans (subset_of_eq hx.2.1)
  have h4 := ae_bind_fibre ζ L (hRL ▸ h3)
  have : Nonempty (LevelIndex s) := by
    obtain ⟨n, hn⟩ := (hs.2.1.eventually_gt_atTop 1).exists
    exact ⟨⟨(n, 1), by simp, by simpa using hn⟩⟩
  filter_upwards [h1, hS1, hA1, hL1, hfib, h4] with c hc1 hSc hAc hLc hc hU0
  intro hlaw V a hV ha hax hlift m H hmd hH hG' hres τ hτ
  have hprob : IsProbabilityMeasure (L c) := hc.1
  choose K hK using hc1
  have hS2 := hSc hlaw V a hV ha hax m H hmd hH hG' hres τ hτ K hK
  obtain ⟨idx, had, happ⟩ := hAc hlaw V a hV ha hax hlift m H hmd hH hG' hres τ hτ K hK
  have hL2 := hLc hlaw V a hV ha hax hlift m H hmd hH hG' hres τ hτ K hK
  have hpair : AEMeasurable (fun x => (a x, H x)) (L c) := ha.prodMk hH.aemeasurable
  have hτle : ∀ᵐ x ∂L c, τ (a x) ≤ (a x).exitTime V := ae_of_ae_map hpair hτ.2
  have hadm : ∀ᵐ x ∂L c, (a x).admissibleTo ((a x).exitTime V) := hax.mono fun x hx => ⟨hx.2.1.1, hx.2.1.2.1⟩
  have hgoodray : ∀ᵐ x ∂L c, a x ∈ N22_1Fin.Good := by
    filter_upwards [hax, hadm] with x hx h
    have h5 := N22_1.continuous_stopped_plane hx.1 h
    exact ⟨h5.1.1, h5.1.2, h5.2⟩
  have happr : ∀ᵐ x ∂L c, Approaches M (a x) (τ (a x)) (fun n => K (idx n x) x) := by
    filter_upwards [hS2, happ, hax, hτle] with x hSx hax' hx hτx
    obtain ⟨sx, hsx, hout⟩ := hx.2.2.2
    have hexit : (a x).exitTime V ≤ sx := exitTime_le hV.1 hx.2.1.1.1 hx.2.2.1 hout
    obtain ⟨e, hg, hag, hst⟩ := hSx.2 (idx 0 x)
    refine ⟨e, hg, fun t ht => ?_, fun n => ?_, hax'.2.2⟩
    · rw [hag t (ht.trans (hτx.trans (hexit.trans hsx))), hx.2.2.1 t (ht.trans hτx)]
    · exact ⟨(hSx.1 _).1, (hSx.1 _).2.1, hst _ (hax'.1 n), hax'.2.1 n⟩
  have hgeoP : ∀ᵐ x ∂L c, (a x).geometricTo (τ (a x)) ∧
      ((a x).exterior (τ (a x)))ᶜ ⊆ points (win (pt ⁻¹' M.region)) := by
    filter_upwards [hax, hadm, hτle] with x hx h h5
    exact ⟨N30_1PastGeometry.geometricTo_mono hx.2.1.1 h5, fill_sub hM hV hx.1 h h5⟩
  set mt : ℂ → ℝ := fun z => m z + twist p M z with hmt
  have hmtH : Harmonic (points (win (pt ⁻¹' M.region))) mt := fun z hz => (hmd.2.2.2.2 z hz).add (twistHarmonic p M hM z hz)
  have hJp : IsProbabilityMeasure (stopLaw (L c) a H) := (Measure.isProbabilityMeasure_map_iff hpair).2 inferInstance
  have hcg : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian
    fun_prop
  have hgoodJ : ∀ᵐ y ∂stopLaw (L c) a H, y.1 ∈ N22_1Fin.Good :=
    (ae_map_iff hpair (N22_1Fin.measurableSet_good.preimage measurable_fst)).2 hgoodray
  have hrec : AEMeasurable (stopRead τ) (stopLaw (L c) a H) := N22_1Fin.aemeasurable_record hgoodJ hτ.1.1
  refine mean_of_char hmd.1.2 hmd.1.1 (stopLaw (L c) a H) hrec (p.seed c) (b := twist p M) hmtH ?_ fun φ => ?_
  · exact ae_law hpair hgoodray hgeoP
  · refine char_of_levels p hM0 (L c) c s hc.2.2.1 hU0 ha hH hgoodray hres hτ K hK φ
      (fun y => charE (p.seed c) (win (pt ⁻¹' M.region)) mt (twistField p M) φ (τ y.1, y.1))
      (charE (p.seed c) (win (pt ⁻¹' M.region)) mt (twistField p M) φ) (fun y => charE_stop _ _ _ _ _ _ _) idx had
      (happr.mono fun x hx => approach_iff M (a x) (τ (a x)) _ hx φ) ?_
    filter_upwards [happr, hL2 φ, hgeoP] with x hx h5 h6 h7
    have h8 := h5 (fun n => idx n x) hx h7 _ (platOf_spec (fill_compact h6.1) h6.2)
    have h9 := (cov_limit M (a x) (τ (a x)) _ hx φ h7).2
    exact (hcg.tendsto _).comp (h8.prodMk_nhds h9)

/-- **Node 80.5** from the nodes 79.1 and 80.1, the two line pieces of 79.1, `LiftChoice`, `LevelApproachF` and `MeanLimitE`. -/
theorem n80_5_of_level_pieces (h791 : type_of% @IGBlueprint.n79_1) (h801 : type_of% @IGBlueprint.n80_1)
    (hN : ∀ p : PairParameters, p.good → QMeas.Nested p)
    (hD : ∀ p : PairParameters, p.good → QMeas.DrivenLines p)
    (hLift : ∀ p : PairParameters, p.good → LiftChoice p (TailCoupled p))
    (hA : ∀ p : PairParameters, p.good → LevelApproachF p (TailCoupled p))
    (hL : ∀ p : PairParameters, p.good → MeanLimitE p (TailCoupled p)) : N80_5Fin.Stm80_5 :=
  n80_5_of_exterior h791 h801 hN hD hLift hA hL (fun p _ => markovStep p) N22_1.Ext.E.exteriorRayUniqueE

end IGBlueprint.Lib.N80_5FinGrf

end
