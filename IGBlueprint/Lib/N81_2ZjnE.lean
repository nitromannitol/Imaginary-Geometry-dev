import IGBlueprint.Lib.GaMeasurable79
import IGBlueprint.Lib.N79_1LwcMen
import IGBlueprint.Lib.N80_4FinEnt
import IGBlueprint.Lib.N80_5FinJnCan3
import IGBlueprint.Lib.N80_5FinJnExc8
import IGBlueprint.Lib.N80_5FinJnGrt
import IGBlueprint.Lib.N80_5FinJnMkn4
import IGBlueprint.Lib.N80_5FinJnEru5
import IGBlueprint.Lib.N80_5FinJnRay2
import IGBlueprint.Lib.N80_5FinJnDsk4
import IGBlueprint.Lib.N80_5FinJnDrf2
import IGBlueprint.Lib.N80_5FinJnAsm
import IGBlueprint.Lib.N80_5FinNodCod
import IGBlueprint.Lib.N80_5FinFasExt
import IGBlueprint.Lib.N80_5FinFixAsm
import IGBlueprint.Lib.N80_5FinFixTw
import IGBlueprint.Lib.N80_5FinStb
import IGBlueprint.Lib.N80_5FinEdbTop
import IGBlueprint.Lib.N80_2Fin
import IGBlueprint.Lib.N80_5FinGrfExt
import IGBlueprint.Lib.N80_5FinGrfMka
import IGBlueprint.Lib.N80_5FinGrfChr
import IGBlueprint.Lib.N80_5FinGrfUg
import IGBlueprint.Lib.N80_5FinGrfMnl
import IGBlueprint.Lib.N80_5FinMlfGap
import IGBlueprint.Lib.N80_5FinLch
import IGBlueprint.Lib.N80_5FinApf
import IGBlueprint.Lib.N80_5FinMlfCut

/-!
# Node 80.5 from the texts of 79.1 and 80.1, without the node files

The theorems of `N80_5FinNod`, `N80_5FinGrfNod`, `N80_5FinGrfMkv`, `N80_5FinGrfEnd`, `N80_5FinMlfEnd` which the last join uses, with their
proofs unchanged. Those files import `S79Gaussian` and `S80Clock`, which hold open theorems, only to write the hypotheses as `type_of%`; here
the texts `Root80_5.N79_1`, `Root80_5.N80_1` stand in their place.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N81_2Zjn

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
  IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5FinGrf
open scoped NNReal ENNReal Real Classical

/-- The text of node 80.5. -/
def Stm80_5 : Prop :=
  ∀ (p : PairParameters) (M : OuterObservation) (_hp : p.good) (_hM : M.good) (_hm : M.matched p)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (_hs : selectedTransitions p M s μ)
    (R : Measure (markedHistory M)) (_h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (_hζ : gaussianSteps p s ζ (R.map Prod.fst)),
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), AEMeasurable L ζ ∧ R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c)

/-- `MeanBorel`: the Borel versions of the window and of the mean. -/
theorem meanBorel (p : PairParameters) : MeanBorel p := fun μ _ h => N79_1Lwc.exists_mean_borel p μ h

/-- `GrowsSome` is a clause of node 79.1. -/
theorem growsSome (h79 : N79_1) (p : PairParameters) (hp : p.good) : GrowsSome p := fun I h1 h2 h3 s hs =>
  ((h79 p I hp h1 h2 h3).2.2.2.2.2.2.2 s hs).1

/-- `LevelGrowth` from node 79.1 and `GrowthVersion`. -/
theorem levelGrowth (h79 : N79_1) (p : PairParameters) (hp : p.good) (hV : GrowthVersion p) : LevelGrowth p :=
  levelGrowth_of p (growsSome h79 p hp) hV markedNull (cutMeasurable_of p (meanBorel p) markedNull)

/-- `ChainCoupling` from the nodes 79.1, 80.1, 80.2 and `GrowthVersion`. -/
theorem chainCoupling (h79 : N79_1) (h801 : N80_1) (h802 : N80_2) (p : PairParameters) (hp : p.good)
    (hV : GrowthVersion p) : ChainCoupling p :=
  chainCoupling_of p hp h79 h801 h802 Root80_4.entrance QMeas.edgeAngle_borel (coupledExtension_of p hp hV)

/-- Node 80.5 from node 79.1, `ExitField` and `GrowthAnalytic`. -/
theorem n80_5_of_exitField (h791 : N79_1)
    (hE : ∀ p : PairParameters, p.good → ExitField p) (hGA : Piece.GrowthAnalytic) : Stm80_5 :=
  fun p M hp hM hm => n80_5_of_drift p M hp hM hm h791 QMeas.edgeAngle_borel
    (driftRead p hp h791 QMeas.edgeAngle_borel hGA) (diskLimit p hp) (rayReading p hp)
    (domination_of p hp stubExit canonicalReading_holds (diskLimit p hp) (hE p hp))

/-- `exitField_of` (`N80_5FinJnExc2`) with the exterior form. -/
theorem exitField_ofE (p : PairParameters) (hp : p.good) (hExt : ExteriorExitE p)
    (hUniq : ExteriorRayUniqueE) : ExitField p := by
  have hLift : RayLift p := rayLift_of p hp (cutField_of p)
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h1 := hExt M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  have h2 := hLift M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  filter_upwards [h1, h2] with c hc1 hc2
  intro hlaw V a hV ha haP
  obtain ⟨m, J, hU, hJ, hJa⟩ := hc1 hlaw V a hV ha haP
  have hseed : (p.seed c).good := ⟨hp.1.1, rho_gt p hp⟩
  obtain ⟨J₀, hJ₀, -⟩ := N22_1.exists_proper_exit_full_witness (p.seed c) hseed hU hV
  have hsame := hUniq (p.seed c) hseed _ V m hU hV (exists_hull_region M hM V hV) J J₀ hJ hJ₀
  obtain ⟨G, hG, hGη, hmap⟩ := hc2 hlaw V a hV ha haP m J₀ hU hJ₀ (hsame.symm.trans hJa)
  exact ⟨m, G, hU, hG, hGη, hmap.symm ▸ hJ₀⟩

/-- `ExteriorExitE` from the level pieces in the exterior form. -/
theorem exteriorExitE_of_pieces (p : PairParameters) (hp : p.good) (h79 : N79_1) (hC : ChainCoupling p)
    (hV : GrowthVersion p) (hS : LevelStubs p (TailCoupled p)) (hLift : LiftChoice p (TailCoupled p))
    (hA : LevelApproachF p (TailCoupled p)) (hL : MeanLimitE p (TailCoupled p)) (hMk : MarkovStep p) :
    ExteriorExitE p :=
  exteriorExitE_of_coupled p QMeas.edgeAngle_borel hC (twistHarmonic p) hLift
    (hMk hS hA hL (cutMeasurable_of p (meanBorel p) markedNull) (levelGrowth h79 p hp hV))

/-- **Node 80.5** from the nodes 79.1 and 80.1, the two line pieces of 79.1, `LiftChoice`, `LevelApproachF`, `MeanLimitE`,
`MarkovStep` and `ExteriorRayUniqueE`. `GroundedReadingF` is not used. -/
theorem n80_5_of_exterior (h791 : N79_1) (h801 : N80_1)
    (hN : ∀ p : PairParameters, p.good → QMeas.Nested p)
    (hD : ∀ p : PairParameters, p.good → QMeas.DrivenLines p)
    (hLift : ∀ p : PairParameters, p.good → LiftChoice p (TailCoupled p))
    (hA : ∀ p : PairParameters, p.good → LevelApproachF p (TailCoupled p))
    (hL : ∀ p : PairParameters, p.good → MeanLimitE p (TailCoupled p))
    (hMk : ∀ p : PairParameters, p.good → MarkovStep p) (hUq : ExteriorRayUniqueE) : Stm80_5 :=
  n80_5_of_exitField h791 (fun p hp =>
    have hV : GrowthVersion p := growthVersion_of_lines p hp h791 (hN p hp) (hD p hp)
    exitField_ofE p hp (exteriorExitE_of_pieces p hp h791
      (chainCoupling h791 h801 (N80_2Fin.n80_2_of h791 h801) p hp hV) hV
      (N80_5FinStb.levelStubs p hp h791 (hN p hp) (hD p hp) hV) (hLift p hp) (hA p hp) (hL p hp) (hMk p hp)) hUq)
    QMeas.growthAnalytic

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
theorem n80_5_of_level_pieces (h791 : N79_1) (h801 : N80_1)
    (hN : ∀ p : PairParameters, p.good → QMeas.Nested p)
    (hD : ∀ p : PairParameters, p.good → QMeas.DrivenLines p)
    (hLift : ∀ p : PairParameters, p.good → LiftChoice p (TailCoupled p))
    (hA : ∀ p : PairParameters, p.good → LevelApproachF p (TailCoupled p))
    (hL : ∀ p : PairParameters, p.good → MeanLimitE p (TailCoupled p)) : Stm80_5 :=
  n80_5_of_exterior h791 h801 hN hD hLift hA hL (fun p _ => markovStep p) N22_1.Ext.E.exteriorRayUniqueE

/-- **Node 80.5** from the nodes 79.1 and 80.1, the two line pieces of 79.1 and the deterministic piece `CutGroundedStep`. -/
theorem n80_5_of_cutGrounded (h791 : N79_1) (h801 : N80_1)
    (hN : ∀ p : PairParameters, p.good → QMeas.Nested p)
    (hD : ∀ p : PairParameters, p.good → QMeas.DrivenLines p)
    (hC : ∀ p : PairParameters, p.good → N80_5FinMlf.CutGroundedStep p) : Stm80_5 :=
  have hV : ∀ p : PairParameters, p.good → GrowthVersion p := fun p hp => growthVersion_of_lines p hp h791 (hN p hp) (hD p hp)
  n80_5_of_level_pieces h791 h801 hN hD (fun p hp => N80_5FinLch.liftChoice p hp h791)
    (fun p hp => N80_5FinApf.levelApproachF p hp h791 (hN p hp) (hD p hp) (hV p hp))
    (fun p hp => meanLimitE_of hp h791 (hN p hp) (hD p hp) (hV p hp) (hC p hp) (N80_5FinMlf.gapStep p))

/-- **Node 80.5** from the texts of 79.1 and 80.1 and the two line pieces of 79.1. -/
theorem n80_5_of_lines (h791 : N79_1) (h801 : N80_1) (hN : ∀ p : PairParameters, p.good → QMeas.Nested p)
    (hD : ∀ p : PairParameters, p.good → QMeas.DrivenLines p) : Stm80_5 :=
  n80_5_of_cutGrounded h791 h801 hN hD fun _ hp => N80_5FinMlf.cutGroundedStep hp

end IGBlueprint.Lib.N81_2Zjn
