import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.RadialMarkov
import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N79_1RayWindow
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N79_1RefTail
import IGBlueprint.Lib.N79_1DriverGlue
import IGBlueprint.Lib.N79_1RefCurve
import IGBlueprint.Lib.N79_1RayTransport
import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.Lib.N79_1Lift
import IGBlueprint.Lib.N79_1Inverse
import IGBlueprint.Lib.RadSewC
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N36_3Change
import IGBlueprint.Lib.N24_5G
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N15_6P
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1Stop
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.N27_1PrefixPath
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N6_4Retime
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N79_1Retrace
import IGBlueprint.Lib.N79_1RingEdge
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N20_0View
import IGBlueprint.Lib.N20_0Generated
import IGBlueprint.Lib.N20_0TraceRead
import IGBlueprint.Lib.N20_0WindowCover
import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N74_1Scale
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.RadSewB
import IGBlueprint.Lib.N20_2Acc
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import IGBlueprint.Geometry
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N5_2
import InteractingSLE.Foundations.Measure.AnalyticUniversal

section Part_CutStub
section
attribute [-instance] IGBlueprint.curveTopology

/-! # Node 79.1: the reference line

The line of the radial reference of a cut: the radial tip, lifted and read back in the strip of the cut by the
inverse of the exterior chart, up to its first visit of the level `x`. It is a simple curve from the driver's point,
it depends measurably on the radial path, and joined after the stub it is a piece of the reference ray. The chart,
the ray `a` of the stub and the glued rays `b r` enter as hypotheses. -/


open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RefCurve79

open IGBlueprint
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

local notation "I₁" => unitInterval

/-- The first visit of the level by a measurable family of paths is measurable. -/
theorem aemeasurable_hit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Set ℂ} {Φ : ℂ → ℂ} {x : ℝ}
    (hN : IsClosed N) (hΦ : ContinuousOn Φ N) {L : Ω → ℝ≥0 → ℂ} (hL : ∀ t, AEMeasurable (fun ω => L ω t) P)
    {τ : Ω → ℝ≥0}
    (h : ∀ᵐ ω ∂P, Continuous (L ω) ∧ (∀ t ≤ τ ω, L ω t ∈ N) ∧ (Φ (L ω (τ ω))).re = x ∧
      ∀ t < τ ω, (Φ (L ω t)).re < x) : AEMeasurable τ P := by
  classical
  set Φ' : ℂ → ℂ := N.piecewise Φ 0 with hΦ'
  have hΦm : Measurable Φ' := hΦ.measurable_piecewise continuousOn_const hN.measurableSet
  set M : ℚ≥0 → Ω → ℂ := fun q => (hL (q : ℝ≥0)).mk _ with hM
  have hMm : ∀ q, Measurable (M q) := fun q => (hL _).measurable_mk
  set A : ℚ≥0 → Set Ω := fun q => ⋃ c ∈ {c : ℚ | (c : ℝ) < x}, ⋂ s ∈ {s : ℚ≥0 | s ≤ q},
    {ω | M s ω ∈ N ∧ (Φ' (M s ω)).re ≤ c} with hA
  have hAm : ∀ q, MeasurableSet (A q) := by
    intro q
    refine MeasurableSet.biUnion (to_countable _) fun c _ => MeasurableSet.biInter (to_countable _) fun s _ => ?_
    exact (hMm s hN.measurableSet).inter
      (measurableSet_le (Complex.measurable_re.comp (hΦm.comp (hMm s))) measurable_const)
  set g : Ω → ℝ≥0∞ := fun ω => ⨆ q : ℚ≥0, (A q).indicator (fun _ => ((q : ℝ≥0) : ℝ≥0∞)) ω with hg
  have hgm : Measurable g := Measurable.iSup fun q => measurable_const.indicator (hAm q)
  refine ⟨fun ω => (g ω).toNNReal, hgm.ennreal_toNNReal, ?_⟩
  have hMae : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, L ω q = M q ω := ae_all_iff.2 fun q => (hL _).ae_eq_mk
  filter_upwards [h, hMae] with ω hω hq
  obtain ⟨hc, hmem, hat, hlt⟩ := hω
  have key : ∀ q : ℚ≥0, ω ∈ A q ↔ (q : ℝ≥0) < τ ω := by
    intro q
    simp only [hA, mem_iUnion, mem_iInter, mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨c, hcx, hall⟩
      by_contra hge
      have hge' : τ ω ≤ (q : ℝ≥0) := not_lt.1 hge
      -- approximate `τ` by rationals below `q`
      have happ : ∀ n : ℕ, ∃ s : ℚ≥0, s ≤ q ∧ dist ((s : ℝ≥0)) (τ ω) < 1 / ((n : ℝ) + 1) := by
        intro n
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rcases hge'.eq_or_lt with he | he
        · exact ⟨q, le_rfl, by rw [← he, dist_self]; exact hn⟩
        have hlo : (τ ω : ℝ) < min (q : ℝ) (τ ω + 1 / ((n : ℝ) + 1)) :=
          lt_min (by exact_mod_cast he) (by linarith)
        obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hlo
        have hs0 : 0 ≤ s := by exact_mod_cast (show (0 : ℝ) ≤ (s : ℝ) from (τ ω).2.trans hs1.le)
        obtain ⟨s', hs'⟩ : ∃ s' : ℚ≥0, (s' : ℚ) = s := ⟨⟨s, hs0⟩, rfl⟩
        have e : ((s' : ℝ≥0) : ℝ) = (s : ℝ) := by
          rw [← hs']; exact_mod_cast rfl
        refine ⟨s', ?_, ?_⟩
        · have : (s : ℝ) ≤ (q : ℝ) := (hs2.trans_le (min_le_left _ _)).le
          rw [← NNRat.coe_le_coe, hs']
          exact_mod_cast this
        · rw [NNReal.dist_eq, e, abs_of_nonneg (by linarith)]
          linarith [hs2.trans_le (min_le_right _ _)]
      choose s hsq hsd using happ
      have hst : Tendsto (fun n => (s n : ℝ≥0)) atTop (𝓝 (τ ω)) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hsd n).le) ?_)
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      have hLt : Tendsto (fun n => L ω (s n)) atTop (𝓝 (L ω (τ ω))) := (hc.tendsto _).comp hst
      have hLN : ∀ n, L ω (s n) ∈ N := fun n => by
        rw [hq]
        exact (hall (s n) (hsq n)).1
      have hτN : L ω (τ ω) ∈ N := hN.mem_of_tendsto hLt (Eventually.of_forall hLN)
      have hre : Tendsto (fun n => (Φ (L ω (s n))).re) atTop (𝓝 (Φ (L ω (τ ω))).re) :=
        (Complex.continuous_re.tendsto _).comp
          ((hΦ _ hτN).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hLt, Eventually.of_forall hLN⟩))
      have : (Φ (L ω (τ ω))).re ≤ c := by
        refine le_of_tendsto hre (Eventually.of_forall fun n => ?_)
        have h2 := (hall (s n) (hsq n)).2
        rwa [← hq, hΦ', piecewise_eq_of_mem _ _ _ (hLN n)] at h2
      linarith
    · intro hlt'
      have hcont : ContinuousOn (fun t => (Φ (L ω t)).re) (Icc 0 (q : ℝ≥0)) :=
        Complex.continuous_re.comp_continuousOn
          (hΦ.comp hc.continuousOn fun t ht => hmem t (ht.2.trans hlt'.le))
      obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le) hcont
      obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (hlt t0 (ht0.2.trans_lt hlt'))
      refine ⟨c, hc2, fun s hs => ?_⟩
      have hsq : (s : ℝ≥0) ≤ q := by exact_mod_cast hs
      have hsN := hmem s (hsq.trans hlt'.le)
      rw [← hq, hΦ', piecewise_eq_of_mem _ _ _ hsN]
      exact ⟨hsN, (hmax ⟨zero_le, hsq⟩).trans hc1.le⟩
  have e : g ω = (τ ω : ℝ≥0∞) := by
    refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun c hcτ => ?_)
    · by_cases hqA : ω ∈ A q
      · rw [indicator_of_mem hqA]
        exact ENNReal.coe_le_coe.2 ((key q).1 hqA).le
      · rw [indicator_of_notMem hqA]
        exact zero_le
    · obtain ⟨c', rfl⟩ : ∃ c' : ℝ≥0, (c' : ℝ≥0∞) = c := ⟨c.toNNReal, ENNReal.coe_toNNReal (ne_top_of_lt hcτ)⟩
      have hc' : c' < τ ω := ENNReal.coe_lt_coe.1 hcτ
      obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show (c' : ℝ) < (τ ω : ℝ) by exact_mod_cast hc')
      have hs0 : 0 ≤ s := by exact_mod_cast (show (0 : ℝ) ≤ (s : ℝ) from c'.2.trans hs1.le)
      obtain ⟨s', hs'⟩ : ∃ s' : ℚ≥0, (s' : ℚ) = s := ⟨⟨s, hs0⟩, rfl⟩
      have e : ((s' : ℝ≥0) : ℝ) = (s : ℝ) := by
        rw [← hs']; exact_mod_cast rfl
      have h1 : c' < (s' : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe, e]; exact hs1
      have h2 : (s' : ℝ≥0) < τ ω := by
        rw [← NNReal.coe_lt_coe, e]; exact hs2
      refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h1) (le_iSup_of_le s' ?_)
      rw [indicator_of_mem ((key _).2 h2)]
  simp [e]

/-- A measurable family of continuous paths, read at a measurable time, is measurable. -/
theorem aemeasurable_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Ω → ℝ≥0 → ℂ}
    (hL : ∀ t, AEMeasurable (fun ω => L ω t) P) (hc : ∀ᵐ ω ∂P, Continuous (L ω)) {τ : Ω → ℝ≥0}
    (hτ : AEMeasurable τ P) : AEMeasurable (fun ω => L ω (τ ω)) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) ω => L ω ((⌊τ ω * ((n : ℝ≥0) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1))) (fun n => ?_) ?_
  · have hk : AEMeasurable (fun ω => ⌊τ ω * ((n : ℝ≥0) + 1)⌋₊) P :=
      Nat.measurable_floor.comp_aemeasurable (hτ.mul_const _)
    have hm : ∀ k : ℕ, AEMeasurable (fun ω => L ω ((k : ℝ≥0) / ((n : ℝ≥0) + 1))) P := fun k => hL _
    choose M hMm hMae using hm
    obtain ⟨k', hk'm, hk'ae⟩ := hk
    refine ⟨fun ω => M (k' ω) ω, ?_, ?_⟩
    · intro s hs
      have e : (fun ω => M (k' ω) ω) ⁻¹' s = ⋃ k, k' ⁻¹' {k} ∩ M k ⁻¹' s := by
        ext ω
        simp
      rw [e]
      exact MeasurableSet.iUnion fun k => (hk'm (measurableSet_singleton k)).inter (hMm k hs)
    · filter_upwards [ae_all_iff.2 hMae, hk'ae] with ω h1 h3
      rw [← h3, ← h1]
  · filter_upwards [hc] with ω hω
    refine (hω.tendsto _).comp ?_
    have h1 : Tendsto (fun n : ℕ => (⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (τ ω)) := by
      have h0 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (τ ω : ℝ)) (τ ω).2).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_def] using h0
    rw [← NNReal.tendsto_coe]
    refine h1.congr fun n => ?_
    have e : ⌊τ ω * ((n : ℝ≥0) + 1)⌋₊ = ⌊(τ ω : ℝ) * ((n : ℝ) + 1)⌋₊ :=
      Nat.floor_congr fun m => by
        rw [← NNReal.coe_le_coe]
        push_cast
        rfl
    push_cast [e]
    rfl

/-- The curve of the path `F` mapped by `f` is the curve of `f ∘ F`, and its run is a reparametrization. -/
theorem map_ofFun {F : ℝ → Sph} (hF : ContinuousOn F I₁) {f : Sph → Sph} {K : Set Sph} (hf : ContinuousOn f K)
    (hFK : MapsTo F I₁ K) :
    ∃ φ : ℝ → ℝ, MapsTo φ I₁ I₁ ∧ ContinuousOn φ I₁ ∧ MonotoneOn φ I₁ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ s ∈ I₁, ((Curve.ofFun F).map f).run (φ s) = f (F s) := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := N11_1FinFin.clock_exists hF
  have hrun : ContinuousOn (Curve.ofFun F).run I₁ := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : Set.domRestrict I₁ (Curve.ofFun F).run = (Curve.ofFun F).rep := by
      funext u
      exact dif_pos u.2
    rw [e]
    exact (Curve.ofFun F).rep.continuous
  have hrunK : MapsTo (Curve.ofFun F).run I₁ K := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := h5 t ht
    rw [h6 s hs]
    exact hFK hs
  have hfr : ContinuousOn (f ∘ (Curve.ofFun F).run) I₁ := hf.comp hrun hrunK
  have e : (Curve.ofFun F).map f = Curve.ofFun (f ∘ F) := by
    change Curve.ofFun (f ∘ (Curve.ofFun F).run) = _
    rw [← N5_2.ofFun_comp hfr h3 h2 h1 h4 h4']
    exact N5_2.ofFun_congr fun s hs => congrArg f (h6 s hs)
  obtain ⟨ψ, g1, g2, g3, g4, g4', -, g6⟩ :=
    N11_1FinFin.clock_exists (hf.comp hF hFK : ContinuousOn (f ∘ F) I₁)
  exact ⟨ψ, g3, g2, g1, g4, g4', fun s hs => by rw [e]; exact g6 s hs⟩

/-- The coordinatewise measurability of a random path. -/
theorem aemeasurable_rawCurve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → RawCurve}
    (h : ∀ u, AEMeasurable (fun ω => f ω u) P) : AEMeasurable f P := by
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq unitInterval
  set E : RawCurve → ℕ → Sph := fun g n => g (D n) with hE
  have hEc : Continuous E := continuous_pi fun n => continuous_eval_const (D n)
  have hEi : Function.Injective E := fun g g' h => DFunLike.coe_injective
    (Continuous.ext_on hD g.continuous g'.continuous (by
      rintro _ ⟨n, rfl⟩
      exact congrFun h n))
  have h2 : AEMeasurable (E ∘ f) P := aemeasurable_pi_iff.2 fun n => h (D n)
  have : BorelSpace Sph := ⟨rfl⟩
  have := CurveBorel.sph_secondCountable
  letI := CurveBorel.sphMetric
  exact (hEc.measurableEmbedding hEi).aemeasurable_comp_iff.1 h2

/-- The path of a prefix of a generated ray is continuous. -/
theorem prefix_cont {a : PlaneRay} (ha : a.generated) (T : ℝ) :
    ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (a.η (T + Real.log t))) I₁ := by
  set g : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (a.η (T + Real.log t)) with hg
  have he : ∀ t : ℝ, 0 < t → pt (a.η (T + Real.log t)) = g t := fun t ht => (if_neg (not_le.2 ht)).symm
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h0
  · refine ContinuousWithinAt.mono (continuousWithinAt_Ioi_iff_Ici.1 ?_) Icc_subset_Ici_self
    have h1 : Tendsto (fun s => T + Real.log s) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero
    have h2 : Tendsto (fun s => pt (a.η (T + Real.log s))) (𝓝[>] 0) (𝓝 (pt 0)) :=
      (OnePoint.continuous_coe.tendsto _).comp ((ha T).1.comp h1)
    have e : g 0 = pt 0 := if_pos le_rfl
    change Tendsto g (𝓝[>] 0) (𝓝 (g 0))
    rw [e]
    exact h2.congr' (eventually_nhdsWithin_of_forall he)
  · have hm : MapsTo (fun s => T + Real.log s) (I₁ ∩ Ioi 0) (Iic T) := fun s hs => by
      have := Real.log_nonpos hs.1.1 hs.1.2
      show T + Real.log s ≤ T
      linarith
    have h1 : ContinuousOn (fun s => pt (a.η (T + Real.log s))) (I₁ ∩ Ioi 0) :=
      OnePoint.continuous_coe.comp_continuousOn ((ha T).2.2.1.comp
        (continuousOn_const.add (Real.continuousOn_log.mono fun s hs => ne_of_gt hs.2)) hm)
    have h2 : ContinuousWithinAt g (I₁ ∩ Ioi 0) t :=
      (h1.congr fun s hs => (he s hs.2).symm) t ⟨ht, h0⟩
    exact (continuousWithinAt_inter (Ioi_mem_nhds h0)).1 h2

/-- The run of a curve is continuous. -/
theorem run_cont (c : Curve) : ContinuousOn c.run I₁ := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have e : Set.domRestrict I₁ c.run = c.rep := by
    funext u
    exact dif_pos u.2
  rw [e]
  exact c.rep.continuous

/-- The curve of `ref_curve_of`, chosen from the radial path alone: it continues every generated ray of the stub which
is driven by that path. -/
theorem ref_curve_path {P : Measure Radial} {a : PlaneRay} (ha : a.generated) {T m x y0 : ℝ} (hx : x ∈ Ioo 0 m)
    {S : Set ℂ} (hS : S = {w : ℂ | w.re ∈ Ioo 0 m}) {G : ℂ → ℂ} {α : ℝ → ℝ} {arg : ℂ → ℝ}
    (hd : DifferentiableOn ℂ G S) (h1 : ∀ w ∈ S, ‖G w‖ < 1) (hper : ∀ w ∈ S, G (w + (2 * π : ℝ) * I) = G w)
    (hinj : ∀ w ∈ S, ∀ w' ∈ S, G w = G w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I)
    (himg : ∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ S, G w = ζ)
    (hcpt : ∀ ε > 0, ∃ r < 1, ∀ w ∈ S, ε ≤ w.re → ‖G w‖ ≤ r)
    (hα : Continuous α) (hanti : StrictAnti α) (hαper : ∀ y, α (y + 2 * π) = α y - 2 * π)
    (harg : ContinuousOn arg S) (hargOf : ∀ w ∈ S, ArgOf (arg w) (G w))
    (hlim : ∀ y : ℝ, Tendsto arg (𝓝[S] ((y : ℂ) * I)) (𝓝 (α y)))
    (hmod : ∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[S] ((y : ℂ) * I)) (𝓝 1))
    {Lp : ℂ → Sph} (hLc : ContinuousOn Lp {w : ℂ | w.re ∈ Icc 0 m})
    (hLd : ∀ w ∈ S, Lp w ∈ a.domain T) (hLG : ∀ w ∈ S, G w = value (a.j T (Lp w)))
    (htip : ∀ᵐ r ∂P, AllGen r.W ∧ Continuous (radialCoverTip r.W) ∧ Function.Injective (radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (I * radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α y0) :
    ∃ Gc : Radial → Curve, Measurable Gc ∧ ∀ᵐ r ∂P, (Gc r).Simple ∧ (Gc r).start = pt (y0 * I) ∧
      (Gc r).finish ∈ pt '' S ∧ (Gc r).trace ⊆ pt '' S ∪ pt '' {z : ℂ | z.re = 0} ∧
      (Gc r).finish ∈ pt '' {z : ℂ | z.re = x} ∧ (Gc r).firstTime (pt '' {z : ℂ | z.re = x}) = 1 ∧
      (∀ b : PlaneRay, b.generated → (∀ t ≤ T, b.η t = a.η t) → (b.inward T).W = r.W →
        ∃ t > T, (a.prefixTo T).join ((Gc r).map (Lp ∘ value)) = b.prefixTo t) ∧
      ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
        (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧
          (0 < (Pt u).re → Pt u ∈ S ∧ G (Pt u) = radialTip r.W u ∧ arg (Pt u) = (radialCoverTip r.W u).re) ∧
          ((Pt u).re = 0 → (radialCoverTip r.W u).im = 0 ∧ α (Pt u).im = (radialCoverTip r.W u).re)) ∧
        Gc r = Curve.ofFun (fun s => pt (Pt (s.toNNReal * τ))) ∧
        ∀ b : PlaneRay, b.generated → (∀ t ≤ T, b.η t = a.η t) → (b.inward T).W = r.W →
          ∀ u : ℝ≥0, 0 < u → u ≤ τ →
            (a.prefixTo T).join ((Curve.ofFun fun s => pt (Pt (s.toNNReal * u))).map (Lp ∘ value)) =
              b.prefixTo (T + u) := by
  classical
  obtain ⟨N, Φ, C, δ, hNc, hΦc, hΦinj, hδ, hnear, hNp, hNo, hNα, hNi⟩ := N79_1Inverse.strip_inverse hx hS
    hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf hlim hmod
  set L : Radial → ℝ≥0 → ℂ := fun r => radialCoverTip r.W with hL
  have hxm : x < m := hx.2
  have hΦL : ∀ y : ℝ, Φ (α y) = y * I := fun y => (hNα y).2
  have hgen : ∀ r : Radial, AllGen r.W → ∀ t, diskGenerated r.W t := by
    intro r hA t
    have e : RadSew.shiftW r.W 0 = r.W := funext fun u => by simp [RadSew.shiftW]
    exact e ▸ hA.gen 0 t
  have hL0 : ∀ r : Radial, AllGen r.W → r.W 0 = α y0 → L r 0 = (α y0 : ℂ) := by
    intro r hA h
    rw [show L r 0 = radialCoverTip r.W 0 from rfl, N23_1.radialCoverTip_zero hA.cont (hgen r hA 0), h]
  set Q : Radial → ℝ≥0 → Prop := fun r τ => 0 < τ ∧ (∀ t ≤ τ, L r t ∈ N) ∧ (Φ (L r τ)).re = x ∧
    ∀ t < τ, (Φ (L r t)).re < x with hQ
  set τ : Radial → ℝ≥0 := fun r => Classical.epsilon (Q r) with hτ
  have good : ∀ᵐ r ∂P, Q r (τ r) := by
    filter_upwards [htip] with r hr
    obtain ⟨hA, hc, hi, he, h0, hw⟩ := hr
    refine Classical.epsilon_spec (p := Q r) ?_
    have hnorm : ∀ t, ‖radialTip r.W t‖ = Real.exp (-(L r t).im) := fun t => by
      rw [← he, Complex.norm_exp]
      simp [hL]
    have him : ∀ t, 0 ≤ (L r t).im := by
      intro t
      have h2 : ‖radialTip r.W t‖ ≤ 1 := by
        have h3 := RadSew.tip_mem_closure hA.cont (hgen r hA t)
        have h4 : closure D ⊆ Metric.closedBall (0 : ℂ) 1 := Metric.closure_ball_subset_closedBall
        simpa using h4 h3
      rw [hnorm, Real.exp_le_one_iff] at h2
      linarith
    have hesc : Tendsto (fun t => (L r t).im) atTop atTop := by
      have h2 : Tendsto (fun t => ‖radialTip r.W t‖) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h0.norm, Eventually.of_forall fun t => ?_⟩
        rw [hnorm]
        exact Real.exp_pos _
      have h3 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2)
      refine h3.congr fun t => ?_
      simp only [Function.comp_apply, hnorm, Real.log_exp, neg_neg]
    have e0 := hL0 r hA hw
    exact N79_1Lift.first_hit hNc hΦc hNo (fun z hz => (hNp z hz).2.1) hc him (e0 ▸ (hNα y0).1)
      (by rw [e0, hΦL]; simpa using hx.1) hesc
  have hLm : ∀ t, AEMeasurable (fun r => L r t) P := by
    intro t
    obtain ⟨X, hXm, hXe⟩ : ∃ X : ℝ≥0 → Radial → ℂ, (∀ s, Measurable (X s)) ∧
        ∀ s (r : Radial), Continuous r.W → diskGenerated r.W s → X s r = radialTip r.W s :=
      ⟨fun s r => N20_1T.tipM s r.W, fun s => (N20_1T.measurable_tipM s).comp N20_1T.measurable_W,
        fun _ _ hc hg => N20_1T.tipM_eq hc hg⟩
    have hcm : Measurable fun r : Radial => ((r.W 0 : ℝ) : ℂ) := by
      have h1 : Measurable fun g : ℝ≥0 → ℝ => g 0 := measurable_pi_apply 0
      exact Complex.measurable_ofReal.comp (h1.comp N20_1T.measurable_W)
    refine N79_1Lift.aemeasurable_lift (P := P) (L := L) (X := X)
      (c := fun r : Radial => ((r.W 0 : ℝ) : ℂ)) hXm hcm ?_ t
    filter_upwards [htip] with r hr
    obtain ⟨hA, hc, -, he, -, hw⟩ := hr
    refine ⟨hc, fun s => ?_, ?_⟩
    · rw [hXe s r hA.cont (hgen r hA s)]
      exact he s
    · rw [hL0 r hA hw, hw]
  have hτm : AEMeasurable τ P := by
    refine aemeasurable_hit (x := x) hNc hΦc hLm ?_
    filter_upwards [htip, good] with r hr hg
    exact ⟨hr.2.1, hg.2⟩
  set F : Radial → ℝ → Sph := fun r s => pt (Φ (L r (s.toNNReal * τ r))) with hF
  have hmul : ∀ (r : Radial) (s : ℝ), s ∈ I₁ → s.toNNReal * τ r ≤ τ r := fun r s hs =>
    mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hs.2)
  have hFc : ∀ r, Continuous (L r) → Q r (τ r) → ContinuousOn (F r) I₁ := by
    intro r hc hg
    refine OnePoint.continuous_coe.comp_continuousOn (hΦc.comp (hc.comp
      (continuous_real_toNNReal.mul continuous_const)).continuousOn fun s hs => ?_)
    exact hg.2.1 _ (hmul r s hs)
  have hbs : BorelSpace Sph := ⟨rfl⟩
  set H : Radial → Curve := fun r => Curve.ofFun (F r) with hH
  have hHm : AEMeasurable H P := by
    set f : Radial → RawCurve := fun r => Classical.epsilon fun p : RawCurve => ∀ u : I₁, p u = F r u with hf
    have hfa : ∀ᵐ r ∂P, ∀ u : I₁, f r u = F r u := by
      filter_upwards [htip, good] with r hr hg
      exact Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : I₁, p u = F r u)
        ⟨⟨fun u => F r u, continuousOn_iff_continuous_domRestrict.1 (hFc r hr.2.1 hg)⟩, fun _ => rfl⟩
    have hΦ' : Measurable (N.piecewise Φ 0) := hΦc.measurable_piecewise continuousOn_const hNc.measurableSet
    have he : ∀ u : I₁, AEMeasurable (fun r => f r u) P := by
      intro u
      have h2 : AEMeasurable (fun r => L r ((u : ℝ).toNNReal * τ r)) P :=
        aemeasurable_at hLm (htip.mono fun r hr => hr.2.1) (hτm.const_mul _)
      have h3 : AEMeasurable (fun r => pt (N.piecewise Φ 0 (L r ((u : ℝ).toNNReal * τ r)))) P :=
        (OnePoint.continuous_coe.measurable.comp hΦ').comp_aemeasurable h2
      refine h3.congr ?_
      filter_upwards [hfa, good] with r hr hg
      rw [hr u, Set.piecewise_eq_of_mem _ _ _ (hg.2.1 _ (hmul r u u.2))]
    have hfm : AEMeasurable f P := by
      exact aemeasurable_rawCurve he
    refine (CurveBorel.continuous_ofRaw.measurable.comp_aemeasurable hfm).congr ?_
    exact Eventually.of_forall fun r => rfl
  refine ⟨hHm.mk H, hHm.measurable_mk, ?_⟩
  filter_upwards [hHm.ae_eq_mk, htip, good] with r hHr hr hg
  rw [← hHr]
  obtain ⟨hA, hc, hi, he, h0, hw⟩ := hr
  obtain ⟨hτ0, hτN, hτx, hτlt⟩ := hg
  have hFcr := hFc r hc ⟨hτ0, hτN, hτx, hτlt⟩
  have hsN : ∀ s ∈ I₁, L r (s.toNNReal * τ r) ∈ N := fun s hs => hτN _ (hmul r s hs)
  have hFi : InjOn (F r) I₁ := by
    intro s hs s' hs' h
    have h2 := hΦinj (hsN s hs) (hsN s' hs') (OnePoint.coe_injective h)
    have h3 := mul_right_cancel₀ hτ0.ne' (hi h2)
    have h4 := congrArg (fun q : ℝ≥0 => (q : ℝ)) h3
    simpa [Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ hs'.1] using h4
  obtain ⟨hsim, hst, hfin, htr, hft⟩ := N79_1Lift.simple_ends hFcr hFi
  have h1I : (1 : ℝ) ∈ I₁ := ⟨zero_le_one, le_rfl⟩
  have e0 : F r 0 = pt (y0 * I) := by
    change pt (Φ (L r ((0 : ℝ).toNNReal * τ r))) = _
    rw [Real.toNNReal_zero, zero_mul, hL0 r hA hw, hΦL]
  have e1 : F r 1 = pt (Φ (L r (τ r))) := by
    change pt (Φ (L r ((1 : ℝ).toNNReal * τ r))) = _
    rw [Real.toNNReal_one, one_mul]
  have hmemS : ∀ z ∈ N, 0 ≤ (Φ z).re ∧ (Φ z).re ≤ x := fun z hz => (hNp z hz).2.2.1
  have hend : Φ (L r (τ r)) ∈ S := by
    rw [hS]
    exact ⟨hτx ▸ hx.1, hτx ▸ hxm⟩
  have key : ∀ br : PlaneRay, br.generated → (∀ t ≤ T, br.η t = a.η t) → (br.inward T).W = r.W →
      ∀ u : ℝ≥0, 0 < u → u ≤ τ r →
        (a.prefixTo T).join ((Curve.ofFun fun s => pt (Φ (L r (s.toNNReal * u)))).map (Lp ∘ value)) =
          br.prefixTo (T + u) := by
    -- the continuation: the glued ray reads the radial tip through the chart of the stub
    intro br hbg hbη hbW u hu0 huτ
    have huN : ∀ s ∈ I₁, L r (s.toNNReal * u) ∈ N := fun s hs =>
      hτN _ ((mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hs.2)).trans huτ)
    set Fu : ℝ → Sph := fun s => pt (Φ (L r (s.toNNReal * u))) with hFu
    have hFuc : ContinuousOn Fu I₁ := by
      refine (OnePoint.continuous_coe.comp_continuousOn (hΦc.comp
        ((hc.comp (continuous_real_toNNReal.mul continuous_const)).continuousOn) fun s hs => huN s hs))
    have hat := ((ha T).2.2.2 T le_rfl).2.1
    obtain ⟨⟨-, -, hbij, -, -⟩, hcl⟩ := hat.1.1
    have hmemI : ∀ z ∈ N, Φ z ∈ {w : ℂ | w.re ∈ Icc 0 m} := fun z hz =>
      ⟨(hmemS z hz).1, (hmemS z hz).2.trans hxm.le⟩
    have hdisc : ∀ z : ℂ, 0 < z.im → pt (Complex.exp (I * z)) ∈ disc := by
      intro z hz
      refine ⟨_, ?_, rfl⟩
      have e : ‖Complex.exp (I * z)‖ < 1 := by
        rw [Complex.norm_exp]
        simpa using hz
      simpa [D] using e
    have phys1 : ∀ z ∈ N, 0 < z.im → a.inv T (pt (Complex.exp (I * z))) = Lp (Φ z) := by
      intro z hz hz0
      obtain ⟨hzS, hzG⟩ := hNi z hz hz0
      have hex : ∃ y, y ∈ disc ∧ a.inv T y = Lp (Φ z) := hbij.surjOn (hLd _ hzS)
      have hj : a.j T (Lp (Φ z)) ∈ disc ∧ a.inv T (a.j T (Lp (Φ z))) = Lp (Φ z) := Classical.epsilon_spec hex
      obtain ⟨⟨v, -, hv⟩, h2⟩ := hj
      have h3 := hLG _ hzS
      rw [← hv, hzG] at h3
      have h4 : v = Complex.exp (I * z) := h3.symm
      rw [← hv, h4] at h2
      exact h2
    have phys : ∀ z ∈ N, a.inv T (pt (Complex.exp (I * z))) = Lp (Φ z) := by
      intro z hz
      rcases (hNp z hz).1.eq_or_lt with h0 | h0
      swap
      · exact phys1 z hz h0
      set z' : ℕ → ℂ := fun n => z + ((δ / ((n : ℝ) + 2) : ℝ) : ℂ) * I with hz'
      have him : ∀ n, (z' n).im = δ / ((n : ℝ) + 2) := fun n => by
        simp only [hz', Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, ← h0]
        ring
      have hpos : ∀ n, 0 < (z' n).im := fun n => by
        rw [him]
        positivity
      have hN' : ∀ n, z' n ∈ N := fun n => by
        refine hnear _ (hpos n).le ?_
        rw [him, div_lt_iff₀ (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)]
      have hz'z : Tendsto z' atTop (𝓝 z) := by
        have h1 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        have h2 := (tendsto_const_nhds (x := z)).add
          (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const I)
        simpa only [Complex.ofReal_zero, zero_mul, add_zero, Function.comp_def] using h2
      have hexp : Tendsto (fun n => pt (Complex.exp (I * z' n))) atTop (𝓝 (pt (Complex.exp (I * z)))) :=
        (OnePoint.continuous_coe.tendsto _).comp
          (((by fun_prop : Continuous fun w => Complex.exp (I * w)).tendsto _).comp hz'z)
      have hcld : pt (Complex.exp (I * z)) ∈ closure disc :=
        mem_closure_of_tendsto hexp (Eventually.of_forall fun n => hdisc _ (hpos n))
      have h3 : Tendsto (fun n => a.inv T (pt (Complex.exp (I * z' n)))) atTop
          (𝓝 (a.inv T (pt (Complex.exp (I * z))))) :=
        (hcl _ hcld).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hexp, Eventually.of_forall fun n => subset_closure (hdisc _ (hpos n))⟩)
      have h4 : Tendsto (fun n => Lp (Φ (z' n))) atTop (𝓝 (Lp (Φ z))) := by
        have h5 : Tendsto (fun n => Φ (z' n)) atTop (𝓝[{w : ℂ | w.re ∈ Icc 0 m}] (Φ z)) :=
          tendsto_nhdsWithin_iff.2 ⟨(hΦc z hz).tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨hz'z, Eventually.of_forall hN'⟩), Eventually.of_forall fun n => hmemI _ (hN' n)⟩
        exact (hLc _ (hmemI z hz)).tendsto.comp h5
      exact tendsto_nhds_unique h3 (h4.congr fun n => (phys1 _ (hN' n) (hpos n)).symm)
    -- the tip of the glued ray up to the time of the hit
    have htr : br.trace T = a.trace T := congrArg (insert 0) (image_congr fun t ht => hbη t ht)
    have htipb : ∀ u : ℝ≥0, u ≤ τ r → pt (br.η (T + u)) = Lp (Φ (L r u)) := by
      intro u hu
      have hstep : br.step T u := ((hbg (T + u)).2.2.2 T (by simp)).2.2.2 u le_rfl
      have h2 : br.inv T (pt ((br.inward T).tip u)) = pt (br.η (T + u)) := hstep.2.1
      have e1 : br.inv T = a.inv T := by
        unfold PlaneRay.inv
        rw [htr]
      have e2 : (br.inward T).tip u = Complex.exp (I * L r u) := by
        change radialTip (br.inward T).W u = _
        rw [hbW]
        exact (he u).symm
      rw [← h2, e1, e2]
      exact phys _ (hτN u hu)
    have hstart : Lp (y0 * I) = pt (a.η T) := by
      have h2 := htipb 0 zero_le
      rw [hL0 r hA hw, hΦL, NNReal.coe_zero, add_zero, hbη T le_rfl] at h2
      exact h2.symm
    -- the paths
    set f : Sph → Sph := Lp ∘ value with hf
    set P1 : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (a.η (T + Real.log t)) with hP1
    set Q1 : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (br.η (T + u + Real.log t)) with hQ1
    set H1 : ℝ → Sph := fun t => if t ≤ 1 / 2 then P1 (2 * t) else f (Fu (2 * t - 1)) with hH1
    have hP1c : ContinuousOn P1 I₁ := prefix_cont ha T
    have hQ1c : ContinuousOn Q1 I₁ := prefix_cont hbg (T + u)
    have hfF : ∀ s ∈ I₁, f (Fu s) = Lp (Φ (L r (s.toNNReal * u))) := fun s _ => rfl
    have hfK : ContinuousOn f (pt '' {w : ℂ | w.re ∈ Icc 0 m}) := by
      have hv : ContinuousOn value (pt '' {w : ℂ | w.re ∈ Icc 0 m}) := by
        rintro _ ⟨z, -, rfl⟩
        refine ContinuousAt.continuousWithinAt ?_
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      refine hLc.comp hv ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have hFK : MapsTo (Fu) I₁ (pt '' {w : ℂ | w.re ∈ Icc 0 m}) := fun s hs =>
      ⟨_, hmemI _ (huN s hs), rfl⟩
    obtain ⟨φ1, a3, a2, a1, a4, a5, -, a6⟩ := N11_1FinFin.clock_exists hP1c
    obtain ⟨φ2, b1, b2, b3, b4, b5, b6⟩ := map_ofFun hFuc hfK hFK
    set c1 : Curve := a.prefixTo T with hc1
    set c2 : Curve := (Curve.ofFun Fu).map f with hc2
    have hc1r : ∀ s ∈ I₁, c1.run (φ1 s) = P1 s := a6
    have hc2r : ∀ s ∈ I₁, c2.run (φ2 s) = f (Fu s) := b6
    have h0I : (0 : ℝ) ∈ I₁ := ⟨le_rfl, zero_le_one⟩
    set J : ℝ → Sph := fun t => if t ≤ 1 / 2 then c1.run (2 * t) else c2.run (2 * t - 1) with hJ
    have hmid : c1.run 1 = c2.run 0 := by
      have h2 := hc1r 1 h1I
      have h3 := hc2r 0 h0I
      rw [a5] at h2
      rw [b4] at h3
      rw [h2, h3, hfF 0 h0I, Real.toNNReal_zero, zero_mul, hL0 r hA hw, hΦL, hstart]
      change (if (1 : ℝ) ≤ 0 then pt 0 else pt (a.η (T + Real.log 1))) = _
      rw [if_neg (by norm_num), Real.log_one, add_zero]
    have hJc : ContinuousOn J I₁ := by
      refine ContinuousOn.if ?_ ?_ ?_
      · rintro t ⟨-, ht⟩
        have e : t = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const ht
        rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self]
        exact hmid
      · refine (run_cont c1).comp (continuous_const.mul continuous_id).continuousOn fun t ht => ?_
        have e : closure {t : ℝ | t ≤ 1 / 2} = {t : ℝ | t ≤ 1 / 2} := (isClosed_le continuous_id continuous_const).closure_eq
        have h2 : t ≤ 1 / 2 := by
          have h3 := ht.2
          rwa [e] at h3
        exact ⟨by linarith [ht.1.1], by linarith⟩
      · refine (run_cont c2).comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
          fun t ht => ?_
        have e : closure {t : ℝ | ¬t ≤ 1 / 2} ⊆ {t : ℝ | 1 / 2 ≤ t} :=
          closure_minimal (fun t ht => (not_le.1 ht).le) (isClosed_le continuous_const continuous_id)
        have h2 : 1 / 2 ≤ t := e ht.2
        have h3 := ht.1.2
        refine ⟨?_, ?_⟩
        · change (0 : ℝ) ≤ 2 * t - 1
          linarith
        · change 2 * t - 1 ≤ (1 : ℝ)
          linarith
    set χ : ℝ → ℝ := fun t => if t ≤ 1 / 2 then φ1 (2 * t) / 2 else (1 + φ2 (2 * t - 1)) / 2 with hχ
    have m1 : ∀ t ∈ I₁, t ≤ 1 / 2 → 2 * t ∈ I₁ := fun t ht h => ⟨by linarith [ht.1], by linarith⟩
    have m2 : ∀ t ∈ I₁, ¬t ≤ 1 / 2 → 2 * t - 1 ∈ I₁ := fun t ht h =>
      ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
    have hχm : MapsTo χ I₁ I₁ := by
      intro t ht
      by_cases h : t ≤ 1 / 2
      · have := a1 (m1 t ht h)
        simp only [hχ, if_pos h]
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := b1 (m2 t ht h)
        simp only [hχ, if_neg h]
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hχc : ContinuousOn χ I₁ := by
      refine ContinuousOn.if ?_ ?_ ?_
      · rintro t ⟨-, ht⟩
        have e : t = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const ht
        rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, a5, b4, add_zero]
      · refine (a2.comp (continuous_const.mul continuous_id).continuousOn fun t ht => ?_).div_const 2
        have e : closure {t : ℝ | t ≤ 1 / 2} = {t : ℝ | t ≤ 1 / 2} := (isClosed_le continuous_id continuous_const).closure_eq
        have h3 := ht.2
        rw [e] at h3
        exact m1 t ht.1 h3
      · refine (continuousOn_const.add (b2.comp ((continuous_const.mul continuous_id).sub
          continuous_const).continuousOn fun t ht => ?_)).div_const 2
        have e : closure {t : ℝ | ¬t ≤ 1 / 2} ⊆ {t : ℝ | 1 / 2 ≤ t} :=
          closure_minimal (fun t ht => (not_le.1 ht).le) (isClosed_le continuous_const continuous_id)
        have h2 : 1 / 2 ≤ t := e ht.2
        have h3 := ht.1.2
        refine ⟨?_, ?_⟩
        · change (0 : ℝ) ≤ 2 * t - 1
          linarith
        · change 2 * t - 1 ≤ (1 : ℝ)
          linarith
    have hχmono : MonotoneOn χ I₁ := by
      intro s hs t ht hst
      by_cases h : t ≤ 1 / 2
      · have h' := hst.trans h
        simp only [hχ, if_pos h, if_pos h']
        have := a3 (m1 s hs h') (m1 t ht h) (by linarith)
        linarith
      · by_cases h' : s ≤ 1 / 2
        · simp only [hχ, if_neg h, if_pos h']
          linarith [(a1 (m1 s hs h')).2, (b1 (m2 t ht h)).1]
        · simp only [hχ, if_neg h, if_neg h']
          have := b3 (m2 s hs h') (m2 t ht h) (by linarith)
          linarith
    have hJH : ∀ t ∈ I₁, J (χ t) = H1 t := by
      intro t ht
      by_cases h : t ≤ 1 / 2
      · have h2 := a1 (m1 t ht h)
        have h3 : χ t = φ1 (2 * t) / 2 := if_pos h
        rw [show H1 t = P1 (2 * t) from if_pos h, ← hc1r _ (m1 t ht h), h3]
        rw [show J (φ1 (2 * t) / 2) = c1.run (2 * (φ1 (2 * t) / 2)) from if_pos (by linarith [h2.2]),
          mul_div_cancel₀ _ (two_ne_zero)]
      · have h2 := b1 (m2 t ht h)
        have h3 : χ t = (1 + φ2 (2 * t - 1)) / 2 := if_neg h
        rw [show H1 t = f (Fu (2 * t - 1)) from if_neg h, ← hc2r _ (m2 t ht h), h3]
        by_cases h4 : (1 + φ2 (2 * t - 1)) / 2 ≤ 1 / 2
        · have h5 : φ2 (2 * t - 1) = 0 := le_antisymm (by linarith) h2.1
          rw [h5, add_zero, show J (1 / 2) = c1.run (2 * (1 / 2)) from if_pos le_rfl,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num]
          exact hmid
        · rw [show J ((1 + φ2 (2 * t - 1)) / 2) = c2.run (2 * ((1 + φ2 (2 * t - 1)) / 2) - 1) from if_neg h4,
            mul_div_cancel₀ _ (two_ne_zero), add_sub_cancel_left]
    set χ' : ℝ → ℝ := fun t => if t ≤ 1 / 2 then 2 * t * Real.exp (-(u : ℝ))
      else Real.exp ((u : ℝ) * (2 * t - 2)) with hχ'
    have hτr : (0 : ℝ) ≤ u := u.2
    have hex1 : Real.exp (-(u : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hχ'm : MapsTo χ' I₁ I₁ := by
      intro t ht
      by_cases h : t ≤ 1 / 2
      · simp only [hχ', if_pos h]
        exact ⟨mul_nonneg (by linarith [ht.1]) (Real.exp_pos _).le,
          mul_le_one₀ (by linarith) (Real.exp_pos _).le hex1⟩
      · simp only [hχ', if_neg h]
        exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
          (mul_nonpos_of_nonneg_of_nonpos hτr (by linarith [ht.2]))⟩
    have hχ'c : ContinuousOn χ' I₁ := by
      refine (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_).continuousOn
      intro t ht
      have e : t = 1 / 2 := ht
      rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
      congr 1
      ring
    have hχ'mono : MonotoneOn χ' I₁ := by
      intro s hs t ht hst
      by_cases h : t ≤ 1 / 2
      · have h' := hst.trans h
        simp only [hχ', if_pos h, if_pos h']
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      · by_cases h' : s ≤ 1 / 2
        · simp only [hχ', if_neg h, if_pos h']
          refine (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)).trans (Real.exp_le_exp.2 ?_)
          nlinarith [not_le.1 h]
        · simp only [hχ', if_neg h, if_neg h']
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hτr)
    have hQH : ∀ t ∈ I₁, Q1 (χ' t) = H1 t := by
      intro t ht
      by_cases h : t ≤ 1 / 2
      · have h3 : χ' t = 2 * t * Real.exp (-(u : ℝ)) := if_pos h
        rw [show H1 t = P1 (2 * t) from if_pos h, h3]
        rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, zero_mul]
          change (if (0 : ℝ) ≤ 0 then pt 0 else _) = (if (0 : ℝ) ≤ 0 then pt 0 else _)
          rw [if_pos le_rfl, if_pos le_rfl]
        · have h2 : 0 < 2 * t := by linarith
          have h4 : Real.log (2 * t) ≤ 0 := Real.log_nonpos h2.le (by linarith)
          rw [show Q1 _ = pt (br.η (T + u + Real.log (2 * t * Real.exp (-(u : ℝ))))) from
            if_neg (not_le.2 (mul_pos h2 (Real.exp_pos _))),
            show P1 (2 * t) = pt (a.η (T + Real.log (2 * t))) from if_neg (not_le.2 h2),
            Real.log_mul h2.ne' (Real.exp_pos _).ne', Real.log_exp,
            show T + u + (Real.log (2 * t) + -(u : ℝ)) = T + Real.log (2 * t) by ring,
            hbη _ (by linarith)]
      · have h3 : χ' t = Real.exp ((u : ℝ) * (2 * t - 2)) := if_neg h
        have h2 := m2 t ht h
        rw [show H1 t = f (Fu (2 * t - 1)) from if_neg h, h3,
          show Q1 _ = pt (br.η (T + u + Real.log (Real.exp ((u : ℝ) * (2 * t - 2))))) from
            if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, hfF _ h2,
          ← htipb _ ((mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 h2.2)).trans huτ), NNReal.coe_mul, Real.coe_toNNReal _ h2.1]
        congr 2
        ring
    have e1 : c1.join c2 = Curve.ofFun H1 := by
      change Curve.ofFun J = _
      rw [← N5_2.ofFun_comp hJc hχm hχc hχmono (by
          rw [show χ 0 = φ1 (2 * 0) / 2 from if_pos (by norm_num), mul_zero, a4, zero_div]) (by
          rw [show χ 1 = (1 + φ2 (2 * 1 - 1)) / 2 from if_neg (by norm_num),
            show (2 : ℝ) * 1 - 1 = 1 by norm_num, b5]
          norm_num)]
      exact N5_2.ofFun_congr hJH
    have e2 : br.prefixTo (T + u) = Curve.ofFun H1 := by
      change Curve.ofFun Q1 = _
      rw [← N5_2.ofFun_comp hQ1c hχ'm hχ'c hχ'mono (by
          rw [show χ' 0 = 2 * 0 * Real.exp (-(u : ℝ)) from if_pos (by norm_num), mul_zero, zero_mul]) (by
          rw [show χ' 1 = Real.exp ((u : ℝ) * (2 * 1 - 2)) from if_neg (by norm_num),
            show (u : ℝ) * (2 * 1 - 2) = 0 by ring, Real.exp_zero])]
      exact N5_2.ofFun_congr hQH
    rw [e1, e2]
  refine ⟨hsim, hst.trans e0, ?_, ?_, ?_, ?_, ?_, ?last⟩
  case last =>
    have hsur : ∀ v : ℝ, ∃ y, α y = v := by
      intro v
      have hk : ∀ k : ℤ, α (2 * π * k) = α 0 - 2 * π * k := by
        intro k
        have hstep : ∀ y, α (y + 2 * π) = α y - 2 * π := hαper
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih =>
          push_cast at ih ⊢
          rw [mul_add, mul_one, hstep, ih]; ring
        | pred n ih =>
          push_cast at ih ⊢
          have := hstep (2 * π * (-(n : ℝ) - 1))
          rw [show 2 * π * (-(n : ℝ) - 1) + 2 * π = 2 * π * -(n : ℝ) by ring, ih] at this
          linarith
      obtain ⟨n, hn⟩ := exists_nat_ge ((|v - α 0|) / (2 * π))
      have h2π : (0 : ℝ) < 2 * π := by positivity
      rw [div_le_iff₀ h2π] at hn
      have h1 := hk n
      have h2 := hk (-n)
      push_cast at h1 h2
      have hab : 2 * π * -(n : ℝ) ≤ 2 * π * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hv := abs_le.1 (show |v - α 0| ≤ n * (2 * π) from hn)
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc' hab hα.continuousOn
        (show v ∈ Icc (α (2 * π * (n : ℝ))) (α (2 * π * -(n : ℝ))) by
          rw [h1, h2]; constructor <;> nlinarith [hv.1, hv.2])
      exact ⟨y, hy⟩
    have hmaps : MapsTo (L r) (Icc 0 (τ r)) N := fun u hu => hτN u hu.2
    have hPc : ContinuousOn (fun u => Φ (L r u)) (Icc 0 (τ r)) := hΦc.comp hc.continuousOn hmaps
    have hre0 : ∀ v ≤ τ r, (Φ (L r v)).re = 0 → α (Φ (L r v)).im = (L r v).re := by
      intro v hv h0
      have him : (L r v).im = 0 := (hNp _ (hτN v hv)).2.2.2.1 h0
      obtain ⟨y, hy⟩ := hsur (L r v).re
      have e1 : L r v = (α y : ℂ) := Complex.ext (by simp [hy]) (by simpa using him)
      have e2 : Φ (L r v) = y * I := by rw [e1]; exact (hNα y).2
      rw [e2]; simpa using hy
    have hpos : ∀ v ≤ τ r, (Φ (L r v)).re ≠ 0 → Φ (L r v) ∈ S ∧ G (Φ (L r v)) = radialTip r.W v := by
      intro v hv h0
      have hp := hNp _ (hτN v hv)
      have him : 0 < (L r v).im := lt_of_le_of_ne hp.1 fun e => h0 (hp.2.2.2.2 e.symm)
      obtain ⟨hS1, hG1⟩ := hNi _ (hτN v hv) him
      exact ⟨hS1, hG1.trans (he v)⟩
    have hSo : IsOpen S := hS ▸ (isOpen_Ioo.preimage Complex.continuous_re)
    set g : ℝ≥0 → ℝ := fun u => if (Φ (L r u)).re = 0 then α (Φ (L r u)).im else arg (Φ (L r u)) with hg
    have hgc : ContinuousOn g (Icc 0 (τ r)) := by
      intro v hv
      have hsplit : Icc 0 (τ r) = (Icc 0 (τ r) ∩ {u | (Φ (L r u)).re = 0}) ∪
          (Icc 0 (τ r) ∩ {u | (Φ (L r u)).re ≠ 0}) := by
        rw [← inter_union_distrib_left]
        exact (inter_eq_left.2 fun u _ => em _).symm
      by_cases h0 : (Φ (L r v)).re = 0
      · have hv0 : g v = α (Φ (L r v)).im := if_pos h0
        unfold ContinuousWithinAt
        have hnh : 𝓝[Icc 0 (τ r)] v = 𝓝[Icc 0 (τ r) ∩ {u | (Φ (L r u)).re = 0}] v ⊔
            𝓝[Icc 0 (τ r) ∩ {u | (Φ (L r u)).re ≠ 0}] v := by
          rw [← nhdsWithin_union, ← hsplit]
        rw [hnh, tendsto_sup, hv0]
        constructor
        · have h1 : ContinuousWithinAt (fun u => α (Φ (L r u)).im) (Icc 0 (τ r)) v :=
            (hα.comp Complex.continuous_im).continuousAt.comp_continuousWithinAt (hPc v hv)
          refine (h1.mono inter_subset_left).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (if_pos hu.2).symm
        · have e1 : (((Φ (L r v)).im : ℝ) : ℂ) * I = Φ (L r v) := Complex.ext (by simp [h0]) (by simp)
          have h1 : Tendsto (fun u => Φ (L r u)) (𝓝[Icc 0 (τ r) ∩ {u | (Φ (L r u)).re ≠ 0}] v)
              (𝓝[S] ((((Φ (L r v)).im : ℝ) : ℂ) * I)) := by
            rw [e1]
            refine tendsto_nhdsWithin_iff.2 ⟨(hPc v hv).mono inter_subset_left, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with u hu
            exact (hpos u hu.1.2 hu.2).1
          refine ((hlim _).comp h1).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (if_neg hu.2).symm
      · have hvS := (hpos v hv.2 h0).1
        have h1 : ContinuousWithinAt (fun u => arg (Φ (L r u))) (Icc 0 (τ r)) v :=
          (harg.continuousAt (hSo.mem_nhds hvS)).comp_continuousWithinAt (f := fun u => Φ (L r u)) (hPc v hv)
        refine h1.congr_of_eventuallyEq ?_ (if_neg h0)
        have h2 : ∀ᶠ u in 𝓝[Icc 0 (τ r)] v, (Φ (L r u)).re ≠ 0 :=
          (Complex.continuous_re.continuousAt.comp_continuousWithinAt (hPc v hv)).eventually_ne h0
        filter_upwards [h2] with u hu
        exact if_neg hu
    have hkz : ∀ v ≤ τ r, ∃ k : ℤ, g v - (L r v).re = k * (2 * π) := by
      intro v hv
      by_cases h0 : (Φ (L r v)).re = 0
      · exact ⟨0, by rw [show g v = α (Φ (L r v)).im from if_pos h0, hre0 v hv h0]; simp⟩
      · rw [show g v = arg (Φ (L r v)) from if_neg h0]
        obtain ⟨hvS, hvG⟩ := hpos v hv h0
        obtain ⟨hne, heq⟩ := hargOf _ hvS
        rw [hvG, ← he v] at heq hne
        have hn : ‖Complex.exp (I * L r v)‖ = Real.exp (-(L r v).im) := by
          rw [Complex.norm_exp]; simp
        have hsp : Complex.exp (I * L r v) =
            (Real.exp (-(L r v).im) : ℂ) * Complex.exp (((L r v).re : ℂ) * I) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          exact Complex.ext (by simp) (by simp)
        rw [hn] at heq
        have h2 : Complex.exp ((arg (Φ (L r v)) : ℂ) * I) = Complex.exp (((L r v).re : ℂ) * I) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos (-(L r v).im)).ne') (heq.symm.trans hsp)
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
        have h3 := congrArg Complex.im hk
        simp at h3
        exact ⟨k, by linarith⟩
    have hang : ∀ v ≤ τ r, g v = (L r v).re := by
      intro v hv
      set d : ℝ≥0 → ℝ := fun u => g u - (L r u).re with hd'
      have hdc : ContinuousOn d (Icc 0 v) :=
        (hgc.mono (Icc_subset_Icc_right hv)).sub (Complex.continuous_re.comp hc).continuousOn
      have hd0 : d 0 = 0 := by
        have h1 : L r 0 = (α y0 : ℂ) := hL0 r hA hw
        have h2 : Φ (L r 0) = y0 * I := by rw [h1]; exact hΦL y0
        have h3 : (Φ (L r 0)).re = 0 := by rw [h2]; simp
        have h4 := hre0 0 zero_le h3
        rw [show d 0 = g 0 - (L r 0).re from rfl, show g 0 = α (Φ (L r 0)).im from if_pos h3, h4, sub_self]
      obtain ⟨k, hk⟩ := hkz v hv
      have h2π : (0 : ℝ) < 2 * π := by positivity
      have hno : ∀ w ≤ v, d w ≠ π ∧ d w ≠ -π := by
        intro w hw
        obtain ⟨j, hj⟩ := hkz w (hw.trans hv)
        refine ⟨fun e => ?_, fun e => ?_⟩
        · have h1 : ((2 * j : ℤ) : ℝ) * π = ((1 : ℤ) : ℝ) * π := by
            push_cast; rw [show d w = g w - (L r w).re from rfl, hj] at e; linear_combination e
          have h2 := Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
          omega
        · have h1 : ((2 * j : ℤ) : ℝ) * π = ((-1 : ℤ) : ℝ) * π := by
            push_cast; rw [show d w = g w - (L r w).re from rfl, hj] at e; linear_combination e
          have h2 := Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
          omega
      have hk0 : k = 0 := by
        have hdv : d v = k * (2 * π) := hk
        rcases lt_trichotomy k 0 with h | h | h
        · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' (zero_le : 0 ≤ v) hdc
            (show -π ∈ Icc (d v) (d 0) by
              rw [hd0, hdv]
              constructor <;> nlinarith [Real.pi_pos])
          exact ((hno w hw.2).2 hwe).elim
        · exact h
        · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
          obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc (zero_le : 0 ≤ v) hdc
            (show π ∈ Icc (d 0) (d v) by
              rw [hd0, hdv]
              constructor <;> nlinarith [Real.pi_pos])
          exact ((hno w hw.2).1 hwe).elim
      rw [hk0] at hk
      simp at hk
      linarith
    refine ⟨τ r, hτ0, fun u => Φ (L r u), hΦc.comp hc.continuousOn hmaps, fun u hu u' hu' h =>
      hi (hΦinj (hmaps hu) (hmaps hu') h), fun u hu => ?_, rfl,
      fun br h1 h2 h3 u h4 h5 => key br h1 h2 h3 u h4 h5⟩
    have hz := hτN u hu
    have hp := hNp _ hz
    refine ⟨hp.2.2.1, fun h0 => ?_, fun h0 => ?_⟩
    · have him : 0 < (L r u).im := lt_of_le_of_ne hp.1 fun e => h0.ne' (hp.2.2.2.2 e.symm)
      obtain ⟨hS1, hG1⟩ := hNi _ hz him
      refine ⟨hS1, hG1.trans (he u), ?_⟩
      have h1 := hang u hu
      rwa [show g u = arg (Φ (L r u)) from if_neg h0.ne'] at h1
    · have him : (L r u).im = 0 := hp.2.2.2.1 h0
      refine ⟨him, ?_⟩
      obtain ⟨y, hy⟩ := hsur (L r u).re
      have e1 : L r u = (α y : ℂ) := Complex.ext (by simp [hy]) (by simpa using him)
      have e2 : Φ (L r u) = y * I := by rw [e1]; exact (hNα y).2
      change α (Φ (L r u)).im = (L r u).re
      rw [e2]; simpa using hy
  · rw [hfin, e1]
    exact ⟨_, hend, rfl⟩
  · refine htr.trans ?_
    rintro _ ⟨s, hs, rfl⟩
    have hz := hmemS _ (hsN s hs)
    rcases hz.1.eq_or_lt with h | h
    · exact Or.inr ⟨_, h.symm, rfl⟩
    · exact Or.inl ⟨_, by rw [hS]; exact ⟨h, hz.2.trans_lt hxm⟩, rfl⟩
  · rw [hfin, e1]
    exact ⟨_, hτx, rfl⟩
  · refine hft _ (fun s hs hmem => ?_) (e1 ▸ ⟨_, hτx, rfl⟩)
    obtain ⟨z, hz, hze⟩ := hmem
    have hzx : (Φ (L r (s.toNNReal * τ r))).re = x := by
      rw [← OnePoint.coe_injective hze]
      exact hz
    have hnlt : ¬ s.toNNReal * τ r < τ r := fun h => (hτlt _ h).ne hzx
    have heq := le_antisymm (hmul r s hs) (not_lt.1 hnlt)
    have h2 : s.toNNReal = 1 := mul_right_cancel₀ hτ0.ne' (heq.trans (one_mul _).symm)
    have h3 := congrArg (fun q : ℝ≥0 => (q : ℝ)) h2
    simpa [Real.coe_toNNReal _ hs.1] using h3
  · intro br hbg hbη hbW
    exact ⟨T + τ r, lt_add_of_pos_right T (by exact_mod_cast hτ0), key br hbg hbη hbW (τ r) hτ0 le_rfl⟩

/-- **The reference line.** `a` is the ray of the stub, `T` its time, `G` the exterior chart of the stub read on the
strip, `Lp` the chart of the cut, `b r` the ray of the stub continued by the radial path `r`. -/
theorem ref_curve_of {P : Measure Radial} {a : PlaneRay} (ha : a.generated) {T m x y0 : ℝ} (hx : x ∈ Ioo 0 m)
    {S : Set ℂ} (hS : S = {w : ℂ | w.re ∈ Ioo 0 m}) {G : ℂ → ℂ} {α : ℝ → ℝ} {arg : ℂ → ℝ}
    (hd : DifferentiableOn ℂ G S) (h1 : ∀ w ∈ S, ‖G w‖ < 1) (hper : ∀ w ∈ S, G (w + (2 * π : ℝ) * I) = G w)
    (hinj : ∀ w ∈ S, ∀ w' ∈ S, G w = G w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I)
    (himg : ∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ S, G w = ζ)
    (hcpt : ∀ ε > 0, ∃ r < 1, ∀ w ∈ S, ε ≤ w.re → ‖G w‖ ≤ r)
    (hα : Continuous α) (hanti : StrictAnti α) (hαper : ∀ y, α (y + 2 * π) = α y - 2 * π)
    (harg : ContinuousOn arg S) (hargOf : ∀ w ∈ S, ArgOf (arg w) (G w))
    (hlim : ∀ y : ℝ, Tendsto arg (𝓝[S] ((y : ℂ) * I)) (𝓝 (α y)))
    (hmod : ∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[S] ((y : ℂ) * I)) (𝓝 1))
    {Lp : ℂ → Sph} (hLc : ContinuousOn Lp {w : ℂ | w.re ∈ Icc 0 m})
    (hLd : ∀ w ∈ S, Lp w ∈ a.domain T) (hLG : ∀ w ∈ S, G w = value (a.j T (Lp w)))
    {b : Radial → PlaneRay}
    (hb : ∀ᵐ r ∂P, (b r).generated ∧ (∀ t ≤ T, (b r).η t = a.η t) ∧ ((b r).inward T).W = r.W)
    (htip : ∀ᵐ r ∂P, AllGen r.W ∧ Continuous (radialCoverTip r.W) ∧ Function.Injective (radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (I * radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α y0) :
    ∃ Gc : Radial → Curve, Measurable Gc ∧ ∀ᵐ r ∂P, (Gc r).Simple ∧ (Gc r).start = pt (y0 * I) ∧
      (Gc r).finish ∈ pt '' S ∧ (Gc r).trace ⊆ pt '' S ∪ pt '' {z : ℂ | z.re = 0} ∧
      (Gc r).finish ∈ pt '' {z : ℂ | z.re = x} ∧ (Gc r).firstTime (pt '' {z : ℂ | z.re = x}) = 1 ∧
      (∃ t > T, (a.prefixTo T).join ((Gc r).map (Lp ∘ value)) = (b r).prefixTo t) ∧
      ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
        (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧
          (0 < (Pt u).re → Pt u ∈ S ∧ G (Pt u) = radialTip r.W u ∧ arg (Pt u) = (radialCoverTip r.W u).re) ∧
          ((Pt u).re = 0 → (radialCoverTip r.W u).im = 0 ∧ α (Pt u).im = (radialCoverTip r.W u).re)) ∧
        Gc r = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ)) := by
  obtain ⟨Gc, hm, h⟩ := ref_curve_path ha hx hS hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf hlim hmod
    hLc hLd hLG htip
  refine ⟨Gc, hm, ?_⟩
  filter_upwards [h, hb] with r hr hbr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
  obtain ⟨τ, hτ, Pt, hPc, hPi, hPu, hGe, -⟩ := h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7 _ hbr.1 hbr.2.1 hbr.2.2, τ, hτ, Pt, hPc, hPi, hPu, hGe⟩

end IGBlueprint.Lib.N79_1RefCurve79

end














/-! ## The reference coupling route to `Remainder` of 79.1: the words shared by `CutStop` and `CutJ` (x2) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### copied word for word from s4, `QLinesRoot.lean` (cef98db4dcf6; unchanged in d02d1c0fe705) -/

namespace IGBlueprint.QLines

def ReadsTip (I : AnnularCut) (e : PlaneRay) : Prop :=
  Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I))
    (𝓝 (cis (e.w I.time)))

/-- a ray of which the stub is a prefix and which reads the tip at `driver` -/
def refRay (I : AnnularCut) : PlaneRay :=
  Classical.epsilon fun e : PlaneRay => e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

/-- from the strip to the exterior disk of the stub -/
def stubMap (I : AnnularCut) (w : ℂ) : ℂ := value ((refRay I).j I.time (I.logPoint w))

/-- continuous argument of `stubMap`, equal to the driver's angle at the tip -/
def refArg (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun a : ℂ → ℝ => ContinuousOn a I.openStrip ∧ (∀ w ∈ I.openStrip, ArgOf (a w) (stubMap I w)) ∧
    Tendsto a (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)) (𝓝 ((refRay I).w I.time))

/-- the angle of the force point in the exterior disk -/
def refForce (I : AnnularCut) : ℝ := limUnder (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)) (refArg I)

/-- the word of the radial reference: the tip and the force point of the cut, read in the exterior disk -/
def refWord (p : PairParameters) (I : AnnularCut) : CircleWord :=
  CircleWord.reciprocal ((refRay I).w I.time) (refForce I) p.ρ

end IGBlueprint.QLines

/-! ### new words -/

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines

/-- `A` is the tip of the radial path `r` up to the time `t`, read back in the strip of `I` (s4's `RefPath` up to a
time instead of up to a level) -/
def RadialArc (I : AnnularCut) (r : Radial) (t : ℝ≥0) (A : Curve) : Prop :=
  0 < t ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 t) ∧ InjOn Pt (Icc 0 t) ∧
    (∀ u ≤ t, (Pt u).re ∈ Ico 0 I.modulus ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ t, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ A = Curve.ofFun fun s => pt (Pt (s.toNNReal * t))

/-- `J` is the cut of modulus `s` obtained from `I` by growing along the radial path `r` up to the time `t` -/
def CutAt (I : AnnularCut) (s : ℝ) (r : Radial) (t : ℝ≥0) (J : AnnularCut) : Prop :=
  ∃ A : Curve, RadialArc I r t A ∧ J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧
    I.stub.StrictPrefix J.stub ∧ J.stub = I.stub.join (A.map (I.logPoint ∘ value)) ∧ I.grownAlong A J

/-- `τ` is a stopping time of the radial reference of `I` at which the grown cut has modulus `s` -/
def CutTime (p : PairParameters) (I : AnnularCut) (s : ℝ) (τ : Radial → ℝ≥0) : Prop :=
  RecordStop (radial p.q 0 (refWord p I)) Radial.past τ ∧
    ∀ᵐ r ∂radial p.q 0 (refWord p I), (τ r : ℝ≥0∞) < r.life ∧ ∃ J : AnnularCut, CutAt I s r (τ r) J

/-- the value of `Radial.record`: the time, the past, the word at that time -/
abbrev StateRec : Type := ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord

/-- the same word with all lifts moved by `n` turns -/
def shiftWord (n : ℤ) (a : CircleWord) : CircleWord :=
  ⟨a.w + n * (2 * π), a.data.map fun x => (x.1 + n * (2 * π), x.2)⟩

/-- **CutJ.** The grown cut is a measurable function of the stopped record of the radial path, and its reference word
is, up to whole turns, a measurable function of the cut. (`refRay` is a choice, so `refWord` itself need not be
measurable.) -/
def CutJ (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ (G : StateRec → AnnularCut) (W : AnnularCut → CircleWord), Measurable G ∧ Measurable W ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (G (r.record (refWord p I) (τ r))) ∧
        ((G (r.record (refWord p I) (τ r))).separated →
          ∃ n : ℤ, refWord p (G (r.record (refWord p I) (τ r))) =
            shiftWord n (W (G (r.record (refWord p I) (τ r)))))

/-! ### root: `CutJ` from four named parts -/

/-- The stub of the grown cut is a measurable function of the stopped record. -/
def CutStubMeas (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ S : StateRec → Curve, Measurable S ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ J : AnnularCut, CutAt I s r (τ r) J →
        J.stub = S (r.record (refWord p I) (τ r))

/-- The capacity of a prefix of a generated ray is a measurable function of the prefix. -/
def CapTimeMeas : Prop :=
  ∃ T : Curve → ℝ, Measurable T ∧ ∀ e : PlaneRay, e.generated → ∀ t : ℝ, T (e.prefixTo t) = t

/-- The driver and the force mark of a grown cut are measurable functions of the stopped record. -/
def CutMarksMeas (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ D F : StateRec → ℝ, Measurable D ∧ Measurable F ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∃ J : AnnularCut, CutAt I s r (τ r) J ∧
        J.driver = D (r.record (refWord p I) (τ r)) ∧ J.force = F (r.record (refWord p I) (τ r))

/-- The reference word of the grown cut is, up to whole turns, a measurable function of the cut. -/
def CutWordMeas (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ W : AnnularCut → CircleWord, Measurable W ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ J : AnnularCut, CutAt I s r (τ r) J → J.separated →
        ∃ n : ℤ, refWord p J = shiftWord n (W J)

theorem cutJ_of_parts (p : PairParameters) (hStub : CutStubMeas p) (hCap : CapTimeMeas)
    (hMarks : CutMarksMeas p) (hWord : CutWordMeas p) : CutJ p := by
  intro I hI hsep s hs τ hτ
  obtain ⟨S, hS, hSa⟩ := hStub I hI hsep s hs τ hτ
  obtain ⟨T, hT, hTe⟩ := hCap
  obtain ⟨D, F, hD, hF, hMa⟩ := hMarks I hI hsep s hs τ hτ
  obtain ⟨W, hW, hWa⟩ := hWord I hI hsep s hs τ hτ
  refine ⟨fun z => ⟨I.outer, S z, T (S z), s, D z, F z⟩, W, ?_, hW, ?_⟩
  · exact measurable_comap_iff.2 (measurable_const.prodMk (hS.prodMk ((hT.comp hS).prodMk
      (measurable_const.prodMk (hD.prodMk hF)))))
  · filter_upwards [hSa, hMa, hWa] with r h1 h2 h3
    obtain ⟨J, hJ, hd, hf⟩ := h2
    have hstub := h1 J hJ
    have key : J = ⟨I.outer, S (r.record (refWord p I) (τ r)), T (S (r.record (refWord p I) (τ r))), s,
        D (r.record (refWord p I) (τ r)), F (r.record (refWord p I) (τ r))⟩ := by
      obtain ⟨A, -, ho, hm, hmod, -⟩ := hJ
      obtain ⟨e, he, hse, -⟩ := hm.2.2.2.2.2.2.2.1
      have htime : J.time = T J.stub := by rw [hse, hTe e he]
      rw [hstub] at htime
      cases J
      simp only at ho hmod htime hstub hd hf
      subst ho hmod htime hstub hd hf
      rfl
    have hJ' := hJ
    have hw := h3 J hJ
    rw [key] at hJ' hw
    exact ⟨hJ', hw⟩



end IGBlueprint.CutRoute


/-! ### Reference lines, taken from the block Q file (author: the Q writer) -/

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- the level `x` of the strip -/
def level (x : ℝ) : Set Sph := pt '' {z : ℂ | z.re = x}

/-- the part of the window left of the level `x'` -/
def collar (I : AnnularCut) (x' : ℝ) : Window := win (pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}))

/-- a point of the strip over the physical point `z` -/
def stripPoint (I : AnnularCut) (z : ℂ) : ℂ :=
  Classical.epsilon fun w : ℂ => w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z

/-! The reference disk is the EXTERIOR chart of the stub (not the annular chart): there the radial driver of the
reference continues the driver of the stub's ray. -/

/-- the clause `marked` gets in Joint6; a named hypothesis until then -/
def TipRead (I : AnnularCut) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

/-- continuous argument of its derivative, `π` more than `refArg` on the inner edge -/
def refTurn (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun b : ℂ → ℝ => Lift I.openStrip (stubMap I) b ∧
    Tendsto (fun w => b w - refArg I w) (𝓝[I.openStrip] ((((I.driver + I.force) / 2 : ℝ) : ℂ) * Complex.I)) (𝓝 π)

/-- the physical point read in the exterior disk -/
def diskPoint (I : AnnularCut) (z : ℂ) : ℂ := stubMap I (stripPoint I z)

/-- what the change from the disk to the physical coordinate adds to the regular field: the insertion at `0` of the
disk field, the turning of the chart, and the two terms of `physicalMean` -/
def diskShift (p : PairParameters) (I : AnnularCut) (z : ℂ) : ℝ :=
  (refWord p I).strength p.q * refArg I (stripPoint I z) - chi p.q * refTurn I (stripPoint I z) +
    AnnularCut.γ p * (I.diskLift (stripPoint I z)).im + chi p.q * I.diskTurn (stripPoint I z)

open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

theorem cut_fill {I : AnnularCut} {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) : I.fill = (e.domain I.time)ᶜ := by
  unfold AnnularCut.fill
  rw [hs, IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg]
  rfl

/-- What the lemmas of the strip ask of a marked cut. -/
theorem cut_data {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) :
    reciprocalDisk (e.trace I.time) I.time (e.inv I.time) ∧
      Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ e.domain I.time) ∧
      (e.domain I.time)ᶜ ⊆ I.outer.region ∧ ((e.domain I.time)ᶜ).Nonempty ∧
      I.region = I.outer.region ∩ e.domain I.time ∧ IsOpen I.outer.region ∧
      IsPreconnected I.outer.region ∧ pole ∉ I.outer.region ∧
      Extended I.outer.diskChart disc I.outer.region ∧
      I.outer.diskChart (pt 0) ∉ I.outer.region ∩ e.domain I.time ∧
      Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
  have hfill := cut_fill hg hs
  have hreg : I.region = I.outer.region ∩ e.domain I.time := by
    unfold AnnularCut.region
    rw [hfill, sdiff_eq, compl_compl]
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  have h0 : pt 0 ∈ (e.domain I.time)ᶜ := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact hfill ▸ h
  refine ⟨((hg I.time).2.2.2 I.time le_rfl).2.1.1, hreg ▸ hI.2.2.2.2.1, hfill ▸ hI.2.1,
    ⟨_, h0⟩, hreg, hc.1.2.1.1, hc.1.2.1.2.isPreconnected,
    pole_not_mem_region ho.1 _, hc, ?_, hI.2.2.2.2.2.2.2.2.1⟩
  rw [ho.2.2.1]
  exact fun h => h0 h.2

/-- The exterior chart of the stub read on the strip. -/
theorem ref_strip {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) (strip I.modulus) ∧ (∀ w ∈ strip I.modulus, stubMap I w ≠ 0) ∧
      (∀ w ∈ strip I.modulus, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ strip I.modulus, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ strip I.modulus, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ strip I.modulus, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖)
        (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      Tendsto (stubMap I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 (cis ((refRay I).w I.time))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, -, h1⟩ := cut_data hI he.1 he.2.1
  obtain ⟨hGd, hG0, hGlt, hGper, hGinj, hGmod, hGann, hGr⟩ := exterior_read hm hf hF hO hOc hpole hK
    hKne hc h1 (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w)) rfl
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨-, hLpt, -, -, -⟩ := logMap_props hF hV
  have heq : EqOn (stubMap I) (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w))
      (strip I.modulus) := fun w hw => by
    show value ((refRay I).j I.time (I.logPoint w)) =
      value ((refRay I).j I.time (pt (logMap I.modulus I.map w)))
    rw [hLpt w hw]
    rfl
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨hGd.congr heq, fun w hw => by rw [heq hw]; exact hG0 w hw,
    fun w hw => by rw [heq hw]; exact hGlt w hw,
    fun w hw => by rw [heq (hsh hw), heq hw]; exact hGper w hw,
    fun w hw w' hw' h => hGinj w hw w' hw' (by
      have h' := h
      rw [heq hw, heq hw'] at h'
      exact h'), ?_, ?_,
    fun y => (hGmod y).congr' (eventually_nhdsWithin_of_forall fun w hw => by beta_reduce; rw [heq hw]),
    he.2.2⟩
  · obtain ⟨r0, hr0, h⟩ := hGann
    refine ⟨r0, hr0, fun ζ h1 h2 => ?_⟩
    obtain ⟨w, hw, hwz⟩ := h ζ h1 h2
    exact ⟨w, hw, (heq hw).trans hwz⟩
  · intro ε hε
    obtain ⟨r, hr, h⟩ := hGr ε hε
    exact ⟨r, hr, fun w hw hwe => by rw [heq hw]; exact h w hw hwe⟩

/-- The angles of the exterior chart of the stub along the strip. -/
theorem ref_data {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧ refForce I = α I.force ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      (ContinuousOn (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
        InnerProductSpace.HarmonicOnNhd (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refArg I (w + (2 * π : ℝ) * Complex.I) = refArg I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (refArg I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (α y))) ∧
      (Lift (strip I.modulus) (stubMap I) (refTurn I) ∧
        InnerProductSpace.HarmonicOnNhd (refTurn I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refTurn I (w + (2 * π : ℝ) * Complex.I) = refTurn I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (fun w => refTurn I w - refArg I w)
          (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 π)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hFd, h0, hlt, hper, hinj, -, -, hmod, htip⟩ := ref_strip hI ht
  obtain ⟨α, hαc, hαa, hαp, hαd, hαF, haex, ha⟩ := arg_data hm (F := stubMap I) hFd h0 hlt hper
    hinj hmod (driver := I.driver) (wt := (refRay I).w I.time) htip
  have hasp : ContinuousOn (refArg I) (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
      Tendsto (refArg I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 ((refRay I).w I.time)) := Classical.epsilon_spec haex
  obtain ⟨hah, hap, hal, hb⟩ := ha (refArg I) hasp.1 hasp.2.1 hasp.2.2
  obtain ⟨hbex, hbu⟩ := hb ((I.driver + I.force) / 2)
  have hbsp : Lift (strip I.modulus) (stubMap I) (refTurn I) ∧
      Tendsto (fun w => refTurn I w - refArg I w)
        (𝓝[strip I.modulus] ((((I.driver + I.force) / 2 : ℝ) : ℂ) * Complex.I)) (𝓝 π) :=
    Classical.epsilon_spec hbex
  obtain ⟨hbh, hbp, hbl⟩ := hbu (refTurn I) hbsp.1 hbsp.2
  have := neBot_left hm I.force
  exact ⟨α, hαc, hαa, hαp, hαd, (hal I.force).limUnder_eq, hαF, ⟨hasp.1, hasp.2.1, hah, hap, hal⟩,
    hbsp.1, hbh, hbp, hbl⟩

/-- The inner edge read in the exterior chart, in the words of s4. -/
theorem ref_edge (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y)) := by
  obtain ⟨α, hc, ha, hp, hd, -, hF, ⟨-, -, -, -, hal⟩, -⟩ := ref_data hI ht
  exact ⟨α, hc, ha, hp, hd, hF, hal⟩

/-- The words of s4. -/
theorem ref_read (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) I.openStrip ∧ (∀ w ∈ I.openStrip, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ I.openStrip, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ I.openStrip, ∀ w' ∈ I.openStrip, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ I.openStrip, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ I.openStrip, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      ContinuousOn (refArg I) I.openStrip ∧ ∀ w ∈ I.openStrip, ArgOf (refArg I w) (stubMap I w) := by
  obtain ⟨h1, -, h2, h3, h4, h5, h6, h7, -⟩ := ref_strip hI ht
  obtain ⟨-, -, -, -, -, -, -, ⟨h8, h9, -⟩, -⟩ := ref_data hI ht
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The order of the force point behind the tip. -/
theorem ref_force_mem {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    refForce I - (refRay I).w I.time ∈ Icc (-(2 * π)) 0 ∧
      (I.separated → refForce I - (refRay I).w I.time ∈ Ioo (-(2 * π)) 0) := by
  obtain ⟨α, -, hαa, hαp, hαd, hF, -⟩ := ref_data hI ht
  have h : I.force - I.driver ∈ Icc 0 (2 * π) := hI.2.2.2.2.2.2.1
  rw [hF, ← hαd]
  constructor
  · have h1 := hαa.antitone (show I.driver ≤ I.force by linarith [h.1])
    have h2 := hαa.antitone (show I.force ≤ I.driver + 2 * π by linarith [h.2])
    rw [hαp] at h2
    exact ⟨by linarith, by linarith⟩
  · intro hs
    have hs' : I.force - I.driver ∈ Ioo 0 (2 * π) := hs
    have h1 := hαa (show I.driver < I.force by linarith [hs'.1])
    have h2 := hαa (show I.force < I.driver + 2 * π by linarith [hs'.2])
    rw [hαp] at h2
    exact ⟨by linarith, by linarith⟩

/-- The logarithm of the disk coordinate of a marked cut and its turning. -/
theorem cut_lift {I : AnnularCut} (hI : I.marked) :
    (DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ∧
      (∀ w ∈ strip I.modulus,
        I.diskLift (w + (2 * π : ℝ) * Complex.I) = I.diskLift w + (2 * π : ℝ) * Complex.I) ∧
      InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) (strip I.modulus) ∧
      Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) ∧
      InnerProductSpace.HarmonicOnNhd I.diskTurn (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, I.diskTurn (w + (2 * π : ℝ) * Complex.I) = I.diskTurn w) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, h0, h1⟩ := cut_data hI hg hs.1
  have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
  have hsp := (stripDisk_edge hm hF hc inter_subset_left h0 hpole h1
    hI.2.2.2.2.2.2.2.2.2.2 _ rfl).1
  have hζ : DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) =
        stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) := hsp
  obtain ⟨hζp, hζh, τ, hτl, hτ0, hτh, hτp, hτu⟩ := disk_turn hm hF hO hOc hpole hdom hK hKne hc
    h0 hζ.1 hζ.2.1 hζ.2.2
  have hasp : Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a => Lift (strip I.modulus) I.diskLift a ∧
      Tendsto a (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ⟨τ, hτl, hτ0⟩
  have heq : EqOn I.diskTurn τ (strip I.modulus) := hτu _ hasp.1 hasp.2
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨⟨hζ.1, hζ.2.1, hζ.2.2⟩, hζp, hζh, hasp.1, hasp.2, fun w hw => ?_, fun w hw => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hτh w hw)
    exact heq.eventuallyEq_of_mem ((isOpen_strip _).mem_nhds hw)
  · rw [heq (hsh hw), heq hw]
    exact hτp w hw


/-- the driver of the stub's ray up to `I.time`, then the radial driver of the reference -/
def glued (I : AnnularCut) (r : Radial) : ℝ → ℝ := fun t =>
  if t ≤ I.time then (refRay I).U t
  else (refRay I).U I.time - (r.W (t - I.time).toNNReal - r.W 0)

/-- the level read by the collar of the reference -/
abbrev mid (I : AnnularCut) (x : ℝ) : ℝ := (x + I.modulus) / 2

/-- `A` is the radial tip read back in the strip, with the branches of the two arguments matching -/
def RefPath (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
    (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ τ, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ A = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ))

/-- what the curve `A` has to do with the radial path `r`: geometry only, no field -/
def RefLine (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base ∧
    A.finish ∈ level x ∧ A.firstTime (level x) = 1 ∧
    (∃ e : PlaneRay, e.U = glued I r ∧ e.generated ∧ I.stub = e.prefixTo I.time ∧
      ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t) ∧ RefPath I x r A

def refC (p : PairParameters) : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2


theorem ref_ordered (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) : (refWord p I).ordered := by
  obtain ⟨α, -, ha, hper, hd, -, hlim⟩ := ref_edge I hI ht
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hne : (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    change _ ∈ closure (Complex.re ⁻¹' Ioo 0 I.modulus)
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
    simpa using hm.le
  have hf : refForce I = α I.force := (hlim I.force).limUnder_eq
  have hsep : I.force - I.driver ∈ Ioo (0 : ℝ) (2 * π) := hs
  have h1 : α I.force < α I.driver := ha (by linarith [hsep.1])
  have h2 : α (I.driver + 2 * π) < α I.force := ha (by linarith [hsep.2])
  rw [hper] at h2
  have hgap : ∀ i : (refWord p I).Idx, (refWord p I).gap i = refForce I + 2 * π - (refRay I).w I.time := by
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst hi
    change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
    push_cast; ring
  refine ⟨fun i k _ => le_of_eq (by rw [hgap i, hgap k]), fun i => ?_⟩
  rw [hgap i, hf, ← hd]
  exact ⟨by linarith, by linarith⟩

/-- the exterior chart read on the collar (the same facts as in E4) -/
theorem ref_chart (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x' : ℝ) (hx : x' ∈ Ioo 0 I.modulus) :
    DifferentiableOn ℂ (diskPoint I) (points (collar I x')) ∧ InjOn (diskPoint I) (points (collar I x')) ∧
      MapsTo (diskPoint I) (points (collar I x')) (points dWin) ∧
      ContinuousOn (diskShift p I) (points (collar I x')) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, -, -, hreg, -, -, hpole, -, -, -⟩ := cut_data hI he.1 he.2.1
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, hLV, hLinj, hLim⟩ := logMap_props hF hV
  set T : Set ℂ := pt ⁻¹' (I.outer.region ∩ (refRay I).domain I.time) with hT
  -- the collar lies in the image of the strip
  have hsubT : points (collar I x') ⊆ T := fun z hz => by
    obtain ⟨w, hw, hwz⟩ : pt z ∈ I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'} := interior_subset (s := pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'})) hz
    have hws : w ∈ strip I.modulus := ⟨hw.1, hw.2.trans hx.2⟩
    rw [hT, mem_preimage, ← hwz]
    show I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) ∈ _
    rw [← hLpt w hws]
    exact hLV w hws
  -- a point of the strip over a point of `T`
  have hsp : ∀ z ∈ T, stripPoint I z ∈ strip I.modulus ∧
      logMap I.modulus I.map (stripPoint I z) = z := by
    intro z hz
    obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' strip I.modulus := by
      rw [hLim]; exact hz
    set n := ⌊w0.im / (2 * π)⌋ with hn
    set w := w0 - n * (2 * π * Complex.I) with hw
    have hwre : w.re = w0.re := by simp [hw]
    have hwim : w.im = w0.im - n * (2 * π) := by simp [hw]
    have hex : ∃ w : ℂ, w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z := by
      refine ⟨w, hwre ▸ hw0, ?_, ?_⟩
      · rw [hwim]
        show _ ∈ Ico 0 (2 * π)
        have h2 := Real.two_pi_pos
        have h3 := Int.floor_le (w0.im / (2 * π))
        have h4 := Int.lt_floor_add_one (w0.im / (2 * π))
        rw [← hn, le_div_iff₀ h2] at h3
        rw [← hn, div_lt_iff₀ h2] at h4
        exact ⟨by linarith, by linarith⟩
      · have hexp : Complex.exp (w - (I.modulus : ℂ)) = Complex.exp (w0 - (I.modulus : ℂ)) := by
          rw [show w - (I.modulus : ℂ) = w0 - (I.modulus : ℂ) - n * (2 * π * Complex.I) by
            rw [hw]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
        show I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) = pt z
        rw [hexp, ← hLpt w0 hw0, hw0z]
    have h : (stripPoint I z).re ∈ Ioo 0 I.modulus ∧ (stripPoint I z).im ∈ Ico 0 fullTurn ∧
        I.logPoint (stripPoint I z) = pt z := Classical.epsilon_spec hex
    refine ⟨h.1, ?_⟩
    show value (I.logPoint (stripPoint I z)) = z
    rw [h.2.2]
    rfl
  have hext : T ⊆ (refRay I).exterior I.time := fun z hz => hz.2
  have hdp : EqOn (diskPoint I) ((refRay I).jCoord I.time) T := fun z hz => by
    have h : I.logPoint (stripPoint I z) = pt z := by
      have h1 := hLpt _ (hsp z hz).1
      rw [(hsp z hz).2] at h1
      exact h1.symm
    show value ((refRay I).j I.time (I.logPoint (stripPoint I z))) = _
    rw [h]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((differentiableOn_jCoord hf).mono hext).congr hdp).mono hsubT
  · refine InjOn.mono hsubT fun a ha b hb h => ?_
    rw [hdp ha, hdp hb] at h
    rw [← chart_jCoord hf (hext ha), ← chart_jCoord hf (hext hb), h]
  · intro z hz
    have h := (jCoord_mem hf (hext (hsubT hz))).1
    rw [← hdp (hsubT hz)] at h
    show diskPoint I z ∈ interior (Metric.ball (0 : ℂ) 1)
    rw [Metric.isOpen_ball.interior_eq]
    exact h
  · -- the shift is a periodic function of the strip read at `stripPoint`
    obtain ⟨α, -, -, -, -, -, -, ⟨hac, -, -, hap, -⟩, hbl, -, hbp, -⟩ := ref_data hI ht
    obtain ⟨⟨hζd, -, -⟩, hζp, -, hτl, -, -, hτp⟩ := cut_lift hI
    have hs' : (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
      have htot : (refWord p I).total = p.ρ := by
        change ∑ _i : Fin 1, p.ρ = p.ρ
        exact Fin.sum_univ_one _
      have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
      unfold CircleWord.strength AnnularCut.γ fullTurn
      rw [htot]
      congr 1
      unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
      field_simp
      ring
    set f : ℂ → ℝ := fun w => (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w +
      AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w with hfdef
    have hfc : ContinuousOn f (strip I.modulus) :=
      (((continuousOn_const.mul hac).sub (continuousOn_const.mul hbl.1)).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn))).add
        (continuousOn_const.mul hτl.1)
    have hfp : ∀ w ∈ strip I.modulus, f (w + (2 * π : ℝ) * Complex.I) = f w := fun w hw => by
      simp only [hfdef, hap w hw, hbp w hw, hζp w hw, hτp w hw, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, hs']
      ring
    have hE : Cover I.modulus (logMap I.modulus I.map) (stripPoint I) := by
      refine ⟨hLd, fun w _ => logMap_periodic _ _ w, hLinj, fun z hz => ?_, fun z hz => ?_⟩
      · exact (hsp z (hLim ▸ hz)).1
      · exact (hsp z (hLim ▸ hz)).2
    have h := hE.continuousOn_comp hfc hfp
    rw [hLim] at h
    exact (h.mono hsubT : ContinuousOn (fun z => f (stripPoint I z)) (points (collar I x')))

/-- the ray of the glued driver -/
def gluedRay (I : AnnularCut) (r : Radial) : PlaneRay :=
  ⟨glued I r, fun _ => 0, IGBlueprint.Lib.N20_0.exteriorTipM (glued I r)⟩

/-- the reference radial path continues the stub's ray: w2's glue -/
theorem ref_glue (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) :
    ∀ᵐ r ∂radial p.q 0 (refWord p I), (gluedRay I r).generated ∧ I.stub = (gluedRay I r).prefixTo I.time := by
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  obtain ⟨hg, hst, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  have hUa := (IGBlueprint.Lib.N20_0.continuous_of_generated hg).1
  have h := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
    (v := refForce I) hp.1.1 hρ hx
  refine h.mono fun r hr => ?_
  have hU : Continuous (glued I r) := by
    unfold glued
    refine Continuous.if_le hUa (continuous_const.sub ((hr.cont.comp (continuous_real_toNNReal.comp
      (continuous_id.sub continuous_const))).sub continuous_const)) continuous_id continuous_const ?_
    rintro t rfl
    simp
  have heq : EqOn (refRay I).U (glued I r) (Iic I.time) := fun t h => (if_pos (show t ≤ I.time from h)).symm
  have hform : ∀ t, I.time ≤ t →
      glued I r t = glued I r I.time - (r.W (t - I.time).toNNReal - r.W 0) := by
    intro t htt
    have h0 : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
    rcases htt.eq_or_lt with rfl | htt
    · simp
    · rw [h0]; exact if_neg (not_le.2 htt)
  obtain ⟨h1, -, h3⟩ := IGBlueprint.Lib.N79_1Glue.generated_glue hU hg heq
    (IGBlueprint.Lib.N79_1RefTail.glue_tail hr hform) (X := fun _ => 0)
    (fun _ => ⟨le_rfl, by positivity⟩)
  exact ⟨h1, hst.trans h3.symm⟩


/-- the chart of the cut, on the closed strip -/
theorem logPoint_cont (I : AnnularCut) (hI : I.marked) :
    ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcl := hI.2.2.2.2.1.2
  have hin : MapsTo (fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) {w : ℂ | w.re ∈ Ioo 0 I.modulus}
      (pt '' AnnularCut.ring I.modulus) := by
    intro w hw
    refine ⟨_, ?_, rfl⟩
    have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [e, Real.exp_lt_one_iff]; linarith [hw.2]
  have hc : Continuous fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ))) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have hclos : closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} = {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
    change closure (Complex.re ⁻¹' Ioo 0 I.modulus) = Complex.re ⁻¹' Icc 0 I.modulus
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
  have h2 := hin.closure hc
  rw [hclos] at h2
  exact hcl.comp hc.continuousOn h2

/-- the open strip is carried into the exterior domain of the stub -/
theorem logPoint_domain (I : AnnularCut) (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hst : I.stub = e.prefixTo I.time) : ∀ w ∈ I.openStrip, I.logPoint w ∈ e.domain I.time := by
  intro w hw
  have hbij := hI.2.2.2.2.1.1.2.2.1
  have hmem : I.logPoint w ∈ I.region := by
    refine hbij.mapsTo ⟨_, ?_, rfl⟩
    have e1 : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    have hw' : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨?_, ?_⟩
    · rw [e1]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
    · rw [e1, Real.exp_lt_one_iff]; linarith [hw'.2]
  have h2 : I.logPoint w ∈ connectedComponentIn I.stub.traceᶜ pole := not_not.1 hmem.2
  rw [hst, IGBlueprint.Lib.N23_1.prefix_trace_eq hg] at h2
  exact h2

/-- the data of `RefPath`, with the line joined after the stub read up to each of its times: it is the glued ray -/
def RefRuns (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
    (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ τ, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ (A = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ))) ∧
    ∀ u ∈ Ioc 0 τ, I.stub.join ((Curve.ofFun fun s => pt (Pt (s.toNNReal * u))).map (I.logPoint ∘ value)) =
      (gluedRay I r).prefixTo (I.time + u)

/-- the glued ray, read back in the strip and stopped at the level `x`, read at every time -/
theorem ref_curve_runs (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWord p I),
      (G r).Simple ∧ (G r).start = I.start false ∧ (G r).finish ∈ I.strip ∧ (G r).trace ⊆ I.strip ∪ I.base ∧
      (G r).finish ∈ level x ∧ (G r).firstTime (level x) = 1 ∧
      (∃ t > I.time, I.stub.join ((G r).map (I.logPoint ∘ value)) = (gluedRay I r).prefixTo t) ∧
      RefRuns I x r (G r) := by
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxw : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  obtain ⟨hg, hst, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨α, hα, hanti, hαper, hαd, -, hlim⟩ := ref_edge I hI ht
  obtain ⟨hd, h1, hper, hinj, himg, hcpt, hmod, harg, hargOf⟩ := ref_read I hI ht
  have hUa := (IGBlueprint.Lib.N20_0.continuous_of_generated hg).1
  have hW0 : ∀ᵐ r ∂radial p.q 0 (refWord p I), r.W 0 = (refRay I).w I.time :=
    (IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hxw).mono fun r h => h.2.2.2.2.1
  have hb : ∀ᵐ r ∂radial p.q 0 (refWord p I), (gluedRay I r).generated ∧
      (∀ t ≤ I.time, (gluedRay I r).η t = (refRay I).η t) ∧ ((gluedRay I r).inward I.time).W = r.W := by
    have h := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1.1 hρ hxw
    refine (h.and hW0).mono fun r hr => ?_
    obtain ⟨hr, h0⟩ := hr
    have hU : Continuous (glued I r) := by
      unfold glued
      refine Continuous.if_le hUa (continuous_const.sub ((hr.cont.comp (continuous_real_toNNReal.comp
        (continuous_id.sub continuous_const))).sub continuous_const)) continuous_id continuous_const ?_
      rintro t rfl
      simp
    have heq : EqOn (refRay I).U (glued I r) (Iic I.time) := fun t h => (if_pos (show t ≤ I.time from h)).symm
    have hat : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
    have hform : ∀ t, I.time ≤ t →
        glued I r t = glued I r I.time - (r.W (t - I.time).toNNReal - r.W 0) := by
      intro t htt
      rcases htt.eq_or_lt with rfl | htt
      · simp
      · rw [hat]; exact if_neg (not_le.2 htt)
    obtain ⟨g1, g2, -⟩ := IGBlueprint.Lib.N79_1Glue.generated_glue hU hg heq
      (IGBlueprint.Lib.N79_1RefTail.glue_tail hr hform) (X := fun _ => 0)
      (fun _ => ⟨le_rfl, by positivity⟩)
    refine ⟨g1, g2, funext fun u => ?_⟩
    have hwT : (gluedRay I r).w I.time = (refRay I).w I.time := by
      change -fracTurn (glued I r I.time) = -fracTurn ((refRay I).U I.time)
      rw [hat]
    have hu : (0 : ℝ) ≤ (u : ℝ) := u.2
    change (gluedRay I r).w I.time - (glued I r (I.time + u) - glued I r I.time) = r.W u
    rw [hwT, hform (I.time + u) (by linarith), add_sub_cancel_left, Real.toNNReal_coe, h0]
    ring
  have htip : ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W ∧
      Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      Function.Injective (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * IGBlueprint.Lib.N23_1.radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α I.driver := by
    have h := IGBlueprint.Lib.N79_1RefTail.ae_tip_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1 hρ hxw
    refine (h.and hW0).mono fun r hr => ?_
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := hr
    exact ⟨a1, a2, a3, a4, a5, a6.trans hαd.symm⟩
  obtain ⟨G, hG, hae⟩ := IGBlueprint.Lib.N79_1RefCurve79.ref_curve_path hg hx
    (rfl : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus}) hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf
    hlim hmod (logPoint_cont I hI) (logPoint_domain I hI hg hst) (fun w _ => rfl) htip
  refine ⟨G, hG, (hae.and (htip.and hb)).mono fun r hr => ?_⟩
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, hcont, τ, hτ, Pt, hPc, hPi, hPu, hGe, hrun⟩, ⟨-, hcov, -, hexp, -⟩, g1, g2, g3⟩ := hr
  obtain ⟨t, htt, he⟩ := hcont (gluedRay I r) g1 g2 g3
  rw [← hst] at he
  refine ⟨r1, r2, r3, r4, r5, r6, ⟨t, htt, he⟩, τ, hτ, Pt, hPc, hPi, fun u hu => ⟨(hPu u hu).1, (hPu u hu).2.1⟩, ?_, hcov,
    hGe, fun u hu => by rw [hst]; exact hrun (gluedRay I r) g1 g2 g3 u hu.1 hu.2⟩
  intro u hu h1
  refine lt_of_le_of_ne (hPu u hu).1.1 fun h0 => ?_
  have h2 := ((hPu u hu).2.2 h0.symm).1
  rw [← hexp u, Complex.norm_exp] at h1
  simp [Complex.mul_re, h2] at h1


end IGBlueprint.QLines

/-! ### The stub of the grown cut is a measurable function of the stopped record -/

namespace IGBlueprint.Cut79

open IGBlueprint IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.Lib
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

attribute [-instance] IGBlueprint.curveTopology

theorem measurable_ofRaw79 : Measurable Curve.ofRaw := CurveBorel.continuous_ofRaw.measurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [local instance] N24_5.sph_borel'

/-- `ofFun` of a function continuous on the unit interval, as `ofRaw`. -/
theorem ofFun_eq_ofRaw {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    Curve.ofFun F = Curve.ofRaw ⟨fun u => F u, continuousOn_iff_continuous_domRestrict.1 hF⟩ := by
  unfold Curve.ofFun
  have hex : ∃ p : RawCurve, ∀ u : unitInterval, p u = F u :=
    ⟨⟨fun u => F u, continuousOn_iff_continuous_domRestrict.1 hF⟩, fun _ => rfl⟩
  have h := Classical.epsilon_spec hex
  congr 1
  exact ContinuousMap.ext h

theorem ofFun_congrI {F G : ℝ → Sph} (h : ∀ u : unitInterval, F u = G u) : Curve.ofFun F = Curve.ofFun G := by
  unfold Curve.ofFun
  have e : (fun p : RawCurve => ∀ u : unitInterval, p u = F u) = (fun p : RawCurve => ∀ u : unitInterval, p u = G u) := by
    funext p
    exact propext (forall_congr' fun u => by rw [h u])
  rw [e]

/-- the rational points of the unit interval -/
abbrev Qpt : Type := {u : unitInterval // ∃ x : ℚ, (x : ℝ) = (u : ℝ)}

instance : Countable Qpt := by
  have h : ∀ u : Qpt, ∃ x : ℚ, (x : ℝ) = (u.1 : ℝ) := fun u => u.2
  choose f hf using h
  refine Function.Injective.countable (f := f) fun a b hab => ?_
  refine Subtype.ext (Subtype.ext ?_)
  rw [← hf a, ← hf b, hab]

theorem dense_qpt : Dense {u : unitInterval | ∃ x : ℚ, (x : ℝ) = (u : ℝ)} := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h01 : (0 : ℝ) < 1 := one_pos
  have key : ∃ x : ℚ, (x : ℝ) ∈ Ioo 0 1 ∧ |(x : ℝ) - u| < ε := by
    have hlt : max 0 ((u : ℝ) - ε) < min 1 ((u : ℝ) + ε) := by
      refine max_lt (lt_min h01 ?_) (lt_min ?_ ?_)
      · linarith [u.2.1]
      · linarith [u.2.2]
      · linarith
    obtain ⟨x, h1, h2⟩ := exists_rat_btwn hlt
    refine ⟨x, ⟨lt_of_le_of_lt (le_max_left _ _) h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩, ?_⟩
    rw [abs_sub_lt_iff]
    constructor
    · linarith [lt_of_lt_of_le h2 (min_le_right _ _)]
    · linarith [lt_of_le_of_lt (le_max_right _ _) h1]
  obtain ⟨x, hx, hxu⟩ := key
  refine ⟨⟨x, hx.1.le, hx.2.le⟩, ⟨x, rfl⟩, ?_⟩
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
  exact hxu

/-- a curve can be read measurably from the values of a path at the rational times -/
theorem exists_curveOfSamples : ∃ c : (Qpt → Sph) → Curve, Measurable c ∧
    ∀ F : ℝ → Sph, ContinuousOn F unitInterval → c (fun q => F (q.1 : ℝ)) = Curve.ofFun F := by
  letI : MeasurableSpace RawCurve := borel RawCurve
  haveI : BorelSpace RawCurve := ⟨rfl⟩
  set smp : RawCurve → (Qpt → Sph) := fun f q => f q.1 with hsmp
  have hc : Continuous smp := continuous_pi fun q => continuous_eval_const q.1
  have hinj : Function.Injective smp := by
    intro f g h
    refine ContinuousMap.coe_injective (Continuous.ext_on dense_qpt f.continuous g.continuous fun u hu => ?_)
    exact congrFun h ⟨u, hu⟩
  have hemb : MeasurableEmbedding smp := hc.measurable.measurableEmbedding hinj
  obtain ⟨c, hcm, hce⟩ := hemb.exists_measurable_extend (g := Curve.ofRaw)
    measurable_ofRaw79 (fun _ => inferInstance)
  refine ⟨c, hcm, fun F hF => ?_⟩
  rw [ofFun_eq_ofRaw hF]
  exact congrFun hce ⟨fun u => F u, continuousOn_iff_continuous_domRestrict.1 hF⟩

/-- the dyadic point below `s` -/
def dyad (k : ℕ) (s : ℝ) : ℝ := (⌊s * 2 ^ k⌋ : ℝ) / 2 ^ k

theorem dyad_le (k : ℕ) (s : ℝ) : dyad k s ≤ s := by
  unfold dyad
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem tendsto_dyad (s : ℝ) : Tendsto (fun k => dyad k s) atTop (𝓝 s) := by
  have hlow : ∀ k, s - (1 / 2) ^ k ≤ dyad k s := by
    intro k
    unfold dyad
    rw [le_div_iff₀ (by positivity)]
    have h := Int.sub_one_lt_floor (s * 2 ^ k)
    have e : (s - (1 / 2) ^ k) * 2 ^ k = s * 2 ^ k - 1 := by
      rw [sub_mul, ← mul_pow]
      norm_num
    rw [e]
    exact h.le
  have h0 : Tendsto (fun k : ℕ => s - (1 / 2 : ℝ) ^ k) atTop (𝓝 s) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub s
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hlow fun k => dyad_le k s

/-- a jointly measurable version of the tip -/
def tipJ (U : ℝ → ℝ) (s : ℝ) : ℂ := limUnder atTop fun k => IGBlueprint.Lib.N20_0.exteriorTipM U (dyad k s)

theorem measurable_tipJ {α : Type*} [MeasurableSpace α] {U : α → ℝ → ℝ} {s : α → ℝ} (hU : Measurable U)
    (hs : Measurable s) : Measurable fun a => tipJ (U a) (s a) := by
  unfold tipJ
  refine (StronglyMeasurable.limUnder (l := atTop) (fun k => ?_)).measurable
  have h2 : Measurable fun x : (ℝ → ℝ) × ℤ => IGBlueprint.Lib.N20_0.exteriorTipM x.1 ((x.2 : ℝ) / 2 ^ k) :=
    measurable_from_prod_countable_left fun m => IGBlueprint.Lib.N20_0.measurable_exteriorTipM ((m : ℝ) / 2 ^ k)
  have hfl : Measurable fun a => ⌊s a * 2 ^ k⌋ := Int.measurable_floor.comp (hs.mul_const _)
  exact (h2.comp (hU.prodMk hfl)).stronglyMeasurable

/-- the tip read through `tipJ`, on times where `exteriorTipM` is a known continuous function -/
theorem tipJ_eq {U : ℝ → ℝ} {η : ℝ → ℂ} (hη : Continuous η) {s : ℝ}
    (h : ∀ t ≤ s, IGBlueprint.Lib.N20_0.exteriorTipM U t = η t) : tipJ U s = η s := by
  unfold tipJ
  refine Tendsto.limUnder_eq ?_
  have e : (fun k => IGBlueprint.Lib.N20_0.exteriorTipM U (dyad k s)) = fun k => η (dyad k s) :=
    funext fun k => h _ (dyad_le k s)
  rw [e]
  exact (hη.tendsto s).comp (tendsto_dyad s)

/-- the tip reads the driver only up to the time -/
theorem exteriorTipM_congr {U U' : ℝ → ℝ} (hU : Continuous U) (hU' : Continuous U') {s : ℝ}
    (h : EqOn U U' (Iic s)) : IGBlueprint.Lib.N20_0.exteriorTipM U s = IGBlueprint.Lib.N20_0.exteriorTipM U' s := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  have key : (fun n : ℕ => (Real.exp (-(n : ℝ)) : ℂ) *
        (IGBlueprint.Lib.N20_1T.tipM (s + (n : ℝ)).toNNReal (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ))))⁻¹)
      =ᶠ[atTop] fun n : ℕ => (Real.exp (-(n : ℝ)) : ℂ) *
        (IGBlueprint.Lib.N20_1T.tipM (s + (n : ℝ)).toNNReal (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))))⁻¹ := by
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hsn : 0 ≤ s + (n : ℝ) := by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    set t := (s + (n : ℝ)).toNNReal with ht
    have hg : Continuous (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ))) :=
      (hU.comp (continuous_const.add NNReal.continuous_coe)).neg
    have hg' : Continuous (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) :=
      (hU'.comp (continuous_const.add NNReal.continuous_coe)).neg
    have heq : EqOn (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ)))
        (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) (Iic t) := by
      intro u hu
      have hu' : (u : ℝ) ≤ s + n := by
        have h1 : (u : ℝ) ≤ t := NNReal.coe_le_coe.2 hu
        rwa [ht, Real.coe_toNNReal _ hsn] at h1
      exact congrArg Neg.neg (h (show -(n : ℝ) + (u : ℝ) ∈ Iic s from by
        show -(n : ℝ) + (u : ℝ) ≤ s
        linarith))
    have htip : IGBlueprint.Lib.N20_1T.tipM t (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ))) =
        IGBlueprint.Lib.N20_1T.tipM t (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) := by
      unfold IGBlueprint.Lib.N20_1T.tipM
      congr 1
      funext m
      rw [IGBlueprint.Lib.N20_1T.toC_of_continuous hg, IGBlueprint.Lib.N20_1T.toC_of_continuous hg']
      unfold IGBlueprint.Lib.N20_1T.psi
      have hinv := IGBlueprint.Lib.N27_1.DiskCongr.radialInv_congr
        (W := IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ)))
        (W' := IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) (t := t) heq
      have hval : IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ)) t =
          IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ)) t := heq (mem_Iic.2 le_rfl)
      change radialInv (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ))) t _ =
        radialInv (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ))) t _
      rw [hinv]
      change radialInv _ t ((IGBlueprint.Lib.N20_1T.rho m : ℂ) *
          cis (IGBlueprint.Lib.N20_0.exteriorDriver U (-(n : ℝ)) t)) =
        radialInv _ t ((IGBlueprint.Lib.N20_1T.rho m : ℂ) *
          cis (IGBlueprint.Lib.N20_0.exteriorDriver U' (-(n : ℝ)) t))
      rw [hval]
    change _ * (IGBlueprint.Lib.N20_1T.tipM t _)⁻¹ = _ * (IGBlueprint.Lib.N20_1T.tipM t _)⁻¹
    rw [htip]
  unfold IGBlueprint.Lib.N20_0.exteriorTipM limUnder
  rw [Filter.map_congr key]

/-- the stopped driver, as a radial path -/
def stopR (z : StateRec) : Radial := ⟨z.2.1.1, z.2.1.2.1, ⊤⟩

theorem measurable_glued_stop (I : AnnularCut) : Measurable fun z : StateRec => glued I (stopR z) := by
  refine measurable_pi_iff.2 fun t => ?_
  unfold glued stopR
  by_cases ht : t ≤ I.time
  · simp only [if_pos ht]
    exact measurable_const
  · simp only [if_neg ht]
    have h1 : ∀ s : ℝ≥0, Measurable fun z : StateRec => z.2.1.1 s := fun s =>
      (measurable_pi_apply s).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
    exact measurable_const.sub ((h1 _).sub (h1 0))

/-- the stub read off the record -/
def stubPath (I : AnnularCut) (z : StateRec) (t : ℝ) : Sph :=
  if t ≤ 0 then pt 0 else pt (tipJ (glued I (stopR z)) (I.time + (z.1 : ℝ) + Real.log t))

theorem measurable_stubPath (I : AnnularCut) (t : ℝ) : Measurable fun z => stubPath I z t := by
  unfold stubPath
  by_cases ht : t ≤ 0
  · simp only [if_pos ht]
    exact measurable_const
  · simp only [if_neg ht]
    refine (OnePoint.continuous_coe (X := ℂ)).measurable.comp
      (measurable_tipJ (measurable_glued_stop I) ?_)
    exact (measurable_const.add (measurable_coe_nnreal_real.comp measurable_fst)).add measurable_const

/-- For a continuous driver, the record reads the stub of the glued ray. -/
theorem stubPath_record (I : AnnularCut) (r : Radial) (a : CircleWord) (t : ℝ≥0) (hW : Continuous r.W)
    (hU : Continuous (glued I r)) (hg : (gluedRay I r).generated) (hUa : Continuous (refRay I).U)
    {q : ℝ} (hq : q ∈ unitInterval) :
    stubPath I (r.record a t) q =
      (if q ≤ 0 then pt 0 else pt ((gluedRay I r).η (I.time + (t : ℝ) + Real.log q))) := by
  unfold stubPath
  by_cases h0 : q ≤ 0
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0]
  have hz : (r.record a t).1 = t := rfl
  rw [hz]
  refine congrArg pt ?_
  have hW' : (stopR (r.record a t)).W = fun s => r.W (min t s) := rfl
  have hUs : Continuous (glued I (stopR (r.record a t))) := by
    unfold glued
    rw [hW']
    refine Continuous.if_le hUa (continuous_const.sub (((hW.comp (continuous_const.min
      continuous_id)).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).sub
      continuous_const)) continuous_id continuous_const ?_
    rintro x rfl
    simp
  have heq : EqOn (glued I (stopR (r.record a t))) (glued I r) (Iic (I.time + (t : ℝ))) := by
    intro x hx
    have hx' : x ≤ I.time + (t : ℝ) := hx
    unfold glued
    rw [hW']
    by_cases h : x ≤ I.time
    · rw [if_pos h, if_pos h]
    rw [if_neg h, if_neg h]
    have hle : (x - I.time).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 (by linarith)
    have e1 : min t (x - I.time).toNNReal = (x - I.time).toNNReal := min_eq_right hle
    have e0 : min t (0 : ℝ≥0) = 0 := min_eq_right (zero_le)
    simp only [e1, e0]
  have hη : Continuous (gluedRay I r).η := (IGBlueprint.Lib.N20_0.continuous_of_generated hg).2
  have hlog : Real.log q ≤ 0 := Real.log_nonpos hq.1 hq.2
  refine tipJ_eq hη fun x hx => ?_
  have hxt : x ≤ I.time + (t : ℝ) := by linarith
  rw [exteriorTipM_congr hUs hU (heq.mono (Iic_subset_Iic.2 hxt))]
  rfl

/-- `marked` gives the reading of the tip. -/
theorem tipRead_of_marked {I : AnnularCut} (hI : I.marked) : TipRead I :=
  hI.2.2.2.2.2.2.2.1

/-- A curve on the circle cannot fill a capacity interval. -/
theorem exists_tip_inside {W : Angle} (hW : Continuous W) (hgen : ∀ t, diskGenerated W t)
    (htip : Continuous (radialTip W)) {a b : ℝ≥0} (hab : a < b) :
    ∃ u ∈ Ioo a b, ‖radialTip W u‖ < 1 := by
  by_contra h
  have h' : ∀ u ∈ Ioo a b, 1 ≤ ‖radialTip W u‖ := fun u hu => not_lt.1 fun hl => h ⟨u, hu, hl⟩
  have hcl : ∀ u ∈ Icc a b, 1 ≤ ‖radialTip W u‖ := by
    have hsub : closure (Ioo a b) ⊆ {u | 1 ≤ ‖radialTip W u‖} :=
      closure_minimal h' (isClosed_le continuous_const htip.norm)
    rw [closure_Ioo hab.ne] at hsub
    exact hsub
  have hset : D \ radialTip W '' Icc 0 b = D \ radialTip W '' Icc 0 a := by
    refine Subset.antisymm (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hab.le))) ?_
    rintro z ⟨hz, hza⟩
    refine ⟨hz, ?_⟩
    rintro ⟨u, hu, rfl⟩
    rcases le_or_gt u a with hua | hua
    · exact hza ⟨u, ⟨hu.1, hua⟩, rfl⟩
    · have h1 := hcl u ⟨hua.le, hu.2⟩
      have h2 : ‖radialTip W u‖ < 1 := by
        have : radialTip W u ∈ ball (0 : ℂ) 1 := hz
        rwa [mem_ball_zero_iff] at this
      exact absurd h2 (not_lt.2 h1)
  have ha := hgen a
  have hb := hgen b
  simp only [diskGenerated] at ha hb
  obtain ⟨-, -, haB, haI, hag, haU⟩ := ha
  obtain ⟨-, -, hbB, -, hbg, hbU⟩ := hb
  have hdom : radialDomain W b = radialDomain W a := by rw [hbU, haU, hset]
  have hwa := IGBlueprint.Lib.RadSew.contW hW a
  have hwb := IGBlueprint.Lib.RadSew.contW hW b
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have h0U : (0 : ℂ) ∈ radialDomain W a := by
    have hne : (radialDomain W a).Nonempty := ⟨_, haB.mapsTo h0D⟩
    rw [haU] at hne ⊢
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
  have hga0 : radialMap W a 0 = 0 := IGBlueprint.Lib.RadGen.radialMap_zero hwa
  have hfa0 : radialInv W a 0 = 0 := by
    have := haI.2 h0U
    rwa [hga0] at this
  have hDo : IsOpen D := isOpen_ball
  have hfd : DifferentiableOn ℂ (radialInv W a) D := IGBlueprint.Lib.radialInv_differentiableOn hwa
  have hgad := IGBlueprint.Lib.N36_3.differentiableOn_radialMap hwa
  have hgbd := IGBlueprint.Lib.N36_3.differentiableOn_radialMap hwb
  have hfdat : DifferentiableAt ℂ (radialInv W a) 0 := hfd.differentiableAt (hDo.mem_nhds h0D)
  have hUo := IGBlueprint.Lib.RadGen.isOpen_radialDomain hwa
  have hgaat : DifferentiableAt ℂ (radialMap W a) (radialInv W a 0) := by
    rw [hfa0]; exact hgad.differentiableAt (hUo.mem_nhds h0U)
  have hgbat : DifferentiableAt ℂ (radialMap W b) (radialInv W a 0) := by
    rw [hfa0]
    exact hgbd.differentiableAt ((IGBlueprint.Lib.RadGen.isOpen_radialDomain hwb).mem_nhds (hdom ▸ h0U))
  have h1 : deriv (radialMap W a ∘ radialInv W a) 0 = 1 := by
    have e : radialMap W a ∘ radialInv W a =ᶠ[𝓝 0] id := by
      filter_upwards [hDo.mem_nhds h0D] with z hz
      exact haI.1 hz
    rw [e.deriv_eq, deriv_id]
  rw [deriv_comp _ hgaat hfdat, hfa0, IGBlueprint.Lib.RadGen.deriv_radialMap_zero hwa] at h1
  have h2 : deriv (radialMap W b ∘ radialInv W a) 0 = (Real.exp b : ℂ) * deriv (radialInv W a) 0 := by
    rw [deriv_comp _ hgbat hfdat, hfa0, IGBlueprint.Lib.RadGen.deriv_radialMap_zero hwb]
  have hmaps : MapsTo (radialInv W a) D (radialDomain W b) := by
    rw [hdom]; exact haB.mapsTo
  have hFd : DifferentiableOn ℂ (radialMap W b ∘ radialInv W a) (ball 0 1) := hgbd.comp hfd hmaps
  have hF0 : (radialMap W b ∘ radialInv W a) 0 = 0 := by
    rw [Function.comp_apply, hfa0, IGBlueprint.Lib.RadGen.radialMap_zero hwb]
  have hFm : MapsTo (radialMap W b ∘ radialInv W a) (ball 0 1)
      (closedBall ((radialMap W b ∘ radialInv W a) 0) 1) := by
    rw [hF0]
    intro z hz
    exact ball_subset_closedBall (IGBlueprint.Lib.radialMap_mem (hmaps hz))
  have hbound := Complex.norm_deriv_le_one_of_mapsTo_ball hFd hFm one_pos
  have h3 : deriv (radialInv W a) 0 = ((Real.exp a : ℂ))⁻¹ := eq_inv_of_mul_eq_one_right h1
  rw [h2, h3, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hbound
  exact absurd (Real.exp_le_exp.1 hbound) (not_le.2 (NNReal.coe_lt_coe.2 hab))

/-- what a path in the strip has to do with the radial path `r` up to the time `T` -/
def Traces (I : AnnularCut) (r : Radial) (T : ℝ≥0) (Pt : ℝ≥0 → ℂ) : Prop :=
  ContinuousOn Pt (Icc 0 T) ∧
    (∀ u ≤ T, 0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re) ∧
    ∀ u ≤ T, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re

/-- there is only one such path -/
theorem traces_unique {I : AnnularCut} (hI : I.marked) {r : Radial} {T : ℝ≥0} (hT : 0 < T)
    (hW : Continuous r.W) (hgen : ∀ t, diskGenerated r.W t) (htip : Continuous (radialTip r.W))
    {Pt Pt' : ℝ≥0 → ℂ} (h : Traces I r T Pt) (h' : Traces I r T Pt') : EqOn Pt Pt' (Icc 0 T) := by
  have ht := tipRead_of_marked hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨α, -, ha, hper, -, -, hlim⟩ := ref_edge I hI ht
  obtain ⟨-, -, hsper, hsinj, -, -, -, hac, harg⟩ := ref_read I hI ht
  have hopen : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  have hconv : Convex ℝ I.openStrip := by
    rw [hopen]
    exact (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm
  have hne : (𝓝[I.openStrip] (0 : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, hopen, Complex.closure_preimage_re, closure_Ioo hm.ne]
    simpa using hm.le
  -- a turn of the strip turns the argument back
  have hturn : ∀ j : ℤ, ∀ w ∈ I.openStrip,
      refArg I (w + ((j * (2 * π) : ℝ) : ℂ) * Complex.I) = refArg I w - j * (2 * π) := by
    intro j
    set c : ℂ := ((j * (2 * π) : ℝ) : ℂ) * Complex.I with hc
    have hcre : c.re = 0 := by simp [hc]
    have hmem : ∀ w ∈ I.openStrip, w + c ∈ I.openStrip := by
      intro w hw
      have : (w + c).re = w.re := by rw [Complex.add_re, hcre, add_zero]
      show (w + c).re ∈ Ioo 0 I.modulus
      rw [this]; exact hw
    have hper2 : Function.Periodic (stubMap I ·) 0 := fun w => by simp
    have hsp : ∀ w ∈ I.openStrip, stubMap I (w + c) = stubMap I w := by
      have h1 : ∀ n : ℕ, ∀ w ∈ I.openStrip,
          stubMap I (w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I) = stubMap I w ∧
          w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I ∈ I.openStrip := by
        intro n
        induction n with
        | zero => intro w hw; simp [hw]
        | succ n ih =>
          intro w hw
          obtain ⟨e1, m1⟩ := ih w hw
          have e : w + (((n + 1 : ℕ) * (2 * π) : ℝ) : ℂ) * Complex.I =
              (w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I) + ((2 * π : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [e]
          refine ⟨(hsper _ m1).trans e1, ?_⟩
          show _ ∈ Ioo 0 I.modulus
          have : ((w + ((n * (2 * π) : ℝ) : ℂ) * Complex.I) + ((2 * π : ℝ) : ℂ) * Complex.I).re = w.re := by simp
          rw [this]; exact hw
      intro w hw
      rcases Int.eq_nat_or_neg j with ⟨n, hn | hn⟩
      · have : c = ((n * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hc, hn]; push_cast; ring
        rw [this]; exact (h1 n w hw).1
      · have e : c = -(((n * (2 * π) : ℝ) : ℂ) * Complex.I) := by rw [hc, hn]; push_cast; ring
        have m : w + c ∈ I.openStrip := hmem w hw
        have h2 := (h1 n _ m).1
        have e2 : w + c + ((n * (2 * π) : ℝ) : ℂ) * Complex.I = w := by rw [e]; ring
        rw [e2] at h2
        exact h2.symm
    set g : ℂ → ℝ := fun w => (refArg I (w + c) - refArg I w) / (2 * π) with hg
    have hgc : ContinuousOn g I.openStrip :=
      ((hac.comp (continuousOn_id.add continuousOn_const) hmem).sub hac).div_const _
    have hgint : ∀ w ∈ I.openStrip, ∃ n : ℤ, g w = n := by
      intro w hw
      have h1 := (harg _ (hmem w hw)).2
      have h2 := (harg w hw).2
      rw [hsp w hw] at h1
      have h3 : cis (refArg I (w + c)) = cis (refArg I w) := by
        have hn : (‖stubMap I w‖ : ℂ) ≠ 0 := by
          exact_mod_cast (norm_ne_zero_iff.2 (harg w hw).1)
        exact mul_left_cancel₀ hn (h1.symm.trans h2)
      unfold cis at h3
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
      refine ⟨n, ?_⟩
      have h4 := congrArg Complex.im hn
      simp at h4
      rw [hg]
      dsimp only
      rw [div_eq_iff (by positivity), h4]
      ring
    have hgconst : ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, g x = g y := by
      intro x hx y hy
      by_contra hxy
      have hconn := (hconv.isPreconnected.image g hgc)
      have key : ∀ x y, x ∈ I.openStrip → y ∈ I.openStrip → g x < g y → False := by
        intro x y hx hy hlt
        obtain ⟨m, hm'⟩ := hgint x hx
        obtain ⟨n, hn'⟩ := hgint y hy
        have hmn : m < n := by exact_mod_cast (hm' ▸ hn' ▸ hlt)
        have hmid : (m : ℝ) + 1 / 2 ∈ Icc (g x) (g y) := by
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
          rw [hm', hn']
          constructor <;> linarith
        obtain ⟨z, hz, hzz⟩ := hconn.Icc_subset (mem_image_of_mem g hx) (mem_image_of_mem g hy) hmid
        obtain ⟨k, hk⟩ := hgint z hz
        rw [hk] at hzz
        have h2 : (2 : ℤ) * k = 2 * m + 1 := by
          have : (2 : ℝ) * k = 2 * m + 1 := by rw [hzz]; ring
          exact_mod_cast this
        omega
      rcases lt_or_gt_of_ne hxy with hl | hl
      · exact key x y hx hy hl
      · exact key y x hy hx hl
    intro w hw
    have hlim0 : Tendsto (refArg I) (𝓝[I.openStrip] (0 : ℂ)) (𝓝 (α 0)) := by simpa using hlim 0
    have hlimc : Tendsto (refArg I) (𝓝[I.openStrip] c) (𝓝 (α (j * (2 * π)))) := hlim _
    have htr : Tendsto (fun x => x + c) (𝓝[I.openStrip] (0 : ℂ)) (𝓝[I.openStrip] c) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun x => x + c) (𝓝 (0 : ℂ)) (𝓝 (0 + c)) := (continuous_add_const c).tendsto 0
        rw [zero_add] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using hmem x hx
    have hg0 : Tendsto g (𝓝[I.openStrip] (0 : ℂ)) (𝓝 ((α (j * (2 * π)) - α 0) / (2 * π))) :=
      ((hlimc.comp htr).sub hlim0).div_const _
    have hgw : Tendsto g (𝓝[I.openStrip] (0 : ℂ)) (𝓝 (g w)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using hgconst w hw x hx
    have hval := tendsto_nhds_unique hgw hg0
    have hα : α (j * (2 * π)) = α 0 - j * (2 * π) := by
      have h1 : ∀ n : ℕ, α (n * (2 * π)) = α 0 - n * (2 * π) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have e : ((n + 1 : ℕ) : ℝ) * (2 * π) = n * (2 * π) + 2 * π := by push_cast; ring
          rw [e, hper, ih]
          ring
      have h2 : ∀ n : ℕ, α (-(n * (2 * π))) = α 0 + n * (2 * π) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h3 := hper (-(((n + 1 : ℕ) : ℝ) * (2 * π)))
          have e : -(((n + 1 : ℕ) : ℝ) * (2 * π)) + 2 * π = -(n * (2 * π)) := by push_cast; ring
          rw [e, ih] at h3
          push_cast at h3 ⊢
          linarith
      rcases Int.eq_nat_or_neg j with ⟨n, hn | hn⟩
      · rw [hn]; push_cast; exact h1 n
      · rw [hn]; push_cast
        rw [neg_mul, h2 n]; ring
    have hgv : g w = -j := by
      rw [hval, hα]
      field_simp
      ring
    have : (refArg I (w + c) - refArg I w) / (2 * π) = -j := hgv
    rw [div_eq_iff (by positivity)] at this
    linarith
  -- the two paths agree where the tip is inside the disk
  set E : Set ℝ≥0 := {u | u ∈ Icc 0 T ∧ ‖radialTip r.W u‖ < 1} with hE
  have hEq : EqOn Pt Pt' E := by
    rintro u ⟨hu, hin⟩
    obtain ⟨m1, s1, a1⟩ := h.2.1 u hu.2 (h.2.2 u hu.2 hin)
    obtain ⟨m2, s2, a2⟩ := h'.2.1 u hu.2 (h'.2.2 u hu.2 hin)
    obtain ⟨j, hj⟩ := hsinj _ m1 _ m2 (s1.trans s2.symm)
    have h1 := hturn j _ m1
    rw [← hj, a1, a2] at h1
    have hj0 : (j : ℝ) * (2 * π) = 0 := by linarith
    rw [hj, hj0]
    simp
  have hdense : Icc 0 T ⊆ closure E := by
    have hsub : Ioo 0 T ⊆ closure E := by
      intro u hu
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨b, hub, hb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨T, hu.2⟩
      obtain ⟨v, hv, hin⟩ := exists_tip_inside hW hgen htip (lt_min hub hu.2)
      refine ⟨v, hb ⟨hv.1.le, lt_of_lt_of_le hv.2 (min_le_left _ _)⟩, ?_, hin⟩
      exact ⟨zero_le, (lt_of_lt_of_le hv.2 (min_le_right _ _)).le⟩
    have h2 := closure_minimal hsub isClosed_closure
    rwa [closure_Ioo hT.ne] at h2
  exact hEq.of_subset_closure h.1 h'.1 (fun u hu => hu.1) hdense

/-- **The stub of the grown cut is a measurable function of the stopped record.** -/
theorem cutStubMeas (p : PairParameters) (hp : p.good) : CutStubMeas p := by
  intro I hI hsep s hs τ hτ
  have ht := tipRead_of_marked hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨c, hc, hce⟩ := exists_curveOfSamples
  refine ⟨fun z => c fun q => stubPath I z (q.1 : ℝ), hc.comp (measurable_pi_iff.2 fun q => measurable_stubPath I _), ?_⟩
  set x : ℕ → ℝ := fun n => I.modulus * (1 - 1 / ((n : ℝ) + 2)) with hx
  have hxm : ∀ n, x n ∈ Ioo 0 I.modulus := by
    intro n
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    refine ⟨mul_pos hm (by linarith), ?_⟩
    calc x n < I.modulus * 1 := mul_lt_mul_of_pos_left (by linarith) hm
      _ = I.modulus := mul_one _
  have hruns : ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ n, ∃ A : Curve, A.finish ∈ IGBlueprint.QLines.level (x n) ∧ RefRuns I (x n) r A := by
    rw [ae_all_iff]
    intro n
    obtain ⟨G, -, hG⟩ := ref_curve_runs p I hp hI hsep ht (x n) (hxm n)
    filter_upwards [hG] with r hr
    exact ⟨G r, hr.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxf : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hsep ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  have hgen := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
    (v := refForce I) hp.1.1 hρ hxf
  obtain ⟨hg0, -, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  have hUa := (IGBlueprint.Lib.N20_0.continuous_of_generated hg0).1
  filter_upwards [hruns, show ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W from hgen,
    ref_glue p I hp hI hsep ht] with r hr hAll hglue J hJ
  have hW : Continuous r.W := hAll.cont
  have hgW : ∀ t, diskGenerated r.W t := fun t => by
    have h := hAll.gen 0 t
    have e : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := funext fun u => by
      unfold IGBlueprint.Lib.RadSew.shiftW; rw [zero_add]
    rwa [e] at h
  have htip : Continuous (radialTip r.W) := by
    have h := hAll.tip 0
    have e : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := funext fun u => by
      unfold IGBlueprint.Lib.RadSew.shiftW; rw [zero_add]
    rwa [e] at h
  have hU : Continuous (glued I r) := by
    unfold glued
    refine Continuous.if_le hUa (continuous_const.sub ((hW.comp (continuous_real_toNNReal.comp
      (continuous_id.sub continuous_const))).sub continuous_const)) continuous_id continuous_const ?_
    rintro t rfl
    simp
  -- the record reads the stub of the glued ray up to the time `τ r`
  have hS : c (fun q => stubPath I (r.record (refWord p I) (τ r)) (q.1 : ℝ)) =
      (gluedRay I r).prefixTo (I.time + (τ r : ℝ)) := by
    set F : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else
      pt ((gluedRay I r).η (I.time + (τ r : ℝ) + Real.log t)) with hF
    have hFc : ContinuousOn F unitInterval := IGBlueprint.Lib.N79_1RefCurve.prefix_cont hglue.1 _
    have e : (fun q : Qpt => stubPath I (r.record (refWord p I) (τ r)) (q.1 : ℝ)) = fun q : Qpt => F (q.1 : ℝ) :=
      funext fun q => stubPath_record I r _ _ hW hU hglue.1 hUa q.1.2
    rw [e, hce F hFc]
    rfl
  -- the arc of `J` is the arc of the reference lines
  obtain ⟨A, hA, -, -, -, -, -, hjoin, -⟩ := hJ
  obtain ⟨hτ0, Pt, hPc, -, hPp, hPin, -, hAe⟩ := hA
  have hmax : ∃ u0 ∈ Icc 0 (τ r), ∀ u ∈ Icc 0 (τ r), (Pt u).re ≤ (Pt u0).re := by
    obtain ⟨u0, hu0, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : (0 : ℝ≥0) ≤ τ r))
      (Complex.continuous_re.comp_continuousOn hPc)
    exact ⟨u0, hu0, fun u hu => h hu⟩
  obtain ⟨u0, hu0, hu0max⟩ := hmax
  have hu0m : (Pt u0).re < I.modulus := (hPp u0 hu0.2).1.2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Pt u0).re < x n := by
    have hd : 0 < I.modulus - (Pt u0).re := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (I.modulus / (I.modulus - (Pt u0).re))
    refine ⟨n, ?_⟩
    have h1 : I.modulus < n * (I.modulus - (Pt u0).re) := by
      rwa [div_lt_iff₀ hd] at hn
    have h2 : I.modulus * (1 / ((n : ℝ) + 2)) < I.modulus - (Pt u0).re := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have e : x n = I.modulus - I.modulus * (1 / ((n : ℝ) + 2)) := by rw [hx]; ring
    rw [e]; linarith
  obtain ⟨G, hfin, σ, hσ, Qt, hQc, -, hQp, hQin, -, hGe, hjoinQ⟩ := hr n
  have htr1 : ∀ T, T ≤ τ r → Traces I r T Pt := fun T hT =>
    ⟨hPc.mono (Icc_subset_Icc_right hT), fun u hu h0 => (hPp u (hu.trans hT)).2 h0,
      fun u hu => hPin u (hu.trans hT)⟩
  have htr2 : ∀ T, T ≤ σ → Traces I r T Qt := fun T hT =>
    ⟨hQc.mono (Icc_subset_Icc_right hT), fun u hu h0 => (hQp u (hu.trans hT)).2 h0,
      fun u hu => hQin u (hu.trans hT)⟩
  have hle : τ r ≤ σ := by
    by_contra hlt
    have hlt' : σ < τ r := not_le.1 hlt
    have heq := traces_unique hI hσ hW hgW htip (htr1 σ hlt'.le) (htr2 σ le_rfl) ⟨zero_le, le_rfl⟩
    have hQs : (Qt σ).re = x n := by
      have hcont : ContinuousOn (fun v : ℝ => pt (Qt (v.toNNReal * σ))) unitInterval := by
        refine (OnePoint.continuous_coe (X := ℂ)).comp_continuousOn (hQc.comp
          ((continuous_real_toNNReal.mul continuous_const).continuousOn) fun v hv => ?_)
        refine ⟨zero_le, ?_⟩
        have : v.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using hv.2)
        calc v.toNNReal * σ ≤ 1 * σ := mul_le_mul_left this σ
          _ = σ := one_mul _
      have hf : G.finish = pt (Qt σ) := by
        rw [hGe, IGBlueprint.Lib.N27_5.finish_ofFun' hcont]
        simp
      rw [hf] at hfin
      obtain ⟨z, hz, hze⟩ := hfin
      have : z = Qt σ := OnePoint.coe_injective hze
      rw [← this]; exact hz
    have h2 := hu0max σ ⟨zero_le, hlt'.le⟩
    rw [heq, hQs] at h2
    linarith
  have heq := traces_unique hI hτ0 hW hgW htip (htr1 (τ r) le_rfl) (htr2 (τ r) hle)
  have hAQ : A = Curve.ofFun fun v => pt (Qt (v.toNNReal * τ r)) := by
    rw [hAe]
    refine ofFun_congrI fun v => ?_
    have h1 : (v : ℝ).toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using v.2.2)
    have h2 : (v : ℝ).toNNReal * τ r ≤ τ r := by
      calc (v : ℝ).toNNReal * τ r ≤ 1 * τ r := mul_le_mul_left h1 _
        _ = τ r := one_mul _
    exact congrArg pt (heq ⟨zero_le, h2⟩)
  rw [hjoin, hAQ, hjoinQ (τ r) ⟨hτ0, hle⟩]
  exact hS.symm

end IGBlueprint.Cut79


end
end Part_CutStub

section Part_CapTime
open Set Metric Filter Topology Complex Polynomial MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Cut79

open IGBlueprint

lemma value_pt (z : ℂ) : value (pt z) = z := rfl
lemma value_pole : value pole = 0 := rfl

lemma value_invert_pt (z : ℂ) : value (invert (pt z)) = z⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp only [inv_zero]
    change value (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = 0
    rw [if_pos rfl]; rfl
  · change value (if z = 0 then pole else pt z⁻¹) = z⁻¹
    rw [if_neg hz]; rfl

/-- The chart of the complement of `K`, written as `v ↦ m v / v`. -/
structure Chart (K : Set ℂ) (s : ℝ) (f : SphereMap) (m : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ m (ball 0 1)
  zero : m 0 = (Real.exp s : ℂ)
  ne : ∀ v ∈ ball (0 : ℂ) 1, ∀ z ∈ K, m v ≠ v * z
  eq : ∀ v ∈ ball (0 : ℂ) 1, v ≠ 0 → f (pt v) = pt (m v / v)

lemma mem_disc {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : pt w ∈ disc := ⟨w, hw, rfl⟩

lemma exists_chart {K : Set ℂ} {s : ℝ} {f : SphereMap} (h0 : (0 : ℂ) ∈ K)
    (hf : reciprocalDisk K s f) : ∃ m, Chart K s f m := by
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, -⟩, hf0, hder⟩ := hf
  set h : ℂ → ℂ := localCoord (invert ∘ f) with hh
  have hhv : ∀ w, h w = value (invert (f (pt w))) := fun w => rfl
  have h00 : h 0 = 0 := by rw [hhv, hf0]; rfl
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpt : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → ∃ F : ℂ, f (pt w) = pt F ∧ F ∉ K := by
    intro w hw hw0
    have hmem : f (pt w) ∈ unboundedComp K := hbij.mapsTo (mem_disc hw)
    have hne : f (pt w) ≠ pole := by
      intro hc
      have := hbij.injOn (mem_disc hw) (mem_disc h0mem) (hc.trans hf0.symm)
      exact hw0 (OnePoint.coe_injective this)
    obtain ⟨F, hF⟩ := OnePoint.ne_infty_iff_exists.1 hne
    refine ⟨F, hF.symm, fun hFK => ?_⟩
    exact (connectedComponentIn_subset _ _ hmem) ⟨F, hFK, hF⟩
  have hder0 : deriv h 0 ≠ 0 := by
    rw [hder]; exact ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hhd : DifferentiableOn ℂ h (ball 0 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; exact (differentiableAt_of_deriv_ne_zero hder0).differentiableWithinAt
    obtain ⟨F, hF, hFK⟩ := hpt w hw hw0
    have hF0 : F ≠ 0 := fun hc => hFK (hc ▸ h0)
    have hd : DifferentiableAt ℂ (localCoord f) w :=
      hdiff w (mem_disc hw) (by rw [hF]; exact OnePoint.coe_ne_infty F)
    have hv : localCoord f w = F := by change value (f (pt w)) = F; rw [hF]; rfl
    have heq : h =ᶠ[𝓝 w] fun u => (localCoord f u)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hw, isOpen_compl_singleton.mem_nhds hw0] with u hu hu0
      obtain ⟨G, hG, -⟩ := hpt u hu hu0
      rw [hhv, hG, value_invert_pt]
      change G⁻¹ = (value (f (pt u)))⁻¹
      rw [hG]; rfl
    exact ((hd.inv (by rw [hv]; exact hF0)).congr_of_eventuallyEq heq).differentiableWithinAt
  set k : ℂ → ℂ := dslope h 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0mem)).2 hhd
  have hk0 : k 0 = (Real.exp (-s) : ℂ) := by rw [hk, dslope_same, hder]
  have hkv : ∀ w, w ≠ 0 → k w = h w / w := by
    intro w hw0
    rw [hk, dslope_of_ne _ hw0, slope_def_field, h00, sub_zero, sub_zero]
  have hkF : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → ∀ F, f (pt w) = pt F → k w = F⁻¹ / w := by
    intro w _ hw0 F hF
    rw [hkv w hw0, hhv, hF, value_invert_pt]
  have hkne : ∀ w ∈ ball (0 : ℂ) 1, k w ≠ 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; rw [hk0]; exact ofReal_ne_zero.2 (Real.exp_pos _).ne'
    obtain ⟨F, hF, hFK⟩ := hpt w hw hw0
    have hF0 : F ≠ 0 := fun hc => hFK (hc ▸ h0)
    rw [hkF w hw hw0 F hF]
    exact div_ne_zero (inv_ne_zero hF0) hw0
  have hval : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → ∀ F, f (pt w) = pt F → (k w)⁻¹ / w = F := by
    intro w hw hw0 F hF
    rw [hkF w hw hw0 F hF, inv_div, div_inv_eq_mul, mul_div_cancel_left₀ _ hw0]
  refine ⟨fun w => (k w)⁻¹, ⟨hkd.inv hkne, ?_, ?_, ?_⟩⟩
  · change (k 0)⁻¹ = _
    rw [hk0, ← ofReal_inv, Real.exp_neg, inv_inv]
  · intro v hv z hz hc
    by_cases hv0 : v = 0
    · subst hv0
      rw [zero_mul] at hc
      exact inv_ne_zero (hkne 0 hv) hc
    obtain ⟨F, hF, hFK⟩ := hpt v hv hv0
    have : F = z := by
      rw [← hval v hv hv0 F hF]
      change (k v)⁻¹ = v * z at hc
      rw [hc, mul_div_cancel_left₀ _ hv0]
    exact hFK (this ▸ hz)
  · intro v hv hv0
    obtain ⟨F, hF, -⟩ := hpt v hv hv0
    change f (pt v) = pt ((k v)⁻¹ / v)
    rw [hval v hv hv0 F hF]; exact hF

/-! ### every monic polynomial is at least `e ^ (n s)` on `K` -/

lemma boundary_bound {K : Set ℂ} {s M ε : ℝ} {f : SphereMap} {m : ℂ → ℂ} (hK : IsCompact K)
    (h0 : (0 : ℂ) ∈ K) (hf : reciprocalDisk K s f) (hm : Chart K s f m) {P : ℂ[X]}
    (hM : ∀ z ∈ K, ‖P.eval z‖ ≤ M) (hε : 0 < ε) :
    ∃ r0 < 1, ∀ w : ℂ, r0 < ‖w‖ → ‖w‖ < 1 → ‖P.eval (m w / w)‖ ≤ M + ε := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ w : ℂ, 1 - 1 / (n + 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 1 ∧
      M + ε < ‖P.eval (m w / w)‖ := by
    intro n
    have : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    exact hcon _ (by linarith)
  choose u hu1 hu2 hu3 using hseq
  obtain ⟨w, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := u) fun n => mem_closedBall_zero_iff.2 (hu2 n).le
  have hnorm : Tendsto (fun n => ‖u (φ n)‖) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - 1 / ((φ n : ℝ) + 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (φ n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      have h2 := h1.inv_tendsto_atTop.const_sub (1 : ℝ)
      rw [sub_zero] at h2
      simpa only [one_div, Pi.inv_apply] using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hu1 (φ n)).le) fun n => (hu2 (φ n)).le
  have hw1 : ‖w‖ = 1 := tendsto_nhds_unique hlim.norm hnorm
  have hmem : ∀ n, u (φ n) ∈ ball (0 : ℂ) 1 := fun n => mem_ball_zero_iff.2 (hu2 _)
  have hpos : ∀ n, u (φ n) ≠ 0 := by
    intro n hc
    have h1 := hu1 (φ n)
    rw [hc, norm_zero] at h1
    have : (1 : ℝ) / ((φ n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (0 : ℝ) ≤ (φ n : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  have hfu : ∀ n, f (pt (u (φ n))) = pt (m (u (φ n)) / u (φ n)) := fun n =>
    hm.eq _ (hmem n) (hpos n)
  obtain ⟨⟨⟨-, -, hbij, -, -⟩, hcl⟩, hf0, -⟩ := hf
  have hwcl : pt w ∈ closure disc := by
    have h1 : w ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_zero_iff.2 hw1.le
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, h1, rfl⟩
  set y := f (pt w) with hy
  have hlimy : Tendsto (fun n => f (pt (u (φ n)))) atTop (𝓝 y) := by
    refine (hcl _ hwcl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto w).comp hlim
    · exact Eventually.of_forall fun n => subset_closure (mem_disc (hmem n))
  have hΩn : ∀ n, f (pt (u (φ n))) ∈ unboundedComp K := fun n => hbij.mapsTo (mem_disc (hmem n))
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpole : pole ∈ unboundedComp K := by rw [← hf0]; exact hbij.mapsTo (mem_disc h0mem)
  have hnot : ∀ z, y = pt z → Tendsto (fun n => m (u (φ n)) / u (φ n)) atTop (𝓝 z) ∧ z ∉ K := by
    intro z hz
    have ht : Tendsto (fun n => m (u (φ n)) / u (φ n)) atTop (𝓝 z) := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff]
      have h2 : Tendsto (fun n => f (pt (u (φ n)))) atTop (𝓝 (pt z)) := hz ▸ hlimy
      exact h2.congr hfu
    refine ⟨ht, fun hzK => ?_⟩
    have h1 : M + ε ≤ ‖P.eval z‖ :=
      ge_of_tendsto' ((P.continuous.tendsto z).comp ht).norm fun n => (hu3 _).le
    have := hM z hzK
    linarith
  have hyΩ : y ∈ unboundedComp K := by
    by_cases hyp : y = pole
    · rw [hyp]; exact hpole
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hyp
    have hz' : y = pt z := hz.symm
    obtain ⟨-, hzK⟩ := hnot z hz'
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hzK
    have hNo : IsOpen (pt '' ball z δ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hyN : y ∈ pt '' ball z δ := ⟨z, mem_ball_self hδ, hz'.symm⟩
    obtain ⟨n, hn⟩ := (hlimy.eventually (hNo.mem_nhds hyN)).exists
    have hNp : IsPreconnected (pt '' ball z δ) :=
      (convex_ball z δ).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have hΩp : IsPreconnected (unboundedComp K) := isPreconnected_connectedComponentIn
    have hun : IsPreconnected (unboundedComp K ∪ pt '' ball z δ) :=
      IsPreconnected.union _ (hΩn n) hn hΩp hNp
    have hsub : unboundedComp K ∪ pt '' ball z δ ⊆ (pt '' K)ᶜ := by
      refine union_subset (connectedComponentIn_subset _ _) ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact hball ha (OnePoint.coe_injective hab ▸ hb)
    exact hun.subset_connectedComponentIn (Or.inl hpole) hsub (Or.inr hyN)
  obtain ⟨_, ⟨v, hv, rfl⟩, hfv⟩ := hbij.surjOn hyΩ
  set h : ℂ → ℂ := fun x => value (invert (f (pt x))) with hh
  have hhm : ∀ x ∈ ball (0 : ℂ) 1, h x = x / m x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp only [hh, hf0, zero_div]; rfl
    simp only [hh, hm.eq x hx hx0, value_invert_pt, inv_div]
  have hmne : ∀ x ∈ ball (0 : ℂ) 1, m x ≠ 0 := fun x hx hc =>
    hm.ne x hx 0 h0 (by rw [hc, mul_zero])
  have hhd : DifferentiableOn ℂ h (ball 0 1) :=
    (differentiableOn_id.div hm.diff hmne).congr hhm
  have hhan : AnalyticOnNhd ℂ h (ball 0 1) := hhd.analyticOnNhd isOpen_ball
  have hhlim : Tendsto (fun n => h (u (φ n))) atTop (𝓝 (h v)) := by
    have hinv : Tendsto (fun n => (m (u (φ n)) / u (φ n))⁻¹) atTop (𝓝 (h v)) := by
      by_cases hyp : y = pole
      · have hv0 : h v = 0 := by simp only [hh, hfv, hyp]; rfl
        rw [hv0]
        have h2 : Tendsto (fun n => invert (f (pt (u (φ n))))) atTop (𝓝 (pt 0)) := by
          have := (Lib.SphereTopology.continuous_invert.tendsto y).comp hlimy
          rw [hyp] at this
          exact this
        have h3 : ∀ n, invert (f (pt (u (φ n)))) = pt (m (u (φ n)) / u (φ n))⁻¹ := by
          intro n
          have hF0 : m (u (φ n)) / u (φ n) ≠ 0 := div_ne_zero (hmne _ (hmem n)) (hpos n)
          rw [hfu n]
          change (if m (u (φ n)) / u (φ n) = 0 then pole else pt (m (u (φ n)) / u (φ n))⁻¹) = _
          rw [if_neg hF0]
        rw [OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff]
        exact h2.congr h3
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hyp
      have hz' : y = pt z := hz.symm
      obtain ⟨ht, hzK⟩ := hnot z hz'
      have hz0 : z ≠ 0 := fun hc => hzK (hc ▸ h0)
      have hv0 : h v = z⁻¹ := by simp only [hh, hfv, hz', value_invert_pt]
      rw [hv0]; exact ht.inv₀ hz0
    refine hinv.congr fun n => ?_
    simp only [hh, hfu n, value_invert_pt]
  set δ : ℝ := (1 - ‖v‖) / 2 with hδ
  have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hsub : ball v δ ⊆ ball (0 : ℂ) 1 := by
    intro x hx
    rw [mem_ball_zero_iff]
    have h1 : ‖x - v‖ < δ := by rwa [← dist_eq_norm]
    have h2 := norm_le_norm_add_norm_sub' x v
    rw [hδ] at h1
    linarith
  have hopen : h '' ball v δ ∈ 𝓝 (h v) := by
    rcases hhan.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | ho
    · exfalso
      have hc0 : h =ᶠ[𝓝 0] fun _ => c := by
        filter_upwards [isOpen_ball.mem_nhds h0mem] with x hx using hc x hx
      have h1 : deriv h 0 = 0 := by rw [hc0.deriv_eq, deriv_const]
      have h2 : h =ᶠ[𝓝 0] fun x => x / m x := by
        filter_upwards [isOpen_ball.mem_nhds h0mem] with x hx using hhm x hx
      have hmd : DifferentiableAt ℂ m 0 := hm.diff.differentiableAt (isOpen_ball.mem_nhds h0mem)
      have h3 := ((hasDerivAt_id (0 : ℂ)).div hmd.hasDerivAt (hmne 0 h0mem)).deriv
      have h4 : deriv h 0 = deriv (fun x => x / m x) 0 := h2.deriv_eq
      change deriv (fun x => x / m x) 0 = _ at h3
      rw [← h4, h1] at h3
      simp only [id_eq, one_mul, zero_mul, sub_zero] at h3
      exact div_ne_zero (hmne 0 h0mem) (pow_ne_zero 2 (hmne 0 h0mem)) h3.symm
    · exact (ho _ hsub isOpen_ball).mem_nhds (mem_image_of_mem h (mem_ball_self hδ0))
  have hev : ∀ᶠ n in atTop, ‖u (φ n)‖ ≤ (1 + ‖v‖) / 2 := by
    filter_upwards [hhlim.eventually hopen] with n hn
    obtain ⟨x, hx, hxe⟩ := hn
    have hx1 := hsub hx
    rw [hhm x hx1, hhm _ (hmem n)] at hxe
    have hne : u (φ n) / m (u (φ n)) ≠ 0 := div_ne_zero (hpos n) (hmne _ (hmem n))
    have hx0 : x ≠ 0 := fun hc => hne (by rw [← hxe, hc, zero_div])
    have hF : m x / x = m (u (φ n)) / u (φ n) := by
      rw [← inv_div x, hxe, inv_div]
    have hxu : x = u (φ n) := by
      have := hbij.injOn (mem_disc hx1) (mem_disc (hmem n))
        (by rw [hm.eq x hx1 hx0, hfu n, hF])
      exact OnePoint.coe_injective this
    rw [← hxu]
    have h1 : ‖x - v‖ < δ := by rwa [← dist_eq_norm]
    have h2 := norm_le_norm_add_norm_sub' x v
    rw [hδ] at h1
    linarith
  have : (1 : ℝ) ≤ (1 + ‖v‖) / 2 := le_of_tendsto hnorm hev
  linarith

lemma exp_le_of_bound {K : Set ℂ} {s M : ℝ} {f : SphereMap} {n : ℕ} (hK : IsCompact K)
    (h0 : (0 : ℂ) ∈ K) (hf : reciprocalDisk K s f) {P : ℂ[X]} (hP : P.Monic)
    (hn : P.natDegree = n) (hM : ∀ z ∈ K, ‖P.eval z‖ ≤ M) : Real.exp s ^ n ≤ M := by
  obtain ⟨m, hm⟩ := exists_chart h0 hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r0, hr0, hb⟩ := boundary_bound hK h0 hf hm hM hε
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hr0 (one_pos : (0 : ℝ) < 1))
  have hrpos : 0 < r := (le_max_right _ _).trans_lt hr
  set g : ℂ → ℂ := fun w => ∑ k ∈ Finset.range (n + 1), P.coeff k * m w ^ k * w ^ (n - k) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    exact ((hm.diff.pow k).const_mul _).mul (differentiableOn_id.pow _)
  have hg0 : g 0 = (Real.exp s : ℂ) ^ n := by
    simp only [hg]
    rw [Finset.sum_eq_single n]
    · rw [← hn, hP.coeff_natDegree, hm.zero, Nat.sub_self, pow_zero, one_mul, mul_one]
    · intro k hk hkn
      have : n - k ≠ 0 := by
        have := Finset.mem_range.1 hk
        omega
      rw [zero_pow this, mul_zero]
    · exact fun h => absurd (Finset.self_mem_range_succ n) h
  have hgw : ∀ w : ℂ, w ≠ 0 → g w = w ^ n * P.eval (m w / w) := by
    intro w hw
    rw [eval_eq_sum_range, hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have : w ^ n = w ^ (n - k) * w ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [this, div_pow]
    field_simp
  have hmax : ‖g 0‖ ≤ M + ε := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
      ?_ ?_ (subset_closure (mem_ball_self hrpos))
    · refine ⟨hgd.mono (ball_subset_ball hr1.le), ?_⟩
      exact hgd.continuousOn.mono
        (by rw [closure_ball (0 : ℂ) hrpos.ne']; exact closedBall_subset_ball hr1)
    · intro w hw
      rw [frontier_ball (0 : ℂ) hrpos.ne', mem_sphere_zero_iff_norm] at hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ hrpos)
      rw [hgw w hw0, norm_mul, norm_pow, hw]
      calc r ^ n * ‖P.eval (m w / w)‖ ≤ 1 * (M + ε) :=
            mul_le_mul (pow_le_one₀ hrpos.le hr1.le)
              (hb w (hw ▸ (le_max_left _ _).trans_lt hr) (hw ▸ hr1)) (norm_nonneg _) zero_le_one
        _ = M + ε := one_mul _
  rwa [hg0, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hmax

/-! ### Faber polynomials: monic polynomials close to `e ^ (n s)` on `K` -/

/-- The polynomials `a_n` with `∑ a_k(z) d_{n-k}(z) = γ_n`, where `d_0 = c`, `d_1 = β_1 - z`,
`d_j = β_j`. -/
noncomputable def faber (c : ℂ) (β γ : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => C (c⁻¹ * γ 0)
  | n + 1 => C c⁻¹ * (C (γ (n + 1)) + X * faber c β γ n -
      ∑ k : Fin (n + 1), faber c β γ k * C (β (n + 1 - k)))

lemma faber_deg {c : ℂ} (hc : c ≠ 0) (β γ : ℕ → ℂ) (h0 : γ 0 = c) (n : ℕ) :
    (faber c β γ n).natDegree = n ∧ (faber c β γ n).leadingCoeff = c⁻¹ ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [faber, h0, inv_mul_cancel₀ hc]; simp
    | succ n =>
      have hn := ih n (Nat.lt_succ_self n)
      have hne : faber c β γ n ≠ 0 := by
        intro h
        have := hn.2
        rw [h, leadingCoeff_zero] at this
        exact pow_ne_zero n (inv_ne_zero hc) this.symm
      have hX : (X * faber c β γ n).natDegree = n + 1 := by rw [natDegree_X_mul hne, hn.1]
      set S : ℂ[X] := ∑ k : Fin (n + 1), faber c β γ k * C (β (n + 1 - k)) with hS
      have hSd : S.natDegree ≤ n := by
        refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
        refine (natDegree_mul_C_le _ _).trans ?_
        rw [(ih k (by omega)).1]; omega
      have hlow : (C (γ (n + 1)) - S).degree < (X * faber c β γ n).degree := by
        refine degree_lt_degree ?_
        rw [hX]
        refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
        rw [natDegree_C]; omega
      have hsum : C (γ (n + 1)) + X * faber c β γ n - S =
          X * faber c β γ n + (C (γ (n + 1)) - S) := by ring
      rw [faber, ← hS, hsum]
      constructor
      · rw [natDegree_C_mul (inv_ne_zero hc), natDegree_add_eq_left_of_degree_lt hlow, hX]
      · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_add_of_degree_lt' hlow,
          leadingCoeff_mul, leadingCoeff_X, one_mul, hn.2, pow_succ']

lemma exists_monic_bound {K : Set ℂ} {s c' : ℝ} {f : SphereMap} (hK : IsCompact K)
    (h0 : (0 : ℂ) ∈ K) (hf : reciprocalDisk K s f) (hc' : Real.exp s < c') :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ K, ‖P.eval z‖ ≤ c' ^ n := by
  obtain ⟨m, hm⟩ := exists_chart h0 hf
  set c : ℂ := (Real.exp s : ℂ) with hc
  have hc0 : c ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hcpos : 0 < Real.exp s := Real.exp_pos _
  have hc'pos : 0 < c' := hcpos.trans hc'
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (show Real.exp s / c' < 1 by rwa [div_lt_one hc'pos])
  have hρ0 : 0 < ρ := (div_pos hcpos hc'pos).trans hρ
  set N : ℂ → ℂ := fun v => m v - v * deriv m v with hN
  set Dz : ℂ → ℂ → ℂ := fun z v => m v - v * z with hDz
  set H : ℂ → ℂ → ℂ := fun z v => N v / Dz z v with hH
  have hmd : DifferentiableOn ℂ (deriv m) (ball 0 1) := hm.diff.deriv isOpen_ball
  have hNd : DifferentiableOn ℂ N (ball 0 1) := hm.diff.sub (differentiableOn_id.mul hmd)
  have hDd : ∀ z, DifferentiableOn ℂ (Dz z) (ball 0 1) := fun z =>
    hm.diff.sub (differentiableOn_id.mul_const z)
  have hDne : ∀ z ∈ K, ∀ v ∈ ball (0 : ℂ) 1, Dz z v ≠ 0 := fun z hz v hv =>
    sub_ne_zero.2 (hm.ne v hv z hz)
  have hHd : ∀ z ∈ K, DifferentiableOn ℂ (H z) (ball 0 1) := fun z hz =>
    hNd.div (hDd z) (hDne z hz)
  -- Taylor coefficients
  set a : ℂ → ℕ → ℂ := fun z n => iteratedDeriv n (H z) 0 / n.factorial with ha
  set β : ℕ → ℂ := fun n => iteratedDeriv n m 0 / n.factorial with hβ
  set γ : ℕ → ℂ := fun n => iteratedDeriv n N 0 / n.factorial with hγ
  have hγ0 : γ 0 = c := by
    simp only [hγ, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hN, zero_mul,
      sub_zero, hm.zero, hc]
  have hsmooth : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g (ball 0 1) → ∀ n : ℕ, ContDiffAt ℂ n g 0 :=
    fun hg n => (hg.analyticOnNhd isOpen_ball 0 h0mem).contDiffAt
  have hconv : ∀ z ∈ K, ∀ n, γ n = ∑ i ∈ Finset.range (n + 1),
      a z i * (iteratedDeriv (n - i) (Dz z) 0 / (n - i).factorial) := by
    intro z hz n
    have hprod : N =ᶠ[𝓝 0] H z * Dz z := by
      filter_upwards [isOpen_ball.mem_nhds h0mem] with v hv
      simp only [Pi.mul_apply, hH, div_mul_cancel₀ _ (hDne z hz v hv)]
    have h1 := (hprod.iteratedDeriv_eq n).trans
      (iteratedDeriv_mul (hsmooth (hHd z hz) n) (hsmooth (hDd z) n))
    simp only [hγ, h1, Finset.sum_div, ha]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hfac : (n.choose i : ℂ) * i.factorial * (n - i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    have hjf : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - i).factorial_ne_zero
    field_simp
    rw [← hfac]
    ring
  have hD0 : ∀ z, iteratedDeriv 0 (Dz z) 0 = c := fun z => by
    simp only [iteratedDeriv_zero, hDz, zero_mul, sub_zero, hm.zero, hc]
  have hDj : ∀ z j, iteratedDeriv (j + 1) (Dz z) 0 / (j + 1).factorial =
      β (j + 1) - if j = 0 then z else 0 := by
    intro z j
    have h1 : iteratedDeriv (j + 1) (Dz z) 0 =
        iteratedDeriv (j + 1) m 0 - iteratedDeriv (j + 1) (fun v : ℂ => v * z) 0 :=
      iteratedDeriv_sub (hsmooth hm.diff _) (contDiffAt_id.mul contDiffAt_const)
    have h2 : iteratedDeriv (j + 1) (fun v : ℂ => v * z) 0 = if j = 0 then z else 0 := by
      rw [iteratedDeriv_succ']
      have : deriv (fun v : ℂ => v * z) = fun _ => z := by
        funext v; exact ((hasDerivAt_id v).mul_const z).deriv.trans (one_mul z)
      rw [this, iteratedDeriv_const]
    rw [h1, h2, sub_div]
    congr 1
    split
    · next hj => subst hj; simp
    · simp
  have hfab : ∀ z ∈ K, ∀ n, a z n = (faber c β γ n).eval z := by
    intro z hz n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := hconv z hz n
      rw [Finset.sum_range_succ, Nat.sub_self, hD0, Nat.factorial_zero, Nat.cast_one, div_one] at h1
      cases n with
      | zero =>
        rw [Finset.sum_range_zero, zero_add] at h1
        rw [faber, eval_C, h1]
        field_simp
      | succ n =>
        have h2 : ∑ i ∈ Finset.range (n + 1),
              a z i * (iteratedDeriv (n + 1 - i) (Dz z) 0 / (n + 1 - i).factorial) =
            (∑ k : Fin (n + 1), (faber c β γ k).eval z * β (n + 1 - k)) -
              (faber c β γ n).eval z * z := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (faber c β γ k).eval z * β (n + 1 - k))]
          have h3 : ∀ i ∈ Finset.range (n + 1),
              a z i * (iteratedDeriv (n + 1 - i) (Dz z) 0 / (n + 1 - i).factorial) =
                (faber c β γ i).eval z * β (n + 1 - i) -
                  if i = n then (faber c β γ n).eval z * z else 0 := by
            intro i hi
            have hin : i < n + 1 := Finset.mem_range.1 hi
            have hj : n + 1 - i = (n - i) + 1 := by omega
            rw [ih i hin, hj, hDj, mul_sub]
            congr 1
            by_cases hie : i = n
            · subst hie; simp
            · have : n - i ≠ 0 := by omega
              simp [hie, this]
          rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_ite_eq',
            if_pos (Finset.self_mem_range_succ n)]
        rw [h2] at h1
        rw [faber]
        simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X, eval_finsetSum]
        rw [eq_inv_mul_iff_mul_eq₀ hc0]
        linear_combination -h1
  -- Cauchy estimate on the circle of radius ρ
  have hsph : sphere (0 : ℂ) ρ ⊆ ball 0 1 := fun v hv => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv]; exact hρ1
  have hcb : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hbound : ∃ B : ℝ, ∀ z ∈ K, ∀ v ∈ sphere (0 : ℂ) ρ, ‖H z v‖ ≤ B := by
    have hcont : ContinuousOn (fun p : ℂ × ℂ => N p.2 / (m p.2 - p.2 * p.1))
        (K ×ˢ sphere (0 : ℂ) ρ) := by
      have hsnd : MapsTo Prod.snd (K ×ˢ sphere (0 : ℂ) ρ) (ball (0 : ℂ) 1) :=
        fun p hp => hsph hp.2
      refine (hNd.continuousOn.comp continuousOn_snd hsnd).div
        ((hm.diff.continuousOn.comp continuousOn_snd hsnd).sub
          (continuousOn_snd.mul continuousOn_fst)) fun p hp => ?_
      exact hDne p.1 hp.1 p.2 (hsph hp.2)
    obtain ⟨B, hB⟩ := (hK.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun z hz v hv => hB (z, v) ⟨hz, hv⟩⟩
  obtain ⟨B, hB⟩ := hbound
  have hcoef : ∀ z ∈ K, ∀ n, ‖(faber c β γ n).eval z‖ ≤ B / ρ ^ n := by
    intro z hz n
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ0
      (f := H z) (c := 0) (C := B)
      ⟨(hHd z hz).mono (ball_subset_closedBall.trans hcb), (hHd z hz).continuousOn.mono
        (by rw [closure_ball (0 : ℂ) hρ0.ne']; exact hcb)⟩ (hB z hz)
    have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [← hfab z hz n]
    simp only [ha, norm_div, norm_natCast]
    rw [div_le_iff₀ hnf]
    refine h1.trans_eq ?_
    ring
  -- choose the degree
  have hq : 1 < c' * ρ / Real.exp s := by
    rw [one_lt_div hcpos]
    rw [div_lt_iff₀ hc'pos] at hρ
    linarith [hρ, mul_comm ρ c']
  obtain ⟨n, hnB, hn1⟩ : ∃ n : ℕ, B ≤ (c' * ρ / Real.exp s) ^ n ∧ 1 ≤ n := by
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop B
    exact (h1.and (eventually_ge_atTop 1)).exists
  obtain ⟨hdeg, hlead⟩ := faber_deg hc0 β γ hγ0 n
  refine ⟨n, hn1, C (c ^ n) * faber c β γ n, ?_, ?_, ?_⟩
  · unfold Monic
    rw [leadingCoeff_mul, leadingCoeff_C, hlead, ← mul_pow, mul_inv_cancel₀ hc0, one_pow]
  · rw [natDegree_C_mul (pow_ne_zero n hc0), hdeg]
  · intro z hz
    rw [eval_mul, eval_C, norm_mul, norm_pow, hc, norm_real, Real.norm_of_nonneg hcpos.le]
    calc Real.exp s ^ n * ‖(faber c β γ n).eval z‖ ≤ Real.exp s ^ n * (B / ρ ^ n) :=
          mul_le_mul_of_nonneg_left (hcoef z hz n) (by positivity)
      _ ≤ Real.exp s ^ n * ((c' * ρ / Real.exp s) ^ n / ρ ^ n) := by gcongr
      _ = c' ^ n := by
          rw [div_pow, mul_pow]
          have h1 : Real.exp s ^ n ≠ 0 := pow_ne_zero _ hcpos.ne'
          have h2 : ρ ^ n ≠ 0 := pow_ne_zero _ hρ0.ne'
          field_simp

/-! ### the Borel functional -/

/-- A monic polynomial of degree `n + 1` with coefficients from a dense sequence. -/
noncomputable def monicOf (i : Σ n : ℕ, Fin (n + 1) → ℕ) : ℂ[X] :=
  X ^ (i.1 + 1) + ∑ k : Fin (i.1 + 1), C (TopologicalSpace.denseSeq ℂ (i.2 k)) * X ^ (k : ℕ)

lemma monicOf_low (i : Σ n : ℕ, Fin (n + 1) → ℕ) :
    (∑ k : Fin (i.1 + 1), C (TopologicalSpace.denseSeq ℂ (i.2 k)) * X ^ (k : ℕ)).degree <
      ((i.1 + 1 : ℕ) : WithBot ℕ) := degree_sum_fin_lt _

lemma monicOf_monic (i) : (monicOf i).Monic := monic_X_pow_add (monicOf_low i)

lemma monicOf_natDegree (i) : (monicOf i).natDegree = i.1 + 1 := by
  refine natDegree_eq_of_degree_eq_some ?_
  have h := monicOf_low i
  rw [monicOf, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

/-- `sup ‖P‖` over the trace of the curve, `∞` if the trace passes through infinity. -/
noncomputable def supOn (P : ℂ[X]) (A : Curve) : ℝ≥0∞ :=
  ⨆ u : unitInterval, (A.rep u).elim ∞ fun z => ‖P.eval z‖ₑ

lemma continuous_elim {P : ℂ[X]} (hP : 0 < P.degree) :
    Continuous fun x : Sph => x.elim ∞ fun z => ‖P.eval z‖ₑ := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · change Tendsto (fun z : ℂ => ‖P.eval z‖ₑ) (coclosedCompact ℂ) (𝓝 ∞)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => ‖P.eval z‖) (Bornology.cobounded ℂ) atTop :=
      P.tendsto_norm_atTop hP tendsto_norm_cobounded_atTop
    have h2 := ENNReal.tendsto_ofReal_atTop.comp h1
    simpa only [Function.comp_def, ofReal_norm] using h2
  · exact continuous_enorm.comp P.continuous

lemma measurable_supOn {P : ℂ[X]} (hP : 0 < P.degree) : Measurable (supOn P) := by
  have h1 : LowerSemicontinuous fun p : RawCurve => ⨆ u, (p u).elim ∞ fun z => ‖P.eval z‖ₑ :=
    lowerSemicontinuous_iSup fun u =>
      ((continuous_elim hP).comp (continuous_eval_const u)).lowerSemicontinuous
  exact h1.measurable.comp Lib.CurveRepMeasurable.measurable_rep

noncomputable def capFun (A : Curve) : ℝ≥0∞ :=
  ⨅ i : Σ n : ℕ, Fin (n + 1) → ℕ, supOn (monicOf i) A ^ (((i.1 + 1 : ℕ) : ℝ)⁻¹)

lemma measurable_capFun : Measurable capFun := by
  refine Measurable.iInf fun i => (measurable_supOn ?_).pow_const _
  rw [degree_eq_natDegree (monicOf_monic i).ne_zero, monicOf_natDegree]
  exact_mod_cast Nat.succ_pos _

lemma rep_image (A : Curve) : A.trace = range A.rep := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (IGBlueprint.Lib.CurveMeas.run_rep A ht).symm⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u, u.2, IGBlueprint.Lib.CurveMeas.run_rep A u.2⟩

lemma capFun_eq {A : Curve} {K : Set ℂ} {s : ℝ} {f : SphereMap} (hK : IsCompact K)
    (h0 : (0 : ℂ) ∈ K) (hf : reciprocalDisk K s f) (htr : A.trace = pt '' K) :
    capFun A = ENNReal.ofReal (Real.exp s) := by
  have hsup : ∀ (P : ℂ[X]), supOn P A = ⨆ z ∈ K, ‖P.eval z‖ₑ := by
    intro P
    rw [rep_image] at htr
    refine le_antisymm (iSup_le fun u => ?_) (iSup₂_le fun z hz => ?_)
    · obtain ⟨z, hz, hzu⟩ : A.rep u ∈ pt '' K := htr ▸ mem_range_self u
      rw [← hzu]
      exact le_iSup₂ (f := fun z (_ : z ∈ K) => ‖P.eval z‖ₑ) z hz
    · obtain ⟨u, hu⟩ : pt z ∈ range A.rep := htr.symm ▸ mem_image_of_mem pt hz
      refine le_iSup_of_le u ?_
      rw [hu]; exact le_rfl
  have hroot : ∀ (x : ℝ) (n : ℕ), 0 ≤ x →
      ENNReal.ofReal (x ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) = ENNReal.ofReal x := by
    intro x n hx
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hx _) (by positivity),
      Real.pow_rpow_inv_natCast hx n.succ_ne_zero]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hc' : Real.exp s < Real.exp s + ε / 2 := by
      have : (0 : ℝ) < ε := hε
      linarith
    obtain ⟨n, hn1, P, hP, hdeg, hb⟩ := exists_monic_bound hK h0 hf hc'
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    -- approximate the coefficients
    have hε2 : (0 : ℝ) < ε / 2 := by
      have : (0 : ℝ) < ε := hε
      linarith
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
    have hR1 : ∀ z ∈ K, ‖z‖ ≤ max R 1 := fun z hz => (hR z hz).trans (le_max_left _ _)
    have happ : ∀ η > (0 : ℝ), ∃ i : Σ n : ℕ, Fin (n + 1) → ℕ, i.1 = d ∧
        ∀ z ∈ K, ‖(monicOf i).eval z‖ ≤ (Real.exp s + ε / 2) ^ (d + 1) + η := by
      intro η hη
      set T : ℝ := ∑ k : Fin (d + 1), max R 1 ^ (k : ℕ) with hT
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => pow_nonneg (zero_le_one.trans
        (le_max_right _ _)) _
      have hτ : 0 < η / (T + 1) := div_pos hη (by linarith)
      have hch : ∀ k : Fin (d + 1), ∃ j : ℕ,
          dist (P.coeff k) (TopologicalSpace.denseSeq ℂ j) < η / (T + 1) := fun k =>
        (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt _ hτ
      choose j hj using hch
      refine ⟨⟨d, j⟩, rfl, fun z hz => ?_⟩
      have hPz : P.eval z = z ^ (d + 1) + ∑ k : Fin (d + 1), P.coeff k * z ^ (k : ℕ) := by
        rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg, hP.coeff_natDegree, one_mul,
          add_comm, hdeg, Fin.sum_univ_eq_sum_range (fun k => P.coeff k * z ^ k)]
      have hQz : (monicOf ⟨d, j⟩).eval z =
          z ^ (d + 1) + ∑ k : Fin (d + 1), TopologicalSpace.denseSeq ℂ (j k) * z ^ (k : ℕ) := by
        simp only [monicOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
      have hdiff : ‖(monicOf ⟨d, j⟩).eval z - P.eval z‖ ≤ η := by
        rw [hQz, hPz, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        have hterm : ∀ k : Fin (d + 1), ‖TopologicalSpace.denseSeq ℂ (j k) * z ^ (k : ℕ) -
            P.coeff k * z ^ (k : ℕ)‖ ≤ η / (T + 1) * max R 1 ^ (k : ℕ) := by
          intro k
          rw [← sub_mul, norm_mul, norm_pow]
          refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (hR1 z hz) _)
            (pow_nonneg (norm_nonneg _) _) hτ.le
          rw [← dist_eq_norm, dist_comm]
          exact (hj k).le
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
        rw [← Finset.mul_sum, ← hT, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      have h2 := norm_le_norm_add_norm_sub' ((monicOf ⟨d, j⟩).eval z) (P.eval z)
      exact h2.trans (add_le_add (hb z hz) hdiff)
    obtain ⟨η, hη, hηb⟩ : ∃ η > (0 : ℝ),
        (Real.exp s + ε / 2) ^ (d + 1) + η ≤ (Real.exp s + ε) ^ (d + 1) := by
      have hlt : (Real.exp s + ε / 2) ^ (d + 1) < (Real.exp s + ε) ^ (d + 1) := by
        refine pow_lt_pow_left₀ (by linarith) ?_ d.succ_ne_zero
        have := Real.exp_pos s
        linarith
      exact ⟨_, sub_pos.2 hlt, by linarith⟩
    obtain ⟨⟨d', j⟩, hd, hQ⟩ := happ η hη
    dsimp only at hd
    subst hd
    refine (iInf_le _ ⟨d', j⟩).trans ?_
    have hsupQ : supOn (monicOf ⟨d', j⟩) A ≤
        ENNReal.ofReal ((Real.exp s + ε) ^ (d' + 1)) := by
      rw [hsup]
      refine iSup₂_le fun z hz => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hQ z hz).trans hηb)
    refine (ENNReal.rpow_le_rpow hsupQ (by positivity)).trans ?_
    have hnn : 0 ≤ Real.exp s + ε := add_nonneg (Real.exp_pos _).le ε.2
    rw [hroot _ _ hnn]
    exact le_of_eq (by rw [ENNReal.ofReal_add (Real.exp_pos s).le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal])
  · refine le_iInf fun i => ?_
    have hne : supOn (monicOf i) A ≠ ∞ → ∀ z ∈ K,
        ‖(monicOf i).eval z‖ ≤ (supOn (monicOf i) A).toReal := by
      intro htop z hz
      rw [← toReal_enorm]
      refine ENNReal.toReal_mono htop ?_
      rw [hsup]
      exact le_iSup₂ (f := fun z (_ : z ∈ K) => ‖(monicOf i).eval z‖ₑ) z hz
    by_cases htop : supOn (monicOf i) A = ∞
    · rw [htop, ENNReal.top_rpow_of_pos (by positivity)]; exact le_top
    have h1 := exp_le_of_bound hK h0 hf (monicOf_monic i) (monicOf_natDegree i) (hne htop)
    rw [← hroot _ i.1 (Real.exp_pos s).le, ← ENNReal.ofReal_toReal htop]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) (by positivity)

/-- The capacity of a prefix of a generated ray is a measurable function of the prefix. -/
theorem capTimeMeas : ∃ T : Curve → ℝ, Measurable T ∧ ∀ e : PlaneRay, e.generated → ∀ t : ℝ,
    T (e.prefixTo t) = t := by
  refine ⟨fun A => Real.log (capFun A).toReal,
    Real.measurable_log.comp measurable_capFun.ennreal_toReal, fun e he t => ?_⟩
  have hg := he t
  have hfin := IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq hg
  have htr : (e.prefixTo t).trace = pt '' e.trace t := by
    rw [← hfin]
    refine (image_preimage_eq_of_subset ?_).symm
    intro x hx
    rw [IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hg,
      IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw] at hx
    rw [IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw] at hx
    obtain ⟨z, -, hz⟩ := hx
    exact ⟨z, hz⟩
  have hK : IsCompact (e.trace t) := by
    have h1 : IsCompact (e.prefixTo t).trace := by
      rw [rep_image]; exact isCompact_range (map_continuous _)
    rw [← hfin]
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff
      (fun x hx => by rw [htr] at hx; obtain ⟨z, -, hz⟩ := hx; exact ⟨z, hz⟩)).2 h1
  have h := capFun_eq (A := e.prefixTo t) hK (mem_insert 0 _) (hg.2.2.2 t le_rfl).2.1.1 htr
  change Real.log (capFun (e.prefixTo t)).toReal = t
  rw [h, ENNReal.toReal_ofReal (Real.exp_pos t).le, Real.log_exp]

end IGBlueprint.Cut79

end Part_CapTime

section Part_Marks
set_option autoImplicit false
noncomputable section

/-! ### Splitting a join, and cancelling its first piece -/

namespace IGBlueprint.Cut79

open IGBlueprint IGBlueprint.Lib MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open scoped NNReal ENNReal Real Classical

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

/-- a part of a curve read in another clock -/
theorem part_of79 {d : Curve} {G : ℝ → Sph} {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hσ : ContinuousOn σ (Icc a b))
    (hm : MonotoneOn σ (Icc a b)) (hr : ∀ t ∈ Icc a b, d.run (σ t) = G t) :
    d.part (σ a) (σ b) = Curve.ofFun fun s => G (a + (b - a) * s) := by
  have aff_mem : ∀ {s : ℝ}, s ∈ unitInterval → a + (b - a) * s ∈ Icc a b := fun {s} hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hA : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hB : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hle : σ a ≤ σ b := hm hA hB hab
  rcases hle.eq_or_lt with he | hlt
  · refine N1_2.ofFun_congr fun s hs => ?_
    have h1 := aff_mem hs
    have h2 : σ (a + (b - a) * s) = σ a := le_antisymm ((hm h1 hB h1.2).trans he.ge) (hm hA h1 h1.1)
    rw [← hr _ h1, h2, ← he, sub_self, zero_mul, add_zero]
  · have hd : 0 < σ b - σ a := by linarith
    let ψ : ℝ → ℝ := fun s => (σ (a + (b - a) * s) - σ a) / (σ b - σ a)
    have hc : ContinuousOn ψ unitInterval :=
      ((hσ.comp (by fun_prop) fun s hs => aff_mem hs).sub continuousOn_const).div_const _
    have hmψ : MonotoneOn ψ unitInterval := fun s hs t ht hst => by
      refine div_le_div_of_nonneg_right (sub_le_sub_right (hm (aff_mem hs) (aff_mem ht) ?_) _) hd.le
      nlinarith
    have h0 : ψ 0 = 0 := by simp [ψ]
    have h1 : ψ 1 = 1 := by
      show (σ (a + (b - a) * 1) - σ a) / (σ b - σ a) = 1
      rw [show a + (b - a) * 1 = b by ring, div_self hd.ne']
    have hF : ContinuousOn (fun s => d.run (σ a + (σ b - σ a) * s)) unitInterval :=
      ((N17_2Window.continuous_run d).comp (by fun_prop)).continuousOn
    have key := StrongMarkov.ofFun_comp' (φ := ψ) hF (fun s hs => ⟨h0 ▸ hmψ ⟨le_rfl, zero_le_one⟩ hs hs.1,
      h1 ▸ hmψ hs ⟨zero_le_one, le_rfl⟩ hs.2⟩) hc hmψ h0 h1
    refine key.symm.trans (N1_2.ofFun_congr fun s hs => ?_)
    rw [← hr _ (aff_mem hs)]
    show d.run (σ a + (σ b - σ a) * ((σ (a + (b - a) * s) - σ a) / (σ b - σ a))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem join_split79 {X Y : Curve} (h : X.finish = Y.start) :
    ∃ θ ∈ Icc (0 : ℝ) 1, (X.join Y).part 0 θ = X ∧ (X.join Y).part θ 1 = Y := by
  have hc : Continuous (N1_1J.joinF X Y) := N1_1J.continuous_joinF h
  obtain ⟨κ, hκ⟩ := exists_clocked hc.continuousOn
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (X.join Y).part (κ a) (κ b) =
      Curve.ofFun fun s => N1_1J.joinF X Y (a + (b - a) * s) := fun a b ha hab hb =>
    part_of79 (d := X.join Y) hab (hκ.cont.mono (Icc_subset_Icc ha hb)) (hκ.mono.mono (Icc_subset_Icc ha hb))
      fun t ht => hκ.run t (Icc_subset_Icc ha hb ht)
  refine ⟨κ (1 / 2), hκ.maps hh, ?_, ?_⟩
  · have := key 0 (1 / 2) le_rfl hh.1 hh.2
    rw [hκ.zero] at this
    rw [this]
    refine (N1_2.ofFun_congr (g := X.run) fun s hs => ?_).trans (N62_7Fin.ofFun_run X)
    have h1 : 0 + (1 / 2 - 0) * s ≤ 1 / 2 := by linarith [hs.2]
    refine (ite_eq_left h1).trans ?_
    congr 1; ring
  · have := key (1 / 2) 1 hh.1 hh.2 le_rfl
    rw [hκ.one] at this
    rw [this]
    refine (N1_2.ofFun_congr (g := Y.run) fun s hs => ?_).trans (N62_7Fin.ofFun_run Y)
    change (if 1 / 2 + (1 - 1 / 2) * s ≤ 1 / 2 then X.run (2 * (1 / 2 + (1 - 1 / 2) * s)) else
      Y.run (2 * (1 / 2 + (1 - 1 / 2) * s) - 1)) = Y.run s
    split_ifs with h1
    · have h0 : s = 0 := by linarith [hs.1]
      rw [h0, show 2 * (1 / 2 + (1 - 1 / 2) * (0 : ℝ)) = 1 by norm_num]
      exact h
    · congr 1; ring

theorem join_left_cancel79 {X Y Y' : Curve} (h : X.finish = Y.start) (h' : X.finish = Y'.start)
    (hL : 0 < N1_1.Lc (X.join Y)) (e : X.join Y = X.join Y') : Y = Y' := by
  obtain ⟨θ, hθ, h1, h2⟩ := join_split79 h
  obtain ⟨θ', hθ', h1', h2'⟩ := join_split79 h'
  rw [← e] at h1' h2'
  have h3 := congrArg N1_1.Lc (h1.trans h1'.symm)
  rw [N1_1.Lc_part _ hθ, N1_1.Lc_part _ hθ'] at h3
  have h4 : θ = θ' := mul_right_cancel₀ hL.ne' h3
  rw [← h2, ← h2', h4]

/-- a curve whose trace has two points has positive clock -/
theorem Lc_pos79 {c : Curve} (h : c.trace.Nontrivial) : 0 < N1_1.Lc c := by
  refine lt_of_le_of_ne (N1_1.Lc_nonneg c) fun h0 => ?_
  have hs := (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  have hs' : ∀ t : unitInterval, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 := hs
  have hz : Curve.clock c.rep 1 = 0 := h0.symm
  have hc : ∀ t : unitInterval, c.rep t = c.rep 0 := fun t =>
    (N4_3Rep.eq_of_clock_eq c.rep (unitInterval.nonneg t : (0 : unitInterval) ≤ t)
      (by rw [hs' t, hs' 0, hz, mul_zero, mul_zero])).symm
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hmem : ∀ z ∈ c.trace, z = c.rep 0 := by
    rintro z ⟨t, ht, rfl⟩
    rw [show c.run t = c.rep ⟨t, ht⟩ from N17_2Chart.run_coe c ⟨t, ht⟩]
    exact hc _
  exact hxy ((hmem x hx).trans (hmem y hy).symm)

/-- the trace of a generated reference line is not one point -/
theorem prefix_nontrivial79 {e : PlaneRay} (hg : e.generated) (t : ℝ) : (e.prefixTo t).trace.Nontrivial := by
  have htr : ∀ s, (e.prefixTo s).trace = pt '' e.trace s := fun s => by
    rw [N26_1.prefixTo_eq_ofRaw_of_geometricTo (hg s), N15_3G1Cut.trace_ofRaw, N30_1PrefixParts.range_prefixRaw]
    rfl
  rw [htr]
  refine Nontrivial.image ?_ OnePoint.coe_injective
  have h0 : ∀ s, (0 : ℂ) ∈ e.trace s := fun s => mem_insert _ _
  by_contra hn
  have h1 : (e.trace t).Subsingleton := Set.not_nontrivial_iff.1 hn
  have h2 : e.trace (t - 1) = e.trace t := by
    refine Subset.antisymm (insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith)))) fun z hz => ?_
    rw [h1 hz (h0 t)]
    exact h0 _
  have := N27_1.PrefixPath.time_eq_of_trace_eq hg hg h2
  linarith

/-! ### A line is fixed by its image in the cut domain -/

/-- the times at which the curve is off the edge are dense -/
def Inner (A : Curve) : Prop :=
  ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 → ∃ c : ℚ, a < c ∧ c < b ∧ 0 < (value (A.run c)).re

theorem Inner.real {A : Curve} (h : Inner A) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ c : ℝ, u < c ∧ c < v ∧ 0 < (value (A.run c)).re := by
  obtain ⟨a, hua, hav⟩ := exists_rat_btwn huv
  obtain ⟨b, hab, hbv⟩ := exists_rat_btwn hav
  obtain ⟨c, h1, h2, h3⟩ := h a b (by exact_mod_cast hu.trans hua.le) (by exact_mod_cast hab)
    (by exact_mod_cast hbv.le.trans hv)
  exact ⟨c, hua.trans (by exact_mod_cast h1), lt_trans (by exact_mod_cast h2) hbv, h3⟩

/-- the image of a line with dense inner times has a strictly increasing clock -/
theorem strict_of_dense79 {m : ℝ} {g : ℂ → Sph} {B : Curve} {F : ℝ → Sph} {φ : ℝ → ℝ} (hB : B.Simple)
    (hF : ∀ u, F u = g (value (B.run u))) (hφ : Clocked F φ)
    (hc : ContinuousOn (fun u => value (B.run u)) (Icc 0 1))
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)))
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, (value (B.run u)).re ∈ Ico 0 m)
    (hinj : ∀ w ∈ IGBlueprint.Lib.N79_1RingEdge.strip m, ∀ w' : ℂ, w'.re ∈ Ico 0 m → g w' = g w →
      ∃ n : ℤ, w' = w + n * IGBlueprint.Lib.N79_1RingEdge.τ)
    (hdense : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c : ℝ, u < c ∧ c < v ∧ 0 < (value (B.run c)).re) :
    StrictMonoOn φ (Icc 0 1) := by
  intro u hu v hv huv
  refine lt_of_le_of_ne (hφ.mono hu hv huv.le) fun h => ?_
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have hτ : ‖IGBlueprint.Lib.N79_1RingEdge.τ‖ = 2 * π := by
    unfold IGBlueprint.Lib.N79_1RingEdge.τ
    simp [abs_of_pos Real.pi_pos]
  have hconst : ∀ t ∈ Icc u v, F t = F u := fun t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
    have h1 : φ t = φ u := le_antisymm (h ▸ hφ.mono ht' hv ht.2) (hφ.mono hu ht' ht.1)
    rw [← hφ.run t ht', h1, hφ.run u hu]
  obtain ⟨c, huc, hcv, hpos⟩ := hdense u v hu.1 huv hv.2
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans huc.le, hcv.le.trans hv.2⟩
  have hcw : ContinuousWithinAt α (Icc 0 1) c := hc c hc01
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] c, dist (α t) (α c) < 2 * π ∧ 0 < (α t).re :=
    (Metric.tendsto_nhds.1 hcw _ Real.two_pi_pos).and
      ((Complex.continuous_re.continuousAt.comp_continuousWithinAt hcw).eventually (lt_mem_nhds hpos))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨t, hct, htb⟩ := exists_between (lt_min hcv (lt_add_of_pos_right c hδ))
  have htv : t < v := htb.trans_le (min_le_left _ _)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hc01.1.trans hct.le, htv.le.trans hv.2⟩
  have htδ : t ∈ Metric.ball c δ ∩ Icc (0 : ℝ) 1 := by
    refine ⟨?_, ht01⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hct)]
    have := htb.trans_le (min_le_right _ _)
    linarith
  obtain ⟨hd, -⟩ := hsub htδ
  have hFeq : g (α t) = g (α c) := by
    have := (hconst t ⟨huc.le.trans hct.le, htv.le⟩).trans (hconst c ⟨huc.le, hcv.le⟩).symm
    rwa [hF, hF] at this
  obtain ⟨n, hn⟩ := hinj (α c) ⟨hpos, (hm c hc01).2⟩ (α t) (hm t ht01) hFeq
  have hn0 : n = 0 := by
    rw [dist_eq_norm, hn, add_sub_cancel_left, norm_mul, hτ, Complex.norm_intCast] at hd
    have h1 : |(n : ℝ)| < 1 := by
      by_contra h'
      have := mul_le_mul_of_nonneg_right (not_lt.1 h') Real.two_pi_pos.le
      linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
  have : B.run t = B.run c := by rw [hr t ht01, hr c hc01]; exact congrArg pt hn
  exact hct.ne' (hB ht01 hc01 this)

/-- two lines from the same point with the same image in the cut domain are equal -/
theorem lift_unique79 {m : ℝ} {g : ℂ → Sph} {B B' : Curve} (hB : B.Simple) (hB' : B'.Simple)
    (hc : ContinuousOn (fun u => value (B.run u)) (Icc 0 1)) (hc' : ContinuousOn (fun u => value (B'.run u)) (Icc 0 1))
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)))
    (hr' : ∀ u ∈ Icc (0 : ℝ) 1, B'.run u = pt (value (B'.run u)))
    (hm : ∀ u ∈ Icc (0 : ℝ) 1, (value (B.run u)).re ∈ Ico 0 m)
    (hm' : ∀ u ∈ Icc (0 : ℝ) 1, (value (B'.run u)).re ∈ Ico 0 m)
    (h0 : B.start = B'.start)
    (hg : ContinuousOn (g ∘ value) B.trace) (hg' : ContinuousOn (g ∘ value) B'.trace)
    (hinj : ∀ w ∈ IGBlueprint.Lib.N79_1RingEdge.strip m, ∀ w' : ℂ, w'.re ∈ Ico 0 m → g w' = g w →
      ∃ n : ℤ, w' = w + n * IGBlueprint.Lib.N79_1RingEdge.τ)
    (hdense : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c : ℝ, u < c ∧ c < v ∧ 0 < (value (B.run c)).re)
    (hdense' : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c : ℝ, u < c ∧ c < v ∧ 0 < (value (B'.run c)).re)
    (e : B.map (g ∘ value) = B'.map (g ∘ value)) : B = B' := by
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  set α' : ℝ → ℂ := fun u => value (B'.run u) with hα'
  set F : ℝ → Sph := fun u => g (α u) with hF
  set F' : ℝ → Sph := fun u => g (α' u) with hF'
  have hrun : Continuous B.run := N17_2Window.continuous_run B
  have hrun' : Continuous B'.run := N17_2Window.continuous_run B'
  have hFc : ContinuousOn F (Icc 0 1) := hg.comp hrun.continuousOn fun u hu => mem_image_of_mem _ hu
  have hF'c : ContinuousOn F' (Icc 0 1) := hg'.comp hrun'.continuousOn fun u hu => mem_image_of_mem _ hu
  change Curve.ofFun F = Curve.ofFun F' at e
  obtain ⟨φ, hφ⟩ := exists_clocked hFc
  obtain ⟨φ', hφ'⟩ := exists_clocked hF'c
  have hstrict : StrictMonoOn φ (Icc 0 1) :=
    strict_of_dense79 (g := g) hB (fun _ => rfl) hφ hc hr hm hinj hdense
  have hstrict' : StrictMonoOn φ' (Icc 0 1) :=
    strict_of_dense79 (g := g) hB' (fun _ => rfl) hφ' hc' hr' hm' hinj hdense'
  -- both clocks as order isomorphisms of the unit interval
  have iso : ∀ (ψ : ℝ → ℝ), MapsTo ψ (Icc 0 1) (Icc 0 1) → SurjOn ψ (Icc 0 1) (Icc 0 1) →
      StrictMonoOn ψ (Icc 0 1) → ∃ E : unitInterval ≃o unitInterval, ∀ t : unitInterval, (E t : ℝ) = ψ t := by
    intro ψ hmaps hsurj hmono
    let f : unitInterval → unitInterval := fun t => ⟨ψ t, hmaps t.2⟩
    have hf : StrictMono f := fun a b hab => hmono a.2 b.2 hab
    have hs : Function.Surjective f := fun y => by
      obtain ⟨x, hx, hxy⟩ := hsurj y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    exact ⟨hf.orderIsoOfSurjective f hs, fun t => rfl⟩
  obtain ⟨E, hE⟩ := iso φ hφ.maps hφ.surj hstrict
  obtain ⟨E', hE'⟩ := iso φ' hφ'.maps hφ'.surj hstrict'
  set β : unitInterval → ℂ := fun t => α (E.symm t) with hβ
  set β' : unitInterval → ℂ := fun t => α' (E'.symm t) with hβ'
  have hsame : ∀ t : unitInterval, g (β' t) = g (β t) := by
    intro t
    have h1 := hφ.run (E.symm t : ℝ) (E.symm t).2
    have h2 := hφ'.run (E'.symm t : ℝ) (E'.symm t).2
    rw [← hE, E.apply_symm_apply] at h1
    rw [← hE', E'.apply_symm_apply] at h2
    rw [e] at h1
    exact h2.symm.trans h1
  have hβc : Continuous β := hc.comp_continuous (continuous_subtype_val.comp E.symm.continuous) fun t => (E.symm t).2
  have hβ'c : Continuous β' :=
    hc'.comp_continuous (continuous_subtype_val.comp E'.symm.continuous) fun t => (E'.symm t).2
  set d : unitInterval → ℂ := fun t => β' t - β t with hd
  have hdc : Continuous d := hβ'c.sub hβc
  -- the times where `B` is off the edge are dense
  have hD : Dense {t : unitInterval | 0 < (β t).re} := by
    have h1 : Dense {s : unitInterval | 0 < (α s).re} := by
      refine dense_of_exists_between fun a b hab => ?_
      obtain ⟨c, h1, h2, h3⟩ := hdense a b a.2.1 hab b.2.2
      exact ⟨⟨c, a.2.1.trans h1.le, h2.le.trans b.2.2⟩, h3, h1, h2⟩
    have h2 : {t : unitInterval | 0 < (β t).re} = E.toHomeomorph '' {s | 0 < (α s).re} := by
      ext t
      constructor
      · intro ht
        exact ⟨E.symm t, ht, E.apply_symm_apply t⟩
      · rintro ⟨s, hs, rfl⟩
        change 0 < (α (E.symm (E s))).re
        rw [E.symm_apply_apply]
        exact hs
    rw [h2]
    exact E.toHomeomorph.surjective.denseRange.dense_image E.toHomeomorph.continuous h1
  set L : Set ℂ := range fun n : ℤ => (n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ with hL
  have hLc : IsClosed L := by
    have hτ0 : IGBlueprint.Lib.N79_1RingEdge.τ ≠ 0 := by
      unfold IGBlueprint.Lib.N79_1RingEdge.τ
      simp [Real.pi_ne_zero]
    have h : IsClosedEmbedding fun n : ℤ => (n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ := by
      have h1 : IsClosedEmbedding (fun n : ℤ => (n : ℂ)) := by
        have h2 := Complex.isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real
        simpa [Function.comp_def] using h2
      exact (Homeomorph.mulRight₀ _ hτ0).isClosedEmbedding.comp h1
    exact h.isClosed_range
  have hdL : ∀ t, d t ∈ L := by
    have h1 : {t : unitInterval | 0 < (β t).re} ⊆ d ⁻¹' L := by
      intro t ht
      have hb : β t ∈ IGBlueprint.Lib.N79_1RingEdge.strip m := ⟨ht, (hm _ (E.symm t).2).2⟩
      obtain ⟨n, hn⟩ := hinj (β t) hb (β' t) (hm' _ (E'.symm t).2) (hsame t)
      exact ⟨n, by change _ = β' t - β t; rw [hn]; ring⟩
    have h2 := closure_minimal h1 (hLc.preimage hdc)
    rw [hD.closure_eq] at h2
    exact fun t => h2 (mem_univ t)
  have hE0 : ∀ (E : unitInterval ≃o unitInterval), E.symm 0 = 0 ∧ E.symm 1 = 1 := fun E =>
    ⟨E.symm.map_bot, E.symm.map_top⟩
  have hd0 : d 0 = 0 := by
    change α' (E'.symm 0) - α (E.symm 0) = 0
    rw [(hE0 E).1, (hE0 E').1]
    have : B'.run 0 = B.run 0 := h0.symm
    simp [hα, hα', this]
  have hdz : ∀ t, d t = 0 := by
    intro t
    have him : ∀ s, ∃ n : ℤ, (d s).im / (2 * π) = n ∧ d s = (n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ := by
      intro s
      obtain ⟨n, hn⟩ := hdL s
      refine ⟨n, ?_, hn.symm⟩
      rw [← hn]
      unfold IGBlueprint.Lib.N79_1RingEdge.τ
      rw [div_eq_iff Real.two_pi_pos.ne']
      simp
    set f : unitInterval → ℝ := fun s => (d s).im / (2 * π) with hf
    have hfc : Continuous f := (Complex.continuous_im.comp hdc).div_const _
    have hf0 : f 0 = 0 := by rw [hf]; simp [hd0]
    obtain ⟨n, hn, hdn⟩ := him t
    suffices n = 0 by rw [hdn, this]; simp
    by_contra hne
    have hft : f t = n := hn
    have half : ∀ y : ℝ, y ∈ uIcc (f 0) (f t) → y ≠ 1 / 2 ∧ y ≠ -1 / 2 := by
      intro y hy
      have : y ∈ range f := by
        have h := intermediate_value_uIcc (f := f) (a := 0) (b := t) hfc.continuousOn hy
        obtain ⟨s, -, hs⟩ := h
        exact ⟨s, hs⟩
      obtain ⟨s, rfl⟩ := this
      obtain ⟨k, hk, -⟩ := him s
      have hk' : f s = k := hk
      constructor <;> intro h <;> rw [hk'] at h
      · have h2 : (2 : ℝ) * k = 1 := by linarith
        have : (2 : ℤ) * k = 1 := by exact_mod_cast h2
        omega
      · have h2 : (2 : ℝ) * k = -1 := by linarith
        have : (2 : ℤ) * k = -1 := by exact_mod_cast h2
        omega
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      refine (half (-1 / 2) ?_).2 rfl
      rw [hf0, hft, uIcc_of_ge (by linarith)]
      constructor <;> linarith
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      refine (half (1 / 2) ?_).1 rfl
      rw [hf0, hft, uIcc_of_le (by linarith)]
      constructor <;> linarith
  have hββ : ∀ t, β' t = β t := fun t => sub_eq_zero.1 (hdz t)
  have himg : ∀ (C : Curve) (γ : ℝ → ℂ) (E : unitInterval ≃o unitInterval),
      (∀ u ∈ Icc (0 : ℝ) 1, C.run u = pt (γ u)) → C.trace = range fun t => pt (γ (E.symm t)) := by
    intro C γ E h
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨E ⟨u, hu⟩, by simp only [E.symm_apply_apply]; exact (h u hu).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨E.symm t, (E.symm t).2, h _ (E.symm t).2⟩
  refine N6_4.eq_of_trace hB hB' ?_ h0 ?_
  · rw [himg B α E hr, himg B' α' E' hr']
    exact congrArg range (funext fun t => congrArg pt (hββ t).symm)
  · have h1 := hββ 1
    change α' (E'.symm 1) = α (E.symm 1) at h1
    rw [(hE0 E).2, (hE0 E').2] at h1
    change B.run 1 = B'.run 1
    rw [hr 1 ⟨zero_le_one, le_rfl⟩, hr' 1 ⟨zero_le_one, le_rfl⟩]
    exact congrArg pt h1.symm

end IGBlueprint.Cut79
end
end Part_Marks

section Part_Grow
set_option autoImplicit false
noncomputable section


/-! ### Uniqueness of the grown cut, taken from the remainder file of block 79 -/

section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.QGrow

open IGBlueprint

theorem isCompact_trace79 (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- what `lineBefore` says of the curve alone -/
def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- the cut after the piece `B` has the stub of `I` continued by `B` -/
def stubAfter (I : AnnularCut) (B : Curve) : Curve := I.stub.join (B.map (I.logPoint ∘ value))



/-- the two arm conditions of `grownAlong`, for the force mark `F` -/
def Arms (I J : AnnularCut) (B : Curve) (Φ : ℂ → ℂ) (F : ℝ) : Prop :=
  (∀ y ∈ Icc J.driver F, ∃ z, pt z ∈ (I.pieces B true).1.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 z)) ∧
    ∀ y ∈ Icc F (J.driver + fullTurn), ∃ z, pt z ∈ (I.pieces B true).2.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 z)


open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- The trace of the stub of a marked cut. -/
theorem stub_facts (I : AnnularCut) (hI : I.marked) : ∃ S : Set ℂ, I.stub.trace = pt '' S ∧ (0 : ℂ) ∈ S := by
  obtain ⟨e, hg, he⟩ := hI.2.2.2.2.2.2.2.1
  have hgeo := hg I.time
  refine ⟨e.trace I.time, ?_, mem_insert _ _⟩
  rw [he.1, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
    IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
  rfl

theorem pole_notin_outer (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  apply h1
  left
  have hf := hI.1.1
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩

/-- The disk chart of the outer region in coordinates. -/
theorem chart_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) ∧ InjOn (localCoord I.outer.diskChart) (ball 0 1) ∧
      localCoord I.outer.diskChart 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z)) ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region ∧
      (∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (localCoord I.outer.diskChart '' s)) := by
  have hg := hI.1
  have hu : IsUniformization I.outer.diskChart disc I.outer.region := hg.2.2.2.1.1
  have h0 : I.outer.diskChart (pt 0) = pt 0 := hg.2.2.1
  have hd : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ hu.2.2.1.mapsTo (hd z hz))
  have hv : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hm z hz)
    show _ = pt (value (I.outer.diskChart (pt z)))
    rw [← hw]
    rfl
  have hdiff : DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) := fun z hz =>
    (hu.2.2.2.2 z (hd z hz) (hm z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord I.outer.diskChart) (ball 0 1) := by
    intro a ha b hb e
    have h1 : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by rw [hv a ha, hv b hb, e]
    exact OnePoint.coe_injective (hu.2.2.1.injOn (hd a ha) (hd b hb) h1)
  have himg : pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region := by
    rw [image_image, ← hu.2.2.1.image_eq]
    show _ = I.outer.diskChart '' (pt '' ball 0 1)
    rw [image_image]
    exact image_congr fun z hz => (hv z hz).symm
  refine ⟨hdiff, hinj, ?_, hv, himg, ?_⟩
  · show value (I.outer.diskChart (pt 0)) = 0
    rw [h0]
    rfl
  · intro s hs hso
    have han : AnalyticOnNhd ℂ (localCoord I.outer.diskChart) (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have a : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have b : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      exact absurd (hinj a b ((hc 0 a).trans (hc _ b).symm)) (by norm_num)
    · exact h s hs hso

/-- The hole of a marked cut. -/
theorem hole_facts (I : AnnularCut) (hI : I.marked) :
    IsCompact (pt ⁻¹' I.fill) ∧ pt ⁻¹' I.fill ⊆ localCoord I.outer.diskChart '' ball 0 1 ∧ (pt ⁻¹' I.fill).Nonempty ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) = I.region := by
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  have hfill := hI.2.1
  have hfc := hI.2.2.1
  have hpole : pole ∉ I.fill := fun h => pole_notin_outer I hI (hfill h)
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  refine ⟨?_, ?_, ⟨0, hsub (hS ▸ mem_image_of_mem _ h0S)⟩, ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun p hp => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole ((show p = pole from h) ▸ hp)
  · intro z hz
    have := hfill hz
    rw [← himg] at this
    obtain ⟨w, hw, e⟩ := this
    exact OnePoint.coe_injective e ▸ hw
  · show _ = I.outer.region \ I.fill
    rw [← himg]
    ext p
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_image_of_mem _ h1, h2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, ⟨hz, h2⟩, rfl⟩

/-- A point of the fill in the closure of the region lies on the stub. -/
theorem fill_closure (I : AnnularCut) (hI : I.marked) {x : ℂ} (hx : pt x ∈ I.fill)
    (hc : x ∈ closure (pt ⁻¹' I.region)) : pt x ∈ I.stub.trace := by
  by_contra h
  have hcl : IsClosed (pt ⁻¹' I.stub.trace) := ((isCompact_trace79 I.stub).isClosed).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x h
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hc ε hε
  have hyb : y ∈ ball x ε := by rwa [mem_ball, dist_comm]
  have hy2 : pt y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h'
    exact hy.2 h'
  have hsub : pt '' ball x ε ⊆ I.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hb hw
  have h1 : pt '' ball x ε ⊆ connectedComponentIn I.stub.traceᶜ (pt y) :=
    (((convex_ball x ε).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hyb) hsub
  rw [← connectedComponentIn_eq hy2] at h1
  exact hx (h1 (mem_image_of_mem _ (mem_ball_self hε)))

/-- The map of the strip coordinate of a marked cut. -/
structure StripFacts (I : AnnularCut) : Prop where
  cont : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus}
  mem : ∀ w ∈ strip I.modulus, I.logPoint w ∈ I.region
  edge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace
  fin : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ≠ pole
  diff : DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus)
  inj : ∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus,
    (value (I.logPoint w) = value (I.logPoint w') ↔ ∃ n : ℤ, w' = w + n * τ)
  per : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w
  surj : ∀ p ∈ I.region, ∃ w ∈ strip I.modulus, I.logPoint w = p

theorem strip_facts (I : AnnularCut) (hI : I.marked) : StripFacts I := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  set m := I.modulus with hmdef
  set g : ℂ → Sph := fun z => I.map (pt z) with hgdef
  have hring : AnnularCut.ring m = IGBlueprint.Lib.N79_1RingEdge.ring m := rfl
  have hrm : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hreg : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo (hrm z hz)
  have hnp : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hreg z hz).1)
  have hgc : ContinuousOn g (closure (IGBlueprint.Lib.N79_1RingEdge.ring m)) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgi : InjOn g (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro a ha b hb e
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) e)
  have hgim : g '' IGBlueprint.Lib.N79_1RingEdge.ring m
      = pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, hring, image_image]
  set G : ℂ → ℂ := fun z => value (g z) with hGdef
  have hgG : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hro : IsOpen (IGBlueprint.Lib.N79_1RingEdge.ring m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hGd : DifferentiableOn ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hrne : ∃ a ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, ∃ b ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, a ≠ b := by
    set r : ℝ := Real.exp (-(m / 2)) with hr
    have h1 : Real.exp (-m) < r := Real.exp_lt_exp.2 (by linarith)
    have h2 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h0 : 0 < r := Real.exp_pos _
    have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨r, ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, -r,
      ⟨by rw [norm_neg, hn]; exact h1, by rw [norm_neg, hn]; exact h2⟩, fun e => ?_⟩
    have := congrArg re e
    simp at this
    linarith
  have hgo : ∀ s ⊆ IGBlueprint.Lib.N79_1RingEdge.ring m, IsOpen s → IsOpen (g '' s) := by
    intro s hs hso
    have e : g '' s = pt '' (G '' s) := by
      rw [image_image]; exact image_congr fun z hz => hgG z (hs hz)
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    have han : AnalyticOnNhd ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := hGd.analyticOnNhd hro
    rcases han.is_constant_or_isOpen (isPreconnected_annulus (Real.exp_pos _).le) with ⟨c, hc⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hrne
      exact absurd (hgi ha hb (by rw [hgG a ha, hgG b hb, hc a ha, hc b hb])) hab
    · exact h s hs hso
  -- the outer edge
  have hcl : ∀ w : ℂ, w.re ∈ Icc 0 m → w ∈ closure (strip m) := by
    intro w hw
    have e : strip m = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hw
  have hexp : ∀ w ∈ strip m, exp (w - m) ∈ IGBlueprint.Lib.N79_1RingEdge.ring m := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hexpc : ∀ w : ℂ, w.re ∈ Icc 0 m → exp (w - m) ∈ closure (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro w hw
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) (hcl w hw))
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hexp w hw) h1
  have hout : ∀ ρ < (1 : ℝ), ∀ r < (1 : ℝ), ∃ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, r < ‖z‖ ∧
      g z ∈ pt '' (localCoord I.outer.diskChart '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ρ hρ r hr
    have hne : (𝓝[strip m] (m : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact hcl _ (by simp [hm.le])
    have h1 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), ρ < ‖I.diskLog w‖ :=
      (hfit.1.norm).eventually (lt_mem_nhds (by rwa [norm_one]))
    have h2 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), r < ‖exp (w - m)‖ := by
      have hc : Continuous fun w : ℂ => ‖exp (w - m)‖ :=
        (continuous_exp.comp (continuous_id.sub continuous_const)).norm
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
      simpa using hr
    obtain ⟨w, ⟨a, b⟩, hw⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hz := hexp w hw
    refine ⟨_, hz, b, ?_⟩
    have hp : g (exp (w - m)) ∈ I.outer.region := (hreg _ hz).1
    rw [← hDimg] at hp
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := hp
    have hch : I.outer.diskChart (pt ζ) = g (exp (w - m)) := (hDv ζ hζ).trans e
    have hinv : InverseOn I.outer.diskChart disc (g (exp (w - m))) = pt ζ := by
      have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = g (exp (w - m)) := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
      have h3 := Classical.epsilon_spec hex
      exact (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    have hlog : I.diskLog w = ζ := by
      have e1 : pt (value (I.logPoint w)) = g (exp (w - m)) := (hgG _ hz).symm
      show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = ζ
      rw [e1, hinv]
      rfl
    rw [hlog] at a
    exact ⟨_, ⟨ζ, ⟨a, by simpa using hζ⟩, rfl⟩, e⟩
  have hinner : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → g z ∈ I.stub.trace := by
    intro z hz
    obtain ⟨x, hx, e, hc⟩ := inner_to_hole hm (g := g) (D := localCoord I.outer.diskChart) (K := pt ⁻¹' I.fill)
      hDd.continuousOn hDi hDo hKc hKs hKn hgc hgi hgim hgo hout hz
    rw [e]
    refine fill_closure I hI hx (closure_mono ?_ hc)
    intro y hy
    show pt y ∈ I.region
    rw [← hKimg]
    exact mem_image_of_mem _ hy
  have hlp : ∀ w, I.logPoint w = g (exp (w - m)) := fun w => rfl
  have hedge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace := by
    intro w hw
    rw [hlp]
    refine hinner _ ?_
    rw [norm_exp]
    simp [hw]
  have hfin : ∀ w : ℂ, w.re ∈ Ico 0 m → I.logPoint w ≠ pole := by
    intro w hw h
    rcases hw.1.lt_or_eq with h0 | h0
    · exact hnp _ (hexp w ⟨h0, hw.2⟩) h
    · obtain ⟨S, hS, -⟩ := stub_facts I hI
      have := hedge w h0.symm
      rw [h, hS] at this
      obtain ⟨z, -, e⟩ := this
      exact OnePoint.coe_ne_infty z e
  have htau : ∀ n : ℤ, exp ((n : ℂ) * τ) = 1 := fun n => by
    rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]; exact exp_int_mul_two_pi_mul_I n
  have hper : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w := by
    intro w n
    rw [hlp, hlp, show w + n * τ - m = (w - m) + n * τ by ring, exp_add, htau, mul_one]
  refine ⟨?_, fun w hw => hreg _ (hexp w hw), hedge, hfin, ?_, ?_, hper, ?_⟩
  · have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    exact hgc.comp hc.continuousOn hexpc
  · have hc : Differentiable ℂ fun w : ℂ => exp (w - m) := (differentiable_id.sub_const _).cexp
    exact hGd.comp hc.differentiableOn hexp
  · intro w hw w' hw'
    constructor
    · intro e
      have h1 : g (exp (w - m)) = g (exp (w' - m)) := by
        rw [hgG _ (hexp w hw), hgG _ (hexp w' hw')]
        exact congrArg pt e
      have h2 := hgi (hexp w hw) (hexp w' hw') h1
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2.symm
      refine ⟨n, ?_⟩
      rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]
      linear_combination hn
    · rintro ⟨n, rfl⟩
      rw [hper]
  · intro p hp
    have : p ∈ g '' IGBlueprint.Lib.N79_1RingEdge.ring m := by
      rw [hgim, hKimg]; exact hp
    obtain ⟨z, hz, rfl⟩ := this
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨log z + m, ⟨?_, ?_⟩, ?_⟩
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rw [Real.log_exp] at this
      linarith
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_neg ((Real.exp_pos _).trans hz.1) hz.2
      linarith
    · rw [hlp, add_sub_cancel_right, exp_log hz0]

/-- The new strip read in the old one satisfies the hypotheses of the uniqueness lemmas. -/
theorem read_facts (I J : AnnularCut) (Φ : ℂ → ℂ) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer)
    (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) :
    Read I.modulus J.modulus (fun w => value (I.logPoint w)) (fun w => value (J.logPoint w)) Φ := by
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  refine ⟨hI.2.2.2.1, hJ.2.2.2.1, sI.diff, sJ.diff, sI.inj, sJ.inj, hc, fun w hw => (hv w hw).1,
    fun w hw => by show value (I.logPoint (Φ w)) = value (J.logPoint w); rw [(hv w hw).2], ?_, ?_⟩
  · intro w hw h
    have hr := sI.mem w hw
    have hne : I.logPoint w ≠ pole := sI.fin w ⟨hw.1.le, hw.2⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hz0 : z = 0 := by
      have : value (I.logPoint w) = z := by rw [← hz]; rfl
      exact this.symm.trans h
    obtain ⟨S, hS, h0S⟩ := stub_facts I hI
    have h0 : pt 0 ∈ I.stub.trace := hS ▸ mem_image_of_mem _ h0S
    apply hr.2
    intro h'
    have : pt 0 = I.logPoint w := by rw [← hz, hz0]; rfl
    rw [← this] at h'
    exact connectedComponentIn_subset _ _ h' h0
  · obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts J hJ
    obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts J hJ
    have hsub : pt ⁻¹' J.fill ⊆ localCoord J.outer.diskChart '' ball 0 1 := hKs
    -- a circle near the boundary misses the hole
    have hcont : ContinuousOn (localCoord J.outer.diskChart) (ball 0 1) := hDd.continuousOn
    obtain ⟨r, hr0, hr1, hrK⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ ζ : ℂ, ‖ζ‖ = r → localCoord J.outer.diskChart ζ ∉ pt ⁻¹' J.fill := by
      have hU : ∀ r : Ioo (0 : ℝ) 1, IsOpen (localCoord J.outer.diskChart '' ball 0 r.1) := fun r =>
        hDo _ (ball_subset_ball r.2.2.le) isOpen_ball
      have hcov : pt ⁻¹' J.fill ⊆ ⋃ r : Ioo (0 : ℝ) 1, localCoord J.outer.diskChart '' ball 0 r.1 := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hsub hy
        rw [mem_ball_zero_iff] at hz
        have h0 := norm_nonneg z
        refine mem_iUnion.2 ⟨⟨(‖z‖ + 1) / 2, by linarith, by linarith⟩, z, ?_, rfl⟩
        rw [mem_ball_zero_iff]
        show ‖z‖ < (‖z‖ + 1) / 2
        linarith
      haveI : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
      obtain ⟨r0, hr0⟩ := hKc.elim_directed_cover _ hU hcov (Monotone.directed_le fun a b h =>
        image_mono (ball_subset_ball (Subtype.coe_le_coe.2 h)))
      have h1 := r0.2.1
      have h2 := r0.2.2
      refine ⟨(r0.1 + 1) / 2, by linarith, by linarith, fun ζ hζ h => ?_⟩
      obtain ⟨z, hz, e⟩ := hr0 h
      rw [mem_ball_zero_iff] at hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
      have hζ1 : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ]; linarith
      rw [hDi hz1 hζ1 e, hζ] at hz
      linarith
    have hnl := no_log_loop hDd hDi hD0 hr0 hr1 (S := (fun w => value (J.logPoint w)) '' strip J.modulus) (by
      intro θ
      have hz : (r : ℂ) * exp (θ * Complex.I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
        exact hr1
      have hzr : ‖(r : ℂ) * exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
      have hreg : pt (localCoord J.outer.diskChart (r * exp (θ * Complex.I))) ∈ J.region := by
        rw [← hKimg]
        exact mem_image_of_mem _ ⟨mem_image_of_mem _ hz, hrK _ hzr⟩
      obtain ⟨w, hw, e⟩ := sJ.surj _ hreg
      exact ⟨w, hw, by show value (J.logPoint w) = _; rw [e]; rfl⟩)
    exact hnl

theorem trace_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).trace = g '' c.trace := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (isCompact_trace79 c) subset_rfl hg, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
  refine Eq.trans ?_ (congrArg (g '' ·) (IGBlueprint.Lib.N15_3G1Cut.trace_eq_range c).symm)
  exact range_comp g c.rep

theorem finish_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).finish = g c.finish := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (isCompact_trace79 c) subset_rfl hg, IGBlueprint.Lib.N4_3Rep.finish_ofRaw,
    IGBlueprint.Lib.N17_2Chart.comp_apply]
  exact congrArg g (IGBlueprint.Lib.N17_2Chart.run_coe c 1).symm

theorem contOn_atInf {f : ℂ → ℂ} (hf : Continuous f) {S : Set Sph} (hS : ∀ p ∈ S, ∃ z, p = pt z) :
    ContinuousOn (atInfinity f) S := by
  intro p hp
  obtain ⟨z, rfl⟩ := hS p hp
  have : ContinuousAt (atInfinity f) (pt z) :=
    OnePoint.continuousAt_coe.2 (by exact (OnePoint.continuous_coe.comp hf).continuousAt)
  exact this.continuousWithinAt

/-- The segment of the inner edge of a marked cut, as a curve. -/
theorem edge_line (a b : ℝ) :
    (((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace
        ⊆ pt '' ((fun s : ℝ => (s : ℂ) * Complex.I) '' uIcc a b)) ∧
      ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).finish = pt (b * Complex.I) := by
  have hS : ∀ p ∈ (linePiece a b).trace, ∃ z, p = pt z := by
    intro p hp
    rw [IGBlueprint.Lib.N7_4.linePiece_trace] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  have hc := contOn_atInf (f := fun z => z * Complex.I) (continuous_id.mul continuous_const) hS
  refine ⟨?_, ?_⟩
  · rw [trace_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_trace]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨_, ⟨a + t * (b - a), ?_, rfl⟩, rfl⟩
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  · rw [finish_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_finish]
    rfl

/-- The arc of the line in the strip, and the data common to the two readings. -/
theorem line_facts (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) :
    ContinuousOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      InjOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 T).run u = pt (value ((A.part 0 T).run u))) ∧
      value ((A.part 0 T).run 0) = I.driver * Complex.I ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re ∈ Ico 0 I.modulus) ∧
      value ((A.part 0 T).run 1) = value (A.part 0 T).finish ∧
      (A.part 0 T).start = pt (I.driver * Complex.I) ∧
      J.stub.trace = I.stub.trace ∪ (fun u => I.logPoint (value ((A.part 0 T).run u))) '' Icc 0 1 ∧
      ContinuousOn (I.logPoint ∘ value) (A.part 0 T).trace ∧
      I.stub.finish = ((A.part 0 T).map (I.logPoint ∘ value)).start := by
  set B := A.part 0 T with hB
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hBs : B.Simple := IGBlueprint.Lib.N4_5B.simple_part hA.1 le_rfl hT.1 hT.2.le
  have hBstart : B.start = pt (I.driver * Complex.I) := by
    rw [hB, IGBlueprint.Lib.N31_6.start_part]
    exact hA.2.1.trans (by rfl)
  have hBt : B.trace = A.run '' Icc 0 T := IGBlueprint.Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hstr : ∀ p ∈ B.trace, ∃ z : ℂ, p = pt z ∧ z.re ∈ Ico 0 I.modulus := by
    intro p hp
    rw [hBt] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    have : A.run u ∈ A.trace := ⟨u, ⟨hu.1, hu.2.trans hT.2.le⟩, rfl⟩
    rcases hA.2.2.2 this with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, e.symm, hz.1.le, hz.2⟩
    · exact ⟨z, e.symm, by rw [hz]; exact ⟨le_rfl, hm⟩⟩
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, B.run u = pt z ∧ z.re ∈ Ico 0 I.modulus := fun u hu =>
    hstr _ ⟨u, hu, rfl⟩
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)) := by
    intro u hu
    obtain ⟨z, e, -⟩ := hrun u hu
    rw [e]; rfl
  have hfin1 : value (B.run 1) = value B.finish := rfl
  have sI := strip_facts I hI
  have hK : IsCompact B.trace := (isCompact_trace79 B)
  have hfc : ContinuousOn (I.logPoint ∘ value) B.trace := by
    refine sI.cont.comp (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨z, rfl, -⟩ := hstr p hp
      exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
    · obtain ⟨z, rfl, hz⟩ := hstr p hp
      exact Ico_subset_Icc_self hz
  have hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start := by
    rw [IGBlueprint.Lib.N27_4.start_map_eq hK subset_rfl hfc, hBstart]
    exact hI.2.2.2.2.2.1.symm
  refine ⟨?_, ?_, hpt, ?_, ?_, hfin1, hBstart, ?_, hfc, hjoin⟩
  · have h1 : ContinuousOn (fun u => B.run u) (Icc 0 1) := (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn
    intro u hu
    have h2 : ContinuousAt value (B.run u) := by
      rw [hpt u hu]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt (h1 u hu)
  · intro a ha b hb e
    refine hBs ha hb ?_
    rw [hpt a ha, hpt b hb]
    exact congrArg pt e
  · show value B.start = _
    rw [hBstart]; rfl
  · intro u hu
    obtain ⟨z, e, hz⟩ := hrun u hu
    rw [e]; exact hz
  · rw [hs, stubAfter, IGBlueprint.Lib.N42_1JoinGeometry.trace_join hjoin, trace_map' B _ hfc]
    congr 1
    rw [Curve.trace, image_image]
    rfl

/-- PIECE 2. The tip of the new stub is read at one height of the inner edge of the new strip only. -/
theorem tip_one (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (y y' : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hJ : J.marked) (ho : J.outer = I.outer)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hy : Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 (value (A.part 0 T).finish)))
    (hy' : Tendsto Φ (𝓝[J.openStrip] (y' * Complex.I)) (𝓝 (value (A.part 0 T).finish))) : y = y' := by
  have h := read_facts I J Φ hI hJ ho hc hv
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨αc, αi, hpt, h0, hre, h1, -, htr, -, -⟩ := line_facts I J A T hI hA hT hs
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  have contP : ∀ y : ℝ, Tendsto (fun w => value (J.logPoint w)) (𝓝[strip J.modulus] (y * Complex.I))
      (𝓝 (value (J.logPoint (y * Complex.I)))) := by
    intro y
    have hre0 : ((y : ℂ) * Complex.I).re = 0 := by simp
    have h2 : ContinuousAt value (J.logPoint (y * Complex.I)) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sJ.fin _ ⟨hre0.ge, by rw [hre0]; exact h.posJ⟩)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    have h3 := sJ.cont (y * Complex.I) ⟨hre0.ge, by rw [hre0]; exact h.posJ.le⟩
    exact h2.tendsto.comp (h3.mono fun a ha => Ioo_subset_Icc_self ha)
  refine h.height_unique contQ contP (T := (fun p => value p) '' J.stub.trace) (fun y => ?_) (fun w hw h' => ?_)
    αc αi (by rw [hα]; show (value ((A.part 0 T).run 0)).re = 0; rw [h0]; simp) hre (fun z hz h' => ?_)
    (fun u hu n h' => ?_) (by rw [hα]; show Tendsto Φ _ (𝓝 (value ((A.part 0 T).run 1))); rw [h1]; exact hy)
    (by rw [hα]; show Tendsto Φ _ (𝓝 (value ((A.part 0 T).run 1))); rw [h1]; exact hy')
  · exact mem_image_of_mem _ (sJ.edge _ (by simp))
  · obtain ⟨p, hp, e⟩ := h'
    have hr := sJ.mem w hw
    obtain ⟨S, hS, -⟩ := stub_facts J hJ
    rw [hS] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (sJ.fin w ⟨hw.1.le, hw.2⟩)
    have hxz : z = x := by
      have e' : z = value (J.logPoint w) := e
      rw [e', ← hx]; rfl
    refine hr.2 fun h'' => ?_
    have : J.logPoint w ∈ J.stub.trace := by
      rw [← hx, hS]
      exact ⟨z, hz, by rw [hxz]; rfl⟩
    exact connectedComponentIn_subset _ _ h'' this
  · obtain ⟨p, hp, e⟩ := h'
    have hfin := sI.fin z ⟨hz.1.le, hz.2⟩
    have hr := sI.mem z hz
    obtain ⟨S, hS, -⟩ := stub_facts J hJ
    have hzJ : I.logPoint z ∈ J.stub.trace := by
      rw [hS] at hp ⊢
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨x', hx'⟩ := OnePoint.ne_infty_iff_exists.1 hfin
      have : x = x' := by
        have e' : x = value (I.logPoint z) := e
        rw [e', ← hx']; rfl
      exact ⟨x, hx, by rw [this]; exact hx'⟩
    have hznI : I.logPoint z ∉ I.stub.trace := fun h'' =>
      hr.2 fun h3 => connectedComponentIn_subset _ _ h3 h''
    rw [htr] at hzJ
    rcases hzJ with h'' | ⟨u, hu, e2⟩
    · exact absurd h'' hznI
    have e3 : I.logPoint (α u) = I.logPoint z := e2
    rcases (hre u hu).1.lt_or_eq with hpos | hzero
    · obtain ⟨n, hn⟩ := (sI.inj (α u) ⟨hpos, (hre u hu).2⟩ z hz).1 (congrArg value e3)
      exact ⟨u, hu, n, hn⟩
    · exact absurd (e3 ▸ sI.edge _ hzero.symm) hznI
  · obtain ⟨w, hw, e⟩ := h'
    have hzw : J.logPoint w = I.logPoint (α u) := by
      rw [← (hv w hw).2, e, sI.per]
    have hr := sJ.mem w hw
    refine hr.2 fun h3 => connectedComponentIn_subset _ _ h3 ?_
    rw [hzw, htr]
    exact Or.inr ⟨u, hu, rfl⟩

/-- A representative of the stub joined with a line, and the parameters of the line in it. -/
theorem joined_moves (I : AnnularCut) (B : Curve) (hfc : ContinuousOn (I.logPoint ∘ value) B.trace)
    (hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start) :
    ∃ j : RawCurve, Curve.ofRaw j = stubAfter I B ∧ ∀ u : unitInterval, ∃ σ : unitInterval,
      j σ = I.logPoint (value (B.run u)) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (value (B.run t))) '' Icc (0 : ℝ) u := by
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  set g : Sph → Sph := I.logPoint ∘ value with hg
  set b : Curve := B.map g with hb
  have hab : I.stub.finish = b.start := hjoin
  set q := IGBlueprint.Lib.N17_2Chart.comp g B.rep hfc
    (fun u => IGBlueprint.Lib.N17_2Chart.rep_mem_trace B u) with hq
  have hbq : b = Curve.ofRaw q := IGBlueprint.Lib.N17_2Chart.map_eq (isCompact_trace79 B) subset_rfl hfc
  have hmc : matchCost q b.rep = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hbq.symm.trans (IGBlueprint.Lib.CurveMeas.ofRaw_rep b).symm)
  set j := IGBlueprint.Lib.WindSwap.pj hab with hj
  have hgα : ∀ u : unitInterval, q u = I.logPoint (α u) := by
    intro u
    show I.logPoint (value (B.rep u)) = I.logPoint (value (B.run u))
    rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  have hqr : ∀ u : unitInterval, q '' Iic u = (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, ⟨v.2.1, hv⟩, (hgα v).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1, ht.2.trans u.2.2⟩, ht.2, hgα _⟩
  have hmove : ∀ u : unitInterval, ∃ σ : unitInterval, j σ = I.logPoint (α u) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    obtain ⟨s, e1, e2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc u
    have hb1 : ∀ w : unitInterval, b.run w = b.rep w := fun w => IGBlueprint.Lib.N17_2Chart.run_coe b w
    have s0 := s.2.1
    have s1 := s.2.2
    let σ : unitInterval := ⟨(1 + (s : ℝ)) / 2, by linarith, by linarith⟩
    have hup : ∀ w : unitInterval, ∀ v : unitInterval, (v : ℝ) = (1 + (w : ℝ)) / 2 → j v = b.rep w := by
      intro w v hv
      show IGBlueprint.Lib.WindSwap.gj I.stub b v = _
      unfold IGBlueprint.Lib.WindSwap.gj
      rcases w.2.1.lt_or_eq with h0 | h0
      · rw [if_neg (by rw [hv]; linarith), show 2 * (v : ℝ) - 1 = w by rw [hv]; ring, hb1]
      · rw [if_pos (by rw [hv, ← h0]; norm_num), show 2 * (v : ℝ) = 1 by rw [hv, ← h0]; norm_num]
        have h5 : I.stub.run 1 = b.run 0 := hab
        have h6 : b.run 0 = b.rep w := by
          have : w = 0 := Subtype.ext h0.symm
          rw [this]
          exact hb1 0
        exact h5.trans h6
    refine ⟨σ, ?_, ?_⟩
    · rw [hup s σ rfl, ← e1, hgα]
    · rw [← hqr, e2]
      apply Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : (v : ℝ) ≤ (1 + (s : ℝ)) / 2 := hv
        by_cases h2 : (v : ℝ) ≤ 1 / 2
        · refine Or.inl ⟨2 * v, ⟨by linarith [v.2.1], by linarith⟩, ?_⟩
          show _ = IGBlueprint.Lib.WindSwap.gj I.stub b v
          unfold IGBlueprint.Lib.WindSwap.gj
          rw [if_pos h2]
        · push Not at h2
          have hw : 2 * (v : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [v.2.2]⟩
          refine Or.inr ⟨⟨_, hw⟩, ?_, (hup ⟨_, hw⟩ v (by push_cast; ring)).symm⟩
          show 2 * (v : ℝ) - 1 ≤ s
          linarith
      · rintro p (⟨t, ht, rfl⟩ | ⟨w, hw, rfl⟩)
        · refine ⟨⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
          · show t / 2 ≤ (1 + (s : ℝ)) / 2
            linarith [ht.2]
          · show IGBlueprint.Lib.WindSwap.gj I.stub b (t / 2) = _
            unfold IGBlueprint.Lib.WindSwap.gj
            rw [if_pos (by linarith [ht.2]), show 2 * (t / 2) = t by ring]
        · have hw' : (w : ℝ) ≤ s := hw
          have w0 := w.2.1
          have w1 := w.2.2
          refine ⟨⟨(1 + (w : ℝ)) / 2, by linarith, by linarith⟩, ?_, hup w _ rfl⟩
          show (1 + (w : ℝ)) / 2 ≤ (1 + (s : ℝ)) / 2
          linarith
  refine ⟨j, ?_, hmove⟩
  exact (IGBlueprint.Lib.WindSwap.join_eq hab).symm

/-- PIECE 3. The arm conditions hold for one force mark only. -/
theorem force_one (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (F F' : ℝ) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hJ : J.marked) (ho : J.outer = I.outer)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hd : Tendsto Φ (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝 (value (A.part 0 T).finish)))
    (hF : F ∈ Icc J.driver (J.driver + fullTurn)) (hF' : F' ∈ Icc J.driver (J.driver + fullTurn))
    (h : Arms I J (A.part 0 T) Φ F) (h' : Arms I J (A.part 0 T) Φ F') : F = F' := by
  have hR := read_facts I J Φ hI hJ ho hc hv
  have sI := strip_facts I hI
  obtain ⟨αc, αi, hpt, h0, hre, h1, hBstart, htr, hfc, hjoin⟩ := line_facts I J A T hI hA hT hs
  set B := A.part 0 T with hB
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have hdf : I.driver ≤ I.force := by
    have := hI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + fullTurn := by
    have := hI.2.2.2.2.2.2.1.2
    linarith
  have hBS : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hpt u hu⟩
  have hval : ∀ z : ℂ, pt z ∈ B.trace → ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    rintro z ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    show z = value (B.run u)
    rw [e]; rfl
  -- the two arms
  have arm1 : ∀ z : ℂ, pt z ∈ (I.pieces B true).1.trace →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
    have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
      rw [hfl, hBstart]
    have e : (I.pieces B true).1.trace
        = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ B.trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_ge hdf] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · exact Or.inr (hval z hz)
  have arm2 : ∀ z : ℂ, pt z ∈ (I.pieces B true).2.trace →
      (∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
    have hdc : ContinuousOn (atInfinity (deck 1)) B.trace :=
      contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
    have hdk : ∀ w : ℂ, deck 1 w = w + τ := by
      intro w
      simp [deck, fullTurn, τ]
    have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
        = (AnnularCut.liftShift B 1).start := by
      rw [hfl]
      show _ = (B.map (atInfinity (deck 1))).start
      rw [IGBlueprint.Lib.N27_4.start_map_eq (isCompact_trace79 B) subset_rfl hdc, hBstart]
      show _ = pt (deck 1 (I.driver * Complex.I))
      rw [hdk]
      congr 1
      simp [fullTurn, τ]
      ring
    have e : (I.pieces B true).2.trace
        = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
          ∪ (AnnularCut.liftShift B 1).trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_le hfd] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · have e2 : (AnnularCut.liftShift B 1).trace = atInfinity (deck 1) '' B.trace := trace_map' B _ hdc
      rw [e2] at hz
      obtain ⟨p, hp, e'⟩ := hz
      obtain ⟨w, rfl⟩ := hBS p hp
      obtain ⟨u, hu, e3⟩ := hval w hp
      have : deck 1 w = z := OnePoint.coe_injective e'
      exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  -- two different force marks give a retraced interval
  have key : ∀ F F' : ℝ, F < F' → J.driver ≤ F → F' ≤ J.driver + fullTurn → Arms I J B Φ F → Arms I J B Φ F' →
      False := by
    intro F F' hlt hF hF' h h'
    have hne : ∀ y : ℝ, (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := by
      intro y
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have e : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hR.posJ.ne]
      exact ⟨by simp, by simpa using hR.posJ.le⟩
    have both : ∀ y ∈ Icc F F', ∃ z, Tendsto Φ (𝓝[strip J.modulus] (y * Complex.I)) (𝓝 z) ∧
        ((∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u) ∧
        ((∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ) := by
      intro y hy
      obtain ⟨z1, m1, t1⟩ := h'.1 y ⟨hF.trans hy.1, hy.2⟩
      obtain ⟨z2, m2, t2⟩ := h.2 y ⟨hy.1, hy.2.trans hF'⟩
      haveI := hne y
      have e : z1 = z2 := tendsto_nhds_unique t1 t2
      exact ⟨z1, t1, arm1 z1 m1, arm2 z1 (e ▸ m2)⟩
    choose! φ hφ using both
    have φc : ContinuousOn φ (Icc F F') := hR.continuousOn_edge fun y hy => (hφ y hy).1
    obtain ⟨u1, u2, hu, hsub, hr⟩ := retrace_interval αc αi (d := I.driver) (f := I.force) hlt φc
      (fun c c' hcc hsub b hb => hR.edge_not_const hcc (fun y hy => (hφ y (hsub hy)).1) hb)
      (fun y hy => (hφ y hy).2.1) (fun y hy => (hφ y hy).2.2)
    -- the parameters of the line carried to the joined stub
    obtain ⟨j, hjs, hmove⟩ := joined_moves I B hfc hjoin
    obtain ⟨e, heg, he⟩ := hJ.2.2.2.2.2.2.2.1
    have hjr : Curve.ofRaw j = e.prefixTo J.time := by rw [hjs, ← he.1, hs]
    have hu1 : u1 ∈ Icc (0 : ℝ) 1 := hsub ⟨le_rfl, hu.le⟩
    have hconst : ∀ u ∈ Icc u1 u2, I.logPoint (α u) = I.logPoint (α u1) := by
      intro u huu
      have huI := hsub huu
      obtain ⟨σ1, v1, i1⟩ := hmove ⟨u1, hu1⟩
      obtain ⟨σ, v, i⟩ := hmove ⟨u, huI⟩
      have heq : j '' Iic σ = j '' Iic σ1 := by
        rw [i, i1]
        apply Subset.antisymm
        · refine union_subset subset_union_left ?_
          rintro _ ⟨t, ht, rfl⟩
          rcases le_or_gt t u1 with h3 | h3
          · exact Or.inr ⟨t, ⟨ht.1, h3⟩, rfl⟩
          · have ht2 : t ∈ Icc u1 u2 := ⟨h3.le, le_trans ht.2 huu.2⟩
            rcases hr t ht2 with h4 | ⟨v, hv, n, h4⟩
            · exact Or.inl (sI.edge _ h4)
            · refine Or.inr ⟨v, hv, ?_⟩
              show I.logPoint (α v) = I.logPoint (α t)
              rw [h4, sI.per]
        · exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl huu.1))
      have := IGBlueprint.Lib.N79_1RingEdge.no_retrace heg hjr heq
      rw [v1, v] at this
      exact this.symm
    refine hR.q_not_const_arc contQ hu (αc.mono hsub) (αi.mono hsub) (fun u huu => hre u (hsub huu))
      (b := value (I.logPoint (α u1))) fun u huu => ?_
    show value (I.logPoint (α u)) = value (I.logPoint (α u1))
    rw [hconst u huu]
  rcases lt_trichotomy F F' with hlt | hlt | hlt
  · exact (key F F' hlt hF.1 hF'.2 h h').elim
  · exact hlt
  · exact (key F' F hlt hF'.1 hF.2 h' h).elim

/-- The ring map of a marked cut in the disk coordinates of its outer region. -/
theorem cut_ringMap (I : AnnularCut) (hI : I.marked) : ∃ F : ℂ → ℂ, IGBlueprint.Lib.RingGrowth.RingMap
    (Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill)) I.modulus F ∧
    Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill) ⊆ ball 0 1 := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  have sI := strip_facts I hI
  set m := I.modulus with hmdef
  set D := localCoord I.outer.diskChart with hD
  set E := Function.invFunOn D (ball 0 1) with hE
  set X := pt ⁻¹' I.fill with hX
  set R : Set ℂ := IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-m)) 1 with hR
  have hDb : BijOn D (ball 0 1) (D '' ball 0 1) := hDi.bijOn_image
  have hDo' : IsOpen (D '' ball 0 1) := hDo _ subset_rfl isOpen_ball
  have hEd : DifferentiableOn ℂ E (D '' ball 0 1) := IGBlueprint.Lib.RingGrowth.differentiableOn_inv isOpen_ball hDd hDb
  have hEm : MapsTo E (D '' ball 0 1) (ball 0 1) := hDb.surjOn.mapsTo_invFunOn
  have hDE : ∀ x ∈ D '' ball 0 1, D (E x) = x := fun x hx => hDb.surjOn.rightInvOn_invFunOn hx
  have hEi : InjOn E (D '' ball 0 1) := fun x hx y hy e => by rw [← hDE x hx, ← hDE y hy, e]
  have hEimg : E '' (D '' ball 0 1) = ball 0 1 := by
    apply Subset.antisymm (image_subset_iff.2 hEm)
    intro z hz
    exact ⟨D z, mem_image_of_mem _ hz, hDb.injOn.leftInvOn_invFunOn hz⟩
  have hKball : E '' X ⊆ ball 0 1 := image_subset_iff.2 fun x hx => hEm (hKs hx)
  set g : ℂ → Sph := fun z => I.map (pt z) with hg
  set G : ℂ → ℂ := fun z => value (g z) with hG
  have hrm : ∀ z ∈ R, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ R, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hext.1.2.2.1.mapsTo (hrm z hz)).1)
  have hgG : ∀ z ∈ R, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hgim : g '' R = pt '' (D '' ball 0 1 \ X) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, image_image]
    rfl
  have hGim : G '' R = D '' ball 0 1 \ X := by
    apply OnePoint.coe_injective.image_injective
    change _ = pt '' (D '' ball 0 1 \ X)
    rw [← hgim]
    change pt '' (G '' R) = g '' R
    rw [image_image]
    exact image_congr fun z hz => (hgG z hz).symm
  have hGi : InjOn G R := by
    intro a ha b hb e
    have h1 : g a = g b := by rw [hgG a ha, hgG b hb, e]
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) h1)
  have hGd : DifferentiableOn ℂ G R := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hGm : MapsTo G R (D '' ball 0 1) := fun z hz => (hGim ▸ mem_image_of_mem G hz : G z ∈ D '' ball 0 1 \ X).1
  have hFimg : (E ∘ G) '' R = ball 0 1 \ (E '' X) := by
    rw [image_comp, hGim, hEi.image_sdiff_subset hKs, hEimg]
  have hb : BijOn (E ∘ G) R (ball 0 1 \ (E '' X)) := by
    rw [← hFimg]
    exact InjOn.bijOn_image fun a ha b hb e => hGi ha hb (hEi (hGm ha) (hGm hb) e)
  have hXc : IsCompact (E '' X) := hKc.image_of_continuousOn (hEd.continuousOn.mono hKs)
  refine ⟨E ∘ G, ringMap_of hm hXc hKball (hEd.comp hGd hGm) hb fun z hz => ?_, hKball⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ Real.exp_pos _)
  have hw0 : (log z + m).re = 0 := by
    rw [add_re, log_re, ofReal_re, hz, Real.log_exp]
    ring
  have hfill : g z ∈ I.stub.trace := by
    have := sI.edge _ hw0
    show I.map (pt z) ∈ I.stub.trace
    rwa [AnnularCut.logPoint, ← hmdef, add_sub_cancel_right, exp_log hz0] at this
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hzc : z ∈ closure R := by
    have hw : log z + m ∈ closure (strip m) := by
      have e : strip m = re ⁻¹' Ioo 0 m := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
      show (log z + m).re ∈ Icc 0 m
      rw [hw0]
      exact ⟨le_rfl, hm.le⟩
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) hw)
    rw [add_sub_cancel_right, exp_log hz0] at h1
    refine closure_mono (image_subset_iff.2 fun w hw => ?_) h1
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hgc : ContinuousOn g (closure R) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (show g z ≠ pole from fun h =>
    pole_notin_outer I hI (hI.2.1 (h ▸ hsub hfill)))
  have hxX : x ∈ X := by
    show pt x ∈ I.fill
    rw [show pt x = g z from hx]
    exact hsub hfill
  have h1 : Tendsto g (𝓝[R] z) (𝓝 (pt x)) := by
    rw [show pt x = g z from hx]
    exact (hgc z hzc).mono subset_closure
  have h2 : Tendsto G (𝓝[R] z) (𝓝 x) := by
    have h3 : ContinuousAt value (pt x) := OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h3.tendsto.comp h1
  refine ⟨E x, mem_image_of_mem _ hxX, ?_⟩
  exact ((hEd.continuousOn.continuousAt (hDo'.mem_nhds (hKs hxX))).tendsto).comp h2

theorem cut_ringMap_val (I : AnnularCut) (hI : I.marked) : ∃ F : ℂ → ℂ, IGBlueprint.Lib.RingGrowth.RingMap
    (Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill)) I.modulus F ∧
    Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill) ⊆ ball 0 1 ∧
    ∀ z ∈ IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-I.modulus)) 1,
      localCoord I.outer.diskChart (F z) = value (I.map (pt z)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  have sI := strip_facts I hI
  set m := I.modulus with hmdef
  set D := localCoord I.outer.diskChart with hD
  set E := Function.invFunOn D (ball 0 1) with hE
  set X := pt ⁻¹' I.fill with hX
  set R : Set ℂ := IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-m)) 1 with hR
  have hDb : BijOn D (ball 0 1) (D '' ball 0 1) := hDi.bijOn_image
  have hDo' : IsOpen (D '' ball 0 1) := hDo _ subset_rfl isOpen_ball
  have hEd : DifferentiableOn ℂ E (D '' ball 0 1) := IGBlueprint.Lib.RingGrowth.differentiableOn_inv isOpen_ball hDd hDb
  have hEm : MapsTo E (D '' ball 0 1) (ball 0 1) := hDb.surjOn.mapsTo_invFunOn
  have hDE : ∀ x ∈ D '' ball 0 1, D (E x) = x := fun x hx => hDb.surjOn.rightInvOn_invFunOn hx
  have hEi : InjOn E (D '' ball 0 1) := fun x hx y hy e => by rw [← hDE x hx, ← hDE y hy, e]
  have hEimg : E '' (D '' ball 0 1) = ball 0 1 := by
    apply Subset.antisymm (image_subset_iff.2 hEm)
    intro z hz
    exact ⟨D z, mem_image_of_mem _ hz, hDb.injOn.leftInvOn_invFunOn hz⟩
  have hKball : E '' X ⊆ ball 0 1 := image_subset_iff.2 fun x hx => hEm (hKs hx)
  set g : ℂ → Sph := fun z => I.map (pt z) with hg
  set G : ℂ → ℂ := fun z => value (g z) with hG
  have hrm : ∀ z ∈ R, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ R, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hext.1.2.2.1.mapsTo (hrm z hz)).1)
  have hgG : ∀ z ∈ R, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hgim : g '' R = pt '' (D '' ball 0 1 \ X) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, image_image]
    rfl
  have hGim : G '' R = D '' ball 0 1 \ X := by
    apply OnePoint.coe_injective.image_injective
    change _ = pt '' (D '' ball 0 1 \ X)
    rw [← hgim]
    change pt '' (G '' R) = g '' R
    rw [image_image]
    exact image_congr fun z hz => (hgG z hz).symm
  have hGi : InjOn G R := by
    intro a ha b hb e
    have h1 : g a = g b := by rw [hgG a ha, hgG b hb, e]
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) h1)
  have hGd : DifferentiableOn ℂ G R := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hGm : MapsTo G R (D '' ball 0 1) := fun z hz => (hGim ▸ mem_image_of_mem G hz : G z ∈ D '' ball 0 1 \ X).1
  have hFimg : (E ∘ G) '' R = ball 0 1 \ (E '' X) := by
    rw [image_comp, hGim, hEi.image_sdiff_subset hKs, hEimg]
  have hb : BijOn (E ∘ G) R (ball 0 1 \ (E '' X)) := by
    rw [← hFimg]
    exact InjOn.bijOn_image fun a ha b hb e => hGi ha hb (hEi (hGm ha) (hGm hb) e)
  have hXc : IsCompact (E '' X) := hKc.image_of_continuousOn (hEd.continuousOn.mono hKs)
  refine ⟨E ∘ G, ringMap_of hm hXc hKball (hEd.comp hGd hGm) hb fun z hz => ?_, hKball, fun z hz => hDE _ (hGm hz)⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ Real.exp_pos _)
  have hw0 : (log z + m).re = 0 := by
    rw [add_re, log_re, ofReal_re, hz, Real.log_exp]
    ring
  have hfill : g z ∈ I.stub.trace := by
    have := sI.edge _ hw0
    show I.map (pt z) ∈ I.stub.trace
    rwa [AnnularCut.logPoint, ← hmdef, add_sub_cancel_right, exp_log hz0] at this
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hzc : z ∈ closure R := by
    have hw : log z + m ∈ closure (strip m) := by
      have e : strip m = re ⁻¹' Ioo 0 m := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
      show (log z + m).re ∈ Icc 0 m
      rw [hw0]
      exact ⟨le_rfl, hm.le⟩
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) hw)
    rw [add_sub_cancel_right, exp_log hz0] at h1
    refine closure_mono (image_subset_iff.2 fun w hw => ?_) h1
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hgc : ContinuousOn g (closure R) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (show g z ≠ pole from fun h =>
    pole_notin_outer I hI (hI.2.1 (h ▸ hsub hfill)))
  have hxX : x ∈ X := by
    show pt x ∈ I.fill
    rw [show pt x = g z from hx]
    exact hsub hfill
  have h1 : Tendsto g (𝓝[R] z) (𝓝 (pt x)) := by
    rw [show pt x = g z from hx]
    exact (hgc z hzc).mono subset_closure
  have h2 : Tendsto G (𝓝[R] z) (𝓝 x) := by
    have h3 : ContinuousAt value (pt x) := OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h3.tendsto.comp h1
  refine ⟨E x, mem_image_of_mem _ hxX, ?_⟩
  exact ((hEd.continuousOn.continuousAt (hDo'.mem_nhds (hKs hxX))).tendsto).comp h2

/-- A generated ray's prefix fixes its time. -/
theorem time_det (e e' : PlaneRay) (s s' : ℝ) (hg : e.generated) (hg' : e'.generated)
    (heq : e.prefixTo s = e'.prefixTo s') : s = s' := by
  have htr : e.trace s = e'.trace s' := by
    rw [← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg s), ← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg' s'), heq]
  exact IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _) ((hg s).2.2.2 s le_rfl).2.1.1
    (htr ▸ ((hg' s').2.2.2 s' le_rfl).2.1.1)

/-- The reading of the new strip in the old one is fixed by its limit at the outer edge. -/
theorem phi_unique (I J : AnnularCut) (hI : I.marked) (hJm : 0 < J.modulus) (Φ Φ' : ℂ → ℂ)
    (hc : ContinuousOn Φ J.openStrip) (hc' : ContinuousOn Φ' J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hv' : ∀ w ∈ J.openStrip, Φ' w ∈ I.openStrip ∧ I.logPoint (Φ' w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hm' : Tendsto Φ' (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) : EqOn Φ Φ' J.openStrip := by
  have hS : IsPreconnected J.openStrip :=
    ((convex_Ioo (0 : ℝ) J.modulus).linear_preimage Complex.reLm).isPreconnected
  have hne : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hJm.ne]
    exact ⟨hJm.le, le_rfl⟩
  have hring : ∀ z ∈ I.openStrip, pt (Complex.exp (z - I.modulus)) ∈ pt '' AnnularCut.ring I.modulus := by
    intro z hz
    have h0 : z.re ∈ Ioo 0 I.modulus := hz
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.norm_exp]
      apply Real.exp_lt_exp.2
      simp; linarith [h0.1]
    · rw [Complex.norm_exp, Real.exp_lt_one_iff]
      simp; linarith [h0.2]
  have hg : ∀ w ∈ J.openStrip, ∃ n : ℤ, (Φ w - Φ' w).im / (2 * π) = n ∧ Φ w - Φ' w = n * (2 * π * Complex.I) := by
    intro w hw
    have h := (hv w hw).2.trans (hv' w hw).2.symm
    have h1 := hI.2.2.2.2.1.1.2.2.1.injOn (hring _ (hv w hw).1) (hring _ (hv' w hw).1) h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
    have e : Φ w - Φ' w = n * (2 * π * Complex.I) := by linear_combination hn
    refine ⟨n, ?_, e⟩
    rw [e]
    simp [Real.pi_ne_zero]
  have hgc : ContinuousOn (fun w => (Φ w - Φ' w).im / (2 * π)) J.openStrip :=
    (Complex.continuous_im.comp_continuousOn (hc.sub hc')).div_const _
  have key : ∀ a ∈ J.openStrip, ∀ b ∈ J.openStrip, ¬ (Φ a - Φ' a).im / (2 * π) < (Φ b - Φ' b).im / (2 * π) := by
    intro a ha b hb hlt
    obtain ⟨na, ea, -⟩ := hg a ha
    obtain ⟨nb, eb, -⟩ := hg b hb
    have hn : na < nb := by rw [ea, eb] at hlt; exact_mod_cast hlt
    have h1 : (na : ℝ) + 1 / 2 ∈ Icc ((Φ a - Φ' a).im / (2 * π)) ((Φ b - Φ' b).im / (2 * π)) := by
      rw [ea, eb]
      have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hn
      constructor <;> linarith
    obtain ⟨c, hc1, e⟩ := hS.intermediate_value ha hb hgc h1
    obtain ⟨n, en, -⟩ := hg c hc1
    simp only at e
    rw [en] at e
    have : (2 : ℤ) * n = 2 * na + 1 := by
      have : (2 : ℝ) * n = 2 * na + 1 := by rw [e]; ring
      exact_mod_cast this
    omega
  intro w hw
  obtain ⟨n, en, hn⟩ := hg w hw
  have hlim : Tendsto (fun z => Φ z - Φ' z) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
    simpa using hm.sub hm'
  have hev : (fun z => Φ z - Φ' z) =ᶠ[𝓝[J.openStrip] (J.modulus : ℂ)] fun _ => Φ w - Φ' w := by
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    obtain ⟨m, em, hzm⟩ := hg z hz
    have : m = n := by
      have : (Φ z - Φ' z).im / (2 * π) = (Φ w - Φ' w).im / (2 * π) :=
        le_antisymm (not_lt.1 (key w hw z hz)) (not_lt.1 (key z hz w hw))
      rw [em, en] at this
      exact_mod_cast this
    show Φ z - Φ' z = Φ w - Φ' w
    rw [hzm, hn, this]
  exact sub_eq_zero.1 (tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds).symm

end IGBlueprint.QGrow
end

end
end Part_Grow

section Part_P31_rayAnalytic
section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.PieceRay
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
attribute [-instance] IGBlueprint.curveTopology

def RayAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Set (AnnularCut × Y)), MeasurableSet Q ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ((∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e) ↔ ∃ y, (I, y) ∈ Q)

/-- The radial driver generates a continuous trace. -/
def DrvGen (W : Angle) : Prop := Continuous (radialTip W) ∧ ∀ t : ℝ≥0, diskGenerated W t

/-- The ray read from a driver of the plane, with no gap. -/
noncomputable def rayOf (U : ℝ → ℝ) : PlaneRay := ⟨U, fun _ => 0, exteriorTipM U⟩

/-- Part A: the generating radial drivers are a Borel condition on the driver and one more path. -/
def DriverBorel : Prop :=
  ∃ M : Set (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)), MeasurableSet M ∧
    (∀ (w : C(ℝ≥0, ℝ)) (γ : C(ℝ≥0, ℂ)), (w, γ) ∈ M → DrvGen w) ∧
    ∀ w : C(ℝ≥0, ℝ), DrvGen w → ∃ γ : C(ℝ≥0, ℂ), (w, γ) ∈ M

/-- Part B: a generating radial driver has a chordal trace in every small window. -/
def TracedFromGen : Prop :=
  ∀ (W : Angle) (T : ℝ), Continuous W → 0 < T → T ≤ π / 16 →
    (∀ r ∈ Icc (0 : ℝ) T, |W r.toNNReal - W 0| < π / 8) → DrvGen W → TracedShortWindow W T

/-- Part C: on a cut with its conformal maps, the two clauses with the ray are Borel. -/
def CutBorel : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
    (R : Set ((AnnularCut × C(ℝ, ℝ)) × Z)), MeasurableSet R ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ∀ U : C(ℝ, ℝ), exteriorGenerated U →
        ((I.stub = (rayOf U).prefixTo I.time ∧ I.readsTip (rayOf U)) ↔ ∃ z, ((I, U), z) ∈ R)

/-- The radial driver of the exterior from a rational time. -/
def drvFrom (q : ℚ) (U : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  -(U.comp ⟨fun u : ℝ≥0 => (q : ℝ) + u, continuous_const.add NNReal.continuous_coe⟩)

theorem drvFrom_coe (q : ℚ) (U : C(ℝ, ℝ)) : ⇑(drvFrom q U) = exteriorDriver U q := rfl

theorem continuous_drvFrom (q : ℚ) : Continuous (drvFrom q) :=
  (ContinuousMap.continuous_precomp _).neg

theorem readsTip_congr (I : AnnularCut) {e e' : PlaneRay} (hU : e.U = e'.U) (hη : e.η = e'.η) :
    I.readsTip e ↔ I.readsTip e' := by
  cases e
  cases e'
  subst hU hη
  rfl

theorem prefixTo_congr {e e' : PlaneRay} (hη : e.η = e'.η) (s : ℝ) : e.prefixTo s = e'.prefixTo s := by
  cases e
  cases e'
  subst hη
  rfl

theorem rayAnalytic_of_parts (hA : DriverBorel) (hB : TracedFromGen) (hC : CutBorel) : RayAnalytic := by
  obtain ⟨M, hM, hMgen, hMex⟩ := hA
  obtain ⟨Z, mZ, sZ, R, hR, hRiff⟩ := hC
  refine ⟨C(ℝ, ℝ) × (ℚ → C(ℝ≥0, ℂ)) × Z, inferInstance, inferInstance,
    {p | (∀ q : ℚ, (drvFrom q p.2.1, p.2.2.1 q) ∈ M) ∧ ((p.1, p.2.1), p.2.2.2) ∈ R}, ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_
    · have hq : ∀ q : ℚ, Measurable fun p : AnnularCut × (C(ℝ, ℝ) × (ℚ → C(ℝ≥0, ℂ)) × Z) =>
          (drvFrom q p.2.1, p.2.2.1 q) := fun q =>
        ((continuous_drvFrom q).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply q).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      change MeasurableSet {p : AnnularCut × (C(ℝ, ℝ) × (ℚ → C(ℝ≥0, ℂ)) × Z) |
        ∀ q : ℚ, (drvFrom q p.2.1, p.2.2.1 q) ∈ M}
      rw [setOf_forall]
      exact MeasurableSet.iInter fun q => hq q hM
    · exact (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))) hR)
  · intro I hg hfs hfc hm hext htip hforce hfits
    have key := hRiff I hg hfs hfc hm hext htip hforce hfits
    constructor
    · rintro ⟨e, hgen, hstub, hread⟩
      let U : C(ℝ, ℝ) := ⟨e.U, (N20_0.continuous_of_generated hgen).1⟩
      have hgU : exteriorGenerated U := exteriorGenerated_of_generated hgen
      have hη : e.η = (rayOf U).η := (exteriorTipM_eq_generated hgen).symm
      have hstub' : I.stub = (rayOf U).prefixTo I.time := hstub.trans (prefixTo_congr hη _)
      have hread' : I.readsTip (rayOf U) := (readsTip_congr I (e := e) (e' := rayOf U) rfl hη).1 hread
      obtain ⟨z, hz⟩ := (key U hgU).1 ⟨hstub', hread'⟩
      have hq : ∀ q : ℚ, ∃ γ : C(ℝ≥0, ℂ), (drvFrom q U, γ) ∈ M := fun q =>
        hMex _ (by rw [drvFrom_coe]; exact hgU q)
      choose γ hγ using hq
      exact ⟨(U, γ, z), hγ, hz⟩
    · rintro ⟨⟨U, γ, z⟩, hγ, hz⟩
      have hgU : exteriorGenerated U := by
        refine exteriorGenerated_of_rational_short_windows U.continuous fun q T hT0 hTπ hclose => ?_
        have hgen : DrvGen (exteriorDriver U q) := drvFrom_coe q U ▸ hMgen _ _ (hγ q)
        exact hB _ _ (drvFrom_coe q U ▸ (drvFrom q U).continuous) (by exact_mod_cast hT0) hTπ hclose hgen
      have hray : (rayOf U).generated :=
        generated_of_exteriorGenerated U.continuous hgU fun _ => ⟨le_rfl, by positivity⟩
      have h := (key U hgU).2 ⟨z, hz⟩
      exact ⟨rayOf U, hray, h⟩

end IGBlueprint.PieceRay
end Piece

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.HydroTrack IGBlueprint.Lib.SphereRiemann
open Set Filter Topology Metric
open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.PieceRay

theorem contDrv (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    ContinuousOn (fun r : ℝ => w r.toNNReal) (Icc 0 (t : ℝ)) :=
  (w.continuous.comp continuous_real_toNNReal).continuousOn

/-- Projection along a σ-compact factor of the difference of two open sets is Borel. -/
theorem meas_fst_diff {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace (X × Y)] {A B : Set (X × Y)} (hA : IsOpen A)
    (hB : IsOpen B) : MeasurableSet (Prod.fst '' (A ∩ Bᶜ)) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × Y)
  obtain ⟨F, hFc, -, hFU, -⟩ := hA.exists_iUnion_isClosed
  have heq : Prod.fst '' (A ∩ Bᶜ) =
      ⋃ n : ℕ, ⋃ k : ℕ, Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) := by
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨hpA, hpB⟩, rfl⟩
      rw [← hFU, mem_iUnion] at hpA
      obtain ⟨n, hn⟩ := hpA
      have : p.2 ∈ ⋃ k, compactCovering Y k := by rw [iUnion_compactCovering]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact ⟨n, k, p, ⟨⟨hn, hpB⟩, trivial, hk⟩, rfl⟩
    · rintro ⟨n, k, p, ⟨⟨hn, hpB⟩, -⟩, rfl⟩
      exact ⟨p, ⟨hFU ▸ mem_iUnion.2 ⟨n, hn⟩, hpB⟩, rfl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  haveI : CompactSpace (compactCovering Y k) :=
    isCompact_iff_compactSpace.1 (isCompact_compactCovering Y k)
  have hcl : IsClosed (Prod.map id Subtype.val ⁻¹' (F n ∩ Bᶜ) : Set (X × compactCovering Y k)) :=
    ((hFc n).inter hB.isClosed_compl).preimage (continuous_id.prodMap continuous_subtype_val)
  have himg : Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) =
      Prod.fst '' (Prod.map id Subtype.val ⁻¹' (F n ∩ Bᶜ) : Set (X × compactCovering Y k)) := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp, -, hk⟩, rfl⟩
      exact ⟨(p.1, ⟨p.2, hk⟩), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2.1), ⟨hp, trivial, p.2.2⟩, rfl⟩
  rw [himg]
  exact isClosedMap_fst_of_compactSpace _ hcl

theorem near_of_uniform (w : C(ℝ≥0, ℝ)) (q : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w' : C(ℝ≥0, ℝ) in 𝓝 w, ∀ s ∈ Icc (0 : ℝ) q, |w' s.toNNReal - w s.toNNReal| ≤ ε := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 w))) (Icc 0 q) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with w' hw' s hs
  have := hw' s.toNNReal ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

/-- The growth constant of the flow on the disk of radius `ρ`. -/
noncomputable def flowK (ρ : ℝ) : ℝ := 2 / ((1 - ρ) * (1 - ρ))

theorem gron_mono {K ε x y : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hxy : x ≤ y) :
    gronwallBound 0 K ε x ≤ gronwallBound 0 K ε y := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  simp only [zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hK.le)) 1)
    (div_nonneg hε hK.le)

/-- The inverse radial map depends on the driver uniformly in the time and the point. -/
theorem inv_near (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) {ρ : ℝ} (hρ : ρ < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ w' : C(ℝ≥0, ℝ) in 𝓝 w, ∀ t ≤ T, ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv w' t x - radialInv w t x‖ < η := by
  set L : ℝ := flowK ρ with hL
  have hL0 : 0 ≤ L := div_nonneg zero_le_two (mul_self_nonneg _)
  set K : ℝ := ((Real.toNNReal (1 + L) : ℝ≥0) : ℝ) with hK
  have hK0 : 0 < K := by
    rw [hK, Real.coe_toNNReal _ (by linarith)]; linarith
  have hc : Continuous fun ε : ℝ => gronwallBound 0 K (L * ε) T := by
    have : (fun ε : ℝ => gronwallBound 0 K (L * ε) T) =
        fun ε : ℝ => L * ε / K * (Real.exp (K * T) - 1) := by
      funext ε
      rw [gronwallBound_of_K_ne_0 hK0.ne']
      simp
    rw [this]
    fun_prop
  have h0 : gronwallBound 0 K (L * 0) T = 0 := by
    rw [gronwallBound_of_K_ne_0 hK0.ne']; simp
  have : ∀ᶠ ε : ℝ in 𝓝[>] 0, gronwallBound 0 K (L * ε) T < η :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by rw [h0]; exact hη))
  obtain ⟨ε, hε, hε0⟩ := (this.and self_mem_nhdsWithin).exists
  filter_upwards [near_of_uniform w T (mem_Ioi.1 hε0)] with w' hw' t ht x hx
  have h := N20_1T.radialInv_stable (W₁ := w') (W₂ := w) (T := t) (contDrv w' t) (contDrv w t)
    hρ hx hx (ε := ε) (fun s hs => hw' s ⟨hs.1, hs.2.trans (by exact_mod_cast ht)⟩)
  rw [sub_self, norm_zero] at h
  exact lt_of_le_of_lt (h.trans (gron_mono hK0 (mul_nonneg hL0 (le_of_lt hε0))
    (by exact_mod_cast ht))) hε

theorem inv_step {W : Angle} (hW : Continuous W) (r : ℝ≥0) {ρ : ℝ} (hρ : ρ < 1) {x : ℂ}
    (hx : ‖x‖ ≤ ρ) :
    ‖radialInv W r x - x‖ ≤ ρ * ((1 + ρ) / (1 - ρ)) * r ∧ ‖radialInv W r x‖ ≤ ρ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans hx
  have hxD : x ∈ D := mem_ball_zero_iff.2 (lt_of_le_of_lt hx hρ)
  obtain ⟨⟨u, hu⟩, hmap⟩ := radialInv_spec (RadSew.contW hW r) hxD
  have hur : u r = x := by rw [← radialMap_eq hu, hmap]
  have hsol : SolOn W 0 r u := fun a ha => ⟨hu.2.1 ha, hu.2.2 a ha⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) r := ⟨le_rfl, r.coe_nonneg⟩
  have hr : (r : ℝ) ∈ Icc (0 : ℝ) r := ⟨r.coe_nonneg, le_rfl⟩
  have hn : ∀ a ∈ Icc (0 : ℝ) r, ‖u a‖ ≤ ρ := fun a ha => by
    have := hsol.norm_mono ha hr ha.2
    simp only [hur] at this
    exact this.trans hx
  refine ⟨?_, hu.1 ▸ hn 0 h0⟩
  have hb : ∀ a ∈ Icc (0 : ℝ) r, ‖radField W a (u a)‖ ≤ ρ * ((1 + ρ) / (1 - ρ)) := by
    intro a ha
    set ξ := u a * cis (-W a.toNNReal) with hξ
    have hξn : ‖ξ‖ ≤ ρ := by
      rw [hξ, norm_mul, cis, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hn a ha
    have hq : ‖radQ ξ‖ ≤ (1 + ρ) / (1 - ρ) := by
      rw [radQ, norm_div]
      have h1 : ‖1 + ξ‖ ≤ 1 + ρ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have h2 : 1 - ρ ≤ ‖1 - ξ‖ := by
        have := norm_sub_norm_le (1 : ℂ) ξ
        rw [norm_one] at this
        linarith
      exact div_le_div₀ (by linarith) h1 (by linarith) h2
    rw [radField, norm_mul]
    exact mul_le_mul (hn a ha) hq (norm_nonneg _) hρ0
  have h := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hsol a ha).2) hb h0 hr
  rw [hur, hu.1, sub_zero, Real.norm_of_nonneg r.coe_nonneg] at h
  rwa [norm_sub_rev]

theorem inv_time (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv w t x - radialInv w s x‖ ≤ L * ((t : ℝ) - s) := by
  set K : ℝ := ((Real.toNNReal (1 + flowK ρ) : ℝ≥0) : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hQ : 0 ≤ ρ * ((1 + ρ) / (1 - ρ)) :=
    mul_nonneg hρ0 (div_nonneg (by linarith) (by linarith))
  refine ⟨ρ * ((1 + ρ) / (1 - ρ)) * Real.exp (K * T), mul_nonneg hQ (Real.exp_pos _).le, ?_⟩
  intro s t hst htT x hx
  obtain ⟨r, rfl⟩ : ∃ r, t = s + r := ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
  have hxD : x ∈ D := mem_ball_zero_iff.2 (lt_of_le_of_lt hx hρ)
  obtain ⟨h1, h2⟩ := inv_step (RadSew.continuous_shiftW w.continuous s) r hρ hx
  rw [RadSew.radialInv_add w.continuous hxD]
  set y := radialInv (RadSew.shiftW w s) r x
  have h := N20_1T.radialInv_stable (W₁ := w) (W₂ := w) (T := s) (contDrv w s) (contDrv w s)
    hρ h2 hx (ε := 0) (fun a _ => by simp)
  rw [mul_zero, gronwallBound_ε0] at h
  have hsT : (s : ℝ) ≤ T := by exact_mod_cast le_trans hst htT
  have he : Real.exp (K * s) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsT hK0)
  calc ‖radialInv w s y - radialInv w s x‖ ≤ ‖y - x‖ * Real.exp (K * s) := h
    _ ≤ (ρ * ((1 + ρ) / (1 - ρ)) * r) * Real.exp (K * T) :=
        mul_le_mul h1 he (Real.exp_pos _).le (mul_nonneg hQ r.coe_nonneg)
    _ = ρ * ((1 + ρ) / (1 - ρ)) * Real.exp (K * T) * (((s + r : ℝ≥0) : ℝ) - s) := by
        push_cast; ring

/-- The inverse radial map depends on driver and time jointly, uniformly in the point. -/
theorem inv_near2 (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ p : C(ℝ≥0, ℝ) × ℝ≥0 in 𝓝 (w, t), ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv p.1 p.2 x - radialInv w t x‖ < η := by
  obtain ⟨L, hL, hlip⟩ := inv_time w (t + 1) hρ0 hρ
  have h1 := inv_near w (t + 1) hρ (η := η / 2) (half_pos hη)
  have h2 : ∀ᶠ t' : ℝ≥0 in 𝓝 t, t' ≤ t + 1 ∧ ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv w t' x - radialInv w t x‖ < η / 2 := by
    have hL1 : 0 < L + 1 := by linarith
    refine Metric.eventually_nhds_iff.2 ⟨min 1 (η / 2 / (L + 1)),
      lt_min one_pos (div_pos (half_pos hη) hL1), fun t' ht' => ?_⟩
    rw [NNReal.dist_eq, lt_min_iff] at ht'
    have ht1 : t' ≤ t + 1 := by
      have := (abs_lt.1 ht'.1).2
      exact_mod_cast (show (t' : ℝ) ≤ t + 1 by linarith)
    refine ⟨ht1, fun x hx => ?_⟩
    have hsmall : L * |(t' : ℝ) - t| < η / 2 := by
      have := (lt_div_iff₀ hL1).1 ht'.2
      nlinarith [abs_nonneg ((t' : ℝ) - t)]
    refine lt_of_le_of_lt ?_ hsmall
    rcases le_total t t' with h | h
    · have := hlip t t' h ht1 x hx
      rwa [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
    · have := hlip t' t h le_self_add x hx
      rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
      exact this
  filter_upwards [prod_mem_nhds h1 h2] with ⟨w', t'⟩ ⟨a, b⟩ x hx
  have c := a t' b.1 x hx
  have d := b.2 x hx
  have := norm_sub_le_norm_sub_add_norm_sub (radialInv w' t' x) (radialInv w t' x)
    (radialInv w t x)
  change ‖radialInv w' t' x - radialInv w t x‖ < η
  linarith

theorem cont_inv {x : ℂ} (hx : x ∈ D) :
    Continuous fun p : C(ℝ≥0, ℝ) × ℝ≥0 => radialInv p.1 p.2 x := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, t⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  filter_upwards [inv_near2 w t (norm_nonneg x) (mem_ball_zero_iff.1 hx) hη] with p hp
  rw [dist_eq_norm]
  exact hp x le_rfl

theorem isOpen_dom :
    IsOpen {p : (C(ℝ≥0, ℝ) × ℝ≥0) × ℂ | p.2 ∈ radialDomain p.1.1 p.1.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨w, q⟩, z⟩ (hz : z ∈ radialDomain w q)
  have hbij := RadGen.bijOn_radialInv (contDrv w q)
  have hdom : ∀ (w' : C(ℝ≥0, ℝ)) (q' : ℝ≥0), radialInv w' q' '' D = radialDomain w' q' :=
    fun w' q' => (RadGen.bijOn_radialInv (contDrv w' q')).image_eq
  rw [← hdom w q] at hz
  obtain ⟨x₀, hx₀, rfl⟩ := hz
  have hx₀' : ‖x₀‖ < 1 := mem_ball_zero_iff.1 hx₀
  set r : ℝ := (1 - ‖x₀‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set ρ : ℝ := ‖x₀‖ + r with hρ
  have hρ1 : ρ < 1 := by rw [hρ, hr]; linarith
  have hsub : closedBall x₀ r ⊆ closedBall 0 ρ := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hx
    have := norm_le_norm_add_norm_sub' x x₀
    linarith
  have hsubD : closedBall x₀ r ⊆ D := hsub.trans (closedBall_subset_ball hρ1)
  set f := radialInv w q with hf
  have hfd : DifferentiableOn ℂ f D := radialInv_differentiableOn (contDrv w q)
  have hfinj : InjOn f D := hbij.injOn
  have hsph : sphere x₀ r ⊆ D := sphere_subset_closedBall.trans hsubD
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_sphere x₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr0.le)
    (((hfd.continuousOn.mono hsph).sub continuousOn_const).norm :
      ContinuousOn (fun x => ‖f x - f x₀‖) (sphere x₀ r))
  set ε := ‖f x₁ - f x₀‖ with hεdef
  have hε : 0 < ε := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := hfinj (hsph hx₁) hx₀ h
    rw [this, mem_sphere, dist_self] at hx₁
    exact hr0.ne hx₁
  have hw' := inv_near2 w q (ρ := ρ) (by positivity) hρ1 (η := ε / 8) (by positivity)
  have hz' : ball (f x₀) (ε / 8) ∈ 𝓝 (f x₀) := ball_mem_nhds _ (by positivity)
  filter_upwards [prod_mem_nhds hw' hz'] with ⟨⟨w', q'⟩, z'⟩ ⟨h1, h2⟩
  change z' ∈ radialDomain w' q'
  rw [← hdom w' q']
  set g := radialInv w' q' with hg
  have hgd : DifferentiableOn ℂ g D := radialInv_differentiableOn (contDrv w' q')
  have hnear : ∀ x ∈ closedBall x₀ r, ‖g x - f x‖ < ε / 8 := fun x hx =>
    h1 x (mem_closedBall_zero_iff.1 (hsub hx))
  have hdc : DiffContOnCl ℂ g (ball x₀ r) := by
    refine DifferentiableOn.diffContOnCl (hgd.mono ?_)
    rw [closure_ball x₀ hr0.ne']
    exact hsubD
  have hbd : ∀ x ∈ sphere x₀ r, 3 * ε / 4 ≤ ‖g x - g x₀‖ := by
    intro x hx
    have a := hnear x (sphere_subset_closedBall hx)
    have b := hnear x₀ (mem_closedBall_self hr0.le)
    have c : ε ≤ ‖f x - f x₀‖ := hmin hx
    have : f x - f x₀ = (g x - g x₀) - (g x - f x) + (g x₀ - f x₀) := by ring
    have d : ‖f x - f x₀‖ ≤ ‖g x - g x₀‖ + ‖g x - f x‖ + ‖g x₀ - f x₀‖ := by
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  have hne : ∃ᶠ x in 𝓝 x₀, g x ≠ g x₀ := by
    have hinj := (RadGen.bijOn_radialInv (contDrv w' q')).injOn
    have : ∀ᶠ x in 𝓝[≠] x₀, g x ≠ g x₀ := by
      filter_upwards [nhdsWithin_le_nhds (RadGen.isOpen_D.mem_nhds hx₀), self_mem_nhdsWithin]
        with x hx hxne h
      exact hxne (hinj hx hx₀ h)
    exact this.frequently.filter_mono nhdsWithin_le_nhds
  have hcover := hdc.ball_subset_image_closedBall hr0 hbd hne
  refine image_mono hsubD (hcover ?_)
  rw [mem_ball, dist_eq_norm]
  have b := hnear x₀ (mem_closedBall_self hr0.le)
  have c : ‖z' - f x₀‖ < ε / 8 := by rwa [mem_ball, dist_eq_norm] at h2
  have : z' - g x₀ = (z' - f x₀) - (g x₀ - f x₀) := by ring
  have d : ‖z' - g x₀‖ ≤ ‖z' - f x₀‖ + ‖g x₀ - f x₀‖ := this ▸ norm_sub_le _ _
  linarith

theorem isOpen_comp :
    IsOpen {p : (C(ℝ≥0, ℂ) × ℝ≥0) × ℂ |
      p.2 ∈ connectedComponentIn (D \ p.1.1 '' Icc 0 p.1.2) 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨γ, q⟩, z⟩ (hz : z ∈ connectedComponentIn (D \ γ '' Icc 0 q) 0)
  have hTc : IsClosed (γ '' Icc 0 q) := (isCompact_Icc.image γ.continuous).isClosed
  set V := connectedComponentIn (D \ γ '' Icc 0 q) 0 with hV
  have hVo : IsOpen V := (RadGen.isOpen_D.sdiff hTc).connectedComponentIn
  have h0 : (0 : ℂ) ∈ D \ γ '' Icc 0 q := connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩
  have h0V : (0 : ℂ) ∈ V := mem_connectedComponentIn h0
  have hVc : IsConnected V := ⟨⟨0, h0V⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hVo z hz
  have hj := (hVo.isConnected_iff_isPathConnected.1 hVc).joinedIn 0 h0V z hz
  set K := range hj.somePath ∪ closedBall z (r / 2) with hK
  have hKc : IsCompact K :=
    (isCompact_range hj.somePath.continuous).union (isCompact_closedBall _ _)
  have hKV : K ⊆ V := by
    refine union_subset (range_subset_iff.2 hj.somePath_mem) ?_
    exact (closedBall_subset_ball (by linarith)).trans hrV
  have hKpre : IsPreconnected K := by
    refine IsPreconnected.union z ?_ (mem_closedBall_self (by positivity))
      (isPreconnected_range hj.somePath.continuous) (convex_closedBall _ _).isPreconnected
    exact ⟨1, hj.somePath.target⟩
  have h0K : (0 : ℂ) ∈ K := Or.inl ⟨0, hj.somePath.source⟩
  have hdisj : Disjoint K (γ '' Icc 0 q) :=
    disjoint_left.2 fun x hx hx' => (connectedComponentIn_subset _ _ (hKV hx)).2 hx'
  obtain ⟨δ, hδ, hsep⟩ := hdisj.exists_thickenings hKc hTc
  have hγ : ∀ᶠ γ' : C(ℝ≥0, ℂ) in 𝓝 γ, ∀ s ∈ Icc 0 (q + 1), dist (γ s) (γ' s) < δ / 2 := by
    have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      (tendsto_id (x := 𝓝 γ))) (Icc 0 (q + 1)) isCompact_Icc
    exact Metric.tendstoUniformlyOn_iff.1 h (δ / 2) (half_pos hδ)
  obtain ⟨τ, hτ, hτγ⟩ := Metric.continuousAt_iff.1 (γ.continuous.continuousAt (x := q))
    (δ / 2) (half_pos hδ)
  have hq' : ball q (min τ 1) ∈ 𝓝 q := ball_mem_nhds _ (lt_min hτ one_pos)
  have hz' : ball z (r / 2) ∈ 𝓝 z := ball_mem_nhds _ (by positivity)
  filter_upwards [prod_mem_nhds (prod_mem_nhds hγ hq') hz'] with ⟨⟨γ', q'⟩, z'⟩ ⟨⟨h1, h3⟩, h2⟩
  change z' ∈ connectedComponentIn (D \ γ' '' Icc 0 q') 0
  rw [mem_ball, lt_min_iff] at h3
  have hq1 : q' ≤ q + 1 := by
    have := h3.2
    rw [NNReal.dist_eq] at this
    have := (abs_lt.1 this).2
    exact_mod_cast (show (q' : ℝ) ≤ q + 1 by linarith)
  have hKsub : K ⊆ D \ γ' '' Icc 0 q' := by
    intro x hx
    refine ⟨(connectedComponentIn_subset _ _ (hKV hx)).1, ?_⟩
    rintro ⟨s, hs, rfl⟩
    refine disjoint_left.1 hsep (self_subset_thickening hδ K hx) ?_
    have hs1 := h1 s ⟨hs.1, hs.2.trans hq1⟩
    rcases le_total s q with hsq | hsq
    · exact mem_thickening_iff.2 ⟨γ s, mem_image_of_mem _ ⟨hs.1, hsq⟩,
        by rw [dist_comm]; linarith⟩
    · have hsτ : dist s q < τ := by
        refine lt_of_le_of_lt ?_ h3.1
        rw [NNReal.dist_eq, NNReal.dist_eq,
          abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsq))]
        exact le_trans (sub_le_sub_right (NNReal.coe_le_coe.2 hs.2) _) (le_abs_self _)
      have hs2 := hτγ hsτ
      refine mem_thickening_iff.2 ⟨γ q, mem_image_of_mem _ ⟨bot_le, le_rfl⟩, ?_⟩
      have := dist_triangle (γ' s) (γ s) (γ q)
      rw [dist_comm (γ' s) (γ s)] at this
      linarith
  exact hKpre.subset_connectedComponentIn h0K hKsub (Or.inr (ball_subset_closedBall h2))

theorem exists_later (t : ℝ≥0) {P : ℝ≥0 → Prop} (h : ∀ᶠ s in 𝓝 t, P s) :
    ∃ q : ℚ, t < Real.toNNReal q ∧ P (Real.toNNReal q) := by
  have hc : Tendsto Real.toNNReal (𝓝 (t : ℝ)) (𝓝 t) := by
    have := continuous_real_toNNReal.tendsto (t : ℝ)
    rwa [Real.toNNReal_coe] at this
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 (hc.eventually h)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) < t + δ by linarith)
  refine ⟨q, Real.lt_toNNReal_iff_coe_lt.2 h1, hP ?_⟩
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith

theorem dom_eq (w : C(ℝ≥0, ℝ)) (γ : C(ℝ≥0, ℂ))
    (h : ∀ q : ℚ, ∀ z : ℂ, z ∈ radialDomain w (Real.toNNReal q) ↔
      z ∈ connectedComponentIn (D \ γ '' Icc 0 (Real.toNNReal q)) 0) (t : ℝ≥0) :
    radialDomain w t = connectedComponentIn (D \ γ '' Icc 0 t) 0 := by
  ext z
  constructor
  · intro hz
    have hc : Continuous fun s : ℝ≥0 => (((w, s), z) : (C(ℝ≥0, ℝ) × ℝ≥0) × ℂ) := by fun_prop
    obtain ⟨q, hq, hzq⟩ := exists_later t (P := fun s => z ∈ radialDomain w s)
      ((isOpen_dom.preimage hc).mem_nhds hz)
    exact connectedComponentIn_mono 0 (sdiff_subset_sdiff_right
      (image_mono (Icc_subset_Icc_right hq.le))) ((h q z).1 hzq)
  · intro hz
    have hc : Continuous fun s : ℝ≥0 => (((γ, s), z) : (C(ℝ≥0, ℂ) × ℝ≥0) × ℂ) := by fun_prop
    obtain ⟨q, hq, hzq⟩ := exists_later t
      (P := fun s => z ∈ connectedComponentIn (D \ γ '' Icc 0 s) 0)
      ((isOpen_comp.preimage hc).mem_nhds hz)
    have h2 := (h q z).2 hzq
    rw [← add_tsub_cancel_of_le hq.le] at h2
    exact (RadSew.mem_radialDomain_add_iff.1 h2).1

theorem drvGen_of (w : C(ℝ≥0, ℝ)) (γ : C(ℝ≥0, ℂ))
    (hU : ∀ t : ℝ≥0, radialDomain w t = connectedComponentIn (D \ γ '' Icc 0 t) 0)
    (hcl : ∀ t : ℝ≥0, ∀ n m : ℕ, ∃ x ∈ D, ‖x - cis (w t)‖ < 1 / (n + 1) ∧
      ‖radialInv w t x - γ t‖ < 1 / (m + 1)) : DrvGen w := by
  have hcis : ∀ a : ℝ, cis a ∈ sphere (0 : ℂ) 1 := fun a => by
    rw [mem_sphere_zero_iff_norm, cis, Complex.norm_exp_ofReal_mul_I]
  have h0 : γ 0 = cis (w 0) := by
    have hid : ∀ x ∈ D, radialInv w 0 x = x := fun x hx => by
      obtain ⟨⟨u, hu⟩, hmap⟩ := radialInv_spec (contDrv w 0) hx
      have h := radialMap_eq hu
      rw [hmap, NNReal.coe_zero, hu.1] at h
      exact h.symm
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨x, hx, h1, h2⟩ := hcl 0 n n
    rw [hid x hx] at h2
    rw [zero_add, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (γ 0) x (cis (w 0))
    rw [norm_sub_rev (γ 0) x] at this
    linarith
  have htip : ∀ t : ℝ≥0, ContinuousOn (radialInv w t) (closure D) ∧ radialTip w t = γ t := by
    intro t
    have h0mem : (0 : ℂ) ∈ D \ γ '' Icc 0 t := connectedComponentIn_nonempty_iff.1
      ⟨0, hU t ▸ RadGen.zero_mem_radialDomain (contDrv w t)⟩
    have hR : radialDomain w t = connectedComponentIn (γ '' Icc 0 t ∪ sphere 0 1)ᶜ 0 := by
      rw [hU t]; exact connectedComponentIn_ball h0mem
    have h0C : (0 : ℂ) ∉ γ '' Icc 0 t ∪ sphere 0 1 := by
      rintro (h | h)
      · exact h0mem.2 h
      · simp at h
    have hTc := isCompact_track γ.continuous t
    have hCc : IsCompact (γ '' Icc 0 t ∪ sphere 0 1) := hTc.union (isCompact_sphere _ _)
    have hCconn : IsConnected (γ '' Icc 0 t ∪ sphere 0 1) := by
      refine IsConnected.union ⟨γ 0, mem_image_of_mem _ ⟨le_rfl, bot_le⟩, h0 ▸ hcis _⟩
        (isConnected_track γ.continuous t) (isConnected_sphere ?_ 0 zero_le_one)
      rw [Complex.rank_real_complex]
      exact_mod_cast one_lt_two
    have hlc : LocConn (γ '' Icc 0 t ∪ sphere (0 : ℂ) 1) :=
      locConn_union hTc.isClosed isClosed_sphere (locConn_track γ.continuous t)
        (@locConn_of_locallyConnectedSpace _ _ _ InteractingSLE.locallyConnectedSpace_sphere_one)
    obtain ⟨-, -, hfr⟩ := isLocallyConnected_frontier_of_peano hCc hCconn
      (locallyConnectedSpace_of_locConn hlc) h0C
    have hfr' : LocallyConnectedSpace (frontier (radialDomain w t)) := by rw [hR]; exact hfr
    have hbd : Bornology.IsBounded (radialDomain w t) := by
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
      rw [hU t]
      exact fun y hy => (connectedComponentIn_subset _ _ hy).1
    have hconf : SupercriticalConformalCovariance.IsConformalBijection (radialInv w t)
        (ball 0 1) (radialDomain w t) :=
      ⟨radialInv_differentiableOn (contDrv w t), RadGen.bijOn_radialInv (contDrv w t)⟩
    obtain ⟨heq, hcont, -⟩ := InteractingSLE.Sec6.continuousOn_extendFrom_ball
      (RadGen.isOpen_radialDomain (contDrv w t)) hbd hfr' hconf
    set F := extendFrom (ball (0 : ℂ) 1) (radialInv w t) with hF
    have hEq : EqOn (radialInv w t) F (closedBall 0 1) := by
      intro v hv
      by_cases hvD : v ∈ D
      · exact (heq hvD).symm
      have : NeBot (𝓝[D] v) := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hv
      have hlim : Tendsto F (𝓝[D] v) (𝓝 (F v)) :=
        (hcont v hv).tendsto.mono_left (nhdsWithin_mono v ball_subset_closedBall)
      set g := fun y => Classical.epsilon fun z => z ∈ radialDomain w t ∧ radialMap w t z = y
        with hg
      have hval : radialInv w t v = limUnder (𝓝[D] v) g := by
        unfold radialInv; dsimp only; rw [if_neg hvD]
      rw [hval]
      refine Tendsto.limUnder_eq (hlim.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [heq hy]
      unfold radialInv; dsimp only; rw [if_pos hy]
    have hc : ContinuousOn (radialInv w t) (closure D) := by
      rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hcont.congr hEq
    refine ⟨hc, ?_⟩
    change radialInv w t (cis (w t)) = γ t
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    rw [zero_add]
    have hv : cis (w t) ∈ closure D := RadSew.mem_closure_D_cis _
    obtain ⟨δ, hδ, hcd⟩ := Metric.continuousWithinAt_iff.1 (hc _ hv) (ε / 2) (half_pos hε)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨x, hx, h1, h2⟩ := hcl t n m
    have h3 := hcd (subset_closure hx) (by rw [dist_eq_norm]; exact h1.trans hn)
    rw [dist_comm] at h3
    have h4 : dist (radialInv w t x) (γ t) < ε / 2 := by rw [dist_eq_norm]; exact h2.trans hm
    have := dist_triangle (radialInv w t (cis (w t))) (radialInv w t x) (γ t)
    linarith
  have hT : radialTip w = γ := funext fun t => (htip t).2
  refine ⟨hT ▸ γ.continuous, fun t => ?_⟩
  refine ⟨(htip t).1, radialInv_differentiableOn (contDrv w t),
    RadGen.bijOn_radialInv (contDrv w t), RadGen.invOn_radial (contDrv w t),
    RadGen.deriv_radialMap_zero (contDrv w t), ?_⟩
  rw [hT]
  exact hU t

attribute [local irreducible] radialInv radialDomain in
theorem driverBorel : DriverBorel := by
  set A : ℚ → Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ) :=
    fun q => {p | p.2 ∈ radialDomain p.1.1 (Real.toNNReal q)} with hA
  set B : ℚ → Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ) :=
    fun q => {p | p.2 ∈ connectedComponentIn (D \ p.1.2 '' Icc 0 (Real.toNNReal q)) 0} with hB
  set E : ℕ → ℕ → Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0) := fun n m =>
    {r | ∃ x ∈ D, ‖x - cis (r.1.1 r.2)‖ < 1 / (n + 1) ∧
      ‖radialInv r.1.1 r.2 x - r.1.2 r.2‖ < 1 / (m + 1)} with hE
  have hAo : ∀ q, IsOpen (A q) := fun q => by
    have hc : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ =>
        (((p.1.1, Real.toNNReal q), p.2) : (C(ℝ≥0, ℝ) × ℝ≥0) × ℂ) := by fun_prop
    exact isOpen_dom.preimage hc
  have hBo : ∀ q, IsOpen (B q) := fun q => by
    have hc : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ =>
        (((p.1.2, Real.toNNReal q), p.2) : (C(ℝ≥0, ℂ) × ℝ≥0) × ℂ) := by fun_prop
    exact isOpen_comp.preimage hc
  have hEo : ∀ n m, IsOpen (E n m) := fun n m => by
    have heq : E n m = ⋃ x ∈ D, ({r | ‖x - cis (r.1.1 r.2)‖ < 1 / (n + 1)} ∩
        {r | ‖radialInv r.1.1 r.2 x - r.1.2 r.2‖ < 1 / (m + 1)}) := by
      ext r
      simp only [hE, mem_setOf_eq, mem_iUnion, mem_inter_iff, exists_prop]
    rw [heq]
    refine isOpen_biUnion fun x hx => IsOpen.inter ?_ ?_
    · have hw : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 => r.1.1 r.2 :=
        (continuous_fst.comp continuous_fst).eval continuous_snd
      have hc : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 => cis (r.1.1 r.2) := by
        unfold cis; fun_prop
      exact isOpen_lt (continuous_const.sub hc).norm continuous_const
    · have hw : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 => r.1.2 r.2 :=
        (continuous_snd.comp continuous_fst).eval continuous_snd
      have hg : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 =>
          ((r.1.1, r.2) : C(ℝ≥0, ℝ) × ℝ≥0) :=
        (continuous_fst.comp continuous_fst).prodMk continuous_snd
      have hc := (cont_inv hx).comp hg
      exact isOpen_lt (hc.sub hw).norm continuous_const
  refine ⟨{p | (∀ q : ℚ, ∀ z, (p, z) ∈ A q ↔ (p, z) ∈ B q) ∧ ∀ t n m, (p, t) ∈ E n m},
    ?_, ?_, ?_⟩
  · have heq : {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ) |
          (∀ q : ℚ, ∀ z, (p, z) ∈ A q ↔ (p, z) ∈ B q) ∧ ∀ t n m, (p, t) ∈ E n m} =
        (⋂ q : ℚ, (Prod.fst '' (A q ∩ (B q)ᶜ))ᶜ ∩ (Prod.fst '' (B q ∩ (A q)ᶜ))ᶜ) ∩
          ⋂ n : ℕ, ⋂ m : ℕ, (Prod.fst '' (univ ∩ (E n m)ᶜ))ᶜ := by
      ext p
      simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_image,
        univ_inter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun q => ⟨?_, ?_⟩, fun n m => ?_⟩
        · rintro ⟨⟨p', z⟩, ⟨ha, hb⟩, rfl⟩
          exact hb ((h1 q z).1 ha)
        · rintro ⟨⟨p', z⟩, ⟨hb, ha⟩, rfl⟩
          exact ha ((h1 q z).2 hb)
        · rintro ⟨⟨p', t⟩, ht, rfl⟩
          exact ht (h2 t n m)
      · rintro ⟨h1, h2⟩
        refine ⟨fun q z => ⟨fun ha => ?_, fun hb => ?_⟩, fun t n m => ?_⟩
        · by_contra hb
          exact (h1 q).1 ⟨(p, z), ⟨ha, hb⟩, rfl⟩
        · by_contra ha
          exact (h1 q).2 ⟨(p, z), ⟨hb, ha⟩, rfl⟩
        · by_contra ht
          exact h2 n m ⟨(p, t), ht, rfl⟩
    rw [heq]
    refine MeasurableSet.inter (MeasurableSet.iInter fun q => MeasurableSet.inter ?_ ?_)
      (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => ?_)
    · exact (meas_fst_diff (hAo q) (hBo q)).compl
    · exact (meas_fst_diff (hBo q) (hAo q)).compl
    · exact (meas_fst_diff isOpen_univ (hEo n m)).compl
  · intro w γ h
    exact drvGen_of w γ (dom_eq w γ fun q z => h.1 q z) h.2
  · intro w hw
    let γ : C(ℝ≥0, ℂ) := ⟨radialTip w, hw.1⟩
    have hdom : ∀ t : ℝ≥0, radialDomain w t = connectedComponentIn (D \ γ '' Icc 0 t) 0 :=
      fun t => (hw.2 t).2.2.2.2.2
    refine ⟨γ, fun q z => ?_, fun t n m => ?_⟩
    · change z ∈ radialDomain w (Real.toNNReal q) ↔
        z ∈ connectedComponentIn (D \ γ '' Icc 0 (Real.toNNReal q)) 0
      rw [hdom]
    · have hc : ContinuousOn (radialInv w t) (closure D) := (hw.2 t).1
      have hv : cis (w t) ∈ closure D := RadSew.mem_closure_D_cis _
      have hm : (0 : ℝ) < 1 / (m + 1) := by positivity
      have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
      obtain ⟨δ, hδ, hcd⟩ := Metric.continuousWithinAt_iff.1 (hc _ hv) _ hm
      obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 hv _ (lt_min hδ hn)
      rw [dist_comm, lt_min_iff] at hd
      refine ⟨x, hx, ?_, ?_⟩
      · rw [← dist_eq_norm]; exact hd.2
      · have := hcd (subset_closure hx) hd.1
        rwa [dist_eq_norm] at this

end IGBlueprint.PieceRay

end Piece

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.RadSew IGBlueprint.Lib.N20_0
open Set Filter Topology Metric
open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.PieceRay

theorem norm_mobInv_sub_pole {A C : ℝ} (hA : 0 < A) {p z : ℂ} (hp : ‖p‖ = 1) (hz : 0 < z.im)
    {B : ℝ} (hB : ‖z‖ ≤ B) : 2 / ((B + |C|) / A + 1) ≤ ‖mobInv A C p z - p‖ := by
  set q : ℂ := (z - C) / A with hq
  have hne : q + Complex.I ≠ 0 := q_add_I_ne hA hz
  have he : mobInv A C p z - p = p * (-(2 * Complex.I) / (q + Complex.I)) := by
    have : (q - Complex.I) / (q + Complex.I) - 1 = -(2 * Complex.I) / (q + Complex.I) := by
      field_simp
      ring
    rw [mobInv, ← hq, ← this]
    ring
  have hn : ‖mobInv A C p z - p‖ = 2 / ‖q + Complex.I‖ := by
    rw [he, norm_mul, hp, one_mul, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_two]
  rw [hn]
  refine div_le_div_of_nonneg_left zero_le_two (norm_pos_iff.2 hne) ?_
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_I]
  refine add_le_add ?_ le_rfl
  rw [hq, norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le]
  refine div_le_div_of_nonneg_right ?_ hA.le
  refine (norm_sub_le _ _).trans (add_le_add hB ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem tracedFromGen : TracedFromGen := by
  intro W T hW hT hTπ hcl hg
  have hT0 : 0 ≤ T := hT.le
  have hW' : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 T) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hT0 hW' hk (W 0 - π)
  have hθb : ∀ r ∈ Icc (0 : ℝ) T, |θ r - (W 0 - π)| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) T, 1 / 2 ≤ Real.sin ((W r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := abs_lt.1 (hcl r hr)
    have h2 := abs_le.1 (hθb r hr)
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
  have hpole := pole_of_clamp (W := W) hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) T, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W r.toNNReal) / 2 = -((W r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  obtain ⟨A, C, u, hw, hA0, hC0⟩ :=
    exists_window hT0 hW' hpole hsep (A₀ := 1) one_pos (-(zc θ W 0))
  have hc0 : chordDriver A C θ W u T 0 = 0 := by
    rw [hw.chordDriver_zero, wch, hA0, hC0]; ring
  have hz : shiftW W 0 = W := funext fun r => by simp [shiftW]
  unfold TracedShortWindow
  rw [hz]
  refine ⟨θ, A, C, u, hw, hc0, ?_⟩
  have hUc : Continuous (chordDriver A C θ W u T) := hw.continuous_chordDriver
  have hA : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT0⟩
  have hm : StrictMonoOn u (Icc 0 T) := hw.strictMonoOn_u
  have huc := hw.continuousOn_u
  have hu0 := hw.u_zero
  set p : ℂ := cis (θ 0) with hp
  have hpn : ‖p‖ = 1 := by rw [hp, cis, Complex.norm_exp_ofReal_mul_I]
  have hp0 : p ≠ 0 := by
    intro h; rw [h, norm_zero] at hpn; exact zero_ne_one hpn
  set M0 : ℂ → ℂ := mob (A 0) (C 0) p with hM0
  set M : ℂ → ℂ := mobInv (A 0) (C 0) p with hM
  set τ : ℝ → ℝ := invClock u T with hτ
  have hcont : ∀ t : ℝ≥0, ContinuousOn (radialInv W t) (closure D) := fun t => (hg.2 t).1
  have htipD : ∀ t : ℝ≥0, radialTip W t ∈ closure D := by
    intro t
    have h := ((hcont t) _ (mem_closure_D_cis (W t))).mono subset_closure
    have hmaps : MapsTo (radialInv W t) D D := fun w hw' => radialInv_mem_D hW hw'
    exact h.mem_closure (mem_closure_D_cis (W t)) hmaps
  have hne : ∀ t : ℝ≥0, (t : ℝ) ≤ T → radialTip W t ≠ p := by
    intro t ht heq
    have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
    set v := cis (W t) with hv
    have hvD : v ∈ closure D := mem_closure_D_cis _
    have hval : Tendsto (radialInv W t) (𝓝[D] v) (𝓝 p) := by
      rw [← heq]; exact ((hcont t) v hvD).mono subset_closure
    set G : ℂ → ℂ := mob (A t) (C t - wch A C θ W t) (cis (θ t)) with hG
    have hsept : Real.sin ((θ t - W (t : ℝ).toNNReal) / 2) ≠ 0 := hw.sep t htm
    have hGv : G v = 0 := by
      have hc := cay_cis hsept
      simp only [Real.toNNReal_coe] at hc
      simp only [G, mob_eq, v, hc, wch, zc, Real.toNNReal_coe]
      push_cast; ring
    have hpv : cis (θ t) - v ≠ 0 := by
      have := cis_sub_ne hsept
      simpa only [Real.toNNReal_coe] using this
    have hGc : ContinuousAt G v := continuousAt_mob _ _ hpv
    have hsmall : ∀ᶠ w in 𝓝[D] v, ‖G w‖ ≤ 1 := by
      have h := hGc.norm.tendsto
      rw [hGv, norm_zero] at h
      exact nhdsWithin_le_nhds (h.eventually (eventually_le_nhds one_pos))
    obtain ⟨K, hK⟩ := exists_norm_fwdMapInv_sub_le hUc hc0 (t := u t) (hw.u_mem htm).1
    have : NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.1 hvD
    have hev : ∀ᶠ w in 𝓝[D] v, 2 / ((1 + K + |C 0|) / A 0 + 1) ≤ dist (radialInv W t w) p := by
      filter_upwards [hsmall, self_mem_nhdsWithin] with w hsw hwD
      have hGH : G w ∈ QuantumZipper.H := im_mob_pos (hw.A_pos t htm) (norm_cis _)
        (by simpa [D, Metric.mem_ball, dist_zero_right] using hwD)
      have hFH := QuantumZipper.RS.fwdMapInv_mem_H hUc hc0 (hw.u_mem htm).1 hGH
      rw [hw.radialInv_eq hc0 ht hwD, dist_eq_norm]
      refine norm_mobInv_sub_pole hA hpn hFH ?_
      have h1 := hK (G w) hGH
      have h2 := norm_le_norm_add_norm_sub' (QuantumZipper.fwdMapInv (chordDriver A C θ W u T) (u t) (G w))
        (G w)
      linarith
    have hK0 : 0 ≤ K := by
      have h1 := hK Complex.I (show (0 : ℝ) < Complex.I.im by simp)
      exact (norm_nonneg _).trans h1
    have hδ : (0 : ℝ) < 2 / ((1 + K + |C 0|) / A 0 + 1) := by
      have : 0 ≤ (1 + K + |C 0|) / A 0 :=
        div_nonneg (by linarith [abs_nonneg (C 0)]) hA.le
      exact div_pos two_pos (by linarith)
    have hlim := hval.dist (tendsto_const_nhds (x := p))
    rw [dist_self] at hlim
    exact absurd (ge_of_tendsto hlim hev) (not_le.2 hδ)
  have hτ0 : τ 0 = 0 := by
    have h := invClock_clock hT0 huc hm hu0 (s := 0) ⟨le_rfl, hT0⟩
    rwa [hu0] at h
  have hτc : Continuous τ := continuous_invClock hT0 huc hm hu0
  have hτm : Monotone τ := (strictMono_invClock hT0 huc hm hu0).monotone
  have hτs : ∀ s ∈ Icc 0 (u T), τ s ∈ Icc 0 T ∧ u (τ s) = s := fun s hs =>
    invClock_spec hT0 huc hu0 hs
  have hτn : ∀ s ∈ Icc 0 (u T), ((τ s).toNNReal : ℝ) = τ s := fun s hs =>
    Real.coe_toNNReal _ (hτs s hs).1.1
  set η : ℝ → ℂ := fun s => M0 (radialTip W (τ s).toNNReal) with hη
  have hηc : ContinuousOn η (Icc 0 (u T)) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Continuous fun s => radialTip W (τ s).toNNReal :=
      hg.1.comp (continuous_real_toNNReal.comp hτc)
    refine (continuousAt_mob _ _ ?_).comp h1.continuousAt
    refine sub_ne_zero.2 (Ne.symm (hne _ ?_))
    rw [hτn s hs]; exact (hτs s hs).1.2
  refine ⟨η, ?_, hηc.mono Ico_subset_Icc_self, fun s hs0 hsT => ?_⟩
  · have h0 : (τ 0).toNNReal = 0 := by rw [hτ0, Real.toNNReal_zero]
    have hs0 : Real.sin ((θ 0 - W (0 : ℝ).toNNReal) / 2) ≠ 0 := hsep 0 ⟨le_rfl, hT0⟩
    have hc := cay_cis hs0
    rw [Real.toNNReal_zero] at hc
    change M0 (radialTip W (τ 0).toNNReal) = 0
    rw [h0, N20_2.radialTip_time_zero (hg.2 0), hM0, mob_eq, hp, hc, hA0, hC0, zc,
      Real.toNNReal_zero]
    push_cast; ring
  have hsm : s ∈ Icc 0 (u T) := ⟨hs0, hsT.le⟩
  obtain ⟨hτsm, huτ⟩ := hτs s hsm
  set t : ℝ≥0 := (τ s).toNNReal with ht
  have htc : (t : ℝ) = τ s := hτn s hsm
  have htT : (t : ℝ) ≤ T := htc ▸ hτsm.2
  have hut : u t = s := by rw [htc, huτ]
  set K : Set ℂ := η '' Icc 0 s with hK
  have hsub : Icc 0 s ⊆ Icc 0 (u T) := Icc_subset_Icc_right hsT.le
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (hηc.mono hsub)
  have htipK : ∀ a : ℝ≥0, a ≤ t → M0 (radialTip W a) ∈ K := by
    intro a ha
    have haT : (a : ℝ) ∈ Icc 0 T := ⟨a.coe_nonneg, (NNReal.coe_le_coe.2 ha).trans htT⟩
    refine ⟨u a, ⟨?_, ?_⟩, ?_⟩
    · have := hm.monotoneOn (left_mem_Icc.2 hT0) haT a.coe_nonneg
      rwa [hu0] at this
    · rw [← hut]
      exact hm.monotoneOn haT ⟨t.coe_nonneg, htT⟩ (NNReal.coe_le_coe.2 ha)
    · change M0 (radialTip W (τ (u a)).toNNReal) = _
      rw [hτ, invClock_clock hT0 huc hm hu0 haT, Real.toNNReal_coe]
  have hKtip : ∀ w ∈ K, ∃ a : ℝ≥0, a ≤ t ∧ M0 (radialTip W a) = w := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨(τ r).toNNReal, ?_, rfl⟩
    exact Real.toNNReal_le_toNNReal (hτm hr.2)
  have hMM0 : ∀ x : ℂ, p - x ≠ 0 → M (M0 x) = x := fun x hx =>
    mobInv_mob hA.ne' hp0 hx
  have hDp : ∀ x ∈ D, p - x ≠ 0 := fun x hx => hw.mem_D_ne hx _
  have hM0H : ∀ x ∈ D, M0 x ∈ QuantumZipper.H := fun x hx => hw.im_mob0_pos hx
  have hMD : ∀ w ∈ QuantumZipper.H, M w ∈ D := by
    intro w hw'
    have := norm_mobInv_lt (C := C 0) hA hpn hw'
    simpa [hM, D, Metric.mem_ball, dist_zero_right] using this
  have hM0M : ∀ w ∈ QuantumZipper.H, M0 (M w) = w := by
    intro w hw'
    exact mob_mobInv hA.ne' hp0 (q_add_I_ne hA hw')
  have htpne : ∀ a : ℝ≥0, a ≤ t → p - radialTip W a ≠ 0 := fun a ha =>
    sub_ne_zero.2 (Ne.symm (hne a ((NNReal.coe_le_coe.2 ha).trans htT)))
  set S : Set ℂ := D \ radialTip W '' Icc 0 t with hS
  have hfS : M0 '' S = QuantumZipper.H \ K := by
    ext w
    constructor
    · rintro ⟨x, ⟨hxD, hxt⟩, rfl⟩
      refine ⟨hM0H x hxD, fun hk => hxt ?_⟩
      obtain ⟨a, ha, he⟩ := hKtip _ hk
      refine ⟨a, ⟨bot_le, ha⟩, ?_⟩
      rw [← hMM0 _ (htpne a ha), he, hMM0 x (hDp x hxD)]
    · rintro ⟨hwH, hwK⟩
      refine ⟨M w, ⟨hMD w hwH, ?_⟩, hM0M w hwH⟩
      rintro ⟨a, ha, he⟩
      refine hwK ?_
      rw [← hM0M w hwH, ← he]
      exact htipK a ha.2
  have hdom : radialDomain W t = connectedComponentIn S 0 := (hg.2 t).2.2.2.2.2
  have h0S : (0 : ℂ) ∈ S := connectedComponentIn_nonempty_iff.1
    ⟨0, hdom ▸ RadGen.zero_mem_radialDomain (RadSew.contW hW t)⟩
  have hcomp : M0 '' radialDomain W t = connectedComponentIn (QuantumZipper.H \ K) (M0 0) := by
    have h := component_image (f := M0) (g := M) (S := S) (a := 0) h0S
      (fun x hx => (continuousAt_mob _ _ (hDp x hx.1)).continuousWithinAt)
      (by rw [hfS]; exact (continuousOn_mobInv hA p).mono fun w hw' =>
        QuantumZipper.H_subset_Hbar hw'.1)
      (fun x hx => hMM0 x (hDp x hx.1))
    rw [hdom, h, hfS, image_image]
    conv_rhs => rw [← image_id (connectedComponentIn (QuantumZipper.H \ K) (M0 0))]
    exact image_congr fun w hw' => hM0M w (connectedComponentIn_subset _ _ hw').1
  have hhull : QuantumZipper.H \ QuantumZipper.fwdHull (chordDriver A C θ W u T) s =
      M0 '' radialDomain W t := by
    ext w
    constructor
    · rintro ⟨hwH, hwn⟩
      refine ⟨M w, ?_, hM0M w hwH⟩
      refine (hw.mem_radialDomain_iff htT (hMD w hwH)).2 ?_
      rw [hut]
      change M0 (M w) ∉ _
      rwa [hM0M w hwH]
    · rintro ⟨x, hx, rfl⟩
      have hxD : x ∈ D := by
        rw [hdom] at hx
        exact (connectedComponentIn_subset _ _ hx).1
      refine ⟨hM0H x hxD, ?_⟩
      have := (hw.mem_radialDomain_iff htT hxD).1 hx
      rwa [hut] at this
  obtain ⟨R, hR, hKR⟩ := hKc.isBounded.subset_ball_lt 0 0
  obtain ⟨B, hB⟩ := (InteractingSLE.isBounded_fwdHull hUc s).subset_closedBall 0
  have hfill := H_diff_fillH (A := K) hR (by rwa [hKc.isClosed.closure_eq])
  rw [hKc.isClosed.closure_eq] at hfill
  set Y : ℝ := max R B + 1 with hY
  have hY0 : 0 < Y := by
    have := le_max_left R B
    linarith
  set z0 : ℂ := (Y : ℂ) * Complex.I with hz0
  have hz0H : z0 ∈ QuantumZipper.H := by
    change 0 < z0.im
    simpa [hz0] using hY0
  have hz0n : ‖z0‖ = Y := by
    rw [hz0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  have h1 := mem_connectedComponentIn_of_le_norm hR hKR hz0H
    (by rw [hz0n]; linarith [le_max_left R B])
  have h2 : z0 ∈ connectedComponentIn (QuantumZipper.H \ K) (M0 0) := by
    rw [← hcomp, ← hhull]
    refine ⟨hz0H, fun h => ?_⟩
    have := hB h
    rw [mem_closedBall, dist_zero_right, hz0n] at this
    linarith [le_max_right R B]
  have hE : QuantumZipper.H \ QuantumZipper.fwdHull (chordDriver A C θ W u T) s =
      QuantumZipper.H \ fillH K := by
    rw [hhull, hcomp, hfill, connectedComponentIn_eq h2, connectedComponentIn_eq h1]
  have hsubH : QuantumZipper.fwdHull (chordDriver A C θ W u T) s ⊆ QuantumZipper.H :=
    fun z hz' => hz'.1
  calc QuantumZipper.fwdHull (chordDriver A C θ W u T) s
      = QuantumZipper.H \ (QuantumZipper.H \
          QuantumZipper.fwdHull (chordDriver A C θ W u T) s) := (sdiff_sdiff_cancel_left hsubH).symm
    _ = QuantumZipper.H \ (QuantumZipper.H \ fillH K) := by rw [hE]
    _ = fillH K := sdiff_sdiff_cancel_left (fillH_subset_H K)

end IGBlueprint.PieceRay

end Piece

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.PieceRay

theorem meas_fst_diff' {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y]
    [PseudoMetrizableSpace (X × Y)] {A B : Set (X × Y)} (hA : IsOpen A)
    (hB : IsOpen B) : MeasurableSet (Prod.fst '' (A ∩ Bᶜ)) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × Y)
  obtain ⟨F, hFc, -, hFU, -⟩ := hA.exists_iUnion_isClosed
  have heq : Prod.fst '' (A ∩ Bᶜ) =
      ⋃ n : ℕ, ⋃ k : ℕ, Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) := by
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨hpA, hpB⟩, rfl⟩
      rw [← hFU, mem_iUnion] at hpA
      obtain ⟨n, hn⟩ := hpA
      have : p.2 ∈ ⋃ k, compactCovering Y k := by rw [iUnion_compactCovering]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact ⟨n, k, p, ⟨⟨hn, hpB⟩, trivial, hk⟩, rfl⟩
    · rintro ⟨n, k, p, ⟨⟨hn, hpB⟩, -⟩, rfl⟩
      exact ⟨p, ⟨hFU ▸ mem_iUnion.2 ⟨n, hn⟩, hpB⟩, rfl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  haveI : CompactSpace (compactCovering Y k) :=
    isCompact_iff_compactSpace.1 (isCompact_compactCovering Y k)
  have : Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) =
      Prod.fst '' ((fun p : X × compactCovering Y k => (p.1, (p.2 : Y))) ⁻¹' (F n ∩ Bᶜ)) := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, -, h2⟩, rfl⟩
      exact ⟨(a, ⟨b, h2⟩), h1, rfl⟩
    · rintro ⟨⟨a, b⟩, h1, rfl⟩
      exact ⟨(a, b.1), ⟨h1, trivial, b.2⟩, rfl⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ (((hFc n).inter hB.isClosed_compl).preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ### The sphere -/

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem value_pole : value pole = 0 := rfl

theorem isOpenEmbedding_pt : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem exists_pt {p : Sph} (hp : p ≠ pole) : ∃ z, pt z = p := OnePoint.ne_infty_iff_exists.1 hp

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := exists_pt hp
  rfl

theorem continuousAt_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := exists_pt hp
  exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem measurable_value : Measurable value :=
  measurable_of_continuousOn_compl_singleton pole fun _ hp =>
    (continuousAt_value hp).continuousWithinAt

theorem far_nhds (R : ℝ) : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole :=
  (((isCompact_closedBall _ _).image isOpenEmbedding_pt.continuous).isClosed.isOpen_compl).mem_nhds
    (by rintro ⟨z, -, hz⟩; exact pt_ne_pole z hz)

theorem continuousAt_invValue {p : Sph} (hp : p ≠ pt 0) :
    ContinuousAt (fun y => (value y)⁻¹) p := by
  by_cases h : p = pole
  · subst h
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [far_nhds (2 / δ)] with y hy
    rw [value_pole, inv_zero, dist_zero_right, norm_inv]
    by_cases hy' : y = pole
    · rw [hy', value_pole, norm_zero, inv_zero]; exact hδ
    · obtain ⟨w, rfl⟩ := exists_pt hy'
      rw [value_pt]
      have h1 : 2 / δ < ‖w‖ := by
        by_contra h1
        exact hy ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      have h2 : δ⁻¹ < ‖w‖ :=
        lt_of_le_of_lt (by rw [inv_eq_one_div]; gcongr; norm_num) h1
      exact inv_lt_of_inv_lt₀ hδ h2
  · obtain ⟨w, rfl⟩ := exists_pt h
    have hw : w ≠ 0 := fun h0 => hp (by rw [h0])
    exact (continuousAt_value h).inv₀ (by rwa [value_pt])

/-! ### Holomorphic maps into the sphere -/

def Hol (g : ℂ → Sph) (V : Set ℂ) : Prop :=
  ∀ z ∈ V, g z ≠ pole → DifferentiableAt ℂ (fun x => value (g x)) z

def qc (c : ℚ × ℚ) : ℂ := ⟨c.1, c.2⟩

theorem exists_rat_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ c : ℚ × ℚ, ∃ r : ℚ, 0 < (r : ℝ) ∧ z ∈ ball (qc c) r ∧ closedBall (qc c) r ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hd : dist z (qc (a, b)) ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |(z - qc (a, b)).re| ≤ ε / 8 := by
      rw [abs_le]; simp only [qc, Complex.sub_re]; constructor <;> linarith
    have h2 : |(z - qc (a, b)).im| ≤ ε / 8 := by
      rw [abs_le]; simp only [qc, Complex.sub_im]; constructor <;> linarith
    linarith
  refine ⟨(a, b), r, by linarith, mem_ball.2 (lt_of_le_of_lt hd hr1), fun x hx => hsub ?_⟩
  rw [mem_ball]
  have := dist_triangle x (qc (a, b)) z
  rw [dist_comm (qc (a, b)) z] at this
  linarith [mem_closedBall.1 hx]

def CauchyAt (g : ℂ → Sph) (c : ℂ) (r : ℝ) (w : ℂ) : Prop :=
  (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(c, r), (z - w)⁻¹ • value (g z)) = value (g w)

def CauchyCond (g : ℂ → Sph) (V : Set ℂ) : Prop :=
  ∀ (c : ℚ × ℚ) (r : ℚ), 0 < (r : ℝ) → closedBall (qc c) r ⊆ V →
    (∀ z ∈ closedBall (qc c) (r : ℝ), g z ≠ pole) →
    ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) → CauchyAt g (qc c) r (denseSeq ℂ n)

theorem hol_iff {g : ℂ → Sph} {V : Set ℂ} (hV : IsOpen V) (hg : ContinuousOn g V) :
    Hol g V ↔ CauchyCond g V := by
  constructor
  · intro h c r hr hsub hne n hn
    have d : DifferentiableOn ℂ (fun x => value (g x)) (closedBall (qc c) r) := fun z hz =>
      (h z (hsub hz) (hne z hz)).differentiableWithinAt
    exact (d.diffContOnCl_ball subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hn
  · intro h z hz hp
    have hW : IsOpen (V ∩ g ⁻¹' {pole}ᶜ) :=
      hg.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
    obtain ⟨c, r, hr, hzb, hsub⟩ := exists_rat_disc hW ⟨hz, hp⟩
    set f : ℂ → ℂ := fun x => value (g x) with hf
    have hfc : ContinuousOn f (closedBall (qc c) r) := fun x hx =>
      (continuousAt_value (hsub hx).2).comp_continuousWithinAt
        ((hg x (hsub hx).1).mono fun y hy => (hsub hy).1)
    set R : ℝ≥0 := ⟨r, hr.le⟩ with hR
    have hRr : (R : ℝ) = r := rfl
    have hci : CircleIntegrable f (qc c) R :=
      (hfc.mono sphere_subset_closedBall).circleIntegrable hr.le
    set F : ℂ → ℂ := fun w => (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(qc c, R), (z - w)⁻¹ • f z
      with hF
    have hps := hasFPowerSeriesOn_cauchy_integral hci (show 0 < R from hr)
    have hFd : ∀ w ∈ ball (qc c) (r : ℝ), DifferentiableAt ℂ F w := by
      intro w hw
      refine (hps.analyticAt_of_mem ?_).differentiableAt
      rw [Metric.eball_coe]
      exact hw
    have heq : EqOn F f (ball (qc c) r) := by
      refine EqOn.of_subset_closure (s := ball (qc c) r ∩ range (denseSeq ℂ)) ?_
        (fun w hw => (hFd w hw).continuousAt.continuousWithinAt)
        (hfc.mono ball_subset_closedBall) inter_subset_left
        ((denseRange_denseSeq ℂ).open_subset_closure_inter isOpen_ball)
      rintro w ⟨hw, n, rfl⟩
      exact h c r hr (fun x hx => (hsub hx).1) (fun x hx => (hsub hx).2) n hw
    exact (hFd z hzb).congr_of_eventuallyEq
      (heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzb))

/-- An injective holomorphic map into the sphere is open. -/
theorem image_nhds {g : ℂ → Sph} {V : Set ℂ} (hV : IsOpen V) (hg : ContinuousOn g V)
    (hi : InjOn g V) (hh : Hol g V) {a : ℂ} (ha : a ∈ V) {W : Set ℂ} (hW : W ∈ 𝓝 a) :
    g '' (V ∩ W) ∈ 𝓝 (g a) := by
  have hga : ContinuousAt g a := hg.continuousAt (hV.mem_nhds ha)
  by_cases hp : g a = pole
  · have h0 : g a ≠ pt 0 := by rw [hp]; exact (pt_ne_pole 0).symm
    have hN : V ∩ W ∩ g ⁻¹' {pt 0}ᶜ ∈ 𝓝 a :=
      inter_mem (inter_mem (hV.mem_nhds ha) hW)
        (hga.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds h0))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
    have haB : a ∈ ball a ε := mem_ball_self hε
    have hBV : ball a ε ⊆ V := fun x hx => (hsub hx).1.1
    set k : ℂ → ℂ := fun x => (value (g x))⁻¹ with hk
    have hka : k a = 0 := by simp only [hk, hp, value_pole, inv_zero]
    have hne : ∀ x ∈ ball a ε, x ≠ a → g x ≠ pole := fun x hx hxa h =>
      hxa (hi (hBV hx) ha (h.trans hp.symm))
    have hk0 : ∀ x ∈ ball a ε, x ≠ a → value (g x) ≠ 0 := by
      intro x hx hxa h
      have := pt_value (hne x hx hxa)
      rw [h] at this
      exact (hsub hx).2 this.symm
    have hkd : DifferentiableOn ℂ k (ball a ε) := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (isOpen_ball.mem_nhds haB)).1 ⟨fun x hx => ?_, ?_⟩
      · have hxa : x ≠ a := hx.2
        exact ((hh x (hBV hx.1) (hne x hx.1 hxa)).inv (hk0 x hx.1 hxa)).differentiableWithinAt
      · exact (continuousAt_invValue h0).comp hga
    have hki : InjOn k (ball a ε) := by
      intro x hx y hy h
      by_cases hxa : x = a
      · by_contra hxy
        have hya : y ≠ a := fun h' => hxy (hxa.trans h'.symm)
        rw [hxa, hka] at h
        exact inv_ne_zero (hk0 y hy hya) h.symm
      · have hya : y ≠ a := by
          intro h'
          rw [h', hka] at h
          exact inv_ne_zero (hk0 x hx hxa) h
        refine hi (hBV hx) (hBV hy) ?_
        rw [← pt_value (hne x hx hxa), ← pt_value (hne y hy hya), inv_injective h]
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hkd hki isOpen_ball
      subset_rfl
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hopen 0 ⟨a, haB, hka⟩
    rw [hp]
    refine mem_of_superset (far_nhds (2 / δ)) fun y hy => ?_
    by_cases hy' : y = pole
    · exact ⟨a, ⟨ha, mem_of_mem_nhds hW⟩, hp.trans hy'.symm⟩
    · obtain ⟨w, rfl⟩ := exists_pt hy'
      have h1 : 2 / δ < ‖w‖ := by
        by_contra h1
        exact hy ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      have h2 : δ⁻¹ < ‖w‖ :=
        lt_of_le_of_lt (by rw [inv_eq_one_div]; gcongr; norm_num) h1
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hδ).trans h2)
      obtain ⟨x, hx, hxw⟩ := hδs (show w⁻¹ ∈ ball (0 : ℂ) δ by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hδ h2)
      have hxa : x ≠ a := by
        intro h
        rw [h, hka] at hxw
        exact inv_ne_zero hw0 hxw.symm
      refine ⟨x, ⟨hBV hx, (hsub hx).1.2⟩, ?_⟩
      rw [← pt_value (hne x hx hxa), inv_injective hxw]
  · have hN : V ∩ W ∩ g ⁻¹' {pole}ᶜ ∈ 𝓝 a :=
      inter_mem (inter_mem (hV.mem_nhds ha) hW)
        (hga.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
    have hBV : ball a ε ⊆ V := fun x hx => (hsub hx).1.1
    set h : ℂ → ℂ := fun x => value (g x) with hh'
    have hd : DifferentiableOn ℂ h (ball a ε) := fun x hx =>
      (hh x (hBV hx) (hsub hx).2).differentiableWithinAt
    have hinj : InjOn h (ball a ε) := fun x hx y hy e => by
      refine hi (hBV hx) (hBV hy) ?_
      have e' : value (g x) = value (g y) := e
      rw [← pt_value (hsub hx).2, ← pt_value (hsub hy).2, e']
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hd hinj isOpen_ball
      subset_rfl
    have h2 : pt '' (h '' ball a ε) ∈ 𝓝 (g a) :=
      (isOpenEmbedding_pt.isOpenMap _ hopen).mem_nhds
        ⟨h a, mem_image_of_mem h (mem_ball_self hε), pt_value hp⟩
    refine mem_of_superset h2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, ⟨hBV hx, (hsub hx).1.2⟩, (pt_value (hsub hx).2).symm⟩

theorem closure_image_pt {V : Set ℂ} (hb : closure V ⊆ closedBall 0 1) :
    closure (pt '' V) = pt '' closure V := by
  have hc : IsCompact (closure V) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hb
  exact Subset.antisymm
    (closure_minimal (image_mono subset_closure)
      (hc.image isOpenEmbedding_pt.continuous).isClosed)
    (image_closure_subset_closure_image isOpenEmbedding_pt.continuous)

/-- What an extended uniformization says about the map of the plane set. -/
theorem ext_facts {V : Set ℂ} {U : Set Sph} {f : SphereMap} (hV : IsOpen V)
    (hb : closure V ⊆ closedBall 0 1) (hf : Extended f (pt '' V) U) :
    ContinuousOn (fun z => f (pt z)) (closure V) ∧ BijOn (fun z => f (pt z)) V U ∧
      Hol (fun z => f (pt z)) V ∧ (∀ x ∈ closure V, x ∉ V → f (pt x) ∉ U) := by
  have hc : ContinuousOn (fun z => f (pt z)) (closure V) := by
    refine hf.2.comp isOpenEmbedding_pt.continuous.continuousOn fun z hz => ?_
    rw [closure_image_pt hb]
    exact mem_image_of_mem pt hz
  have hbij : BijOn (fun z => f (pt z)) V U :=
    hf.1.2.2.1.comp (InjOn.bijOn_image fun _ _ _ _ h => pt_inj h)
  have hh : Hol (fun z => f (pt z)) V := fun z hz hp =>
    hf.1.2.2.2.2 z (mem_image_of_mem pt hz) hp
  refine ⟨hc, hbij, hh, fun x hx hxV hU => ?_⟩
  obtain ⟨a, ha, hax⟩ := hbij.surjOn hU
  have hax' : a ≠ x := fun h => hxV (h ▸ ha)
  set δ : ℝ := dist a x / 2 with hδ
  have hδ0 : 0 < δ := half_pos (dist_pos.2 hax')
  have hW : (closedBall x δ)ᶜ ∈ 𝓝 a := by
    refine isClosed_closedBall.isOpen_compl.mem_nhds fun h => ?_
    rw [mem_closedBall] at h
    linarith
  have hN := image_nhds hV (hc.mono subset_closure) hbij.injOn hh ha hW
  change _ ∈ 𝓝 (f (pt a)) at hN
  rw [show f (pt a) = f (pt x) from hax] at hN
  have h1 : ∀ᶠ y in 𝓝[closure V] x, f (pt y) ∈ (fun z => f (pt z)) '' (V ∩ (closedBall x δ)ᶜ) :=
    (hc x hx).eventually_mem hN
  have h2 : ∀ᶠ y in 𝓝[closure V] x, y ∈ ball x δ :=
    nhdsWithin_le_nhds (ball_mem_nhds x hδ0)
  have : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, ⟨hy1, hy2⟩, hyV⟩ := (((h1.and h2).filter_mono
    (nhdsWithin_mono x subset_closure)).and self_mem_nhdsWithin).exists
  obtain ⟨y', ⟨hy'V, hy'W⟩, hy'⟩ := hy1
  have := hbij.injOn hy'V hyV hy'
  rw [this] at hy'W
  exact hy'W (ball_subset_closedBall hy2)

open Classical in
/-- The sphere map given by a plane map on a plane set, `pole` elsewhere. -/
noncomputable def extS (g : ℂ → Sph) (S : Set ℂ) : SphereMap := fun y =>
  y.elim pole (fun z => if z ∈ S then g z else pole)

theorem extS_pt {g : ℂ → Sph} {S : Set ℂ} {z : ℂ} (h : z ∈ S) : extS g S (pt z) = g z := if_pos h

theorem extS_off {g : ℂ → Sph} {S : Set ℂ} {y : Sph} (h : y ∉ pt '' S) : extS g S y = pole := by
  by_cases hy : y = pole
  · rw [hy]; rfl
  · obtain ⟨w, rfl⟩ := exists_pt hy
    exact if_neg fun hw => h (mem_image_of_mem pt hw)

theorem extS_extended {V : Set ℂ} {U : Set Sph} {g : ℂ → Sph} (hV : IsOpen V)
    (hVc : IsConnected V) (hb : closure V ⊆ closedBall 0 1) (hU : IsRegion U)
    (hc : ContinuousOn g (closure V)) (hm : MapsTo g V U) (hbd : ∀ x ∈ closure V, x ∉ V → g x ∉ U)
    (hi : InjOn g V) (hh : Hol g V) : Extended (extS g (closure V)) (pt '' V) U := by
  have hcV : ContinuousOn g V := hc.mono subset_closure
  have hsurj : SurjOn g V U := by
    have hopen : IsOpen (g '' V) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      have := image_nhds hV hcV hi hh ha (W := univ) univ_mem
      rwa [inter_univ] at this
    have hK : IsCompact (closure V) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hb
    obtain ⟨a, ha⟩ := hVc.nonempty
    refine IsPreconnected.subset_left_of_subset_union hopen
      (hK.image_of_continuousOn hc).isClosed.isOpen_compl ?_ ?_ ⟨g a, hm ha, a, ha, rfl⟩
      hU.2.isPreconnected
    · exact disjoint_compl_right.mono_left (image_mono subset_closure)
    · intro y hy
      by_cases h : y ∈ g '' closure V
      · obtain ⟨x, hx, rfl⟩ := h
        by_cases hxV : x ∈ V
        · exact Or.inl ⟨x, hxV, rfl⟩
        · exact absurd hy (hbd x hx hxV)
      · exact Or.inr h
  have he : ∀ z ∈ closure V, extS g (closure V) (pt z) = g z := fun z hz => extS_pt hz
  have hco : ContinuousOn (extS g (closure V)) (pt '' closure V) := by
    have h1 : ContinuousOn (fun y => g (value y)) (pt '' closure V) := by
      refine hc.comp (fun y hy => ?_) ?_
      · obtain ⟨z, -, rfl⟩ := hy
        exact (continuousAt_value (pt_ne_pole z)).continuousWithinAt
      · rintro _ ⟨z, hz, rfl⟩
        exact hz
    refine h1.congr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact he z hz
  refine ⟨⟨⟨isOpenEmbedding_pt.isOpenMap _ hV,
    hVc.image _ isOpenEmbedding_pt.continuous.continuousOn⟩, hU, ⟨?_, ?_, ?_⟩,
    hco.mono (image_mono subset_closure), ?_⟩, by rwa [closure_image_pt hb]⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [he z (subset_closure hz)]
    exact hm hz
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [he z (subset_closure hz), he w (subset_closure hw)] at h
    rw [hi hz hw h]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hsurj hy
    exact ⟨pt z, mem_image_of_mem pt hz, he z (subset_closure hz)⟩
  · rintro z ⟨w, hw, hwz⟩ hp
    have hz : z ∈ V := pt_inj hwz ▸ hw
    rw [he z (subset_closure hz)] at hp
    refine (hh z hz hp).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz] with x hx
    change value (extS g (closure V) (pt x)) = value (g x)
    rw [he x (subset_closure hx)]

/-! ### Borel sets of codes -/

section Codes

variable {Q K : Type} [TopologicalSpace K]

noncomputable def gq (π0 : Q × ℂ → K) (q : Q) (G : C(K, Sph)) (x : ℂ) : Sph := G (π0 (q, x))

def Code (π0 : Q × ℂ → K) (V Cl : Set (Q × ℂ)) (O : Set (Q × Sph)) : Set (Q × C(K, Sph)) :=
  {p | (∀ x, (p.1, x) ∈ V → (p.1, gq π0 p.1 p.2 x) ∈ O) ∧
    (∀ x, (p.1, x) ∈ Cl → (p.1, x) ∉ V → (p.1, gq π0 p.1 p.2 x) ∉ O) ∧
    InjOn (gq π0 p.1 p.2) {x | (p.1, x) ∈ V} ∧
    CauchyCond (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}}

theorem meas_circ {α : Type*} [MeasurableSpace α] (c : ℂ) (r : ℝ) (f : α → ℂ → ℂ)
    (hf : Measurable (fun p : α × ℝ => f p.1 (circleMap c r p.2))) :
    Measurable (fun a => ∮ z in C(c, r), f a z) := by
  simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * π)))
    (f := fun p : α × ℝ => deriv (circleMap c r) p.2 • f p.1 (circleMap c r p.2)) ?_).measurable
  exact ((((measurable_deriv (circleMap c r)).comp measurable_snd).smul hf)).stronglyMeasurable

variable [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
  [MetrizableSpace Q] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem meas_code {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {W : Set (Q × ℂ)}
    (hW : IsOpen W) (hπ : ContinuousOn π0 W) (hπm : Measurable π0) (hV : IsOpen V)
    (hCl : IsClosed Cl) (hVW : V ⊆ W) (hClW : Cl ⊆ W) (hO : IsOpen O) :
    MeasurableSet (Code π0 V Cl O) := by
  have hg : ContinuousOn (fun r : (Q × C(K, Sph)) × ℂ => gq π0 r.1.1 r.1.2 r.2)
      {r | (r.1.1, r.2) ∈ W} := by
    have h1 : ContinuousOn (fun r : (Q × C(K, Sph)) × ℂ => π0 (r.1.1, r.2))
        {r | (r.1.1, r.2) ∈ W} :=
      hπ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun r hr => hr
    exact continuous_eval.comp_continuousOn
      ((continuous_snd.comp continuous_fst).continuousOn.prodMk h1)
  have hWo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ W} :=
    hW.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hAo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ W ∧
      (r.1.1, gq π0 r.1.1 r.1.2 r.2) ∈ O} :=
    ((continuous_fst.comp continuous_fst).continuousOn.prodMk hg).isOpen_inter_preimage hWo hO
  have hVo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ V} :=
    hV.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hClc : IsClosed {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ Cl} :=
    hCl.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h1 : MeasurableSet {p : Q × C(K, Sph) |
      ∀ x, (p.1, x) ∈ V → (p.1, gq π0 p.1 p.2 x) ∈ O} := by
    have := (meas_fst_diff' hVo hAo).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, not_exists, not_and]
    constructor
    · rintro h ⟨p', x⟩ ⟨hx, hn⟩ rfl
      exact hn (hVW hx) (h x hx)
    · intro h x hx
      by_contra hn
      exact h (p, x) ⟨hx, fun _ ho => hn ho⟩ rfl
  have h2 : MeasurableSet {p : Q × C(K, Sph) |
      ∀ x, (p.1, x) ∈ Cl → (p.1, x) ∉ V → (p.1, gq π0 p.1 p.2 x) ∉ O} := by
    have := (meas_fst_diff' hAo (hVo.union hClc.isOpen_compl)).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, mem_union, not_exists,
      not_and]
    constructor
    · rintro h ⟨p', x⟩ ⟨⟨-, hx⟩, hn⟩ rfl
      rw [not_or, not_not] at hn
      exact h x hn.2 hn.1 hx
    · intro h x hx hxV hxO
      refine h (p, x) ⟨⟨hClW hx, hxO⟩, ?_⟩ rfl
      rw [not_or, not_not]
      exact ⟨hxV, hx⟩
  have h3 : MeasurableSet {p : Q × C(K, Sph) |
      InjOn (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}} := by
    set A : Set ((Q × C(K, Sph)) × (ℂ × ℂ)) :=
      {r | (r.1.1, r.2.1) ∈ V ∧ (r.1.1, r.2.2) ∈ V ∧ r.2.1 ≠ r.2.2} with hA
    have hc1 : Continuous fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => (r.1, r.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hc2 : Continuous fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => (r.1, r.2.2) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hAo' : IsOpen A :=
      (hVo.preimage hc1).and ((hVo.preimage hc2).and
        (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
    set B : Set ((Q × C(K, Sph)) × (ℂ × ℂ)) :=
      A ∩ {r | gq π0 r.1.1 r.1.2 r.2.1 ≠ gq π0 r.1.1 r.1.2 r.2.2} with hB
    have hBo : IsOpen B := by
      have hf1 : ContinuousOn (fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => gq π0 r.1.1 r.1.2 r.2.1) A :=
        hg.comp hc1.continuousOn fun r hr => hVW hr.1
      have hf2 : ContinuousOn (fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => gq π0 r.1.1 r.1.2 r.2.2) A :=
        hg.comp hc2.continuousOn fun r hr => hVW hr.2.1
      exact (hf1.prodMk hf2).isOpen_inter_preimage hAo'
        (t := {w : Sph × Sph | w.1 ≠ w.2}) (isOpen_ne_fun continuous_fst continuous_snd)
    have := (meas_fst_diff' hAo' hBo).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, not_exists, not_and]
    constructor
    · rintro h ⟨p', x, y⟩ ⟨hr, hn⟩ rfl
      exact hn ⟨hr, fun e => hr.2.2 (h hr.1 hr.2.1 e)⟩
    · intro h x hx y hy e
      by_contra hxy
      exact h (p, x, y) ⟨⟨hx, hy, hxy⟩, fun hh => hh.2 e⟩ rfl
  have hev : ∀ x : ℂ, Measurable fun p : Q × C(K, Sph) => gq π0 p.1 p.2 x := fun x =>
    continuous_eval.measurable.comp (measurable_snd.prodMk
      (hπm.comp (measurable_fst.prodMk measurable_const)))
  have h4 : MeasurableSet {p : Q × C(K, Sph) |
      CauchyCond (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}} := by
    unfold CauchyCond
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ => ?_
    have hsub : MeasurableSet {p : Q × C(K, Sph) |
        closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} := by
      have hb : IsOpen {r' : (Q × C(K, Sph)) × ℂ | r'.2 ∉ closedBall (qc c) (r : ℝ)} :=
        isClosed_closedBall.isOpen_compl.preimage continuous_snd
      have := (meas_fst_diff' isOpen_univ (hVo.union hb)).compl
      convert this using 1
      ext p
      simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, mem_union, not_exists,
        not_and, mem_univ, true_and]
      constructor
      · rintro h ⟨p', x⟩ hn rfl
        rw [not_or, not_not] at hn
        exact hn.1 (h hn.2)
      · intro h x hx
        by_contra hxV
        refine h (p, x) ?_ rfl
        rw [not_or, not_not]
        exact ⟨hxV, hx⟩
    have hpole : MeasurableSet {p : Q × C(K, Sph) |
        closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} := by
      have hb : IsOpen {r' : (Q × C(K, Sph)) × ℂ | r'.2 ∉ closedBall (qc c) (r : ℝ)} :=
        isClosed_closedBall.isOpen_compl.preimage continuous_snd
      have hP : IsOpen ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ W} ∩
          (fun r' => gq π0 r'.1.1 r'.1.2 r'.2) ⁻¹' {pole}ᶜ) :=
        hg.isOpen_inter_preimage hWo isClosed_singleton.isOpen_compl
      have h5 := (meas_fst_diff' hVo (hP.union hb)).compl
      have e : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} =
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            {p | ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} ∪
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}}ᶜ := by
        ext p
        simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      have e2 : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            {p | ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} =
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            (Prod.fst '' ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ V} ∩
              ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ W} ∩
                (fun r' => gq π0 r'.1.1 r'.1.2 r'.2) ⁻¹' {pole}ᶜ ∪
                {r' | r'.2 ∉ closedBall (qc c) (r : ℝ)})ᶜ))ᶜ := by
        ext p
        simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, and_congr_right_iff]
        intro hs
        constructor
        · rintro h ⟨⟨p', x⟩, ⟨hxV, hn⟩, rfl⟩
          refine hn ?_
          by_cases hx : x ∈ closedBall (qc c) (r : ℝ)
          · exact Or.inl ⟨hVW hxV, h x hx⟩
          · exact Or.inr hx
        · intro h z hz hzp
          refine h ⟨(p, z), ⟨hs hz, ?_⟩, rfl⟩
          rintro (hh | hh)
          · exact hh.2 hzp
          · exact hh hz
      rw [e, e2]
      exact (hsub.inter h5).union hsub.compl
    have hC : MeasurableSet {p : Q × C(K, Sph) | ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
        CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} := by
      simp only [setOf_forall]
      refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
      refine measurableSet_eq_fun ?_ (measurable_value.comp (hev _))
      refine (continuous_const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).measurable.comp
        (meas_circ _ _ (fun (p : Q × C(K, Sph)) z =>
          (z - denseSeq ℂ n)⁻¹ • value (gq π0 p.1 p.2 z)) ?_)
      have m1 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          (circleMap (qc c) (r : ℝ) p.2 - denseSeq ℂ n)⁻¹ :=
        (((continuous_circleMap _ _).measurable.comp measurable_snd).sub_const _).inv
      have m2 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          π0 (p.1.1, circleMap (qc c) (r : ℝ) p.2) :=
        hπm.comp ((measurable_fst.comp measurable_fst).prodMk
          ((continuous_circleMap _ _).measurable.comp measurable_snd))
      have m3 : Measurable fun p : C(K, Sph) × K => p.1 p.2 := continuous_eval.measurable
      have m4 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          gq π0 p.1.1 p.1.2 (circleMap (qc c) (r : ℝ) p.2) :=
        m3.comp ((measurable_snd.comp measurable_fst).prodMk m2)
      have m5 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          value (gq π0 p.1.1 p.1.2 (circleMap (qc c) (r : ℝ) p.2)) := measurable_value.comp m4
      exact m1.smul m5
    have : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          (∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole) →
          ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
            CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} =
        {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
            ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole}ᶜ ∪
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}}ᶜ ∪
          {p | ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
            CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} := by
      ext p
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    exact this ▸ (hpole.compl.union hsub.compl).union hC
  exact h1.inter (h2.inter (h3.inter h4))

end Codes

section Sound

variable {Q K : Type} [TopologicalSpace K]

theorem code_sound {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {q : Q}
    {G : C(K, Sph)} {Vq : Set ℂ} {U : Set Sph} (hVq : ∀ x, (q, x) ∈ V ↔ x ∈ Vq)
    (hClq : ∀ x, (q, x) ∈ Cl ↔ x ∈ closure Vq) (hOq : ∀ y, (q, y) ∈ O ↔ y ∈ U)
    (hV : IsOpen Vq) (hVc : IsConnected Vq) (hb : closure Vq ⊆ closedBall 0 1) (hU : IsRegion U)
    (hπ : ContinuousOn (fun x => π0 (q, x)) (closure Vq)) (h : (q, G) ∈ Code π0 V Cl O) :
    Extended (extS (gq π0 q G) (closure Vq)) (pt '' Vq) U := by
  have hs : {x | (q, x) ∈ V} = Vq := Set.ext hVq
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hs] at h3 h4
  have hc : ContinuousOn (gq π0 q G) (closure Vq) := G.continuous.comp_continuousOn hπ
  refine extS_extended hV hVc hb hU hc (fun x hx => (hOq _).1 (h1 x ((hVq x).2 hx)))
    (fun x hx hxV hU' => h2 x ((hClq x).2 hx) (fun hh => hxV ((hVq x).1 hh)) ((hOq _).2 hU'))
    h3 ((hol_iff hV (hc.mono subset_closure)).2 h4)

theorem code_complete {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {q : Q}
    {G : C(K, Sph)} {Vq : Set ℂ} {U : Set Sph} {f : SphereMap} (hVq : ∀ x, (q, x) ∈ V ↔ x ∈ Vq)
    (hClq : ∀ x, (q, x) ∈ Cl ↔ x ∈ closure Vq) (hOq : ∀ y, (q, y) ∈ O ↔ y ∈ U)
    (hV : IsOpen Vq) (hb : closure Vq ⊆ closedBall 0 1) (hf : Extended f (pt '' Vq) U)
    (hG : ∀ x ∈ closure Vq, gq π0 q G x = f (pt x)) : (q, G) ∈ Code π0 V Cl O := by
  have hs : {x | (q, x) ∈ V} = Vq := Set.ext hVq
  obtain ⟨hc, hbij, hh, hbd⟩ := ext_facts hV hb hf
  have hGV : EqOn (gq π0 q G) (fun x => f (pt x)) Vq := fun x hx => hG x (subset_closure hx)
  have hcont : ContinuousOn (gq π0 q G) Vq := (hc.mono subset_closure).congr hGV
  refine ⟨fun x hx => ?_, fun x hx hxV hU => ?_, ?_, ?_⟩
  · have hx' := (hVq x).1 hx
    rw [hOq, hGV hx']
    exact hbij.mapsTo hx'
  · have hx' := (hClq x).1 hx
    rw [hOq, hG x hx'] at hU
    exact hbd x hx' (fun h => hxV ((hVq x).2 h)) hU
  · rw [hs]
    exact hbij.injOn.congr hGV.symm
  · rw [hs]
    refine (hol_iff hV hcont).1 fun z hz hp => ?_
    rw [hGV hz] at hp
    refine (hh z hz hp).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz] with x hx
    rw [hGV hx]

end Sound

/-! ### Uniqueness of the disc map and of the ring map -/

theorem disk_unique {g1 g2 : ℂ → Sph} {U : Set Sph} (hU : pole ∉ U)
    (h1 : BijOn g1 (ball 0 1) U) (h2 : BijOn g2 (ball 0 1) U) (d1 : Hol g1 (ball 0 1))
    (d2 : Hol g2 (ball 0 1)) (z1 : g1 0 = pt 0) (z2 : g2 0 = pt 0)
    (p1 : 0 < (deriv (fun x => value (g1 x)) 0).re ∧ (deriv (fun x => value (g1 x)) 0).im = 0)
    (p2 : 0 < (deriv (fun x => value (g2 x)) 0).re ∧ (deriv (fun x => value (g2 x)) 0).im = 0) :
    EqOn g1 g2 (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ {a b : ℂ → Sph}, BijOn a (ball 0 1) U → BijOn b (ball 0 1) U →
      Hol a (ball 0 1) → Hol b (ball 0 1) → a 0 = pt 0 → b 0 = pt 0 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ x ∈ ball (0 : ℂ) 1, b (h x) = a x := by
    intro a b ha hb da db a0 b0
    have hne : ∀ {c : ℂ → Sph}, BijOn c (ball 0 1) U → ∀ x ∈ ball (0 : ℂ) 1, c x ≠ pole :=
      fun hc x hx h => hU (h ▸ hc.mapsTo hx)
    have hdv : ∀ {c : ℂ → Sph}, BijOn c (ball 0 1) U → Hol c (ball 0 1) →
        DifferentiableOn ℂ (fun x => value (c x)) (ball 0 1) := fun hc dc x hx =>
      (dc x hx (hne hc x hx)).differentiableWithinAt
    have hbv : InjOn (fun x => value (b x)) (ball 0 1) := fun x hx y hy e => by
      refine hb.injOn hx hy ?_
      have e' : value (b x) = value (b y) := e
      rw [← pt_value (hne hb x hx), ← pt_value (hne hb y hy), e']
    set E := QuantumZipper.CA.univalentOPH isOpen_ball (hdv hb db) hbv with hE
    have himg : ∀ x ∈ ball (0 : ℂ) 1, value (a x) ∈ (fun x => value (b x)) '' ball 0 1 := by
      intro x hx
      obtain ⟨y, hy, e⟩ := hb.surjOn (ha.mapsTo hx)
      exact ⟨y, hy, by simp only [e]⟩
    refine ⟨fun x => E.symm (value (a x)), ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
    · exact (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball (hdv hb db)
        hbv).comp (hdv ha da) himg
    · exact E.map_target (himg x hx)
    · have := QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball (hdv hb db) hbv h0
      simpa only [a0, b0, value_pt] using this
    · have h := QuantumZipper.CA.univalentOPH_apply_symm_apply isOpen_ball (hdv hb db) hbv
        (himg x hx)
      have hm : E.symm (value (a x)) ∈ ball (0 : ℂ) 1 := E.map_target (himg x hx)
      have e' : value (b (E.symm (value (a x)))) = value (a x) := h
      exact (pt_value (hne hb _ hm)).symm.trans
        ((congrArg pt e').trans (pt_value (hne ha x hx)))
  obtain ⟨h, hd, hm, h00, he⟩ := key h1 h2 d1 d2 z1 z2
  obtain ⟨k, kd, km, k0, ke⟩ := key h2 h1 d2 d1 z2 z1
  have hkh : ∀ x ∈ ball (0 : ℂ) 1, k (h x) = x := fun x hx =>
    h1.injOn (km (hm hx)) hx ((ke _ (hm hx)).trans (he x hx))
  have hnorm : ∀ x ∈ ball (0 : ℂ) 1, ‖h x‖ = ‖x‖ := by
    intro x hx
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    refine le_antisymm (Complex.norm_le_norm_of_mapsTo_ball hd
      (hm.mono_right ball_subset_closedBall) h00 hx') ?_
    have := Complex.norm_le_norm_of_mapsTo_ball kd (km.mono_right ball_subset_closedBall) k0
      (mem_ball_zero_iff.1 (hm hx))
    rwa [hkh x hx] at this
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hsl : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hd
  have hsn : ∀ x ∈ ball (0 : ℂ) 1, x ≠ 0 → ‖dslope h 0 x‖ = 1 := by
    intro x hx hx0
    rw [dslope_of_ne _ hx0, slope_def_field, h00, sub_zero, sub_zero, norm_div, hnorm x hx,
      div_self (norm_ne_zero_iff.2 hx0)]
  have hle : ∀ x ∈ ball (0 : ℂ) 1, ‖dslope h 0 x‖ ≤ 1 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, dslope_same]
      exact Complex.norm_deriv_le_one_of_mapsTo_ball hd
        (by rw [h00]; exact hm.mono_right ball_subset_closedBall) one_pos
    · exact (hsn x hx hx0).le
  have hmax : IsMaxOn (norm ∘ dslope h 0) (ball 0 1) (1 / 2) := by
    intro x hx
    change ‖dslope h 0 x‖ ≤ ‖dslope h 0 (1 / 2)‖
    rw [hsn (1 / 2) hhalf (by norm_num)]
    exact hle x hx
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hsl hhalf hmax
  set lam : ℂ := dslope h 0 (1 / 2) with hlam
  have hlin : ∀ x ∈ ball (0 : ℂ) 1, h x = lam * x := by
    intro x hx
    have h5 := sub_smul_dslope h 0 x
    rw [hconst hx, sub_zero, h00, sub_zero] at h5
    rw [← h5, smul_eq_mul, mul_comm]
    rfl
  have hlam1 : ‖lam‖ = 1 := hsn _ hhalf (by norm_num)
  have hder : deriv (fun x => value (g1 x)) 0 = deriv (fun x => value (g2 x)) 0 * lam := by
    have hev : (fun x => value (g1 x)) =ᶠ[𝓝 0] (fun x => value (g2 x)) ∘ (fun x => lam * x) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with x hx
      simp only [Function.comp_apply, ← hlin x hx, he x hx]
    have hd2 : DifferentiableAt ℂ (fun x => value (g2 x)) (lam * 0) := by
      rw [mul_zero]
      exact d2 0 h0 (by rw [z2]; exact pt_ne_pole 0)
    have hl : HasDerivAt (fun x : ℂ => lam * x) lam 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul lam
    rw [hev.deriv_eq, deriv_comp 0 hd2 hl.differentiableAt, hl.deriv, mul_zero]
  have hlam2 : lam = 1 := by
    set a := deriv (fun x => value (g1 x)) 0 with ha
    set b := deriv (fun x => value (g2 x)) 0 with hb
    have hab : ‖a‖ = ‖b‖ := by rw [hder, norm_mul, hlam1, mul_one]
    have hpos : ∀ c : ℂ, 0 < c.re → c.im = 0 → (‖c‖ : ℂ) = c := by
      intro c hc hc'
      have hcc : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hc'])
      rw [hcc, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have e : a = b := by rw [← hpos a p1.1 p1.2, ← hpos b p2.1 p2.2, hab]
    have hb0 : b ≠ 0 := by
      intro h
      have := p2.1
      rw [h] at this
      exact lt_irrefl _ this
    rw [e] at hder
    exact mul_left_cancel₀ hb0 (hder.symm.trans (mul_one b).symm)
  intro x hx
  rw [← he x hx, hlin x hx, hlam2, one_mul]

def closedRing (M : ℝ) : Set ℂ := {x | Real.exp (-M) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

theorem isOpen_ring (M : ℝ) : IsOpen (AnnularCut.ring M) :=
  (isOpen_lt continuous_const continuous_norm).and (isOpen_lt continuous_norm continuous_const)

theorem closure_ring {M : ℝ} (hM : 0 < M) : closure (AnnularCut.ring M) = closedRing M := by
  have hρ : Real.exp (-M) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM)
  refine Subset.antisymm (closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).and
      (isClosed_le continuous_norm continuous_const))) fun x hx => ?_
  have hx0 : 0 < ‖x‖ := (Real.exp_pos _).trans_le hx.1
  set u : ℂ := (‖x‖⁻¹ : ℝ) • x with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hxu : x = (‖x‖ : ℝ) • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  have hc : Continuous fun r : ℝ => r • u := continuous_id.smul continuous_const
  have h := map_mem_closure (f := fun r : ℝ => r • u) (s := Ioo (Real.exp (-M)) 1)
    (t := AnnularCut.ring M) (x := ‖x‖) hc (by rw [closure_Ioo hρ.ne]; exact hx) fun r hr => by
      have hr0 : 0 ≤ r := (Real.exp_pos _).le.trans hr.1.le
      change Real.exp (-M) < ‖r • u‖ ∧ ‖r • u‖ < 1
      rw [norm_smul, hun, mul_one, Real.norm_of_nonneg hr0]
      exact hr
  exact (congrArg (· ∈ closure (AnnularCut.ring M)) hxu).mpr h

theorem exp_image_strip (M : ℝ) :
    Complex.exp '' {w : ℂ | w.re ∈ Ioo (-M) 0} = AnnularCut.ring M := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change Real.exp (-M) < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < 1
    rw [Complex.norm_exp]
    exact ⟨Real.exp_lt_exp.2 hw.1, Real.exp_lt_one_iff.2 hw.2⟩
  · intro hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
    change (Complex.log z).re ∈ Ioo (-M) 0
    rw [Complex.log_re]
    refine ⟨?_, Real.log_neg (norm_pos_iff.2 hz0) hz.2⟩
    have := Real.log_lt_log (Real.exp_pos _) hz.1
    rwa [Real.log_exp] at this

theorem isConnected_ring {M : ℝ} (hM : 0 < M) : IsConnected (AnnularCut.ring M) := by
  rw [← exp_image_strip]
  refine IsConnected.image ?_ _ Complex.continuous_exp.continuousOn
  have hc : Convex ℝ {w : ℂ | w.re ∈ Ioo (-M) 0} :=
    (convex_Ioo (-M) 0).linear_preimage Complex.reLm
  refine hc.isConnected ⟨((-M / 2 : ℝ) : ℂ), ?_⟩
  change ((-M / 2 : ℝ) : ℂ).re ∈ Ioo (-M) 0
  rw [Complex.ofReal_re]
  constructor <;> linarith

/-- The data of a conformal map of the ring onto `Ω`, up to the closed ring. -/
structure RingMap (M : ℝ) (Ω : Set Sph) (g : ℂ → Sph) : Prop where
  cont : ContinuousOn g (closedRing M)
  bij : BijOn g (AnnularCut.ring M) Ω
  hol : Hol g (AnnularCut.ring M)
  bd : ∀ x ∈ closedRing M, x ∉ AnnularCut.ring M → g x ∉ Ω

theorem ring_unique {M : ℝ} (hM : 0 < M) {Ω1 Ω2 : Set Sph} (h1 : IsOpen Ω1) (h2 : IsOpen Ω2)
    (h21 : Ω2ᶜ ⊆ Ω1) (hpole : pole ∉ Ω1 ∩ Ω2) (hne : (closure (Ω1 ∩ Ω2) ∩ Ω2ᶜ).Nonempty)
    {g1 g2 : ℂ → Sph} (r1 : RingMap M (Ω1 ∩ Ω2) g1) (r2 : RingMap M (Ω1 ∩ Ω2) g2)
    {y1 : Sph} (hy1 : y1 ∉ Ω1) (e1 : g1 1 = y1) (e2 : g2 1 = y1) {κ : Sph → ℂ}
    (n1 : Tendsto (fun x => κ (g1 x)) (𝓝[AnnularCut.ring M] 1) (𝓝 1))
    (n2 : Tendsto (fun x => κ (g2 x)) (𝓝[AnnularCut.ring M] 1) (𝓝 1))
    (fits : ∀ y ∈ Ioo 0 fullTurn, ∃ a ∈ Ioo 0 fullTurn,
      Tendsto (fun x => κ (g2 x)) (𝓝[AnnularCut.ring M] (cis y)) (𝓝 (cis a))) :
    EqOn g1 g2 (closedRing M) := by
  set V := AnnularCut.ring M with hVdef
  set ρ := Real.exp (-M) with hρdef
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM)
  have hVo : IsOpen V := isOpen_ring M
  have hcl : closure V = closedRing M := closure_ring hM
  have hK : IsCompact (closedRing M) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (hcl ▸ isClosed_closure)
      fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hsph : ∀ s : ℝ, s = 1 ∨ s = ρ → sphere (0 : ℂ) s ⊆ closedRing M ∧
      Disjoint (sphere (0 : ℂ) s) V := by
    intro s hs
    constructor
    · intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      change ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 1
      rcases hs with h | h <;> rw [hx, h]
      · exact ⟨hρ1.le, le_rfl⟩
      · exact ⟨le_rfl, hρ1.le⟩
    · refine disjoint_left.2 fun x hx hxV => ?_
      rw [mem_sphere_zero_iff_norm] at hx
      have h' : ρ < ‖x‖ ∧ ‖x‖ < 1 := hxV
      rcases hs with h | h <;> rw [hx, h] at h'
      · exact lt_irrefl _ h'.2
      · exact lt_irrefl _ h'.1
  have hbcl : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → ∀ x ∈ closedRing M,
      g x ∈ closure (Ω1 ∩ Ω2) := by
    intro g r x hx
    have h := (r.cont x hx).mono (show V ⊆ closedRing M from hcl ▸ subset_closure)
    exact h.mem_closure (hcl ▸ hx) r.bij.mapsTo
  have hcirc : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → g 1 = y1 →
      (∀ x, ‖x‖ = 1 → g x ∉ Ω1) ∧ (∀ x, ‖x‖ = ρ → g x ∉ Ω2) := by
    intro g r e
    have hpre : ∀ s : ℝ, s = 1 ∨ s = ρ → (∀ x ∈ sphere (0 : ℂ) s, g x ∉ Ω1) ∨
        ∀ x ∈ sphere (0 : ℂ) s, g x ∉ Ω2 := by
      intro s hs
      by_contra h
      rw [not_or] at h
      obtain ⟨ha, hb⟩ := h
      push Not at ha hb
      obtain ⟨a, ha, ha1⟩ := ha
      obtain ⟨b, hb, hb2⟩ := hb
      have hs0 : 0 ≤ s := by rcases hs with h | h <;> rw [h]; exacts [zero_le_one, hρ0.le]
      have hconn : IsPreconnected (g '' sphere (0 : ℂ) s) :=
        ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 hs0).isPreconnected).image
          _ (r.cont.mono (hsph s hs).1)
      obtain ⟨y, ⟨x, hx, rfl⟩, hy1', hy2'⟩ := hconn Ω1 Ω2 h1 h2
        (fun y _ => by
          by_cases h : y ∈ Ω2
          · exact Or.inr h
          · exact Or.inl (h21 h))
        ⟨g a, ⟨a, ha, rfl⟩, ha1⟩ ⟨g b, ⟨b, hb, rfl⟩, hb2⟩
      exact r.bd x ((hsph s hs).1 hx) (disjoint_left.1 (hsph s hs).2 hx) ⟨hy1', hy2'⟩
    have hy2 : y1 ∈ Ω2 := by
      by_contra h
      exact hy1 (h21 h)
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hout : ∀ x ∈ sphere (0 : ℂ) 1, g x ∉ Ω1 := by
      rcases hpre 1 (Or.inl rfl) with h | h
      · exact h
      · exact absurd (e ▸ hy2) (h 1 h1s)
    refine ⟨fun x hx => hout x (mem_sphere_zero_iff_norm.2 hx), fun x hx => ?_⟩
    rcases hpre ρ (Or.inr rfl) with h | h
    swap
    · exact h x (mem_sphere_zero_iff_norm.2 hx)
    exfalso
    obtain ⟨y, hy, hy2'⟩ := hne
    have hyK : y ∈ g '' closedRing M := by
      have hcpt := (hK.image_of_continuousOn r.cont).isClosed
      refine closure_minimal (fun w hw => ?_) hcpt hy
      obtain ⟨z, hz, rfl⟩ := r.bij.surjOn hw
      exact ⟨z, hcl ▸ subset_closure hz, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hyK
    have hzV : z ∉ V := fun h => hy2' (r.bij.mapsTo h).2
    have hz' : ‖z‖ = 1 ∨ ‖z‖ = ρ := by
      by_contra hc
      rw [not_or] at hc
      exact hzV ⟨lt_of_le_of_ne hz.1 (Ne.symm hc.2), lt_of_le_of_ne hz.2 hc.1⟩
    have : g z ∉ Ω1 := by
      rcases hz' with h' | h'
      · exact hout z (mem_sphere_zero_iff_norm.2 h')
      · exact h z (mem_sphere_zero_iff_norm.2 h')
    exact this (h21 hy2')
  have c1 := hcirc r1 e1
  have c2 := hcirc r2 e2
  have hnp : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → ∀ x ∈ V, g x ≠ pole :=
    fun r x hx h => hpole (h ▸ r.bij.mapsTo hx)
  have hdv : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g →
      DifferentiableOn ℂ (fun x => value (g x)) V := fun r x hx =>
    (r.hol x hx (hnp r x hx)).differentiableWithinAt
  have hbv : InjOn (fun x => value (g2 x)) V := fun x hx y hy e => by
    refine r2.bij.injOn hx hy ?_
    have e' : value (g2 x) = value (g2 y) := e
    rw [← pt_value (hnp r2 x hx), ← pt_value (hnp r2 y hy), e']
  set E := QuantumZipper.CA.univalentOPH hVo (hdv r2) hbv with hE
  have himg : ∀ x ∈ V, value (g1 x) ∈ (fun x => value (g2 x)) '' V := by
    intro x hx
    obtain ⟨y, hy, e⟩ := r2.bij.surjOn (r1.bij.mapsTo hx)
    exact ⟨y, hy, by simp only [e]⟩
  set h : ℂ → ℂ := fun x => E.symm (value (g1 x)) with hh
  have hm : ∀ x ∈ V, h x ∈ V := fun x hx => E.map_target (himg x hx)
  have he : ∀ x ∈ V, g2 (h x) = g1 x := by
    intro x hx
    have h5 := QuantumZipper.CA.univalentOPH_apply_symm_apply hVo (hdv r2) hbv (himg x hx)
    have e' : value (g2 (h x)) = value (g1 x) := h5
    rw [← pt_value (hnp r2 _ (hm x hx)), ← pt_value (hnp r1 x hx), e']
  have hhd : DifferentiableOn ℂ h V :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hVo (hdv r2) hbv).comp (hdv r1) himg
  have hbdry : ∀ x0 : ℂ, ∀ s : ℝ, (‖x0‖ = s ∧ (s = 1 ∨ s = ρ)) →
      Tendsto (fun x => ‖h x‖) (𝓝[V] x0) (𝓝 s) := by
    rintro x0 s ⟨hx0, hs⟩
    have hx0K : x0 ∈ closedRing M := (hsph s hs).1 (mem_sphere_zero_iff_norm.2 hx0)
    refine (tendsto_iff_ultrafilter _ _ _).2 fun F hF => ?_
    have hFV : ∀ᶠ x in (F : Filter ℂ), x ∈ V := hF self_mem_nhdsWithin
    have hmapK : ((F.map h : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓟 (closedRing M) := by
      refine le_principal_iff.2 ?_
      change ∀ᶠ x in (F : Filter ℂ), h x ∈ closedRing M
      filter_upwards [hFV] with x hx
      exact hcl ▸ subset_closure (hm x hx)
    obtain ⟨x', hx'K, hx'⟩ := hK.ultrafilter_le_nhds (F.map h) hmapK
    have hFx : Tendsto h (F : Filter ℂ) (𝓝[closedRing M] x') :=
      tendsto_nhdsWithin_iff.2 ⟨hx', hFV.mono fun x hx => hcl ▸ subset_closure (hm x hx)⟩
    have hA : Tendsto (fun x => g2 (h x)) (F : Filter ℂ) (𝓝 (g2 x')) := Filter.Tendsto.comp
      (show Tendsto g2 (𝓝[closedRing M] x') (𝓝 (g2 x')) from r2.cont x' hx'K) hFx
    have hB : Tendsto g1 (F : Filter ℂ) (𝓝 (g1 x0)) :=
      (r1.cont x0 hx0K).mono_left (hF.trans (nhdsWithin_mono _
        (show V ⊆ closedRing M from hcl ▸ subset_closure)))
    have heq : g2 x' = g1 x0 :=
      tendsto_nhds_unique_of_eventuallyEq hA hB (hFV.mono fun x hx => he x hx)
    have hx0Ω : g1 x0 ∉ Ω1 ∩ Ω2 :=
      r1.bd x0 hx0K (disjoint_left.1 (hsph s hs).2 (mem_sphere_zero_iff_norm.2 hx0))
    have hx'V : x' ∉ V := fun h => hx0Ω (heq ▸ r2.bij.mapsTo h)
    have hx'n : ‖x'‖ = 1 ∨ ‖x'‖ = ρ := by
      by_contra hc
      rw [not_or] at hc
      exact hx'V ⟨lt_of_le_of_ne hx'K.1 (Ne.symm hc.2), lt_of_le_of_ne hx'K.2 hc.1⟩
    have hs' : ‖x'‖ = s := by
      rcases hs with rfl | rfl
      · rcases hx'n with h | h
        · exact h
        · have a1 : g1 x0 ∉ Ω1 := c1.1 x0 hx0
          have a2 : g2 x' ∉ Ω2 := c2.2 x' h
          rw [heq] at a2
          exact absurd (h21 a2) a1
      · rcases hx'n with h | h
        · have a1 : g1 x0 ∉ Ω2 := c1.2 x0 hx0
          have a2 : g2 x' ∉ Ω1 := c2.1 x' h
          rw [heq] at a2
          exact absurd (h21 a1) a2
        · exact h
    exact hs' ▸ Filter.Tendsto.norm (show Tendsto h (F : Filter ℂ) (𝓝 x') from hx')
  -- the quotient `h x / x` has modulus one
  have hV0 : ∀ x ∈ V, x ≠ 0 := fun x hx => norm_pos_iff.1 (hρ0.trans hx.1)
  have hVc : IsPreconnected V := (isConnected_ring hM).isPreconnected
  have hmaxm : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q V →
      (∀ x0 ∈ closedRing M, x0 ∉ V → Tendsto (fun x => ‖q x‖) (𝓝[V] x0) (𝓝 1)) →
      ∀ x ∈ V, ‖q x‖ ≤ 1 := by
    intro q hq hlim x hx
    classical
    set N : ℂ → ℝ := fun x => if x ∈ V then ‖q x‖ else 1 with hN
    have hNc : ContinuousOn N (closedRing M) := by
      intro x0 hx0
      by_cases h : x0 ∈ V
      · have : N =ᶠ[𝓝 x0] fun x => ‖q x‖ := by
          filter_upwards [hVo.mem_nhds h] with y hy
          simp only [hN, if_pos hy]
        exact ((hq.differentiableAt (hVo.mem_nhds h)).continuousAt.norm.congr
          this.symm).continuousWithinAt
      · have hNx : N x0 = 1 := by simp only [hN, if_neg h]
        refine ContinuousWithinAt.mono (t := V ∪ Vᶜ) ?_ (by rw [union_compl_self]; exact subset_univ _)
        refine ContinuousWithinAt.union ?_ ?_
        · change Tendsto N (𝓝[V] x0) (𝓝 (N x0))
          rw [hNx]
          refine (hlim x0 hx0 h).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          simp only [hN, if_pos hy]
        · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun y hy => ?_) hNx
          exact if_neg hy
    obtain ⟨m, hmK, hmax⟩ := hK.exists_isMaxOn ⟨x, hcl ▸ subset_closure hx⟩ hNc
    have hNm : N m ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have hmV : m ∈ V := by
        by_contra h
        simp only [hN, if_neg h] at hgt
        exact lt_irrefl _ hgt
      have hmq : IsMaxOn (norm ∘ q) V m := by
        intro y hy
        have h6 : N y ≤ N m := hmax (show y ∈ closedRing M from hcl ▸ subset_closure hy)
        simp only [hN, if_pos hy, if_pos hmV] at h6
        exact h6
      have hcst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hVc hVo hq hmV hmq
      have h1K : (1 : ℂ) ∈ closedRing M := by
        change ρ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
        rw [norm_one]; exact ⟨hρ1.le, le_rfl⟩
      have h1V : (1 : ℂ) ∉ V := fun h => by
        have h' : ‖(1 : ℂ)‖ < 1 := h.2
        rw [norm_one] at h'
        exact lt_irrefl _ h'
      have : NeBot (𝓝[V] (1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ h1K)
      have hc' : Tendsto (fun y => ‖q y‖) (𝓝[V] (1 : ℂ)) (𝓝 ‖q m‖) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hcst hy]; rfl
      have := tendsto_nhds_unique hc' (hlim 1 h1K h1V)
      simp only [hN, if_pos hmV, this] at hgt
      exact lt_irrefl _ hgt
    have := hmax (show x ∈ closedRing M from hcl ▸ subset_closure hx)
    have h5 : N x ≤ N m := this
    simp only [hN, if_pos hx] at h5
    exact h5.trans (by simpa only [hN] using hNm)
  have hbn : ∀ x0 ∈ closedRing M, x0 ∉ V → ‖x0‖ = 1 ∨ ‖x0‖ = ρ := by
    intro x0 hx0 h
    by_contra hc
    rw [not_or] at hc
    exact h ⟨lt_of_le_of_ne hx0.1 (Ne.symm hc.2), lt_of_le_of_ne hx0.2 hc.1⟩
  set q : ℂ → ℂ := fun x => h x / x with hq
  have hqd : DifferentiableOn ℂ q V := hhd.div differentiableOn_id hV0
  have hqd' : DifferentiableOn ℂ (fun x => x / h x) V :=
    differentiableOn_id.div hhd fun x hx => hV0 _ (hm x hx)
  have hlimq : ∀ x0 ∈ closedRing M, x0 ∉ V → Tendsto (fun x => ‖q x‖) (𝓝[V] x0) (𝓝 1) := by
    intro x0 hx0 hxV
    have hs0 : ‖x0‖ ≠ 0 := (hρ0.trans_le hx0.1).ne'
    have h5 := (hbdry x0 ‖x0‖ ⟨rfl, hbn x0 hx0 hxV⟩).div
      (continuous_norm.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℂ => ‖x‖)
        (𝓝[V] x0) (𝓝 ‖x0‖)) hs0
    rw [div_self hs0] at h5
    exact h5.congr fun x => (norm_div _ _).symm
  have hlimq' : ∀ x0 ∈ closedRing M, x0 ∉ V →
      Tendsto (fun x => ‖x / h x‖) (𝓝[V] x0) (𝓝 1) := by
    intro x0 hx0 hxV
    have h5 := (hlimq x0 hx0 hxV).inv₀ one_ne_zero
    rw [inv_one] at h5
    refine h5.congr fun x => ?_
    rw [hq, ← norm_inv, inv_div]
  have hq1 : ∀ x ∈ V, ‖q x‖ = 1 := by
    intro x hx
    have a := hmaxm q hqd hlimq x hx
    have b := hmaxm _ hqd' hlimq' x hx
    refine le_antisymm a ?_
    have hpos : 0 < ‖q x‖ :=
      norm_pos_iff.2 (div_ne_zero (hV0 _ (hm x hx)) (hV0 x hx))
    have : ‖x / h x‖ = ‖q x‖⁻¹ := by rw [hq, ← norm_inv, inv_div]
    rw [this] at b
    exact (inv_le_one₀ hpos).1 b
  obtain ⟨x1, hx1⟩ := (isConnected_ring hM).nonempty
  have hqc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hVc hVo hqd hx1
    (fun y hy => by
      change ‖q y‖ ≤ ‖q x1‖
      rw [hq1 y hy, hq1 x1 hx1])
  set lam : ℂ := q x1 with hlam
  have hlam1 : ‖lam‖ = 1 := hq1 x1 hx1
  have hlin : ∀ x ∈ V, g1 x = g2 (lam * x) := by
    intro x hx
    have h5 : q x = lam := hqc hx
    rw [← he x hx, ← h5, hq]
    simp only [div_mul_cancel₀ _ (hV0 x hx)]
  have h1K : (1 : ℂ) ∈ closedRing M := by
    change ρ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
    rw [norm_one]; exact ⟨hρ1.le, le_rfl⟩
  have hne1 : NeBot (𝓝[V] (1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ h1K)
  have hlam2 : lam = 1 := by
    by_contra hl
    have hcis : cis (Complex.arg lam) = lam := by
      have := Complex.norm_mul_exp_arg_mul_I lam
      rwa [hlam1, Complex.ofReal_one, one_mul] at this
    have harg : Complex.arg lam ≠ 0 := fun h => hl (by
      rw [← hcis, h]; simp [cis])
    obtain ⟨y, hy, hyl⟩ : ∃ y ∈ Ioo 0 fullTurn, cis y = lam := by
      rcases lt_or_gt_of_ne harg with h | h
      · refine ⟨Complex.arg lam + 2 * π, ⟨?_, ?_⟩, ?_⟩
        · linarith [Complex.neg_pi_lt_arg lam, Real.pi_pos]
        · unfold fullTurn; linarith
        · refine Eq.trans ?_ hcis
          unfold cis
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          push_cast
          rw [Complex.exp_two_pi_mul_I, mul_one]
      · exact ⟨Complex.arg lam, ⟨h, lt_of_le_of_lt (Complex.arg_le_pi lam)
          (by unfold fullTurn; linarith [Real.pi_pos])⟩, hcis⟩
    obtain ⟨a, ha, hlim⟩ := fits y hy
    rw [hyl] at hlim
    have hmul : Tendsto (fun x => lam * x) (𝓝[V] 1) (𝓝[V] lam) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x => lam * x) (𝓝 1) (𝓝 (lam * 1)) :=
          (continuous_const.mul continuous_id).tendsto 1
        rw [mul_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : ρ < ‖x‖ ∧ ‖x‖ < 1 := hx
        change ρ < ‖lam * x‖ ∧ ‖lam * x‖ < 1
        rwa [norm_mul, hlam1, one_mul]
    have h5 : Tendsto (fun x => κ (g1 x)) (𝓝[V] 1) (𝓝 (cis a)) := by
      refine (hlim.comp hmul).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Function.comp_apply, hlin x hx]
    have h6 : cis a = 1 := tendsto_nhds_unique h5 n1
    unfold cis at h6
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
    have h7 : a = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have ha1 : (0 : ℝ) < n * (2 * π) := h7 ▸ ha.1
    have ha2 : (n : ℝ) * (2 * π) < 2 * π := h7 ▸ ha.2
    have hπ : (0 : ℝ) < 2 * π := by positivity
    have n1' : (0 : ℝ) < n := pos_of_mul_pos_left ha1 hπ.le
    have n2' : (n : ℝ) < 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hπ.le
      rw [one_mul] at this
      linarith
    have m1 : (0 : ℤ) < n := by exact_mod_cast n1'
    have m2 : n < 1 := by exact_mod_cast n2'
    omega
  have heq : EqOn g1 g2 V := fun x hx => by rw [hlin x hx, hlam2, one_mul]
  exact heq.of_subset_closure r1.cont r2.cont (hcl ▸ subset_closure) (hcl ▸ Subset.rfl)

/-! ### Components that move with a compact set -/

theorem isOpen_comp_compl {P : Type*} [TopologicalSpace P] (S : P → Set Sph)
    (hSc : ∀ p, IsClosed (S p)) (hS : ∀ K : Set Sph, IsCompact K → IsOpen {p | Disjoint K (S p)})
    (z0 : Sph) : IsOpen {q : P × Sph | q.2 ∈ connectedComponentIn (S q.1)ᶜ z0} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨p, y⟩ (hy : y ∈ connectedComponentIn (S p)ᶜ z0)
  set C := connectedComponentIn (S p)ᶜ z0 with hC
  have hCo : IsOpen C := (hSc p).isOpen_compl.connectedComponentIn
  have hz0S : z0 ∈ (S p)ᶜ := by
    by_contra h
    rw [hC, connectedComponentIn_eq_empty h] at hy
    exact hy
  have hz0 : z0 ∈ C := mem_connectedComponentIn hz0S
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hnb : ∀ y ∈ C, ∃ V : Set Sph, IsOpen V ∧ y ∈ V ∧ IsPreconnected (closure V) ∧
      closure V ⊆ C := by
    intro y hy
    obtain ⟨t, ht, htc, htC⟩ := exists_mem_nhds_isClosed_subset (hCo.mem_nhds hy)
    have hyt : y ∈ interior t := mem_interior_iff_mem_nhds.2 ht
    refine ⟨connectedComponentIn (interior t) y, isOpen_interior.connectedComponentIn,
      mem_connectedComponentIn hyt, isPreconnected_connectedComponentIn.closure, ?_⟩
    exact (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) htc).trans htC
  set A := {y : Sph | ∃ K : Set Sph, IsCompact K ∧ IsPreconnected K ∧ K ⊆ C ∧ z0 ∈ K ∧ K ∈ 𝓝 y}
    with hA
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro a ⟨K, h1, h2, h3, h4, h5⟩
    filter_upwards [eventually_mem_nhds_iff.2 h5] with b hb
    exact ⟨K, h1, h2, h3, h4, hb⟩
  have h0A : z0 ∈ A := by
    obtain ⟨V, hVo, hyV, hVp, hVC⟩ := hnb z0 hz0
    exact ⟨closure V, isClosed_closure.isCompact, hVp, hVC, subset_closure hyV,
      mem_of_superset (hVo.mem_nhds hyV) subset_closure⟩
  have hCA : C ⊆ A := by
    refine hCp.subset_of_closure_inter_subset hAo ⟨z0, hz0, h0A⟩ ?_
    rintro a ⟨haA, haC⟩
    obtain ⟨V, hVo, haV, hVp, hVC⟩ := hnb a haC
    obtain ⟨b, hbV, K, h1, h2, h3, h4, h5⟩ := mem_closure_iff.1 haA V hVo haV
    refine ⟨K ∪ closure V, h1.union isClosed_closure.isCompact,
      h2.union b (mem_of_mem_nhds h5) (subset_closure hbV) hVp, union_subset h3 hVC, Or.inl h4,
      mem_of_superset (hVo.mem_nhds haV) (subset_closure.trans subset_union_right)⟩
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := hCA hy
  have hd : Disjoint K (S p) :=
    disjoint_left.2 fun a ha => connectedComponentIn_subset _ _ (h3 ha)
  refine mem_of_superset (prod_mem_nhds ((hS K h1).mem_nhds hd) h5) ?_
  rintro ⟨p', y'⟩ ⟨hp', hy'⟩
  exact h2.subset_connectedComponentIn h4 (fun a ha => disjoint_left.1 hp' ha) hy'

theorem isOpen_range_disjoint {K : Set Sph} (hK : IsCompact K) :
    IsOpen {p : RawCurve | Disjoint K (range p)} := by
  have h : {p : RawCurve | Disjoint K (range p)} = {p : RawCurve | MapsTo p univ Kᶜ} := by
    ext p
    constructor
    · intro h u _ hu
      exact disjoint_left.1 h hu ⟨u, rfl⟩
    · intro h
      refine disjoint_left.2 fun a ha => ?_
      rintro ⟨u, rfl⟩
      exact h (mem_univ u) ha
  rw [h]
  exact ContinuousMap.isOpen_setOf_mapsTo isCompact_univ hK.isClosed.isOpen_compl

theorem isClosed_range_raw (p : RawCurve) : IsClosed (range p) :=
  (isCompact_range p.continuous).isClosed

/-! ### The trace of a curve given by a path -/

theorem range_subset_of_cost {f g : RawCurve} (h : matchCost f g = 0) : range f ⊆ range g := by
  letI := CurveBorel.sphMetric
  rintro _ ⟨u, rfl⟩
  rw [← (isClosed_range_raw g).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (f := f) (g := g) (r := ε) (by rw [h]; exact hε)
  exact ⟨g (e u), ⟨e u, rfl⟩, ((CurveBorel.dist_le_sdist _ _).trans
    (CurveBorel.le_mc f g e u)).trans_lt he⟩

theorem trace_ofRaw (p : RawCurve) : (Curve.ofRaw p).trace = range p := by
  set c := Curve.ofRaw p with hc
  have h1 : c.trace = range c.rep := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, (IGBlueprint.Lib.N17_2Chart.run_coe c ⟨u, hu⟩).symm⟩
    · rintro _ ⟨u, rfl⟩
      exact IGBlueprint.Lib.N17_2Chart.rep_mem_trace c u
  have h2 : Curve.ofRaw c.rep = Curve.ofRaw p := IGBlueprint.Lib.N17_2Chart.ofRaw_rep c
  rw [h1]
  exact Subset.antisymm
    (range_subset_of_cost (CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h2)))
    (range_subset_of_cost (CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h2.symm)))

theorem finish_mem_trace (c : Curve) : c.finish ∈ c.trace :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-! ### The path of a ray up to a time -/

theorem continuous_stubFun {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    Continuous fun u : ℝ => if u ≤ 0 then (0 : ℂ) else η (T + Real.log u) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases lt_trichotomy u 0 with hu | hu | hu
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Iio_mem_nhds hu] with v (hv : v < 0)
    rw [if_pos hv.le]
  · subst hu
    rw [ContinuousAt, if_pos le_rfl, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h0 ε hε)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.exp_pos (N - T))] with v hv
    split_ifs with h
    · simpa using hε
    · have hv0 : 0 < v := not_le.1 h
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hv0.le] at hv
      have := (Real.log_lt_iff_lt_exp hv0).2 hv
      exact hN _ (by linarith)
  · have h : ContinuousAt (fun v : ℝ => η (T + Real.log v)) u :=
      hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hu.ne'))
    refine h.congr ?_
    filter_upwards [Ioi_mem_nhds hu] with v (hv : 0 < v)
    rw [if_neg (not_le.2 hv)]

noncomputable def stubPath (η : ℝ → ℂ) (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    RawCurve :=
  ⟨fun u => pt (if (u : ℝ) ≤ 0 then 0 else η (T + Real.log u)),
    isOpenEmbedding_pt.continuous.comp
      ((continuous_stubFun hη h0 T).comp continuous_subtype_val)⟩

theorem stubPath_apply {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ)
    (u : unitInterval) : stubPath η hη h0 T u =
      if (u : ℝ) ≤ 0 then pt 0 else pt (η (T + Real.log u)) := by
  change pt (if (u : ℝ) ≤ 0 then 0 else η (T + Real.log u)) = _
  split_ifs <;> rfl

theorem range_stubPath {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    range (stubPath η hη h0 T) = pt '' insert 0 (η '' Iic T) := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    rw [stubPath_apply]
    split_ifs with h
    · exact ⟨0, mem_insert _ _, rfl⟩
    · refine ⟨_, mem_insert_of_mem _ ⟨T + Real.log u, ?_, rfl⟩, rfl⟩
      have := Real.log_nonpos (not_le.1 h).le u.2.2
      exact mem_Iic.2 (by linarith)
  · rintro _ ⟨z, hz, rfl⟩
    rcases mem_insert_iff.1 hz with rfl | ⟨s, hs, rfl⟩
    · refine ⟨0, ?_⟩
      rw [stubPath_apply, if_pos (le_of_eq (by rfl))]
    · have hu : Real.exp (s - T) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by have := mem_Iic.1 hs; linarith)⟩
      refine ⟨⟨_, hu⟩, ?_⟩
      rw [stubPath_apply]
      change (if Real.exp (s - T) ≤ 0 then pt 0 else pt (η (T + Real.log (Real.exp (s - T))))) = _
      rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]

theorem prefixTo_eq_ofRaw {e : PlaneRay} (hη : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (T : ℝ) : e.prefixTo T = Curve.ofRaw (stubPath e.η hη h0 T) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => stubPath_apply hη h0 T u

/-! ### Limits along an open set, through a dense sequence -/

theorem tendsto_inverse_iff {f : SphereMap} {U : Set Sph} (hf : Extended f disc U) {S : Set ℂ}
    (hS : IsOpen S) {F : ℂ → Sph} (hF : ContinuousOn F S) (hm : MapsTo F S U) (zs c : ℂ)
    {d : ℕ → ℂ} (hd : DenseRange d) :
    Tendsto (fun x => value (InverseOn f disc (F x))) (𝓝[S] zs) (𝓝 c) ↔
      ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ S → dist (d n) zs < 1 / (k + 1) →
        ∃ w ∈ closedBall (0 : ℂ) 1, dist w c ≤ 1 / (m + 1) ∧ f (pt w) = F (d n) := by
  have hb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨hc, hbij, -, hbd⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hb hf
  rw [hcl] at hc hbd
  have hinv : ∀ x ∈ S, ∃ w ∈ ball (0 : ℂ) 1, f (pt w) = F x ∧
      value (InverseOn f disc (F x)) = w := by
    intro x hx
    obtain ⟨w, hw, hfw⟩ := hbij.surjOn (hm hx)
    have hex : ∃ y, y ∈ disc ∧ f y = F x := ⟨pt w, mem_image_of_mem pt hw, hfw⟩
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
    obtain ⟨w', hw', he⟩ := h1
    refine ⟨w', hw', ?_, ?_⟩
    · rw [he]; exact h2
    · unfold InverseOn
      rw [← he]; rfl
  constructor
  · intro h m
    have hm' : (0 : ℝ) < 1 / (m + 1) := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 h _ hm'
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun n hn hdist => ?_⟩
    obtain ⟨w, hw, hfw, hv⟩ := hinv _ hn
    have := hδ' hn (hdist.trans hk)
    rw [hv] at this
    exact ⟨w, ball_subset_closedBall hw, this.le, hfw⟩
  · intro h
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h m
    refine ⟨1 / (k + 1), by positivity, fun x hx hdist => ?_⟩
    obtain ⟨w, hw, hfw, hv⟩ := hinv x hx
    rw [hv]
    set C := (fun w => f (pt w)) '' (closedBall c (1 / (m + 1)) ∩ closedBall 0 1) with hC
    have hCc : IsClosed C :=
      (((isCompact_closedBall _ _).inter_left isClosed_closedBall).image_of_continuousOn
        (hc.mono inter_subset_right)).isClosed
    have hFx : F x ∈ C := by
      set T := S ∩ ball zs (1 / (k + 1)) with hT
      have hTo : IsOpen T := hS.inter isOpen_ball
      have hxT : x ∈ T := ⟨hx, hdist⟩
      have hxc : x ∈ closure (T ∩ range d) := hd.open_subset_closure_inter hTo hxT
      have : NeBot (𝓝[T ∩ range d] x) := mem_closure_iff_nhdsWithin_neBot.1 hxc
      have ht : Tendsto F (𝓝[T ∩ range d] x) (𝓝 (F x)) :=
        ((hF.continuousAt (hS.mem_nhds hx)).tendsto).mono_left nhdsWithin_le_nhds
      refine hCc.mem_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨⟨hyS, hyb⟩, n, rfl⟩ := hy
      obtain ⟨w', hw', hdw, hfw'⟩ := hk n hyS hyb
      exact ⟨w', ⟨hdw, hw'⟩, hfw'⟩
    obtain ⟨w', ⟨hw'1, hw'2⟩, hfw'⟩ := hFx
    have hw'b : w' ∈ ball (0 : ℂ) 1 := by
      by_contra hn
      refine hbd w' hw'2 hn ?_
      rw [show f (pt w') = F x from hfw']
      exact hm hx
    have : w' = w := hbij.injOn hw'b hw (hfw'.trans hfw.symm)
    rw [this] at hw'1
    exact (mem_closedBall.1 hw'1).trans_lt hm'

/-! ### Derivatives at the centre as circle integrals -/

theorem value_invert (p : Sph) : value (invert p) = (value p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty =>
    change (0 : ℂ) = (0 : ℂ)⁻¹
    rw [inv_zero]
  | coe z =>
    change value (if z = 0 then pole else pt z⁻¹) = z⁻¹
    split_ifs with h
    · rw [h, inv_zero]; rfl
    · rfl

noncomputable def circleD (h : ℂ → ℂ) : ℂ :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), 1 / 2), ((z - 0) ^ 2)⁻¹ • h z

theorem circleD_congr {h h' : ℂ → ℂ} (he : EqOn h h' (closedBall 0 1)) :
    circleD h = circleD h' := by
  unfold circleD
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
  have hz' : z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_sphere] at hz
    rw [mem_closedBall, hz]; norm_num
  simp only [he hz']

theorem circleD_eq_deriv {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1)) :
    circleD h = deriv h 0 :=
  Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable isOpen_ball
    (closedBall_subset_ball (by norm_num)) hd (mem_ball_self (by norm_num))

theorem circleD_value {f : SphereMap} {U : Set Sph} (hf : Extended f disc U) (hU : pole ∉ U) :
    circleD (fun z => value (f (pt z))) = deriv (localCoord f) 0 := by
  refine circleD_eq_deriv fun z hz => ?_
  have hz' : pt z ∈ disc := mem_image_of_mem pt hz
  refine (hf.1.2.2.2.2 z hz' fun h => hU ?_).differentiableWithinAt
  rw [← h]
  exact hf.1.2.2.1.mapsTo hz'

theorem circleD_invValue {f : SphereMap} {U : Set Sph} (hf : Extended f disc U)
    (h0 : f (pt 0) = pole) (hU : pt 0 ∉ U) :
    circleD (fun z => (value (f (pt z)))⁻¹) = deriv (localCoord (invert ∘ f)) 0 := by
  have he : localCoord (invert ∘ f) = fun z => (value (f (pt z)))⁻¹ := by
    funext z
    exact value_invert _
  rw [he]
  have hb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  obtain ⟨hc, hbij, hh, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hb hf
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine circleD_eq_deriv ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds h0b)).1 ⟨?_, ?_⟩)
  · rintro z ⟨hz, hz0 : z ≠ 0⟩
    have hp : f (pt z) ≠ pole := fun h => hz0 (hbij.injOn hz h0b (h.trans h0.symm))
    have h0' : value (f (pt z)) ≠ 0 := fun h => hU (by
      have := hbij.mapsTo hz
      have e := pt_value hp
      rw [h] at e
      rwa [e])
    exact ((hh z hz hp).inv h0').differentiableWithinAt
  · have hco : ContinuousAt (fun z => f (pt z)) 0 :=
      (hc.mono subset_closure).continuousAt (isOpen_ball.mem_nhds h0b)
    have hne : f (pt 0) ≠ pt 0 := by
      rw [h0]; exact (pt_ne_pole 0).symm
    have := ContinuousAt.comp (f := fun z : ℂ => f (pt z)) (x := (0 : ℂ)) (continuousAt_invValue hne) hco
    exact this.congr (Eventually.of_forall fun z => rfl)

/-! ### The ring and its strip -/

theorem map_strip_nhds (M : ℝ) (w0 : ℂ) :
    map (fun w => Complex.exp (w - M)) (𝓝[{w : ℂ | w.re ∈ Ioo 0 M}] w0) =
      𝓝[AnnularCut.ring M] (Complex.exp (w0 - M)) := by
  have hpre : (fun w : ℂ => Complex.exp (w - M)) ⁻¹' AnnularCut.ring M =
      {w : ℂ | w.re ∈ Ioo 0 M} := by
    ext w
    change (Real.exp (-M) < ‖Complex.exp (w - M)‖ ∧ ‖Complex.exp (w - M)‖ < 1) ↔
      (0 < w.re ∧ w.re < M)
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp,
      Real.exp_lt_one_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hd : HasStrictDerivAt (fun w : ℂ => Complex.exp (w - M))
      (Complex.exp (w0 - M) * 1) w0 :=
    (Complex.hasStrictDerivAt_exp (w0 - M)).comp w0 ((hasStrictDerivAt_id w0).sub_const _)
  have hm := hd.map_nhds_eq (mul_ne_zero (Complex.exp_ne_zero _) one_ne_zero)
  rw [← hpre, nhdsWithin, nhdsWithin, ← comap_principal, Filter.push_pull, hm]

theorem tendsto_strip_iff (M : ℝ) (w0 : ℂ) {β : Type*} (g : ℂ → β) (l : Filter β) :
    Tendsto (fun w => g (Complex.exp (w - M))) (𝓝[{w : ℂ | w.re ∈ Ioo 0 M}] w0) l ↔
      Tendsto g (𝓝[AnnularCut.ring M] (Complex.exp (w0 - M))) l := by
  rw [← map_strip_nhds M w0, tendsto_map'_iff]
  rfl

theorem isOpen_strip (M : ℝ) : IsOpen {w : ℂ | w.re ∈ Ioo 0 M} :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem exp_strip_mem {M : ℝ} {w : ℂ} (hw : w.re ∈ Ioo 0 M) :
    Complex.exp (w - M) ∈ AnnularCut.ring M := by
  have h1 := hw.1
  have h2 := hw.2
  change Real.exp (-M) < ‖Complex.exp (w - M)‖ ∧ ‖Complex.exp (w - M)‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp, Real.exp_lt_one_iff]
  exact ⟨by linarith, by linarith⟩

theorem ringMap_of_extended {M : ℝ} (hM : 0 < M) {Ω : Set Sph} {f : SphereMap}
    (hf : Extended f (pt '' AnnularCut.ring M) Ω) : RingMap M Ω (fun z => f (pt z)) := by
  have hcl := closure_ring hM
  have hb : closure (AnnularCut.ring M) ⊆ closedBall 0 1 := by
    rw [hcl]; exact fun x hx => mem_closedBall_zero_iff.2 hx.2
  obtain ⟨hc, hbij, hh, hbd⟩ := ext_facts (isOpen_ring M) hb hf
  rw [hcl] at hc hbd
  exact ⟨hc, hbij, hh, hbd⟩

/-! ### Charts of the closed disc and of the closed ring -/

abbrev K1 : Type := closedBall (0 : ℂ) 1

abbrev K2 : Type := unitInterval × sphere (0 : ℂ) 1

noncomputable def proj (x : ℂ) : K1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : (0 : ℝ) < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

theorem continuous_proj : Continuous proj := by
  refine Continuous.subtype_mk ?_ _
  refine ((continuous_const.max continuous_norm).inv₀ fun x => ?_).smul continuous_id
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem proj_val {x : ℂ} (h : x ∈ closedBall (0 : ℂ) 1) : (proj x : ℂ) = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left (mem_closedBall_zero_iff.1 h), inv_one, one_smul]

theorem proj_coe (w : K1) : proj (w : ℂ) = w := Subtype.ext (proj_val w.2)

noncomputable def dirS (z : ℂ) : sphere (0 : ℂ) 1 :=
  ⟨if z = 0 then 1 else ‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm]
    split_ifs with h
    · exact norm_one
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem measurable_dirS : Measurable dirS := by
  refine Measurable.subtype_mk ?_
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (measurable_norm.inv.smul measurable_id)

theorem continuousOn_dirS : ContinuousOn dirS {z | z ≠ 0} := by
  rw [continuousOn_iff_continuous_restrict]
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun z : {z : ℂ | z ≠ 0} => ‖(z : ℂ)‖⁻¹ • (z : ℂ) :=
    ((continuous_subtype_val.norm).inv₀ fun z => norm_ne_zero_iff.2 z.2).smul
      continuous_subtype_val
  refine h.congr fun z => ?_
  exact (if_neg z.2).symm

noncomputable def rc (L : ℝ) (z : ℂ) : K2 :=
  (projIcc 0 1 zero_le_one (-Real.log ‖z‖ / Real.exp L), dirS z)

theorem measurable_rc : Measurable fun p : ℝ × ℂ => rc p.1 p.2 := by
  refine Measurable.prodMk ?_ (measurable_dirS.comp measurable_snd)
  refine continuous_projIcc.measurable.comp (Measurable.div ?_ ?_)
  · exact ((Real.measurable_log.comp measurable_snd.norm)).neg
  · exact Real.measurable_exp.comp measurable_fst

theorem continuousOn_rc (L : ℝ) : ContinuousOn (rc L) {z | z ≠ 0} := by
  refine ContinuousOn.prodMk ?_ continuousOn_dirS
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div_const ?_ _)
  exact ((continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz)).neg

theorem continuousOn_rc2 {P : Type*} [TopologicalSpace P] {l : P → ℝ} (hl : Continuous l) :
    ContinuousOn (fun p : P × ℂ => rc (l p.1) p.2) {p | p.2 ≠ 0} := by
  refine ContinuousOn.prodMk ?_
    (continuousOn_dirS.comp continuous_snd.continuousOn fun p hp => hp)
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div ?_ ?_ fun p _ => ?_)
  · exact ((continuous_snd.norm.continuousOn.log fun p hp => norm_ne_zero_iff.2 hp)).neg
  · exact (Real.continuous_exp.comp (hl.comp continuous_fst)).continuousOn
  · exact (Real.exp_pos _).ne'

noncomputable def ringPt (M : ℝ) (p : K2) : ℂ := Real.exp (-M * (p.1 : ℝ)) • (p.2 : ℂ)

theorem continuous_ringPt (M : ℝ) : Continuous (ringPt M) := by
  unfold ringPt
  fun_prop

theorem ringPt_mem {M : ℝ} (hM : 0 < M) (p : K2) : ringPt M p ∈ closedRing M := by
  have h1 : ‖ringPt M p‖ = Real.exp (-M * (p.1 : ℝ)) := by
    unfold ringPt
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (-M) ≤ ‖ringPt M p‖ ∧ ‖ringPt M p‖ ≤ 1
  rw [h1]
  refine ⟨Real.exp_le_exp.2 ?_, Real.exp_le_one_iff.2 ?_⟩
  · have := mul_le_mul_of_nonneg_left p.1.2.2 hM.le
    linarith
  · have := mul_nonneg hM.le p.1.2.1
    linarith

theorem ringPt_rc {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z ∈ closedRing M) :
    ringPt M (rc (Real.log M) z) = z := by
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hlog1 : -M ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz0).2 hz.1
  have hlog2 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz0.le hz.2
  have hr : -Real.log ‖z‖ / M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hM.le, (div_le_one hM).2 (by linarith)⟩
  unfold ringPt rc
  dsimp only
  rw [Real.exp_log hM, projIcc_of_mem zero_le_one hr]
  change Real.exp (-M * (-Real.log ‖z‖ / M)) • (if z = 0 then (1 : ℂ) else ‖z‖⁻¹ • z) = z
  rw [if_neg hzne, show -M * (-Real.log ‖z‖ / M) = Real.log ‖z‖ by field_simp,
    Real.exp_log hz0, smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]

theorem isClosed_hit (r : ℝ) :
    IsClosed {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} := by
  have h : IsClosed {q : (C(K1, Sph) × ℂ × Sph) × K1 |
      dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    have h1 : Continuous fun q : (C(K1, Sph) × ℂ × Sph) × K1 => dist (q.2 : ℂ) q.1.2.1 :=
      (continuous_subtype_val.comp continuous_snd).dist
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    refine IsClosed.inter (isClosed_le h1 continuous_const) (isClosed_eq ?_ ?_)
    · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
  have e : {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} =
      Prod.fst '' {q : (C(K1, Sph) × ℂ × Sph) × K1 |
        dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    ext p
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(p, w), hw, rfl⟩
    · rintro ⟨⟨p', w⟩, hw, rfl⟩
      exact ⟨w, hw⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

/-! ### The Borel code of the cut condition -/

set_option maxHeartbeats 1000000 in
attribute [local irreducible] rc proj exteriorTipM in
theorem cutBorel : CutBorel := by
  letI := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI : PolishSpace Sph := inferInstance
  haveI : PolishSpace RawCurve := inferInstance
  haveI : PolishSpace C(K1, Sph) := inferInstance
  haveI : PolishSpace C(K2, Sph) := inferInstance
  haveI : PolishSpace C(ℝ, ℂ) := inferInstance
  letI : MeasurableSpace RawCurve := borel _
  haveI : BorelSpace RawCurve := ⟨rfl⟩
  set d : ℕ → ℂ := denseSeq ℂ with hd
  set du : ℕ → unitInterval := denseSeq unitInterval with hdu
  set P1 : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.1 with hP1
  set P2 : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.2.1 with hP2
  set S : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.2.2 with hS
  set G : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph) := fun x => x.2.2.1.1 with hG
  set F : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K2, Sph) := fun x => x.2.2.1.2.1 with hF
  set E : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph) := fun x => x.2.2.1.2.2 with hE
  set η : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(ℝ, ℂ) := fun x => x.2.2.2 with hη
  have mP1 : Measurable P1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have mP2 : Measurable P2 :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have mS : Measurable S :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have mG : Measurable G :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have mF : Measurable F := measurable_fst.comp
    (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have mE : Measurable E := measurable_snd.comp
    (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have mη : Measurable η := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have mobs : Measurable fun I : AnnularCut =>
      (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) := comap_measurable _
  have mI : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) => x.1.1 :=
    measurable_fst.comp measurable_fst
  have mpaths : Measurable fun I : AnnularCut => I.outer.paths := by
    have h1 : Measurable fun M : OuterObservation =>
        (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots) := comap_measurable _
    exact (measurable_fst.comp h1).comp (measurable_fst.comp mobs)
  have mstub : Measurable fun I : AnnularCut => I.stub :=
    measurable_fst.comp (measurable_snd.comp mobs)
  have mtime : Measurable fun I : AnnularCut => I.time :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp mobs))
  have mmod : Measurable fun I : AnnularCut => I.modulus :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mobs)))
  have mdrv : Measurable fun I : AnnularCut => I.driver := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mobs))))
  have mU : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) => x.1.2 :=
    measurable_snd.comp measurable_fst
  set T : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℝ := fun x => x.1.1.time with hT
  set M : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℝ := fun x => x.1.1.modulus with hMdef
  have mT : Measurable T := mtime.comp mI
  have mM : Measurable M := mmod.comp mI
  -- the open sets of the three codes
  set VG : Set ((RawCurve × RawCurve) × ℂ) := {p | p.2 ∈ ball (0 : ℂ) 1} with hVG
  set ClG : Set ((RawCurve × RawCurve) × ℂ) := {p | p.2 ∈ closedBall (0 : ℂ) 1} with hClG
  set OG : Set ((RawCurve × RawCurve) × Sph) :=
    {p | p.2 ∈ connectedComponentIn (range p.1.1 ∪ range p.1.2)ᶜ (pt 0)} with hOG
  set VF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ) :=
    {p | p.2 ∈ AnnularCut.ring (Real.exp p.1.2)} with hVF
  set ClF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ) :=
    {p | p.2 ∈ closedRing (Real.exp p.1.2)} with hClF
  set OF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × Sph) :=
    {p | p.2 ∈ connectedComponentIn (range p.1.1.1 ∪ range p.1.1.2.1)ᶜ (pt 0) ∧
      p.2 ∈ connectedComponentIn (range p.1.1.2.2)ᶜ pole} with hOF
  set VE : Set (RawCurve × ℂ) := {p | p.2 ∈ ball (0 : ℂ) 1} with hVE
  set ClE : Set (RawCurve × ℂ) := {p | p.2 ∈ closedBall (0 : ℂ) 1} with hClE
  set OE : Set (RawCurve × Sph) := {p | p.2 ∈ connectedComponentIn (range p.1)ᶜ pole} with hOE
  have hOGo : IsOpen OG := by
    refine isOpen_comp_compl (fun p : RawCurve × RawCurve => range p.1 ∪ range p.2)
      (fun p => (isClosed_range_raw _).union (isClosed_range_raw _)) (fun K hK => ?_) (pt 0)
    have e : {p : RawCurve × RawCurve | Disjoint K (range p.1 ∪ range p.2)} =
        (Prod.fst ⁻¹' {p : RawCurve | Disjoint K (range p)}) ∩
          (Prod.snd ⁻¹' {p : RawCurve | Disjoint K (range p)}) := by
      ext p
      exact disjoint_union_right
    rw [e]
    exact ((isOpen_range_disjoint hK).preimage continuous_fst).inter
      ((isOpen_range_disjoint hK).preimage continuous_snd)
  have hOEo : IsOpen OE := isOpen_comp_compl (fun p : RawCurve => range p)
    (fun p => isClosed_range_raw _) (fun K hK => isOpen_range_disjoint hK) pole
  have hOFo : IsOpen OF := by
    have h1 : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × Sph =>
        (((p.1.1.1, p.1.1.2.1), p.2) : (RawCurve × RawCurve) × Sph) := by fun_prop
    have h2 : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × Sph =>
        ((p.1.1.2.2, p.2) : RawCurve × Sph) := by fun_prop
    exact (hOGo.preimage h1).inter (hOEo.preimage h2)
  have cG : MeasurableSet (Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG) :=
    meas_code (W := univ) isOpen_univ (continuous_proj.comp continuous_snd).continuousOn
      (continuous_proj.measurable.comp measurable_snd)
      (isOpen_ball.preimage continuous_snd) (isClosed_closedBall.preimage continuous_snd)
      (subset_univ _) (subset_univ _) hOGo
  have cE : MeasurableSet (Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE) :=
    meas_code (W := univ) isOpen_univ (continuous_proj.comp continuous_snd).continuousOn
      (continuous_proj.measurable.comp measurable_snd)
      (isOpen_ball.preimage continuous_snd) (isClosed_closedBall.preimage continuous_snd)
      (subset_univ _) (subset_univ _) hOEo
  have cF : MeasurableSet
      (Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF) := by
    have hexp : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
        Real.exp p.1.2 := by fun_prop
    have hlo : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
        Real.exp (-Real.exp p.1.2) := Real.continuous_exp.comp hexp.neg
    refine meas_code (W := {p | p.2 ≠ 0}) (isOpen_ne.preimage continuous_snd)
      (continuousOn_rc2 (P := (RawCurve × RawCurve × RawCurve) × ℝ) continuous_snd)
      (measurable_rc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      ?_ ?_ ?_ ?_ hOFo
    · exact (isOpen_lt hlo continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    · exact (isClosed_le hlo continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const)
    · exact fun p hp => norm_pos_iff.1 ((Real.exp_pos _).trans hp.1)
    · exact fun p hp => norm_pos_iff.1 ((Real.exp_pos _).trans_le hp.1)
  -- the conditions
  set c1 := {x | Curve.ofRaw (P1 x) = x.1.1.outer.paths.1} with hc1
  set c2 := {x | Curve.ofRaw (P2 x) = x.1.1.outer.paths.2} with hc2
  set c3 := {x | Curve.ofRaw (S x) = x.1.1.stub} with hc3
  set c4 := {x | ((P1 x, P2 x), G x) ∈
    Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG} with hc4
  set c5 := {x | G x (proj 0) = pt 0} with hc5
  set c6 := {x | 0 < (circleD fun z => value (G x (proj z))).re ∧
    (circleD fun z => value (G x (proj z))).im = 0} with hc6
  set c7 := {x | (((P1 x, P2 x, S x), Real.log (M x)), F x) ∈
    Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF} with hc7
  set c8 := {x | (S x, E x) ∈ Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE} with hc8
  set c9 := {x | E x (proj 0) = pole} with hc9
  set c10 := {x | circleD (fun z => (value (E x (proj z)))⁻¹) = (Real.exp (-T x) : ℂ)} with hc10
  set c11 := {x | ∀ q : ℚ, η x q = exteriorTipM x.1.2 q} with hc11
  set c12 := {x | S x 0 = pt 0 ∧ ∀ n, 0 < (du n : ℝ) →
    S x (du n) = pt (η x (T x + Real.log (du n)))} with hc12
  set c13 := {x | ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ AnnularCut.ring (M x) →
    dist (d n) 1 < 1 / (k + 1) → ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧
      G x w = F x (rc (Real.log (M x)) (d n))} with hc13
  set c14 := {x | ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ {w : ℂ | w.re ∈ Ioo 0 (M x)} →
    dist (d n) (x.1.1.driver * Complex.I) < 1 / (k + 1) → ∃ w : K1,
      dist (w : ℂ) (cis (-fracTurn (x.1.2 (T x)))) ≤ 1 / (m + 1) ∧
      E x w = F x (rc (Real.log (M x)) (Complex.exp (d n - M x)))} with hc14
  have m1 : MeasurableSet c1 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mP1)
      (measurable_fst.comp (mpaths.comp mI))
  have m2 : MeasurableSet c2 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mP2)
      (measurable_snd.comp (mpaths.comp mI))
  have m3 : MeasurableSet c3 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mS) (mstub.comp mI)
  have m4 : MeasurableSet c4 := ((mP1.prodMk mP2).prodMk mG) cG
  have eG : ∀ z : ℂ, Measurable fun x => G x (proj z) := fun z =>
    (continuous_eval_const (proj z)).measurable.comp mG
  have eE : ∀ z : ℂ, Measurable fun x => E x (proj z) := fun z =>
    (continuous_eval_const (proj z)).measurable.comp mE
  have m5 : MeasurableSet c5 := measurableSet_eq_fun (eG 0) measurable_const
  have mD : ∀ {H : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph)}, Measurable H →
      ∀ {φ : Sph → ℂ}, Measurable φ → Measurable fun x => circleD (fun z => φ (H x (proj z))) := by
    intro H hH φ hφ
    unfold circleD
    refine (continuous_const_smul ((2 * π * Complex.I : ℂ)⁻¹)).measurable.comp
      (meas_circ _ _ (fun x z => ((z - 0) ^ 2)⁻¹ • φ (H x (proj z))) ?_)
    have hev : Measurable fun p : C(K1, Sph) × ℝ =>
        p.1 (proj (circleMap 0 (1 / 2) p.2)) :=
      (continuous_eval.comp (continuous_fst.prodMk
        ((continuous_proj.comp (continuous_circleMap _ _)).comp continuous_snd))).measurable
    have hg : Measurable fun p : _ × ℝ => φ ((H p.1) (proj (circleMap 0 (1 / 2) p.2))) := by
      exact hφ.comp (hev.comp ((hH.comp measurable_fst).prodMk measurable_snd))
    have hk : Measurable fun p : ((AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
        (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ))) × ℝ =>
        ((circleMap 0 (1 / 2) p.2 - 0) ^ 2)⁻¹ :=
      ((((continuous_circleMap _ _).measurable.comp measurable_snd).sub_const _).pow_const _).inv
    exact hk.smul hg
  have m6 : MeasurableSet c6 := by
    have h := mD mG measurable_value
    exact (measurableSet_lt measurable_const (Complex.measurable_re.comp h)).inter
      (measurableSet_eq_fun (Complex.measurable_im.comp h) measurable_const)
  have m7 : MeasurableSet c7 :=
    (((mP1.prodMk (mP2.prodMk mS)).prodMk (Real.measurable_log.comp mM)).prodMk mF) cF
  have m8 : MeasurableSet c8 := (mS.prodMk mE) cE
  have m9 : MeasurableSet c9 := measurableSet_eq_fun (eE 0) measurable_const
  have m10 : MeasurableSet c10 := by
    have h := mD mE (φ := fun y => (value y)⁻¹) measurable_value.inv
    exact measurableSet_eq_fun h
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp mT.neg))
  have mcoe : Measurable fun U : C(ℝ, ℝ) => (U : ℝ → ℝ) :=
    Measurable.of_eval fun t => (continuous_eval_const t).measurable
  have m11 : MeasurableSet c11 := by
    rw [hc11, setOf_forall]
    refine MeasurableSet.iInter fun q => measurableSet_eq_fun ?_ ?_
    · exact (continuous_eval_const (q : ℝ)).measurable.comp mη
    · exact (measurable_exteriorTipM _).comp (mcoe.comp mU)
  have m12 : MeasurableSet c12 := by
    have e : c12 = {x | S x 0 = pt 0} ∩ ⋂ n : ℕ, {x | 0 < (du n : ℝ) →
        S x (du n) = pt (η x (T x + Real.log (du n)))} := by
      ext x
      simp only [hc12, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [e]
    refine MeasurableSet.inter (measurableSet_eq_fun
      ((continuous_eval_const 0).measurable.comp mS) measurable_const)
      (MeasurableSet.iInter fun n => ?_)
    by_cases hn : 0 < (du n : ℝ)
    · simp only [hn, true_implies]
      refine measurableSet_eq_fun ((continuous_eval_const (du n)).measurable.comp mS)
        (isOpenEmbedding_pt.continuous.measurable.comp ?_)
      have hev : Measurable fun p : C(ℝ, ℂ) × ℝ => p.1 p.2 :=
        (continuous_eval.measurable)
      exact hev.comp (mη.prodMk (mT.add_const _))
    · simp only [hn, false_implies, setOf_true, MeasurableSet.univ]
  have mring : ∀ n, MeasurableSet {x | d n ∈ AnnularCut.ring (M x)} := fun n =>
    (measurableSet_lt (Real.measurable_exp.comp mM.neg) measurable_const).inter
      (MeasurableSet.const _)
  have mstrip : ∀ n, MeasurableSet {x | d n ∈ {w : ℂ | w.re ∈ Ioo 0 (M x)}} := fun n =>
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_const).inter
      (measurableSet_lt measurable_const mM)
  have mFev : ∀ {z : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℂ}, Measurable z →
      Measurable fun x => F x (rc (Real.log (M x)) (z x)) := by
    intro z hz
    have hev : Measurable fun p : C(K2, Sph) × K2 => p.1 p.2 := continuous_eval.measurable
    exact hev.comp (mF.prodMk (measurable_rc.comp ((Real.measurable_log.comp mM).prodMk hz)))
  have mhit : ∀ (r : ℝ) {H : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph)}, Measurable H →
      ∀ {c : _ → ℂ}, Measurable c → ∀ {y : _ → Sph}, Measurable y →
      MeasurableSet {x | ∃ w : K1, dist (w : ℂ) (c x) ≤ r ∧ H x w = y x} := by
    intro r H hH c hc y hy
    exact (hH.prodMk (hc.prodMk hy)) (isClosed_hit r).measurableSet
  have hlim : ∀ (A : ℕ → Set ((AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ))))
      (B : ℕ → ℕ → Set _) (C : ℕ → ℕ → Set _), (∀ n, MeasurableSet (A n)) →
      (∀ k n, MeasurableSet (B k n)) → (∀ m n, MeasurableSet (C m n)) →
      MeasurableSet {x | ∀ m, ∃ k, ∀ n, x ∈ A n → x ∈ B k n → x ∈ C m n} := by
    intro A B C hA hB hC
    have e : {x | ∀ m, ∃ k, ∀ n, x ∈ A n → x ∈ B k n → x ∈ C m n} =
        ⋂ m, ⋃ k, ⋂ n, (A n)ᶜ ∪ ((B k n)ᶜ ∪ C m n) := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_union, mem_compl_iff,
        ← imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      (hA n).compl.union ((hB k n).compl.union (hC m n))
  have m13 : MeasurableSet c13 :=
    hlim _ (fun k n => {_x | dist (d n) 1 < 1 / (k + 1)})
      (fun m n => {x | ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧
        G x w = F x (rc (Real.log (M x)) (d n))}) mring (fun k n => MeasurableSet.const _)
      (fun m n => mhit _ mG measurable_const (mFev measurable_const))
  have m14 : MeasurableSet c14 := by
    have mc : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
        (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) =>
        cis (-fracTurn (x.1.2 (T x))) := by
      have hev : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := continuous_eval.measurable
      have hcis : Measurable cis := by
        unfold cis
        fun_prop
      have hfr : Measurable fracTurn := by
        unfold fracTurn
        exact Complex.measurable_arg.comp hcis
      exact hcis.comp (hfr.comp (hev.comp (mU.prodMk mT))).neg
    refine hlim _ (fun k n => {x | dist (d n) (x.1.1.driver * Complex.I) < 1 / (k + 1)})
      (fun m n => {x | ∃ w : K1, dist (w : ℂ) (cis (-fracTurn (x.1.2 (T x)))) ≤ 1 / (m + 1) ∧
        E x w = F x (rc (Real.log (M x)) (Complex.exp (d n - M x)))}) mstrip (fun k n => ?_)
      (fun m n => mhit _ mE mc (mFev ?_))
    · refine measurableSet_lt (measurable_const.dist ?_) measurable_const
      exact (Complex.measurable_ofReal.comp (mdrv.comp mI)).mul_const _
    · exact Complex.measurable_exp.comp
        (measurable_const.sub (Complex.measurable_ofReal.comp mM))
  set R := c1 ∩ c2 ∩ c3 ∩ c4 ∩ c5 ∩ c6 ∩ c7 ∩ c8 ∩ c9 ∩ c10 ∩ c11 ∩ c12 ∩ c13 ∩ c14 with hRdef
  have mR : MeasurableSet R :=
    (((((((((((((m1.inter m2).inter m3).inter m4).inter m5).inter m6).inter m7).inter m8).inter
      m9).inter m10).inter m11).inter m12).inter m13).inter m14)
  refine ⟨(RawCurve × RawCurve × RawCurve) × (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ),
    inferInstance, inferInstance, R, mR, ?_⟩
  intro I hgood hfsub hfc hM hext htip hforce hfits U hU
  set e := rayOf U with he
  have hgen : e.generated :=
    generated_of_exteriorGenerated U.continuous hU fun _ => ⟨le_rfl, Real.two_pi_pos.le⟩
  have hηc : Continuous e.η := continuous_iff_continuousAt.2 fun s =>
    ((hgen (s + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith)))
  have h0 : Tendsto e.η atBot (𝓝 0) := (hgen 0).1
  have hwt : e.w I.time = -fracTurn (U I.time) := rfl
  -- facts on the cut
  have hdg := hgood.2.2.2.1
  have hreg : IsRegion I.outer.region := hdg.1.2.1
  have hpole : pole ∉ I.outer.region := fun h => by
    have h1 := connectedComponentIn_subset _ _ h
    exact h1 (Or.inl (hgood.1 ▸ finish_mem_trace _))
  have hIreg : IsRegion I.region := hext.1.2.1
  have hballcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hballb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  have hballc : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩
  have hringcl := closure_ring hM
  have hringb : closure (AnnularCut.ring I.modulus) ⊆ closedBall 0 1 := by
    rw [hringcl]; exact fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hexpM : Real.exp (Real.log I.modulus) = I.modulus := Real.exp_log hM
  obtain ⟨gc, gbij, ghol, gbd⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hdg
  rw [hballcl] at gc gbd
  have iM := ringMap_of_extended hM hext
  have h1mem : (1 : ℂ) ∈ closedRing I.modulus := by
    refine ⟨?_, by simp⟩
    rw [norm_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have hringNB : ∀ y ∈ closedRing I.modulus, NeBot (𝓝[AnnularCut.ring I.modulus] y) :=
    fun y hy => mem_closure_iff_nhdsWithin_neBot.1 (hringcl ▸ hy)
  have hFregion : ∀ y ∈ AnnularCut.ring I.modulus, I.map (pt y) ∈ I.outer.region := fun y hy =>
    (iM.bij.mapsTo hy).1
  have hdl : ∀ w0 : ℂ, I.diskLog =ᶠ[𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] w0] fun w =>
      value (InverseOn I.outer.diskChart disc (I.map (pt (Complex.exp (w - I.modulus))))) := by
    intro w0
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hp : I.map (pt (Complex.exp (w - I.modulus))) ≠ pole := fun h =>
      hpole (h ▸ hFregion _ (exp_strip_mem hw))
    change value (InverseOn I.outer.diskChart disc
      (pt (value (I.map (pt (Complex.exp (w - I.modulus))))))) = _
    rw [pt_value hp]
  -- the outer edge of the map of the ring
  have n2 : Tendsto (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z))))
      (𝓝[AnnularCut.ring I.modulus] 1) (𝓝 1) := by
    have h := hfits.1.congr' (hdl _)
    have h2 := (tendsto_strip_iff I.modulus (I.modulus : ℂ)
      (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z)))) (𝓝 1)).1 h
    rwa [sub_self, Complex.exp_zero] at h2
  -- a limit of the outer chart pins down the value at a point of the closed ring
  have hlimval : ∀ (g1 : ℂ → Sph), ContinuousOn g1 (closedRing I.modulus) →
      MapsTo g1 (AnnularCut.ring I.modulus) I.outer.region →
      ∀ y ∈ closedRing I.modulus, ∀ a ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun z => value (InverseOn I.outer.diskChart disc (g1 z)))
        (𝓝[AnnularCut.ring I.modulus] y) (𝓝 a) → g1 y = I.outer.diskChart (pt a) := by
    intro g1 hg1 hm y hy a ha h
    have := hringNB y hy
    have hx : ∀ᶠ z in 𝓝[AnnularCut.ring I.modulus] y,
        value (InverseOn I.outer.diskChart disc (g1 z)) ∈ closedBall (0 : ℂ) 1 ∧
        I.outer.diskChart (pt (value (InverseOn I.outer.diskChart disc (g1 z)))) = g1 z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨w, hw, hfw⟩ := gbij.surjOn (hm hz)
      have hex : ∃ p, p ∈ disc ∧ I.outer.diskChart p = g1 z := ⟨pt w, mem_image_of_mem pt hw, hfw⟩
      obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
      obtain ⟨w', hw', he'⟩ := h1
      have hv : value (InverseOn I.outer.diskChart disc (g1 z)) = w' := by
        unfold InverseOn
        rw [← he']; rfl
      rw [hv, he']
      exact ⟨ball_subset_closedBall hw', h2⟩
    have t1 : Tendsto g1 (𝓝[AnnularCut.ring I.modulus] y) (𝓝 (g1 y)) :=
      (hg1 y hy).mono_left (nhdsWithin_mono _ fun z hz => ⟨hz.1.le, hz.2.le⟩)
    have t2 : Tendsto (fun z => I.outer.diskChart
        (pt (value (InverseOn I.outer.diskChart disc (g1 z)))))
        (𝓝[AnnularCut.ring I.modulus] y) (𝓝 (I.outer.diskChart (pt a))) :=
      (gc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, hx.mono fun z hz => hz.1⟩)
    exact tendsto_nhds_unique t1 (t2.congr' (hx.mono fun z hz => hz.2))
  have h1ball : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have e2 : I.map (pt 1) = I.outer.diskChart (pt 1) :=
    hlimval _ iM.cont hFregion 1 h1mem 1 h1ball n2
  have htimereg : ∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus}, I.logPoint w ∈ I.region := fun w hw =>
    iM.bij.mapsTo (exp_strip_mem hw)
  have hlogc : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Ioo 0 I.modulus} := by
    refine iM.cont.comp (Complex.continuous_exp.comp
      (continuous_id.sub continuous_const)).continuousOn fun w hw => ?_
    have := exp_strip_mem hw
    exact ⟨this.1.le, this.2.le⟩
  -- the stub and the region seen from it
  set Sp := stubPath e.η hηc h0 I.time with hSp
  have hrange : range Sp = pt '' e.trace I.time := range_stubPath hηc h0 I.time
  have hstubmem : I.stub = e.prefixTo I.time → I.stub.trace = range Sp := fun h => by
    rw [h, prefixTo_eq_ofRaw hηc h0, trace_ofRaw]
  have hUreg : ∀ {Sc : RawCurve}, range Sc = pt '' e.trace I.time →
      connectedComponentIn (range Sc)ᶜ pole = unboundedComp (e.trace I.time) := fun h => by
    rw [h]; rfl
  have hsubU : I.stub = e.prefixTo I.time →
      I.region ⊆ unboundedComp (e.trace I.time) := by
    intro h y hy
    have h2 : y ∈ connectedComponentIn I.stub.traceᶜ pole := by
      by_contra hn
      exact hy.2 hn
    rwa [hstubmem h, hrange] at h2
  constructor
  · rintro ⟨hstub, hread⟩
    obtain ⟨p1, hp1⟩ := CurveBorel.ofRaw_surjective I.outer.paths.1
    obtain ⟨p2, hp2⟩ := CurveBorel.ofRaw_surjective I.outer.paths.2
    have hspec := IGBlueprint.Lib.N74_1Scale.inv_spec hgen I.time
    have hEext : Extended (e.inv I.time) disc (unboundedComp (e.trace I.time)) := hspec.1.1
    obtain ⟨ec, -, -, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hEext
    rw [hballcl] at ec
    let gG : C(K1, Sph) := ⟨fun w => I.outer.diskChart (pt w), gc.restrict⟩
    let gF : C(K2, Sph) := ⟨fun p => I.map (pt (ringPt I.modulus p)),
      iM.cont.comp_continuous (continuous_ringPt _) (ringPt_mem hM)⟩
    let gE : C(K1, Sph) := ⟨fun w => e.inv I.time (pt w), ec.restrict⟩
    let ηc : C(ℝ, ℂ) := ⟨e.η, hηc⟩
    have hGw : ∀ w ∈ closedBall (0 : ℂ) 1, gG (proj w) = I.outer.diskChart (pt w) := fun w hw => by
      change I.outer.diskChart (pt (proj w : ℂ)) = _
      rw [proj_val hw]
    have hEw : ∀ w ∈ closedBall (0 : ℂ) 1, gE (proj w) = e.inv I.time (pt w) := fun w hw => by
      change e.inv I.time (pt (proj w : ℂ)) = _
      rw [proj_val hw]
    have hFz : ∀ z ∈ closedRing I.modulus,
        gF (rc (Real.log I.modulus) z) = I.map (pt z) := fun z hz => by
      change I.map (pt (ringPt I.modulus (rc (Real.log I.modulus) z))) = _
      rw [ringPt_rc hM hz]
    have hr1 : (Curve.ofRaw p1).trace = range p1 := trace_ofRaw p1
    have hr2 : (Curve.ofRaw p2).trace = range p2 := trace_ofRaw p2
    have hOut : I.outer.region = connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) := by
      rw [← hr1, ← hr2, hp1, hp2]; rfl
    have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    refine ⟨((p1, p2, Sp), (gG, gF, gE), ηc), ?_⟩
    have k1 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c1 := hp1
    have k2 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c2 := hp2
    have k3 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c3 := by
      change Curve.ofRaw Sp = I.stub
      rw [hstub, prefixTo_eq_ofRaw hηc h0]
    have k4 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c4 := by
      refine code_complete (Vq := ball 0 1) (U := I.outer.region) (f := I.outer.diskChart)
        (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl) (fun y => by rw [hOut]; rfl)
        isOpen_ball hballb hdg fun x hx => ?_
      rw [hballcl] at hx
      exact hGw x hx
    have k5 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c5 := by
      change gG (proj 0) = pt 0
      rw [hGw 0 h0b]; exact hgood.2.2.1
    have k6 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c6 := by
      have hD : (circleD fun z => value (gG (proj z))) =
          deriv (localCoord I.outer.diskChart) 0 := by
        rw [← circleD_value hdg hpole]
        exact circleD_congr fun z hz => by rw [hGw z hz]
      change 0 < (circleD fun z => value (gG (proj z))).re ∧
        (circleD fun z => value (gG (proj z))).im = 0
      rw [hD]
      exact ⟨hgood.2.2.2.2.1, hgood.2.2.2.2.2.1⟩
    have k7 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c7 := by
      refine code_complete (Vq := AnnularCut.ring I.modulus) (U := I.region) (f := I.map)
        (fun x => ?_) (fun x => ?_) (fun y => ?_) (isOpen_ring _) hringb hext fun x hx => ?_
      · change x ∈ AnnularCut.ring (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM]
      · change x ∈ closedRing (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM, hringcl]
      · change (y ∈ connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) ∧
          y ∈ connectedComponentIn (range Sp)ᶜ pole) ↔ _
        rw [← hOut, ← hstubmem hstub]
        change (y ∈ I.outer.region ∧ y ∈ connectedComponentIn I.stub.traceᶜ pole) ↔
          y ∈ I.outer.region ∧ y ∉ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
        rw [notMem_compl_iff]
      · rw [hringcl] at hx
        exact hFz x hx
    have k8 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c8 := by
      refine code_complete (Vq := ball 0 1) (U := unboundedComp (e.trace I.time))
        (f := e.inv I.time) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [← hUreg hrange]; rfl) isOpen_ball hballb hEext fun x hx => ?_
      rw [hballcl] at hx
      exact hEw x hx
    have k9 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c9 := by
      change gE (proj 0) = pole
      rw [hEw 0 h0b]; exact hspec.1.2.1
    have k10 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c10 := by
      have h0U : pt 0 ∉ unboundedComp (e.trace I.time) := fun h =>
        connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _))
      change circleD (fun z => (value (gE (proj z)))⁻¹) = (Real.exp (-I.time) : ℂ)
      rw [← hspec.1.2.2, ← circleD_invValue hEext hspec.1.2.1 h0U]
      exact circleD_congr fun z hz => by rw [hEw z hz]
    have k11 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c11 := fun q => rfl
    have k12 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c12 := by
      refine ⟨?_, fun n hn => ?_⟩
      · change Sp 0 = pt 0
        rw [hSp, stubPath_apply, if_pos (le_of_eq (by rfl))]
      · change Sp (du n) = pt (e.η (I.time + Real.log (du n)))
        rw [hSp, stubPath_apply, if_neg (not_le.2 hn)]
    have k13 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c13 := by
      intro m
      obtain ⟨k, hk⟩ := (tendsto_inverse_iff hdg (isOpen_ring I.modulus)
        (iM.cont.mono fun z hz => ⟨hz.1.le, hz.2.le⟩) hFregion 1 1
        (denseRange_denseSeq ℂ)).1 n2 m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hw, hdw, hfw⟩ := hk n hn hdist
      refine ⟨⟨w, hw⟩, hdw, ?_⟩
      change I.outer.diskChart (pt w) = gF (rc (Real.log I.modulus) (d n))
      rw [hfw, hFz _ ⟨hn.1.le, hn.2.le⟩]
    have k14 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c14 := by
      intro m
      have hread' : Tendsto (fun w => value (InverseOn (e.inv I.time) disc (I.logPoint w)))
          (𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] (I.driver * Complex.I))
          (𝓝 (cis (-fracTurn (U I.time)))) := hread
      obtain ⟨k, hk⟩ := (tendsto_inverse_iff hEext (isOpen_strip I.modulus) hlogc
        (fun w hw => hsubU hstub (htimereg w hw)) _ _ (denseRange_denseSeq ℂ)).1 hread' m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hw, hdw, hfw⟩ := hk n hn hdist
      refine ⟨⟨w, hw⟩, hdw, ?_⟩
      change e.inv I.time (pt w) =
        gF (rc (Real.log I.modulus) (Complex.exp (d n - I.modulus)))
      have hex := exp_strip_mem hn
      rw [hfw, hFz _ ⟨hex.1.le, hex.2.le⟩]
      rfl
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩
  · rintro ⟨⟨⟨p1, p2, Sc⟩, ⟨gG, gF, gE⟩, ηc⟩, hz⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩,
      k14⟩ := hz
    change Curve.ofRaw p1 = I.outer.paths.1 at k1
    change Curve.ofRaw p2 = I.outer.paths.2 at k2
    change Curve.ofRaw Sc = I.stub at k3
    change ((p1, p2), gG) ∈ Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG at k4
    change gG (proj 0) = pt 0 at k5
    change 0 < (circleD fun z => value (gG (proj z))).re ∧
      (circleD fun z => value (gG (proj z))).im = 0 at k6
    change (((p1, p2, Sc), Real.log I.modulus), gF) ∈
      Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF at k7
    change (Sc, gE) ∈ Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE at k8
    change gE (proj 0) = pole at k9
    change circleD (fun z => (value (gE (proj z)))⁻¹) = (Real.exp (-I.time) : ℂ) at k10
    change ∀ q : ℚ, ηc q = exteriorTipM U q at k11
    have k12a : Sc 0 = pt 0 := k12.1
    have k12b : ∀ n, 0 < (du n : ℝ) → Sc (du n) = pt (ηc (I.time + Real.log (du n))) := k12.2
    change ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ AnnularCut.ring I.modulus → dist (d n) 1 < 1 / (k + 1) →
      ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧ gG w = gF (rc (Real.log I.modulus) (d n)) at k13
    change ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus} →
      dist (d n) (I.driver * Complex.I) < 1 / (k + 1) → ∃ w : K1,
        dist (w : ℂ) (cis (-fracTurn (U I.time))) ≤ 1 / (m + 1) ∧
        gE w = gF (rc (Real.log I.modulus) (Complex.exp (d n - I.modulus))) at k14
    have hηeq : (ηc : ℝ → ℂ) = e.η := by
      refine Rat.denseRange_cast.equalizer ηc.continuous hηc (funext fun q => ?_)
      exact k11 q
    have hSc : Sc = Sp := by
      have : (Sc : unitInterval → Sph) = Sp := by
        refine (denseRange_denseSeq unitInterval).equalizer Sc.continuous Sp.continuous
          (funext fun n => ?_)
        change Sc (du n) = Sp (du n)
        rcases (du n).2.1.lt_or_eq with hn | hn
        · rw [k12b n hn, hSp, stubPath_apply, if_neg (not_le.2 hn), hηeq]
        · have h00 : du n = 0 := Subtype.ext hn.symm
          rw [h00, k12a, hSp, stubPath_apply, if_pos (le_of_eq (by rfl))]
      exact DFunLike.coe_injective this
    have hstub : I.stub = e.prefixTo I.time := by
      rw [← k3, hSc, prefixTo_eq_ofRaw hηc h0]
    have hOut : I.outer.region = connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) := by
      rw [← trace_ofRaw p1, ← trace_ofRaw p2, k1, k2]; rfl
    have hrS : range Sc = pt '' e.trace I.time := by rw [hSc, hrange]
    have htr : I.stub.trace = range Sc := by rw [← k3, trace_ofRaw]
    have hOm : ∀ y, (y ∈ connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) ∧
        y ∈ connectedComponentIn (range Sc)ᶜ pole) ↔ y ∈ I.region := fun y => by
      rw [← hOut, ← htr]
      change (y ∈ I.outer.region ∧ y ∈ connectedComponentIn I.stub.traceᶜ pole) ↔
        y ∈ I.outer.region ∧ y ∉ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
      rw [notMem_compl_iff]
    have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    -- the outer chart
    have hGext : Extended (extS (gq (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) (p1, p2) gG)
        (closure (ball (0 : ℂ) 1))) disc I.outer.region :=
      code_sound (Vq := ball 0 1) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [hOut]; rfl) isOpen_ball hballc hballb hreg
        continuous_proj.continuousOn k4
    set fG := extS (gq (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) (p1, p2) gG)
      (closure (ball (0 : ℂ) 1)) with hfG
    have hfGw : ∀ w ∈ closedBall (0 : ℂ) 1, fG (pt w) = gG (proj w) := fun w hw => by
      rw [hfG, extS_pt (by rw [hballcl]; exact hw)]; rfl
    have hGg : ∀ w ∈ closedBall (0 : ℂ) 1, gG (proj w) = I.outer.diskChart (pt w) := by
      obtain ⟨fc, fbij, fhol, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hGext
      rw [hballcl] at fc
      have hE : EqOn (fun z => fG (pt z)) (fun z => I.outer.diskChart (pt z)) (ball 0 1) := by
        refine disk_unique hpole fbij gbij fhol ghol ?_ hgood.2.2.1 ?_
          ⟨hgood.2.2.2.2.1, hgood.2.2.2.2.2.1⟩
        · rw [hfGw 0 h0b]; exact k5
        · have hD : (circleD fun z => value (gG (proj z))) = deriv (localCoord fG) 0 := by
            rw [← circleD_value hGext hpole]
            exact circleD_congr fun z hz => by rw [hfGw z hz]
          change 0 < (deriv (localCoord fG) 0).re ∧ (deriv (localCoord fG) 0).im = 0
          rw [← hD]
          exact k6
      have hE' := hE.of_subset_closure fc gc ball_subset_closedBall (by rw [hballcl])
      intro w hw
      rw [← hfGw w hw]
      exact hE' hw
    -- the map of the ring
    have hFext : Extended (extS (gq (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
          rc p.1.2 p.2) ((p1, p2, Sc), Real.log I.modulus) gF)
        (closure (AnnularCut.ring I.modulus))) (pt '' AnnularCut.ring I.modulus) I.region := by
      refine code_sound (Vq := AnnularCut.ring I.modulus) (fun x => ?_) (fun x => ?_)
        (fun y => hOm y) (isOpen_ring _) (isConnected_ring hM) hringb hIreg ?_ k7
      · change x ∈ AnnularCut.ring (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM]
      · change x ∈ closedRing (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM, hringcl]
      · refine (continuousOn_rc _).mono fun x hx => ?_
        rw [hringcl] at hx
        exact norm_pos_iff.1 ((Real.exp_pos _).trans_le hx.1)
    set fF := extS (gq (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
          rc p.1.2 p.2) ((p1, p2, Sc), Real.log I.modulus) gF)
        (closure (AnnularCut.ring I.modulus)) with hfF
    have hfFz : ∀ z ∈ closedRing I.modulus,
        fF (pt z) = gF (rc (Real.log I.modulus) z) := fun z hz => by
      rw [hfF, extS_pt (by rw [hringcl]; exact hz)]; rfl
    have fM := ringMap_of_extended hM hFext
    have hregion : I.region = I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole := by
      change I.outer.region \ (connectedComponentIn I.stub.traceᶜ pole)ᶜ = _
      rw [diff_compl]
    have n1 : Tendsto (fun z => value (InverseOn I.outer.diskChart disc (fF (pt z))))
        (𝓝[AnnularCut.ring I.modulus] 1) (𝓝 1) := by
      refine (tendsto_inverse_iff hdg (isOpen_ring I.modulus)
        (fM.cont.mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
        (fun z hz => (fM.bij.mapsTo hz).1) 1 1 (denseRange_denseSeq ℂ)).2 fun m => ?_
      obtain ⟨k, hk⟩ := k13 m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hdw, hfw⟩ := hk n hn hdist
      refine ⟨w, w.2, hdw, ?_⟩
      change I.outer.diskChart (pt (w : ℂ)) = fF (pt (d n))
      rw [hfFz _ ⟨hn.1.le, hn.2.le⟩, ← hGg w w.2, proj_coe]
      exact hfw
    have e1 : fF (pt 1) = I.outer.diskChart (pt 1) :=
      hlimval _ fM.cont (fun z hz => (fM.bij.mapsTo hz).1) 1 h1mem 1 h1ball n1
    have hEq : EqOn (fun z => fF (pt z)) (fun z => I.map (pt z)) (closedRing I.modulus) := by
      have hΩ2 : IsOpen (connectedComponentIn I.stub.traceᶜ pole) := by
        rw [htr]
        exact (isClosed_range_raw Sc).isOpen_compl.connectedComponentIn
      have h0tr : pt 0 ∈ I.stub.trace := htr ▸ ⟨0, k12a⟩
      have h0fill : pt 0 ∈ (connectedComponentIn I.stub.traceᶜ pole)ᶜ := fun h =>
        connectedComponentIn_subset _ _ h h0tr
      have hpolec : pole ∈ connectedComponentIn I.stub.traceᶜ pole := by
        refine mem_connectedComponentIn fun h => ?_
        rw [htr, hrS] at h
        obtain ⟨z, -, hz⟩ := h
        exact pt_ne_pole z hz
      have hne : (closure (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole) ∩
          (connectedComponentIn I.stub.traceᶜ pole)ᶜ).Nonempty := by
        by_contra hn
        set W := connectedComponentIn I.stub.traceᶜ pole with hW
        have hfill : Wᶜ = I.outer.region \ closure (I.outer.region ∩ W) := by
          apply Subset.antisymm
          · exact fun y hy => ⟨hfsub hy, fun h => hn ⟨y, h, hy⟩⟩
          · exact fun y hy h => hy.2 (subset_closure ⟨hy.1, h⟩)
        have hclopen : IsClopen Wᶜ := ⟨hΩ2.isClosed_compl, by
          rw [hfill]; exact hreg.1.sdiff isClosed_closure⟩
        rcases isClopen_iff.1 hclopen with h | h
        · rw [h] at h0fill; exact h0fill
        · have : pole ∈ Wᶜ := h ▸ mem_univ _
          exact this hpolec
      have hr1' : RingMap I.modulus (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole)
          (fun z => fF (pt z)) := hregion ▸ fM
      have hr2' : RingMap I.modulus (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole)
          (fun z => I.map (pt z)) := hregion ▸ iM
      refine ring_unique hM (y1 := I.outer.diskChart (pt 1))
        (κ := fun p => value (InverseOn I.outer.diskChart disc p)) hreg.1 hΩ2 ?_
        (fun h => hpole h.1) hne hr1' hr2' ?_ e1 e2 n1 n2 ?_
      · exact fun y hy => hfsub hy
      · exact gbd 1 h1ball (by simp)
      · intro y hy
        obtain ⟨a, ha, h0⟩ := hfits.2.2 y hy
        have h := h0.congr' (hdl _)
        refine ⟨a, ha, ?_⟩
        have h2 := (tendsto_strip_iff I.modulus ((I.modulus : ℂ) + y * Complex.I)
          (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z)))) (𝓝 (cis a))).1 h
        rwa [add_sub_cancel_left] at h2
    -- the exterior chart
    have hUr : IsRegion (unboundedComp (e.trace I.time)) := by
      have hpm : pole ∈ (range Sc)ᶜ := by
        rw [hrS]
        rintro ⟨z, -, hz⟩
        exact pt_ne_pole z hz
      rw [← hUreg hrS]
      exact ⟨(isClosed_range_raw Sc).isOpen_compl.connectedComponentIn,
        isConnected_connectedComponentIn_iff.2 hpm⟩
    have hEext : Extended (extS (gq (fun p : RawCurve × ℂ => proj p.2) Sc gE)
        (closure (ball (0 : ℂ) 1))) disc (unboundedComp (e.trace I.time)) :=
      code_sound (Vq := ball 0 1) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [← hUreg hrS]; rfl) isOpen_ball hballc hballb hUr
        continuous_proj.continuousOn k8
    set fE := extS (gq (fun p : RawCurve × ℂ => proj p.2) Sc gE) (closure (ball (0 : ℂ) 1)) with hfE
    have hfEw : ∀ w ∈ closedBall (0 : ℂ) 1, fE (pt w) = gE (proj w) := fun w hw => by
      rw [hfE, extS_pt (by rw [hballcl]; exact hw)]; rfl
    have hinv : e.inv I.time = fE := by
      have h0U : pt 0 ∉ unboundedComp (e.trace I.time) := fun h =>
        connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _))
      have h0E : fE (pt 0) = pole := by rw [hfEw 0 h0b]; exact k9
      refine IGBlueprint.Lib.N74_1Scale.inv_eq hgen I.time ⟨hEext, h0E, ?_⟩ fun x hx => ?_
      · rw [← circleD_invValue hEext h0E h0U, ← k10]
        exact circleD_congr fun z hz => by rw [hfEw z hz]
      · rw [hfE]
        refine extS_off fun h => hx ?_
        change x ∈ closure (pt '' ball (0 : ℂ) 1)
        rw [closure_image_pt hballb]
        exact h
    refine ⟨hstub, ?_⟩
    change Tendsto (fun w => value (InverseOn (e.inv I.time) disc (I.logPoint w)))
      (𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] (I.driver * Complex.I))
      (𝓝 (cis (-fracTurn (U I.time))))
    rw [hinv]
    refine (tendsto_inverse_iff hEext (isOpen_strip I.modulus) hlogc
      (fun w hw => hsubU hstub (htimereg w hw)) _ _ (denseRange_denseSeq ℂ)).2 fun m => ?_
    obtain ⟨k, hk⟩ := k14 m
    refine ⟨k, fun n hn hdist => ?_⟩
    obtain ⟨w, hdw, hfw⟩ := hk n hn hdist
    refine ⟨w, w.2, hdw, ?_⟩
    have hex := exp_strip_mem hn
    have hex' : Complex.exp (d n - I.modulus) ∈ closedRing I.modulus := ⟨hex.1.le, hex.2.le⟩
    change fE (pt (w : ℂ)) = I.map (pt (Complex.exp (d n - I.modulus)))
    rw [hfEw w w.2, proj_coe, hfw, ← hfFz _ hex']
    exact hEq hex'

end IGBlueprint.PieceRay

end Piece

section Piece
namespace IGBlueprint.PieceRay

theorem rayAnalytic : RayAnalytic := rayAnalytic_of_parts driverBorel tracedFromGen cutBorel

end IGBlueprint.PieceRay
end Piece

end Part_P31_rayAnalytic

section Part_GrowthAnalytic
section GA_Cross
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GACross

open MeasureTheory Set Filter IGBlueprint
open scoped Topology Pointwise

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel

theorem run_projIcc (c : Curve) (t : ℝ) (ht : t ∈ unitInterval) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  rw [dif_pos ht, projIcc_of_mem zero_le_one ht]

theorem measurable_rep_eval : Measurable fun p : Curve × ℝ => p.1.rep (projIcc 0 1 zero_le_one p.2) := by
  have hp : Continuous fun p : RawCurve × ℝ => projIcc (0:ℝ) 1 zero_le_one p.2 :=
    (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp continuous_snd
  have h : Continuous fun p : RawCurve × ℝ => p.1 (projIcc 0 1 zero_le_one p.2) :=
    continuous_eval.comp (continuous_fst.prodMk hp)
  exact h.measurable.comp ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd)

theorem measurable_run : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have h0 : Measurable fun p : Curve × ℝ => p.1.rep 0 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (0:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
    simpa only [Function.comp_def, e] using this
  have h1 : Measurable fun p : Curve × ℝ => p.1.rep 1 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (1:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (1:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
    simpa only [Function.comp_def, e] using this
  have e : (fun p : Curve × ℝ => p.1.run p.2) = fun p => if p.2 ∈ unitInterval then
      p.1.rep (projIcc 0 1 zero_le_one p.2) else if p.2 < 0 then p.1.rep 0 else p.1.rep 1 := by
    funext p
    by_cases h : p.2 ∈ unitInterval
    · rw [if_pos h, run_projIcc _ _ h]
    · rw [if_neg h]
      unfold Curve.run
      rw [dif_neg h]
  rw [e]
  refine Measurable.ite (measurable_snd measurableSet_Icc) measurable_rep_eval ?_
  exact Measurable.ite (measurable_snd measurableSet_Iio) h0 h1

theorem measurable_value : Measurable value := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have e : value ⁻¹' U = OnePoint.some '' U ∪ ({OnePoint.infty} ∩ {_p | (0:ℂ) ∈ U}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [value]
    | coe z => simp [value]
  rw [e]
  refine ((OnePoint.isOpen_image_coe.2 hU).measurableSet).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact isClosed_singleton.measurableSet

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {w : Sph} (h : w ≠ OnePoint.infty) : pt (value w) = w := by
  induction w using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_ne (z : ℂ) : pt z ≠ OnePoint.infty := OnePoint.coe_ne_infty z

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-! ### Sides of a closed set coded by a parameter -/

/-- The sets `G y` are closed, membership is Borel and so is missing a fixed compact set. -/
structure Code {Y : Type*} [MeasurableSpace Y] (G : Y → Set ℂ) : Prop where
  closed : ∀ y, IsClosed (G y)
  mem : MeasurableSet {p : Y × ℂ | p.2 ∈ G p.1}
  miss : ∀ K : Set ℂ, IsCompact K → MeasurableSet {y | Disjoint K (G y)}

/-- The countably many closed discs. -/
abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

def inner (i : Disc) : Set ℂ := Metric.ball (centre i) (i.2 : ℝ)

/-- A chain of discs from `z` to `w`. -/
def Chain (l : List Disc) (z w : ℂ) : Prop :=
  ∃ h : l ≠ [], l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧ z ∈ inner (l.head h) ∧ w ∈ inner (l.getLast h)

theorem exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : Disc, z ∈ inner i ∧ disc i ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  have hd : dist z (centre ((a, b), r)) < ε/4 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - centre ((a, b), r)).re| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    have h2 : |(z - centre ((a, b), r)).im| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨((a, b), r), ?_, fun w hw => hsub ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr0)
  · have hw' : dist w (centre ((a, b), r)) ≤ r := Metric.mem_closedBall.1 hw
    rw [Metric.mem_ball]
    have := dist_triangle_right w z (centre ((a, b), r))
    linarith

/-- In the complement of a closed set, one component is reached by chains of discs that miss the set. -/
theorem mem_component_iff {F : Set ℂ} (hF : IsClosed F) (z w : ℂ) :
    w ∈ connectedComponentIn Fᶜ z ↔ ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w := by
  constructor
  · intro hw
    have hz : z ∈ Fᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
    set R : Set ℂ := {w | ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w} with hR
    have hRopen : IsOpen R := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨l, hl, h, hc, hzl, hxl⟩
      exact ⟨inner (l.getLast h), fun v hv => ⟨l, hl, h, hc, hzl, hv⟩, Metric.isOpen_ball, hxl⟩
    have hsub : ∀ i : Disc, disc i ⊆ Fᶜ → Disjoint (disc i) F := fun i hi =>
      disjoint_left.2 fun x hx => hi hx
    have hzR : z ∈ R := by
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hz
      refine ⟨[i], by simpa using hsub i hiU, by simp, List.isChain_singleton _, hi, hi⟩
    have hcl : ∀ x ∈ Fᶜ, x ∈ closure R → x ∈ R := by
      intro x hx hxc
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hx
      obtain ⟨v, hvi, l, hl, h, hc, hzl, hvl⟩ := mem_closure_iff.1 hxc (inner i) Metric.isOpen_ball hi
      refine ⟨l ++ [i], ?_, by simp, ?_, ?_, by simpa using hi⟩
      · intro j hj
        rcases List.mem_append.1 hj with h' | h'
        · exact hl j h'
        · rw [List.mem_singleton.1 h']; exact hsub i hiU
      · refine List.isChain_append.2 ⟨hc, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast h, Option.mem_some_iff] at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        exact ⟨v, hvl, hvi⟩
      · rw [List.head_append_of_ne_nil h]; exact hzl
    have hpre : IsPreconnected (connectedComponentIn Fᶜ z) := isPreconnected_connectedComponentIn
    have : connectedComponentIn Fᶜ z ⊆ R := by
      refine hpre.subset_of_closure_inter_subset hRopen ⟨z, mem_connectedComponentIn hz, hzR⟩ ?_
      rintro x ⟨hxc, hx⟩
      exact hcl x (connectedComponentIn_subset _ _ hx) hxc
    exact this hw
  · rintro ⟨l, hl, h, hc, hz, hw⟩
    have hin : ∀ i : Disc, inner i ⊆ disc i := fun i => Metric.ball_subset_closedBall
    have key : ∀ (l : List Disc) (h : l ≠ []), (∀ i ∈ l, Disjoint (disc i) F) →
        l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) →
        IsPreconnected (⋃ i ∈ l, inner i) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _ hl hc
        by_cases ht : t = []
        · subst ht
          simpa [inner] using (convex_ball (centre a) (a.2 : ℝ)).isPreconnected
        have hu : (⋃ i ∈ a :: t, inner i) = inner a ∪ ⋃ i ∈ t, inner i := by simp
        rw [hu]
        obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil ht
        rw [List.isChain_cons_cons] at hc
        obtain ⟨v, hva, hvb⟩ := hc.1
        refine IsPreconnected.union v hva ?_ (convex_ball _ _).isPreconnected
          (ih ht (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hc.2)
        exact mem_biUnion (List.mem_cons_self) hvb
    have hsub : (⋃ i ∈ l, inner i) ⊆ Fᶜ := by
      refine iUnion₂_subset fun i hi x hx => ?_
      exact disjoint_left.1 (hl i hi) (hin i hx)
    exact (key l h hl hc).subset_connectedComponentIn (mem_biUnion (List.head_mem h) hz) hsub
      (mem_biUnion (List.getLast_mem h) hw)

section Sides

variable {Y : Type*} [MeasurableSpace Y] {G : Y → Set ℂ}

theorem measurableSet_component (hG : Code G) (w : ℂ) :
    MeasurableSet {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} := by
  have e : {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} =
      ⋃ l : List Disc, (⋂ i ∈ {i | i ∈ l}, Prod.fst ⁻¹' {y | Disjoint (disc i) (G y)}) ∩
        Prod.snd ⁻¹' {z | Chain l w z} := by
    ext p
    simp only [mem_setOf_eq, mem_component_iff (hG.closed p.1), mem_iUnion, mem_inter_iff, mem_iInter, mem_preimage]
  rw [e]
  refine MeasurableSet.iUnion fun l => MeasurableSet.inter ?_ (measurable_snd ?_)
  · exact MeasurableSet.biInter (List.finite_toSet l).countable fun i _ =>
      measurable_fst (hG.miss _ (isCompact_closedBall _ _))
  · by_cases h : l ≠ [] ∧ l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧
        ∃ h : l ≠ [], w ∈ inner (l.head h)
    · have e : {z | Chain l w z} = inner (l.getLast h.1) := by
        ext z
        exact ⟨fun ⟨_, _, _, hz⟩ => hz, fun hz => ⟨h.1, h.2.1, h.2.2.2, hz⟩⟩
      rw [e]
      exact Metric.isOpen_ball.measurableSet
    · have e : {z | Chain l w z} = ∅ := by
        ext z
        exact ⟨fun ⟨h0, h1, h2, _⟩ => (h ⟨h0, h1, h0, h2⟩).elim, fun hz => hz.elim⟩
      rw [e]
      exact MeasurableSet.empty

end Sides

theorem run_eq (B : Curve) : B.run = fun t => B.rep (projIcc 0 1 zero_le_one t) := by
  funext t
  by_cases h : t ∈ unitInterval
  · exact run_projIcc B t h
  · unfold Curve.run
    rw [dif_neg h]
    by_cases h0 : t < 0
    · rw [if_pos h0, projIcc_of_le_left _ h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [if_neg h0, projIcc_of_right_le _ h1]; rfl

theorem continuous_run (B : Curve) : Continuous B.run := by
  rw [run_eq]
  exact B.rep.continuous.comp continuous_projIcc

theorem trace_eq (B : Curve) : B.trace = B.run '' Icc 0 1 := rfl

theorem isCompact_trace (B : Curve) : IsCompact B.trace := by
  rw [trace_eq]
  exact isCompact_Icc.image (continuous_run B)


end IGBlueprint.Piece.GACross

end GA_Cross

section GA_Disk
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GADisk

open MeasureTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.Piece.GACross
open scoped Topology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- A nonnegative function, continuous on a compact space and measurable in the parameter, vanishes
somewhere for a measurable set of parameters. -/
theorem measurableSet_exists_zero {X K : Type*} [MeasurableSpace X] [PseudoMetricSpace K]
    [CompactSpace K] {g : X → K → ℝ} (hc : ∀ x, Continuous (g x)) (hm : ∀ k, Measurable fun x => g x k)
    (h0 : ∀ x k, 0 ≤ g x k) : MeasurableSet {x | ∃ k, g x k = 0} := by
  cases isEmpty_or_nonempty K
  · have : {x : X | ∃ k : K, g x k = 0} = ∅ := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.empty
  have e : {x | ∃ k, g x k = 0} = ⋂ n : ℕ, ⋃ i : ℕ, {x | g x (denseSeq K i) < 1 / (n + 1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩ n
      have ho : IsOpen {k | g x k < 1 / (n + 1)} := isOpen_lt (hc x) continuous_const
      obtain ⟨i, hi⟩ := (denseRange_denseSeq K).exists_mem_open ho
        ⟨k, by show g x k < 1 / (n + 1); rw [hk]; positivity⟩
      exact ⟨i, hi⟩
    · intro h
      choose i hi using h
      obtain ⟨k, -, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq (x := fun n => denseSeq K (i n))
        fun _ => mem_univ _
      refine ⟨k, ?_⟩
      have h1 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 (g x k)) :=
        ((hc x).tendsto k).comp ht
      have h2 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => h0 _ _) (fun n => (hi (φ n)).le) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt (hm _) measurable_const

/-! ### The maps -/

abbrev Ball := Metric.closedBall (0 : ℂ) 1
abbrev Maps := C(Ball, Sph)

instance : MeasurableSpace Maps := borel Maps
instance : BorelSpace Maps := ⟨rfl⟩

theorem maps_standard : StandardBorelSpace Maps := by
  have : CompleteSpace Sph := complete_of_compact
  infer_instance

theorem measurable_eval (z : Ball) : Measurable fun f : Maps => f z :=
  (ContinuousEvalConst.continuous_eval_const z).measurable

/-- The point of the closed disc nearest in the radial direction. -/
def clamp (z : ℂ) : Ball :=
  open Classical in
  if h : z ∈ Metric.closedBall (0 : ℂ) 1 then ⟨z, h⟩ else ⟨0, Metric.mem_closedBall_self zero_le_one⟩

theorem clamp_of_mem {z : ℂ} (h : z ∈ Metric.closedBall (0 : ℂ) 1) : (clamp z : ℂ) = z := by
  unfold clamp
  rw [dif_pos h]

/-- The finite value of `f` at `z`. -/
def fval (f : Maps) (z : ℂ) : ℂ := value (f (clamp z))

theorem measurable_fval (z : ℂ) : Measurable fun f : Maps => fval f z :=
  measurable_value.comp (measurable_eval _)

/-- The polynomial with the listed rational coefficients. -/
def poly : List (ℚ × ℚ) → ℂ → ℂ
  | [], _ => 0
  | q :: l, z => ((q.1 : ℝ) + (q.2 : ℝ) * Complex.I) + z * poly l z

theorem continuous_poly : ∀ l, Continuous (poly l)
  | [] => continuous_const
  | q :: l => continuous_const.add (continuous_id.mul (continuous_poly l))

/-! ### The conditions -/

variable {X : Type*} [MeasurableSpace X] (a b : X → Curve)

/-- The traces of the two curves. -/
def cut (x : X) : Set Sph := (a x).trace ∪ (b x).trace

/-- The component of `0` in the complement. -/
def region (x : X) : Set Sph := connectedComponentIn (cut a b x)ᶜ (pt 0)

/-- The finite part of the cut. -/
def flat (x : X) : Set ℂ := pt ⁻¹' cut a b x

/-- A countable dense set of points of a closed disc. -/
def pts (i : Disc) : Set (GACross.disc i) := Classical.choose (exists_countable_dense (GACross.disc i))

theorem pts_countable (i : Disc) : (pts i).Countable :=
  (Classical.choose_spec (exists_countable_dense (GACross.disc i))).1

theorem pts_dense (i : Disc) : Dense (pts i) :=
  (Classical.choose_spec (exists_countable_dense (GACross.disc i))).2

structure DiskGood (x : X) (f : Maps) : Prop where
  zero : f (clamp 0) = pt 0
  miss : ∀ z : Ball, ‖(z : ℂ)‖ < 1 → f z ∉ cut a b x
  edge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x
  inj : ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → f z = f w → z = w
  holo : ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ, ∃ l : List (ℚ × ℚ),
    ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)
  deriv : ∃ d : ℂ, Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
    0 < d.re ∧ d.im = 0

/-! ### Measurability -/

variable {a b}

theorem isClosed_cut (x : X) : IsClosed (cut a b x) :=
  (isCompact_trace _).isClosed.union (isCompact_trace _).isClosed

theorem code_flat (ha : Measurable a) (hb : Measurable b) : Code (flat a b) where
  closed x := (isClosed_cut x).preimage continuous_pt
  mem := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {p : X × ℂ | pt p.2 ∈ (c p.1).trace} :=
      fun c hc => ((hc.comp measurable_fst).prodMk (continuous_pt.measurable.comp measurable_snd))
        IGBlueprint.Lib.N5_3.measurable_tracePoint
    exact (h a ha).union (h b hb)
  miss K hK := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {x | ∃ z ∈ K, pt z ∈ (c x).trace} := by
      intro c hc
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      have key := measurableSet_exists_zero (X := X) (K := K × Icc (0:ℝ) 1)
        (g := fun x k => dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)))
        (fun x => (continuous_pt.comp (continuous_subtype_val.comp continuous_fst)).dist
          ((continuous_run (c x)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (measurable_const.dist (measurable_run.comp (hc.prodMk (measurable_const
          (a := (k.2 : ℝ))))))) (fun _ _ => dist_nonneg)
      have e : {x | ∃ z ∈ K, pt z ∈ (c x).trace} =
          {x | ∃ k : K × Icc (0:ℝ) 1, dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)) = 0} := by
        ext x
        constructor
        · rintro ⟨z, hz, t, ht, e⟩
          exact ⟨(⟨z, hz⟩, ⟨t, ht⟩), dist_eq_zero.2 e.symm⟩
        · rintro ⟨⟨z, t⟩, h⟩
          exact ⟨z, z.2, t, t.2, (dist_eq_zero.1 h).symm⟩
      rw [e]
      exact key
    have e : {x | Disjoint K (flat a b x)} =
        ({x | ∃ z ∈ K, pt z ∈ (a x).trace} ∪ {x | ∃ z ∈ K, pt z ∈ (b x).trace})ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union, not_or]
      constructor
      · intro hd
        exact ⟨fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inl h),
          fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine disjoint_left.2 fun z hz h => ?_
        rcases h with h | h
        exacts [h1 ⟨z, hz, h⟩, h2 ⟨z, hz, h⟩]
    rw [e]
    exact ((h a ha).union (h b hb)).compl

/-- When the cut reaches infinity, the region lies in the plane. -/
theorem region_eq {x : X} (hp : pole ∈ cut a b x) :
    region a b x = pt '' connectedComponentIn (flat a b x)ᶜ 0 := by
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  have hsub : (cut a b x)ᶜ ⊆ range pt := by
    intro w hw
    rcases eq_or_ne w OnePoint.infty with h | h
    · exact absurd (h ▸ hp) hw
    · exact ⟨value w, pt_value h⟩
  by_cases h0 : pt 0 ∈ cut a b x
  · rw [region, connectedComponentIn_eq_empty (not_not_intro h0),
      connectedComponentIn_eq_empty (F := (flat a b x)ᶜ) (not_not_intro h0), image_empty]
  apply Subset.antisymm
  · have hC : region a b x ⊆ (cut a b x)ᶜ := connectedComponentIn_subset _ _
    have himg : pt '' (pt ⁻¹' region a b x) = region a b x :=
      image_preimage_eq_of_subset (hC.trans hsub)
    have hpre : IsPreconnected (pt ⁻¹' region a b x) := by
      rw [← hind.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    rw [← himg]
    exact image_mono (hpre.subset_connectedComponentIn (mem_connectedComponentIn h0)
      fun z hz => hC hz)
  · refine (isPreconnected_connectedComponentIn.image pt continuous_pt.continuousOn
      ).subset_connectedComponentIn ⟨0, mem_connectedComponentIn h0, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact connectedComponentIn_subset (flat a b x)ᶜ 0 hz

theorem isOpen_region {x : X} (hp : pole ∈ cut a b x) : IsOpen (region a b x) := by
  rw [region_eq hp]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (((isClosed_cut x).preimage continuous_pt).isOpen_compl.connectedComponentIn)

theorem measurableSet_good (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} := by
  have hev : ∀ z : Ball, Measurable fun p : X × Maps => p.2 z := fun z =>
    (measurable_eval z).comp measurable_snd
  have htrace : ∀ c : X → Curve, Measurable c → MeasurableSet {x | pole ∈ (c x).trace} := fun c hc =>
    (hc.prodMk (measurable_const (a := pole))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have hpole : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1} :=
    measurable_fst ((htrace a ha).union (htrace b hb))
  have h0 : MeasurableSet {p : X × Maps | p.2 (clamp 0) = pt 0} :=
    hev _ (measurableSet_singleton _)
  have hmiss : MeasurableSet {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} := by
    have h : ∀ c : X → Curve, Measurable c → ∀ n : ℕ, MeasurableSet {p : X × Maps |
        ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)) = 0} := by
      intro c hc n
      have hsub : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.closedBall_subset_closedBall
          (sub_le_self _ (by positivity)) z.2
      have hcl : Continuous fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z := by
        have : (fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z) =
            fun z => ⟨z, hsub z⟩ := funext fun z => Subtype.ext (clamp_of_mem (hsub z))
        rw [this]
        exact continuous_subtype_val.subtype_mk _
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1) =>
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)))
        (fun p => (p.2.continuous.comp (hcl.comp continuous_fst)).dist
          ((continuous_run (c p.1)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (hev _).dist (measurable_run.comp ((hc.comp measurable_fst).prodMk
          (measurable_const (a := (k.2 : ℝ)))))) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} =
        ⋂ n : ℕ, ({p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((a p.1).run (k.2 : ℝ)) = 0}ᶜ ∩
          {p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((b p.1).run (k.2 : ℝ)) = 0}ᶜ) := by
      ext p
      simp only [mem_iInter, mem_inter_iff, mem_compl_iff]
      constructor
      · intro h n
        have key : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), p.2 (clamp z) ∉ cut a b p.1 := by
          intro z
          have hz : ‖(z : ℂ)‖ ≤ 1 - 1 / (n + 1) := mem_closedBall_zero_iff.1 z.2
          have hn : (0:ℝ) < 1 / (n + 1) := by positivity
          have hm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
          exact h _ (by rw [clamp_of_mem hm]; linarith)
        exact ⟨fun ⟨⟨z, t⟩, he⟩ => key z (Or.inl ⟨t, t.2, (dist_eq_zero.1 he).symm⟩),
          fun ⟨⟨z, t⟩, he⟩ => key z (Or.inr ⟨t, t.2, (dist_eq_zero.1 he).symm⟩)⟩
      · intro h z hz hmem
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
        have hzm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) :=
          mem_closedBall_zero_iff.2 (by linarith)
        have hcz : clamp (z : ℂ) = z := Subtype.ext (clamp_of_mem z.2)
        rcases hmem with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
        · exact (h n).1 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
        · exact (h n).2 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h a ha n).compl.inter (h b hb n).compl
  have hreg : MeasurableSet {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} := by
    have e : {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} =
        Prod.fst ⁻¹' {x | pole ∈ cut a b x} ∩ ((Prod.snd ⁻¹' {OnePoint.infty})ᶜ ∩
          {q : X × Sph | value q.2 ∈ connectedComponentIn (flat a b q.1)ᶜ 0}) := by
      ext ⟨x, w⟩
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
      refine and_congr_right fun hp => ?_
      show w ∈ region a b x ↔ _
      rw [region_eq hp]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨pt_ne z, hz⟩
      · rintro ⟨hw, h⟩
        exact ⟨value w, h, pt_value hw⟩
    rw [e]
    refine (measurable_fst ((htrace a ha).union (htrace b hb))).inter
      ((measurable_snd (measurableSet_singleton _)).compl.inter ?_)
    exact (measurable_fst.prodMk (measurable_value.comp measurable_snd))
      (measurableSet_component (code_flat ha hb) 0)
  have hedge : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} := by
    have : Nonempty (Metric.sphere (0:ℂ) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    set d := denseSeq (Metric.sphere (0:ℂ) 1) with hd
    have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1}
        = {p : X × Maps | pole ∈ cut a b p.1} ∩ ⋂ i : ℕ,
          ((fun p : X × Maps => (p.1, p.2 (clamp (d i)))) ⁻¹'
            {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1})ᶜ := by
      ext p
      simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage]
      refine and_congr_right fun hp => ?_
      have hm : ∀ z : Metric.sphere (0:ℂ) 1, (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.sphere_subset_closedBall z.2
      constructor
      · intro h i hc
        refine h (clamp (d i)) ?_ hc.2
        rw [clamp_of_mem (hm _)]
        exact mem_sphere_zero_iff_norm.1 (d i).2
      · intro h z hz hc
        have hcl : Continuous fun z : Metric.sphere (0:ℂ) 1 => clamp z := by
          have : (fun z : Metric.sphere (0:ℂ) 1 => clamp z) = fun z => ⟨z, hm z⟩ :=
            funext fun z => Subtype.ext (clamp_of_mem (hm z))
          rw [this]
          exact continuous_subtype_val.subtype_mk _
        have ho : IsOpen {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} :=
          (isOpen_region hp).preimage (p.2.continuous.comp hcl)
        have hz' : (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Metric.sphere (0:ℂ) 1) ∈
            {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} := by
          show p.2 (clamp (z : ℂ)) ∈ region a b p.1
          rwa [show clamp (z : ℂ) = z from Subtype.ext (clamp_of_mem z.2)]
        obtain ⟨i, hi⟩ := (denseRange_denseSeq (Metric.sphere (0:ℂ) 1)).exists_mem_open ho ⟨_, hz'⟩
        exact h i ⟨hp, hi⟩
    rw [e]
    exact hpole.inter (MeasurableSet.iInter fun i =>
      ((measurable_fst.prodMk (hev _)) hreg).compl)
  have hinj : MeasurableSet {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 →
      p.2 z = p.2 w → z = w} := by
    let K : ℕ → Set (Ball × Ball) := fun n => {q | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧
      ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧ 1 / (n + 1) ≤ dist q.1 q.2}
    have hK : ∀ n, CompactSpace (K n) := fun n => by
      refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
      show IsClosed ({q : Ball × Ball | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩
        ({q : Ball × Ball | ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩ {q : Ball × Ball | 1 / (n + 1) ≤ dist q.1 q.2}))
      refine (isClosed_le ?_ continuous_const).inter ((isClosed_le ?_ continuous_const).inter
        (isClosed_le continuous_const continuous_dist))
      · exact (continuous_subtype_val.comp continuous_fst).norm
      · exact (continuous_subtype_val.comp continuous_snd).norm
    have h : ∀ n, MeasurableSet {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0} := fun n => by
      have := hK n
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (q : K n) => dist (p.2 q.1.1) (p.2 q.1.2))
        (fun p => (p.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (p.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun q => (hev _).dist (hev _)) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} =
        ⋂ n : ℕ, {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0}ᶜ := by
      ext p
      simp only [mem_iInter, mem_compl_iff]
      constructor
      · rintro h n ⟨⟨⟨z, w⟩, hz, hw, hd⟩, he⟩
        have hn : (0:ℝ) < 1 / (n + 1) := by positivity
        have := h z w (by dsimp only at hz; linarith) (by dsimp only at hw; linarith) (dist_eq_zero.1 he)
        subst this
        dsimp only at hd
        rw [dist_self] at hd
        linarith
      · intro h z w hz hw he
        by_contra hne
        have hpos : 0 < min (min (1 - ‖(z : ℂ)‖) (1 - ‖(w : ℂ)‖)) (dist z w) :=
          lt_min (lt_min (sub_pos.2 hz) (sub_pos.2 hw)) (dist_pos.2 hne)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        have h1 := hn.le.trans ((min_le_left _ _).trans (min_le_left _ _))
        have h2 := hn.le.trans ((min_le_left _ _).trans (min_le_right _ _))
        have h3 := hn.le.trans (min_le_right _ _)
        exact h n ⟨⟨(z, w), show _ ∧ _ ∧ _ from ⟨by linarith, by linarith, h3⟩⟩, dist_eq_zero.2 he⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h n).compl
  have hholo : MeasurableSet {p : X × Maps | ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
      ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} := by
    have h : ∀ (i : Disc) (m : ℕ) (l : List (ℚ × ℚ)),
        MeasurableSet {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      intro i m l
      have e : {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} =
          ⋂ z ∈ pts i, {f : Maps | ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
        ext f
        simp only [mem_iInter]
        exact Iff.rfl
      rw [e]
      exact MeasurableSet.biInter (pts_countable i) fun z _ =>
        measurableSet_le ((measurable_fval _).sub_const _).norm measurable_const
    have e : {p : X × Maps | ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} =
        ⋂ i : Disc, ⋂ _ : GACross.disc i ⊆ Metric.ball 0 1, ⋂ m : ℕ, ⋃ l : List (ℚ × ℚ),
          Prod.snd ⁻¹' {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      ext p
      simp only [mem_iInter, mem_iUnion, mem_preimage]
      exact Iff.rfl
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun m =>
      MeasurableSet.iUnion fun l => measurable_snd (h i m l)
  have hderiv : MeasurableSet {p : X × Maps | ∃ d : ℂ,
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
    set h : ℕ → Maps → ℂ := fun n f => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2)) with hh
    have hm : ∀ n, Measurable (h n) := fun n => (measurable_fval _).const_mul _
    have hex : MeasurableSet {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} :=
      measurableSet_exists_tendsto hm
    have hlim : Measurable fun f : Maps => limUnder atTop fun n => h n f :=
      (MeasureTheory.StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable
    have e : {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧ 0 < d.re ∧ d.im = 0} =
        {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} ∩
          {f | 0 < (limUnder atTop fun n => h n f).re ∧ (limUnder atTop fun n => h n f).im = 0} := by
      ext f
      constructor
      · rintro ⟨d, hd, h1, h2⟩
        refine ⟨⟨d, hd⟩, ?_⟩
        show 0 < (limUnder atTop fun n => h n f).re ∧ _
        rw [hd.limUnder_eq]
        exact ⟨h1, h2⟩
      · rintro ⟨⟨c, hc⟩, h1⟩
        have h1' : 0 < c.re ∧ c.im = 0 := by
          have := h1
          rw [mem_setOf_eq, hc.limUnder_eq] at this
          exact this
        exact ⟨c, hc, h1'⟩
    have key : MeasurableSet {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
      rw [e]
      exact hex.inter ((measurableSet_lt measurable_const (Complex.measurable_re.comp hlim)).inter
        (measurableSet_eq_fun (Complex.measurable_im.comp hlim) measurable_const))
    exact measurable_snd key
  have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} =
      {p : X × Maps | p.2 (clamp 0) = pt 0} ∩
      {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} ∩
      {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} ∩
      {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} ∩
      {p : X × Maps | ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} ∩
      {p : X × Maps | ∃ d : ℂ,
        Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
          0 < d.re ∧ d.im = 0} := by
    ext p
    exact ⟨fun ⟨hp, g⟩ => ⟨⟨⟨⟨⟨g.zero, g.miss⟩, hp, g.edge⟩, g.inj⟩, g.holo⟩, g.deriv⟩,
      fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨h3.1, ⟨h1, h2, h3.2, h4, h5, h6⟩⟩⟩
  rw [e]
  exact ((((h0.inter hmiss).inter hedge).inter hinj).inter hholo).inter hderiv

end

end IGBlueprint.Piece.GADisk

end GA_Disk

section GA_Ring
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GARing

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Piece.GACross
  IGBlueprint.Piece.GADisk IGBlueprint.Lib.N79_1Ring
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

variable {X : Type*} [MeasurableSpace X] {a b c : X → Curve} {s : X → ℝ}

/-! ### The disc chart -/

theorem continuousOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    ContinuousOn (fval f) (ball 0 1) := by
  intro z hz
  have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem hzc]
    exact mem_ball_zero_iff.1 hz
  have hcl : ContinuousOn clamp (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_id.congr fun w => (Subtype.ext (clamp_of_mem w.2)).symm
  have hc : ContinuousAt clamp z :=
    hcl.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hv : ContinuousAt value (f (clamp z)) := by
    revert hfin
    induction f (clamp z) using OnePoint.rec with
    | infty => exact fun h => (h rfl).elim
    | coe w =>
      intro _
      rw [OnePoint.continuousAt_coe]
      exact continuous_id.continuousAt
  have h2 : ContinuousAt (fun w => f (clamp w)) z :=
    ContinuousAt.comp (x := z) (g := fun w => f w) (f := clamp) f.continuous.continuousAt hc
  exact (ContinuousAt.comp (x := z) (g := value) (f := fun w => f (clamp w)) hv h2).continuousWithinAt

theorem differentiableOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    DifferentiableOn ℂ (fval f) (ball 0 1) := by
  intro z0 hz0
  rw [mem_ball_zero_iff] at hz0
  -- a rational disc around `z0` inside the unit disc
  set e := (1 - ‖z0‖) / 4 with he
  have he0 : 0 < e := by
    have := sub_pos.2 hz0
    positivity
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show z0.re - e / 2 < z0.re + e / 2 by linarith)
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show z0.im - e / 2 < z0.im + e / 2 by linarith)
  obtain ⟨ρ, hρa, hρb⟩ := exists_rat_btwn (show e < 2 * e by linarith)
  set i : Disc := ((q1, q2), ρ) with hi
  have hd : dist z0 (centre i) < e := by
    have h1 : |(z0 - centre i).re| < e / 2 := by
      have : (z0 - centre i).re = z0.re - q1 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    have h2 : |(z0 - centre i).im| < e / 2 := by
      have : (z0 - centre i).im = z0.im - q2 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    rw [dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  have hsub : GACross.disc i ⊆ ball 0 1 := by
    intro w hw
    rw [GACross.disc, mem_closedBall] at hw
    rw [mem_ball_zero_iff]
    have h1 := dist_triangle w (centre i) z0
    rw [dist_comm (centre i)] at h1
    have h2 := norm_le_norm_add_norm_sub' w z0
    rw [← dist_eq_norm] at h2
    have h3 : (i.2 : ℝ) < 2 * e := hρb
    have h4 : 4 * e = 1 - ‖z0‖ := by rw [he]; ring
    linarith
  have hin : inner i ∈ 𝓝 z0 := isOpen_ball.mem_nhds (mem_ball.2 (hd.trans hρa))
  have hid : inner i ⊆ GACross.disc i := ball_subset_closedBall
  choose l hl using fun m : ℕ => hf.holo i hsub m
  have hbound : ∀ m, ∀ w ∈ GACross.disc i, ‖fval f w - poly (l m) w‖ ≤ 1 / (m + 1) := by
    intro m w hw
    have hcont : Continuous fun v : GACross.disc i => ‖fval f v - poly (l m) v‖ :=
      ((((continuousOn_fval hp hf).mono hsub).comp_continuous continuous_subtype_val fun v => v.2).sub
        ((continuous_poly _).comp continuous_subtype_val)).norm
    have hcl : IsClosed {v : GACross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} :=
      isClosed_le hcont continuous_const
    have : (⟨w, hw⟩ : GACross.disc i) ∈ closure (pts i) := pts_dense i _
    have hsubp : pts i ⊆ {v : GACross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} := fun v hv =>
      hl m v hv
    have h2 := closure_minimal hsubp hcl this
    exact h2
  have hu : TendstoUniformlyOn (fun m => poly (l m)) (fval f) atTop (inner i) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with m hm w hw
    rw [dist_eq_norm]
    refine (hbound m w (hid hw)).trans_lt (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hpoly : ∀ l, Differentiable ℂ (poly l) := by
    intro l
    induction l with
    | nil => exact differentiable_const 0
    | cons q l ih => exact (differentiable_const _).add (differentiable_id.mul ih)
  have := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun m => (hpoly (l m)).differentiableOn) isOpen_ball
  exact (this.differentiableAt hin).differentiableWithinAt

theorem injOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    InjOn (fval f) (ball 0 1) := by
  intro z hz w hw h
  have hcz : (clamp z : ℂ) = z := clamp_of_mem (ball_subset_closedBall hz)
  have hcw : (clamp w : ℂ) = w := clamp_of_mem (ball_subset_closedBall hw)
  have hfin : ∀ v : Ball, ‖(v : ℂ)‖ < 1 → f v ≠ pole := fun v hv h => hf.miss v hv (h ▸ hp)
  have h1 : ‖(clamp z : ℂ)‖ < 1 := by rw [hcz]; exact mem_ball_zero_iff.1 hz
  have h2 : ‖(clamp w : ℂ)‖ < 1 := by rw [hcw]; exact mem_ball_zero_iff.1 hw
  have hv : ∀ p q : Sph, p ≠ pole → q ≠ pole → value p = value q → p = q := by
    intro p q hp hq h
    induction p using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe p =>
      induction q using OnePoint.rec with
      | infty => exact (hq rfl).elim
      | coe q => exact congrArg _ h
  have := hf.inj _ _ h1 h2 (hv _ _ (hfin _ h1) (hfin _ h2) h)
  rw [← hcz, ← hcw, this]

theorem pt_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : pt (fval f z) = f (clamp z) := by
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  unfold fval
  revert hfin
  induction f (clamp z) using OnePoint.rec with
  | infty => exact fun h => (h rfl).elim
  | coe w => exact fun _ => rfl

/-- The chart maps the open disc onto the component of `0`. -/
theorem image_disc {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    pt '' (fval f '' ball 0 1) = region a b x := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hopen : IsOpen (pt '' (fval f '' ball 0 1)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_image_of_injOn isOpen_ball (differentiableOn_fval hp hf) (injOn_fval hp hf) isOpen_ball
        Subset.rfl)
  have himg : pt '' (fval f '' ball 0 1) = (fun z => f (clamp z)) '' ball 0 1 := by
    rw [image_image]
    exact image_congr fun z hz => pt_fval hp hf hz
  have hconn : IsPreconnected (pt '' (fval f '' ball 0 1)) :=
    (((convex_ball (0 : ℂ) 1).isPreconnected.image _ (continuousOn_fval hp hf)).image _
      continuous_pt.continuousOn)
  have hcut : pt '' (fval f '' ball 0 1) ⊆ (cut a b x)ᶜ := by
    rw [himg]
    rintro _ ⟨z, hz, rfl⟩
    refine hf.miss _ ?_
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  have h00 : pt 0 ∈ pt '' (fval f '' ball 0 1) := by
    rw [himg]
    exact ⟨0, h0, hf.zero⟩
  have hsub : pt '' (fval f '' ball 0 1) ⊆ region a b x := hconn.subset_connectedComponentIn h00 hcut
  refine Subset.antisymm hsub ?_
  have hreg : IsPreconnected (region a b x) := isPreconnected_connectedComponentIn
  refine hreg.subset_of_closure_inter_subset hopen ⟨pt 0, hsub h00, h00⟩ ?_
  rintro y ⟨hy, hyr⟩
  have hK : IsCompact (range fun w : Ball => f w) := isCompact_range f.continuous
  have hcl : closure (pt '' (fval f '' ball 0 1)) ⊆ range fun w : Ball => f w := by
    refine closure_minimal ?_ hK.isClosed
    rw [himg]
    rintro _ ⟨z, -, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ := hcl hy
  have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  rcases hw1.lt_or_eq with h | h
  · rw [himg]
    refine ⟨w, mem_ball_zero_iff.2 h, ?_⟩
    exact congrArg f (Subtype.ext (clamp_of_mem w.2))
  · exact absurd hyr (hf.edge w h)

/-- The normalized chart is unique. -/
theorem diskGood_unique {x : X} {f g : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f)
    (hg : DiskGood a b x g) : f = g := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz : ∀ h : Maps, DiskGood a b x h → fval h 0 = 0 := by
    intro h hh
    unfold fval
    rw [hh.zero]
    rfl
  have himg : fval f '' ball 0 1 = fval g '' ball 0 1 :=
    (image_injective.2 OnePoint.coe_injective) ((image_disc hp hf).trans (image_disc hp hg).symm)
  have key : ∀ f g : Maps, DiskGood a b x f → DiskGood a b x g → fval f '' ball 0 1 = fval g '' ball 0 1 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, fval g (h z) = fval f z := by
    intro f g hf hg himg
    refine ⟨fun z => Function.invFunOn (fval g) (ball 0 1) (fval f z), ?_, ?_, ?_, ?_⟩
    · exact (differentiableOn_invFunOn isOpen_ball (differentiableOn_fval hp hg) (injOn_fval hp hg)).comp
        (differentiableOn_fval hp hf) fun z hz => by
          have := mem_image_of_mem (fval f) hz
          rwa [himg] at this
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_mem h1
    · show Function.invFunOn (fval g) (ball 0 1) (fval f 0) = 0
      have h1 := (injOn_fval hp hg).leftInvOn_invFunOn h0
      rw [hz g hg] at h1
      rwa [hz f hf]
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_eq h1
  obtain ⟨h, hhd, hhm, hh0, hhe⟩ := key f g hf hg himg
  obtain ⟨k, hkd, hkm, hk0, hke⟩ := key g f hg hf himg.symm
  have hkh : ∀ z ∈ ball (0 : ℂ) 1, k (h z) = z := fun z hz =>
    injOn_fval hp hf (hkm (hhm hz)) hz (by rw [hke _ (hhm hz), hhe z hz])
  have hle : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h (ball 0 1) → MapsTo h (ball 0 1) (ball 0 1) → h 0 = 0 →
      ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ := fun h hd hm h0 z hz =>
    Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) h0 (mem_ball_zero_iff.1 hz)
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hle h hhd hhm hh0 z hz) (by simpa [hkh z hz] using hle k hkd hkm hk0 _ (hhm hz))
  have hq : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hhd
  have hslope : ∀ z : ℂ, z ≠ 0 → dslope h 0 z = h z / z := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, hh0, sub_zero, sub_zero]
  have hq1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖dslope h 0 z‖ = 1 := fun z hz hz0 => by
    rw [hslope z hz0, norm_div, heq z hz, div_self (norm_ne_zero_iff.2 hz0)]
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hhalf0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, ‖dslope h 0 z‖ ≤ 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same]
      have := Complex.norm_deriv_le_div_of_mapsTo_ball hhd
        (by rw [hh0]; exact hhm.mono_right ball_subset_closedBall) one_pos
      simpa using this
    · exact (hq1 z hz hz0).le
  have hconst : EqOn (dslope h 0) (Function.const ℂ (dslope h 0 (1 / 2))) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hq hhalf
      (fun z hz => by
        simp only [Function.comp, mem_setOf_eq, hq1 _ hhalf hhalf0]
        exact hmax z hz)
  set u := dslope h 0 (1 / 2) with hu
  have hu1 : ‖u‖ = 1 := hq1 _ hhalf hhalf0
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hhu : ∀ z ∈ ball (0 : ℂ) 1, h z = u * z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hh0, mul_zero]
    have := hconst hz
    rw [hslope z hz0, Function.const_apply] at this
    rwa [div_eq_iff hz0] at this
  -- the derivatives at 0 are positive
  obtain ⟨d, hd, hdre, hdim⟩ := hf.deriv
  obtain ⟨d', hd', hdre', hdim'⟩ := hg.deriv
  have hdq : ∀ (f : Maps), DiskGood a b x f → ∀ v : ℂ, v ≠ 0 →
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (v * (1 / ((n : ℂ) + 2)))) atTop
        (𝓝 (v * deriv (fval f) 0)) := by
    intro f hf v hv
    have hD : HasDerivAt (fval f) (deriv (fval f) 0) 0 :=
      ((differentiableOn_fval hp hf).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have ht : Tendsto (fun n : ℕ => v * (1 / ((n : ℂ) + 2))) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝 0) := by
          refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
          push_cast
          ring_nf
        simpa using h1.const_mul v
      · have : ((n : ℂ) + 2) ≠ 0 := by
          have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          exact_mod_cast this
        exact mul_ne_zero hv (one_div_ne_zero this)
    have := (hD.tendsto_slope.comp ht).const_mul v
    refine this.congr fun n => ?_
    have h2 : ((n : ℂ) + 2) ≠ 0 := by
      have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact_mod_cast this
    simp only [Function.comp, slope_def_field, hz f hf, sub_zero]
    field_simp
  have hdD : d = deriv (fval f) 0 := by
    have := hdq f hf 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd this
  have hdD' : d' = deriv (fval g) 0 := by
    have := hdq g hg 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd' this
  have hdd : d = u * d' := by
    rw [hdD']
    refine tendsto_nhds_unique hd ((hdq g hg u hu0).congr fun n => ?_)
    have hm : (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one]
      have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
        have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [h, Complex.norm_natCast]
        push_cast
        ring
      rw [this, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [← hhu _ hm, hhe _ hm]
  have hu_eq : u = 1 := by
    have hdr : d = (d.re : ℂ) := Complex.ext (by simp) (by simp [hdim])
    have hdr' : d' = (d'.re : ℂ) := Complex.ext (by simp) (by simp [hdim'])
    have hnorm : d.re = d'.re := by
      have := congrArg norm hdd
      rw [norm_mul, hu1, one_mul, hdr, hdr', Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hdre.le, Real.norm_of_nonneg hdre'.le] at this
      exact this
    have hd0 : d' ≠ 0 := fun h => by rw [h] at hdre'; simp at hdre'
    have : d = d' := by rw [hdr, hdr', hnorm]
    rw [this] at hdd
    exact mul_right_cancel₀ hd0 (by rw [one_mul]; exact hdd.symm)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, f (clamp z) = g (clamp z) := by
    intro z hz
    have : fval f z = fval g z := by rw [← hhe z hz, hhu z hz, hu_eq, one_mul]
    rw [← pt_fval hp hf hz, ← pt_fval hp hg hz, this]
  have hdense : Dense {w : Ball | ‖(w : ℂ)‖ < 1} := by
    rw [Metric.dense_iff]
    intro w r hr
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    set t := min (r / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
    have ht1 : t ≤ r / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    have hn : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ = (1 - t) * ‖(w : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hlt : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ < 1 := by
      rw [hn]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) hw) (by linarith)
    refine ⟨⟨((1 - t : ℝ) : ℂ) * (w : ℂ), mem_closedBall_zero_iff.2 hlt.le⟩, ?_, hlt⟩
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    have : ((1 - t : ℝ) : ℂ) * (w : ℂ) - w = -((t : ℂ) * w) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht0.le hw) (by linarith)
  refine ContinuousMap.ext fun w => ?_
  have := Continuous.ext_on hdense f.continuous g.continuous (fun w hw => by
    have h := hball w (mem_ball_zero_iff.2 hw)
    have e : clamp (w : ℂ) = w := Subtype.ext (clamp_of_mem w.2)
    rwa [e] at h)
  exact congrFun this w

/-! ### The code of the ring map -/

/-- The ring of modulus `s` in the coordinates `(−log|z| / s, z / |z|)`. -/
abbrev Dom := Ioo (0 : ℝ) 1 × Circle
abbrev Code := C(Dom, ℂ)

instance : MeasurableSpace Code := borel Code
instance : BorelSpace Code := ⟨rfl⟩

instance : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace

theorem code_standard : StandardBorelSpace Code := by
  infer_instance

def proj (u : ℝ) : Ioo (0 : ℝ) 1 :=
  open Classical in
  if h : u ∈ Ioo (0 : ℝ) 1 then ⟨u, h⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

theorem proj_of_mem {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) : (proj u : ℝ) = u := by
  unfold proj
  rw [dif_pos h]

/-- The point of the code domain of a point of the ring of modulus `s`. -/
def place (s : ℝ) (z : ℂ) : Dom := (proj (-Real.log ‖z‖ / s), Circle.exp z.arg)

def kfun (κ : Code) (s : ℝ) (z : ℂ) : ℂ := κ (place s z)

/-- The function on the strip. -/
def sfun (κ : Code) (s : ℝ) (w : ℂ) : ℂ := κ (proj (1 - w.re / s), Circle.exp w.im)

theorem circle_arg {z : ℂ} (hz : z ≠ 0) : ((Circle.exp z.arg : Circle) : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem mem_ann_iff {s : ℝ} (hs : 0 < s) {z : ℂ} :
    z ∈ ann (Real.exp (-s)) ↔ z ≠ 0 ∧ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1 := by
  have key : z ≠ 0 → (z ∈ ann (Real.exp (-s)) ↔ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1) := by
    intro hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : Real.exp (-s) < ‖z‖ ↔ -s < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hn).symm
    have h2 : ‖z‖ < 1 ↔ Real.log ‖z‖ < 0 := (Real.log_neg_iff hn).symm
    show _ ∧ _ ↔ _ ∧ _
    rw [h1, h2, lt_div_iff₀ hs, zero_mul, div_lt_one hs]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  constructor
  · intro h
    have hz : z ≠ 0 := fun h0 => by
      have := h.1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 (Real.exp_pos _).le)
    exact ⟨hz, (key hz).1 h⟩
  · rintro ⟨hz, h⟩
    exact (key hz).2 h

theorem ne_zero_of_mem_ann {s : ℝ} (hs : 0 < s) {z : ℂ} (h : z ∈ ann (Real.exp (-s))) : z ≠ 0 :=
  ((mem_ann_iff hs).1 h).1

/-- The point of the ring with a given code point. -/
def unplace (s : ℝ) (p : Dom) : ℂ := (Real.exp (-s * p.1) : ℂ) * (p.2 : ℂ)

theorem norm_unplace (s : ℝ) (p : Dom) : ‖unplace s p‖ = Real.exp (-s * p.1) := by
  rw [unplace, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem unplace_spec {s : ℝ} (hs : 0 < s) (p : Dom) :
    unplace s p ∈ ann (Real.exp (-s)) ∧ place s (unplace s p) = p := by
  have h1 := p.1.2.1
  have h2 := p.1.2.2
  have hlog : -Real.log ‖unplace s p‖ / s = p.1 := by
    rw [norm_unplace, Real.log_exp]
    field_simp
  have hne : unplace s p ≠ 0 := norm_pos_iff.1 (by rw [norm_unplace]; exact Real.exp_pos _)
  refine ⟨(mem_ann_iff hs).2 ⟨hne, by rw [hlog]; exact p.1.2⟩, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    show (proj (-Real.log ‖unplace s p‖ / s) : ℝ) = p.1
    rw [hlog, proj_of_mem p.1.2]
  · apply Subtype.ext
    show ((Circle.exp (unplace s p).arg : Circle) : ℂ) = p.2
    rw [circle_arg hne, norm_unplace]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

theorem unplace_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    unplace s (place s z) = z := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : (place s z).1.1 = -Real.log ‖z‖ / s := proj_of_mem h
  have h2 : ((place s z).2 : ℂ) = z / ‖z‖ := circle_arg h0
  unfold unplace
  rw [h1, h2]
  have : -s * (-Real.log ‖z‖ / s) = Real.log ‖z‖ := by field_simp
  rw [this, Real.exp_log hn]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')

theorem sfun_eq {κ : Code} {s : ℝ} (hs : 0 < s) (w : ℂ) : sfun κ s w = kfun κ s (Complex.exp (w - s)) := by
  have h1 : -Real.log ‖Complex.exp (w - s)‖ / s = 1 - w.re / s := by
    rw [Complex.norm_exp, Real.log_exp, Complex.sub_re, Complex.ofReal_re]
    field_simp
    ring
  have h2 : Circle.exp (Complex.exp (w - s)).arg = Circle.exp w.im := by
    apply Subtype.ext
    rw [circle_arg (Complex.exp_ne_zero _), Circle.coe_exp, eq_comm, eq_div_iff
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))), Complex.norm_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp
  unfold sfun kfun place
  rw [h1, h2]

/-- The place of a point of the ring is continuous in the modulus and the point. -/
theorem continuousAt_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    ContinuousAt (fun q : ℝ × ℂ => place q.1 q.2) (s, z) := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hu : ContinuousAt (fun q : ℝ × ℂ => -Real.log ‖q.2‖ / q.1) (s, z) :=
    ((continuousAt_snd.norm.log hn).neg).div continuousAt_fst hs.ne'
  have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, z), -Real.log ‖q.2‖ / q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ≠ 0 :=
    (hu.eventually (isOpen_Ioo.mem_nhds h)).and (continuousAt_snd.eventually_ne h0)
  refine ContinuousAt.prodMk ?_ ?_
  · rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine hu.congr (hev.mono fun q hq => ?_)
    exact (proj_of_mem hq.1).symm
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have : ContinuousAt (fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ)) (s, z) :=
      continuousAt_snd.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd.norm)
        (Complex.ofReal_ne_zero.2 hn)
    refine this.congr (hev.mono fun q hq => ?_)
    exact (circle_arg hq.2).symm

/-- The codes of holomorphic functions form a closed set. -/
theorem measurableSet_holo :
    MeasurableSet {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))} := by
  set T : Set (Ioi (0 : ℝ) × Code) := {q | DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-(q.1 : ℝ))))}
    with hT
  have hclosed : IsClosed T := by
    refine IsSeqClosed.isClosed fun q q0 hq hlim => ?_
    have hs0 : (0 : ℝ) < q0.1 := q0.1.2
    have hs : Tendsto (fun n => ((q n).1 : ℝ)) atTop (𝓝 q0.1) :=
      (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp hlim)
    have hκ : Tendsto (fun n => (q n).2) atTop (𝓝 q0.2) := (continuous_snd.tendsto _).comp hlim
    intro z0 hz0
    -- a closed disc around `z0` in all the rings
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_ann (Real.exp (-(q0.1 : ℝ)))) z0 hz0
    set W := ball z0 (r / 2) with hW
    have hWsub : W ⊆ ann (Real.exp (-(q0.1 : ℝ))) := (ball_subset_ball (by linarith)).trans hrb
    have hev : ∀ᶠ n in atTop, W ⊆ ann (Real.exp (-((q n).1 : ℝ))) := by
      have hC : closedBall z0 (r / 2) ⊆ ann (Real.exp (-(q0.1 : ℝ))) :=
        (closedBall_subset_ball (by linarith)).trans hrb
      have hne : (closedBall z0 (r / 2)).Nonempty := ⟨z0, mem_closedBall_self (by linarith)⟩
      obtain ⟨m, hm, hmin⟩ := (isCompact_closedBall z0 (r / 2)).exists_isMinOn hne continuous_norm.continuousOn
      have h1 : ∀ᶠ n in atTop, Real.exp (-((q n).1 : ℝ)) < ‖m‖ :=
        ((Real.continuous_exp.tendsto _).comp hs.neg).eventually (gt_mem_nhds (hC hm).1)
      refine h1.mono fun n hn w hw => ?_
      have hw' := ball_subset_closedBall hw
      exact ⟨hn.trans_le (hmin hw'), (hC hw').2⟩
    have hunif : TendstoLocallyUniformlyOn (fun n => kfun (q n).2 (q n).1) (kfun q0.2 q0.1) atTop W := by
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro x hx
      have hxA := hWsub hx
      have hev2 : Continuous fun p : Code × Dom => p.1 p.2 := continuous_eval
      have hG : ContinuousAt (fun p : (ℝ × Code) × ℂ => p.1.2 (place p.1.1 p.2)) (((q0.1 : ℝ), q0.2), x) := by
        have h1 : ContinuousAt (fun p : (ℝ × Code) × ℂ => place p.1.1 p.2) (((q0.1 : ℝ), q0.2), x) :=
          ContinuousAt.comp (x := (((q0.1 : ℝ), q0.2), x)) (g := fun q : ℝ × ℂ => place q.1 q.2)
            (f := fun p : (ℝ × Code) × ℂ => (p.1.1, p.2)) (continuousAt_place hs0 hxA)
            ((continuousAt_fst.fst).prodMk continuousAt_snd)
        exact hev2.continuousAt.comp ((continuousAt_fst.snd).prodMk h1)
      have hA : Tendsto (fun p : ℕ × ℂ => ((((q p.1).1 : ℝ), (q p.1).2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        ((hs.prodMk_nhds hκ).comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have hB : Tendsto (fun p : ℕ × ℂ => (((q0.1 : ℝ), q0.2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      exact ((hG.tendsto.comp hB).prodMk_nhds (hG.tendsto.comp hA)).mono_right (nhds_le_uniformity _)
    have hd : DifferentiableOn ℂ (kfun q0.2 q0.1) W :=
      hunif.differentiableOn (hev.mono fun n hn => (hq n).mono hn) isOpen_ball
    exact (hd.differentiableAt (ball_mem_nhds _ (half_pos hr))).differentiableWithinAt
  have himg : {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))}
      = (fun q : Ioi (0 : ℝ) × Code => ((q.1 : ℝ), q.2)) '' T := by
    ext q
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨(⟨q.1, h0⟩, q.2), h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, hp⟩
  rw [himg]
  exact (((MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id).measurableSet_image).2
    hclosed.measurableSet

/-! ### The conditions on the ring map -/

/-- The closest point of the closed disc. -/
def ret (z : ℂ) : Ball :=
  ⟨z / (max 1 ‖z‖ : ℝ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _⟩

theorem continuous_ret : Continuous ret := by
  refine Continuous.subtype_mk (continuous_id.div ?_ fun z => ?_) _
  · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  · exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem ret_of_mem {z : ℂ} (h : ‖z‖ ≤ 1) : (ret z : ℂ) = z := by
  show z / (max 1 ‖z‖ : ℝ) = z
  rw [max_eq_left h]
  simp

def dense : Set Dom := Classical.choose (exists_countable_dense Dom)

theorem dense_countable : dense.Countable := (Classical.choose_spec (exists_countable_dense Dom)).1

theorem dense_dense : Dense dense := (Classical.choose_spec (exists_countable_dense Dom)).2

/-- The code of a normalized map of the ring of modulus `s x` onto the region of the chart `f` without the curve
`c x`. -/
structure AnnGood (c : X → Curve) (s : X → ℝ) (x : X) (f : Maps) (κ : Code) : Prop where
  pos : 0 < s x
  apart : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ (c x).trace
  holo : DifferentiableOn ℂ (kfun κ (s x)) (ann (Real.exp (-s x)))
  inj : Function.Injective κ
  maps : ∀ p, ‖κ p‖ < 1 ∧ f (ret (κ p)) ∉ (c x).trace
  outer : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖κ p‖
  inner : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
    infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)
  base : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
    ‖κ p - 1‖ ≤ 1 / (m + 1)
  arc : ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
    1 / (m + 1) ≤ ‖κ p - 1‖

theorem of_dense {U : Set Dom} (hU : IsOpen U) {T : Set Dom} (hT : IsClosed T) (h : ∀ p ∈ dense, p ∈ U → p ∈ T)
    {p : Dom} (hp : p ∈ U) : p ∈ T :=
  closure_minimal (fun q hq => h q hq.2 hq.1) hT (dense_dense.open_subset_closure_inter hU hp)

theorem trace_compact (d : Curve) : IsCompact d.trace ∧ d.trace.Nonempty := by
  constructor
  · have : d.trace = range d.rep := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [this]
    exact isCompact_range d.rep.continuous
  · exact ⟨d.run 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The set of disc points which the chart sends to the third curve. -/
def K (c : X → Curve) (x : X) (f : Maps) : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 1 ∧ f (clamp z) ∈ (c x).trace}

theorem K_eq (c : X → Curve) (x : X) (f : Maps) :
    K c x f = Subtype.val '' ((fun w : Ball => f w) ⁻¹' (c x).trace) := by
  have e : ∀ w : Ball, clamp (w : ℂ) = w := fun w => Subtype.ext (clamp_of_mem w.2)
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    have := e ⟨z, hz⟩
    simp only at this
    rwa [this] at h
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, by rw [e]; exact hw⟩

theorem isCompact_K (c : X → Curve) (x : X) (f : Maps) : IsCompact (K c x f) := by
  rw [K_eq]
  exact (((trace_compact (c x)).1.isClosed.preimage f.continuous).isCompact).image continuous_subtype_val

theorem ringGood {x : X} {f : Maps} {κ : Code} (h : AnnGood c s x f κ) :
    ∃ ρ < 1, (∀ p ∈ K c x f, ‖p‖ ≤ ρ) ∧ RingGood (K c x f) (Real.exp (-s x)) (kfun κ (s x)) := by
  have hs := h.pos
  set r := Real.exp (-s x) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hKb : ∃ ρ < 1, ∀ p ∈ K c x f, ‖p‖ ≤ ρ := by
    rcases (K c x f).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    obtain ⟨m, hm, hmax⟩ := (isCompact_K c x f).exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖m‖, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm.1) fun h1 => ?_, fun p hp => hmax hp⟩
    refine h.apart (clamp m) ?_ hm.2
    rw [clamp_of_mem hm.1]
    exact h1
  obtain ⟨ρ, hρ, hKρ⟩ := hKb
  refine ⟨ρ, hρ, hKρ, ?_⟩
  have hplace : ∀ z ∈ ann r, place (s x) z = (proj (-Real.log ‖z‖ / s x), Circle.exp z.arg) := fun _ _ => rfl
  have hu : ∀ z ∈ ann r, ((place (s x) z).1 : ℝ) = -Real.log ‖z‖ / s x := fun z hz =>
    proj_of_mem ((mem_ann_iff hs).1 hz).2
  -- near the outer edge the first coordinate is small
  have hsmall : ∀ t : ℝ, 0 < t → ∀ z ∈ ann r, Real.exp (-(s x * t)) < ‖z‖ → ((place (s x) z).1 : ℝ) < t := by
    intro t ht z hz h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have := (Real.lt_log_iff_exp_lt hz0).2 h1
    rw [hu z hz, div_lt_iff₀ hs, mul_comm t]
    linarith
  have hδ : ∀ t : ℝ, 0 < t → 0 < 1 - Real.exp (-(s x * t)) := fun t ht =>
    sub_pos.2 (Real.exp_lt_one_iff.2 (by have := mul_pos hs ht; linarith))
  have hcirc : ∀ z0 : ℂ, z0 ≠ 0 → ‖z0‖ = 1 →
      Tendsto (fun z => ((Circle.exp z.arg : Circle) : ℂ)) (𝓝 z0) (𝓝 z0) := by
    intro z0 h0 h1
    have hc : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) z0 :=
      continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm)
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
    have hv : z0 / (‖z0‖ : ℂ) = z0 := by rw [h1]; simp
    have ht : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝 z0) (𝓝 z0) := by
      have := hc.tendsto
      rwa [hv] at this
    exact ht.congr' ((eventually_ne_nhds h0).mono fun z hz => (circle_arg hz).symm)
  refine ⟨h.holo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw he
    have := h.inj he
    rw [← unplace_place hs hz, ← unplace_place hs hw, this]
  · intro z hz
    obtain ⟨h1, h2⟩ := h.maps (place (s x) z)
    refine ⟨mem_ball_zero_iff.2 h1, fun hK => h2 ?_⟩
    have e : ret (κ (place (s x) z)) = clamp (κ (place (s x) z)) := by
      apply Subtype.ext
      rw [ret_of_mem h1.le, clamp_of_mem (mem_closedBall_zero_iff.2 h1.le)]
    rw [e]
    exact hK.2
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.outer m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    refine ⟨_, hδ _ hn0, fun z hz h1 => ?_⟩
    rw [sub_sub_cancel] at h1
    have h2 := hsmall _ hn0 z hz h1
    have := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2)}) (T := {p | 1 - 1 / (m + 1) ≤ ‖κ p‖})
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const κ.continuous.norm) hn h2
    exact lt_of_lt_of_le (by linarith) this
  · intro ε hε
    have hKc : ∃ η > 0, ∀ w : Ball, infDist (f w) (c x).trace < η → ∃ p ∈ K c x f, ‖(w : ℂ) - p‖ < ε := by
      set C : Set Ball := {w | ∀ p ∈ K c x f, ε ≤ ‖(w : ℂ) - p‖} with hC
      have hCc : IsClosed C := by
        have : C = ⋂ p ∈ K c x f, {w : Ball | ε ≤ ‖(w : ℂ) - p‖} := by
          ext w
          simp [hC]
        rw [this]
        exact isClosed_biInter fun p _ =>
          isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hg : Continuous fun w : Ball => infDist (f w) (c x).trace := (continuous_infDist_pt _).comp f.continuous
      rcases C.eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun w _ => ?_⟩
        have : w ∉ C := by rw [he]; exact notMem_empty _
        simpa [hC] using this
      obtain ⟨m, hm, hmin⟩ := hCc.isCompact.exists_isMinOn hne hg.continuousOn
      have hpos : 0 < infDist (f m) (c x).trace := by
        refine ((trace_compact (c x)).1.isClosed.notMem_iff_infDist_pos (trace_compact (c x)).2).1 fun hmt => ?_
        have hmK : (m : ℂ) ∈ K c x f := by
          refine ⟨m.2, ?_⟩
          have e : clamp (m : ℂ) = m := Subtype.ext (clamp_of_mem m.2)
          rwa [e]
        have := hm _ hmK
        simp at this
        linarith
      refine ⟨_, hpos, fun w hw => ?_⟩
      have : w ∉ C := fun hwC => absurd hw (not_lt.2 (hmin hwC))
      simpa [hC] using this
    obtain ⟨η, hη, hKη⟩ := hKc
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    obtain ⟨n, hn⟩ := h.inner m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hn1 : (1 : ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hd : 0 < Real.exp (-(s x * (1 - 1 / (n + 2)))) - r := by
      refine sub_pos.2 (Real.exp_lt_exp.2 ?_)
      have : s x * (1 - 1 / (n + 2)) < s x * 1 := mul_lt_mul_of_pos_left (by linarith) hs
      linarith
    refine ⟨_, hd, fun z hz h1 => ?_⟩
    rw [add_sub_cancel] at h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have h2 : 1 - 1 / (n + 2) < ((place (s x) z).1 : ℝ) := by
      have := (Real.log_lt_iff_lt_exp hz0).2 h1
      rw [hu z hz, lt_div_iff₀ hs, mul_comm]
      linarith
    have h3 := of_dense (U := {p : Dom | 1 - 1 / (n + 2) < (p.1 : ℝ)})
      (T := {p | infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)})
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
      (isClosed_le ((continuous_infDist_pt _).comp (f.continuous.comp (continuous_ret.comp κ.continuous)))
        continuous_const) hn h2
    have h4 := (h.maps (place (s x) z)).1
    obtain ⟨p, hp, hpd⟩ := hKη (ret (κ (place (s x) z))) (lt_of_le_of_lt h3 hm)
    rw [ret_of_mem h4.le] at hpd
    exact ⟨p, hp, hpd⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.base m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖(1 : ℂ)‖
      rw [norm_one]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ < 1 / (n + 2) := by
      have := Metric.tendsto_nhds.1 (hcirc 1 one_ne_zero norm_one) _ hn0
      simpa only [dist_eq_norm] using this
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h1.and h2), self_mem_nhdsWithin] with z hz hzA
    have h3 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2)})
      (T := {p | ‖κ p - 1‖ ≤ 1 / (m + 1)})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm continuous_const))
      (isClosed_le (κ.continuous.sub continuous_const).norm continuous_const)
      (fun p hp h => hn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt h3 hm
  · intro c0 hc0 hne ht
    have hc00 : c0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hc0]; exact one_ne_zero)
    have hd : 0 < ‖c0 - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
    have hj2 : (1 : ℝ) / (j + 2) < ‖c0 - 1‖ :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj
    obtain ⟨m, n, hmn⟩ := h.arc j
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hne' : (𝓝[{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}] c0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      set t := min (ε / 2) ((1 - r) / 2) with htt
      have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
      have ht1 : t ≤ ε / 2 := min_le_left _ _
      have ht2 : t ≤ (1 - r) / 2 := min_le_right _ _
      have hr0 : 0 < r := Real.exp_pos _
      have hn1 : ‖((1 - t : ℝ) : ℂ) * c0‖ = 1 - t := by
        rw [norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine ⟨((1 - t : ℝ) : ℂ) * c0, ⟨by rw [hn1]; linarith, by rw [hn1]; linarith⟩, ?_⟩
      have : c0 - ((1 - t : ℝ) : ℂ) * c0 = (t : ℂ) * c0 := by push_cast; ring
      rw [dist_eq_norm, this, norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      linarith
    have h1 : ∀ᶠ z in 𝓝 c0, Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖c0‖
      rw [hc0]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 c0, 1 / (j + 2) < ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ :=
      ((hcirc c0 hc00 hc0).sub_const 1).norm.eventually (lt_mem_nhds hj2)
    have h3 : ∀ᶠ z in 𝓝[ann r] c0, ‖kfun κ (s x) z - 1‖ < 1 / (m + 1) := by
      have := Metric.tendsto_nhds.1 ht _ hm0
      simpa only [dist_eq_norm] using this
    obtain ⟨z, ⟨hz, hzA⟩, hz3⟩ :=
      (((eventually_nhdsWithin_of_eventually_nhds (h1.and h2)).and self_mem_nhdsWithin).and h3).exists
    have h4 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖})
      (T := {p | 1 / (m + 1) ≤ ‖κ p - 1‖})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm))
      (isClosed_le continuous_const (κ.continuous.sub continuous_const).norm)
      (fun p hp h => hmn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    exact absurd hz3 (not_lt.2 h4)

theorem annGood_unique {x : X} {f : Maps} {κ κ' : Code} (h : AnnGood c s x f κ) (h' : AnnGood c s x f κ') :
    κ = κ' := by
  obtain ⟨ρ, hρ, hKρ, hr⟩ := ringGood h
  obtain ⟨-, -, -, hr'⟩ := ringGood h'
  have hs := h.pos
  have he := hr.unique (isCompact_K c x f).isClosed hρ hKρ (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by linarith)) hr'
  refine ContinuousMap.ext fun p => ?_
  obtain ⟨hm, hp⟩ := unplace_spec hs p
  have := he hm
  simpa only [kfun, hp] using this

/-! ### Measurability -/

theorem measurable_dist_trace {Y : Type*} [MeasurableSpace Y] {d : Y → Curve} (hd : Measurable d) {g : Y → Sph}
    (hg : Measurable g) : Measurable fun y => infDist (g y) (d y).trace := by
  set t : ℕ → unitInterval := denseSeq unitInterval with ht
  have he : ∀ y, infDist (g y) (d y).trace = ⨅ n, dist (g y) ((d y).run (t n)) := by
    intro y
    have hcont : Continuous fun u : unitInterval => (d y).run u := by
      have : (fun u : unitInterval => (d y).run u) = (d y).rep := funext fun u => by simp [Curve.run, u.2]
      rw [this]
      exact (d y).rep.continuous
    have hbdd : BddBelow (range fun n => dist (g y) ((d y).run (t n))) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem ⟨_, (t n).2, rfl⟩) ?_
    refine (le_infDist (trace_compact (d y)).2).2 fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hw
    have hcl : IsClosed {u : unitInterval | (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run u)} :=
      isClosed_le continuous_const (continuous_const.dist hcont)
    have key : ∀ v : unitInterval, (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run v) := by
      intro v
      exact (denseRange_denseSeq unitInterval).induction_on v hcl fun n => ciInf_le hbdd n
    exact key ⟨u, hu⟩
  simp only [he]
  exact Measurable.iInf fun n => hg.dist
    (measurable_run.comp (hd.prodMk (measurable_const (a := (t n : ℝ)))))

variable (a b c s) in
/-- The graph of the two maps. -/
def Graph : Set (X × Maps × Code) :=
  {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1 ∧ AnnGood c s q.1 q.2.1 q.2.2}

theorem measurableSet_graph (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    MeasurableSet (Graph a b c s) := by
  have : CompleteSpace Sph := complete_of_compact
  have := maps_standard
  have hf : Measurable fun q : X × Maps × Code => q.2.1 := measurable_snd.fst
  have hκ : Measurable fun q : X × Maps × Code => q.2.2 := measurable_snd.snd
  have hdisk : MeasurableSet {q : X × Maps × Code | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} :=
    (measurable_fst.prodMk hf) (measurableSet_good ha hb)
  have hκp : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.2 p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hκ
  have hfw : Measurable fun q : Maps × Ball => q.1 q.2 := continuous_eval.measurable
  have hfr : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.1 (ret (q.2.2 p)) := fun p =>
    hfw.comp (hf.prodMk (continuous_ret.measurable.comp (hκp p)))
  have hcx : Measurable fun q : X × Maps × Code => c q.1 := hc.comp measurable_fst
  have hdist : ∀ p : Dom, Measurable fun q : X × Maps × Code =>
      infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace := fun p => measurable_dist_trace hcx (hfr p)
  have hsx : Measurable fun q : X × Maps × Code => s q.1 := hs.comp measurable_fst
  have hapart : MeasurableSet {q : X × Maps × Code |
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} := by
    set S : Set Ball := {z | ‖(z : ℂ)‖ = 1} with hS
    have : CompactSpace S := isCompact_iff_compactSpace.1
      (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact
    have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := S)
      (g := fun q z => infDist (q.2.1 (z : Ball)) (c q.1).trace)
      (fun q => (continuous_infDist_pt _).comp (q.2.1.continuous.comp continuous_subtype_val))
      (fun z => measurable_dist_trace hcx
        ((ContinuousEvalConst.continuous_eval_const (z : Ball)).measurable.comp hf))
      (fun _ _ => infDist_nonneg)
    refine (congrArg MeasurableSet ?_).mp hz.compl
    ext q
    have hm : ∀ z : Ball, infDist (q.2.1 z) (c q.1).trace = 0 ↔ q.2.1 z ∈ (c q.1).trace := fun z =>
      ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
    simp only [mem_compl_iff, mem_setOf_eq, not_exists, hm]
    exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z z.2⟩
  have hholo : MeasurableSet {q : X × Maps × Code |
      0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} :=
    (hsx.prodMk hκ) measurableSet_holo
  have hcompact : ∀ n : ℕ, IsCompact {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} := by
    intro n
    have h1 : IsCompact (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3)) : Set (Ioo (0 : ℝ) 1)) := by
      refine Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun u hu => ?_
      have h0 : (0 : ℝ) < 1 / (n + 3) := by positivity
      rw [Subtype.range_coe]
      exact ⟨h0.trans_le hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩
    have : {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}
        = (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3))) ×ˢ univ := by
      ext p
      simp
    rw [this]
    exact h1.prod isCompact_univ
  have hcover : ∀ p : Dom, ∀ᶠ n : ℕ in atTop, (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
    intro p
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      refine ((tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
      push_cast
      ring_nf
    filter_upwards [h.eventually (gt_mem_nhds p.1.2.1),
      h.eventually (gt_mem_nhds (sub_pos.2 p.1.2.2))] with n h1 h2
    exact ⟨h1.le, by linarith⟩
  have hinj : MeasurableSet {q : X × Maps × Code | Function.Injective q.2.2} := by
    have hpair : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ pp : Dom × Dom,
        ((pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2) ∧
        q.2.2 pp.1 = q.2.2 pp.2} := by
      intro n
      set P : Set (Dom × Dom) := {pp | (pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2} with hP
      have : CompactSpace P := by
        refine isCompact_iff_compactSpace.1 ?_
        have : P = ({p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} ×ˢ
            {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}) ∩ {pp | 1 / (n + 1) ≤ dist pp.1 pp.2} := by
          ext pp
          simp [hP, and_assoc]
        rw [this]
        exact ((hcompact n).prod (hcompact n)).inter_right (isClosed_le continuous_const continuous_dist)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q pp => dist (q.2.2 (pp : Dom × Dom).1) (q.2.2 (pp : Dom × Dom).2))
        (fun q => (q.2.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (q.2.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun pp => (hκp _).dist (hκp _)) (fun _ _ => dist_nonneg)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      simp only [mem_setOf_eq, dist_eq_zero]
      exact ⟨fun ⟨pp, h⟩ => ⟨pp.1, pp.2, h⟩, fun ⟨pp, h1, h2⟩ => ⟨⟨pp, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hpair).compl
    ext q
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists, not_and]
    constructor
    · intro h p p' he
      by_contra hne
      have hd : 0 < dist p p' := dist_pos.2 hne
      have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ dist p p' :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)).mono fun _ h => h.le
      obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and ((hcover p).and (hcover p'))).exists
      exact h n (p, p') ⟨hn2, hn3, hn1⟩ he
    · intro h n pp hpp he
      have := h he
      rw [this, dist_self] at hpp
      exact absurd hpp.2.2 (not_le.2 (by positivity))
  have hmaps : MeasurableSet {q : X × Maps × Code |
      ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} := by
    have hbad : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ p : Dom,
        (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
        max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0} := by
      intro n
      set P : Set Dom := {p | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} with hP
      have : CompactSpace P := isCompact_iff_compactSpace.1 (hcompact n)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q p => max 0 (min (1 - ‖q.2.2 (p : Dom)‖)
          (infDist (q.2.1 (ret (q.2.2 (p : Dom)))) (c q.1).trace)))
        (fun q => continuous_const.max ((continuous_const.sub
          (q.2.2.continuous.comp continuous_subtype_val).norm).min ((continuous_infDist_pt _).comp
          (q.2.1.continuous.comp (continuous_ret.comp (q.2.2.continuous.comp continuous_subtype_val))))))
        (fun p => measurable_const.max ((measurable_const.sub (hκp _).norm).min (hdist _)))
        (fun _ _ => le_max_left _ _)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      exact ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, h1, h2⟩ => ⟨⟨p, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hbad).compl
    ext q
    have key : ∀ p : Dom, max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0 ↔
        ¬(‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace) := by
      intro p
      have hm : infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace = 0 ↔ q.2.1 (ret (q.2.2 p)) ∈ (c q.1).trace :=
        ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
      rw [max_eq_left_iff, min_le_iff, sub_nonpos, not_and_or, not_lt, not_not, ← hm]
      exact or_congr Iff.rfl ⟨fun h => le_antisymm h infDist_nonneg, fun h => h.le⟩
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists]
    constructor
    · intro h p
      obtain ⟨n, hn⟩ := (hcover p).exists
      by_contra hb
      exact h n p ⟨hn, (key p).2 hb⟩
    · intro h n p hm
      exact (key p).1 hm.2 (h p)
  have hD : ∀ {P : Dom → Set (X × Maps × Code)}, (∀ p, MeasurableSet (P p)) →
      MeasurableSet {q | ∀ p ∈ dense, q ∈ P p} := by
    intro P hP
    have : {q | ∀ p ∈ dense, q ∈ P p} = ⋂ p ∈ dense, P p := by
      ext q
      simp
    rw [this]
    exact MeasurableSet.biInter dense_countable fun p _ => hP p
  have himp : ∀ (A : Prop) (P : X × Maps × Code → Prop), MeasurableSet {q | P q} →
      MeasurableSet {q | A → P q} := by
    intro A P hP
    by_cases h : A
    · simpa [h] using hP
    · simp [h]
  have houter : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖})
        (fun p => himp _ _ (measurableSet_le measurable_const (hκp p).norm)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hinner : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)})
        (fun p => himp _ _ (measurableSet_le (hdist p) measurable_const)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hbase : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)})
        (fun p => himp _ _ (himp _ _ (measurableSet_le ((hκp p).sub measurable_const).norm measurable_const))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have harc : MeasurableSet {q : X × Maps × Code |
      ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun j : ℕ => MeasurableSet.iUnion fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖})
        (fun p => himp _ _ (himp _ _ (measurableSet_le measurable_const ((hκp p).sub measurable_const).norm))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have e : Graph a b c s =
      {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} ∩
      {q | ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} ∩
      {q | 0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} ∩
      {q | Function.Injective q.2.2} ∩
      {q | ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
        infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
        ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} ∩
      {q | ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
        1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    ext q
    simp only [Graph, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3.apart⟩, ⟨h3.pos, h3.holo⟩⟩, h3.inj⟩, h3.maps⟩, h3.outer⟩, h3.inner⟩, h3.base⟩,
        h3.arc⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
      exact ⟨h1, h2, ⟨h4, h3, h5, h6, h7, h8, h9, h10, h11⟩⟩
  rw [e]
  exact ((((((((hdisk.inter hapart).inter hholo).inter hinj).inter hmaps).inter houter).inter hinner).inter
    hbase).inter harc)

/-- The right edge of the ring map depends measurably on the curves and the modulus. -/
theorem exists_edge_code [StandardBorelSpace X] (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hs : Measurable s) : ∃ θ : X × ℝ → ℝ, Measurable θ ∧ ∀ x (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s →
      ∀ y, θ (x, y) = N79_1Edge.edgeApprox (sfun κ (s x)) (s x) y := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have hprod := hemb.prodMap (MeasurableEmbedding.id : MeasurableEmbedding (id : ℝ → ℝ))
  have hE : Measurable fun q : Graph a b c s × ℝ =>
      N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2 := by
    have hsx : Measurable fun q : Graph a b c s × ℝ => s q.1.1.1 :=
      hs.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
    have hκ : Measurable fun q : Graph a b c s × ℝ => q.1.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hF : ∀ w : Graph a b c s × ℝ → ℂ, Measurable w →
        Measurable fun q => sfun q.1.1.2.2 (s q.1.1.1) (w q) := by
      intro w hw
      have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
      have hproj : Measurable proj := by
        classical
        have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
          (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
          measurable_id measurable_const measurableSet_Ioo
        unfold proj
        convert h
      exact hev.comp (hκ.prodMk ((hproj.comp (measurable_const.sub ((Complex.measurable_re.comp hw).div hsx))).prodMk
        (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp hw))))
    have hbase : ∀ m : ℕ, Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) m : ℂ) := fun m =>
      Complex.measurable_ofReal.comp (hsx.mul_const _)
    have hL : ∀ (m : ℕ) (w : Graph a b c s × ℝ → ℂ), Measurable w →
        Measurable fun q => N79_1Edge.Lsum (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) (w q) m := by
      intro m w hw
      unfold N79_1Edge.Lsum
      refine (Complex.measurable_log.comp (hF _ (hbase m))).add (Finset.measurable_sum _ fun j _ => ?_)
      exact Complex.measurable_log.comp
        ((hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))).div
          (hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))))
    unfold N79_1Edge.edgeApprox
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    have hw : Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) n : ℂ) + q.2 * Complex.I :=
      (hbase n).add ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
    exact (Complex.measurable_im.comp
      (StronglyMeasurable.limUnder fun m => (hL m _ hw).stronglyMeasurable).measurable).stronglyMeasurable
  refine ⟨Function.extend (Prod.map (fun q : Graph a b c s => q.1.1) id)
    (fun q => N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2) (fun _ => 0),
    hprod.measurable_extend hE measurable_const, fun x f κ h y => ?_⟩
  exact hprod.injective.extend_apply _ _ (⟨(x, f, κ), h⟩, y)

end

end IGBlueprint.Piece.GARing

end GA_Ring

section GA_Marked
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GAMarked

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Piece.GACross
  IGBlueprint.Piece.GADisk IGBlueprint.Lib.N79_1Ring IGBlueprint.Piece.GARing IGBlueprint.Lib.N79_1Edge
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- Rational polynomials approximate any polynomial on the closed unit disc. -/
theorem exists_poly_sum (n : ℕ) : ∀ (u : ℕ → ℂ) (ε : ℝ), 0 < ε → ∃ l : List (ℚ × ℚ),
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ Finset.range n, z ^ k * u k - poly l z‖ ≤ ε := by
  induction n with
  | zero => exact fun u ε hε => ⟨[], fun z _ => by simpa [poly] using hε.le⟩
  | succ n ih =>
    intro u ε hε
    obtain ⟨l, hl⟩ := ih (fun k => u (k + 1)) (ε / 2) (half_pos hε)
    obtain ⟨q1, h1a, h1b⟩ := exists_rat_btwn (show (u 0).re - ε / 4 < (u 0).re + ε / 4 by linarith)
    obtain ⟨q2, h2a, h2b⟩ := exists_rat_btwn (show (u 0).im - ε / 4 < (u 0).im + ε / 4 by linarith)
    refine ⟨(q1, q2) :: l, fun z hz => ?_⟩
    set c : ℂ := ((q1 : ℝ) : ℂ) + ((q2 : ℝ) : ℂ) * Complex.I with hc
    have h0 : ‖u 0 - c‖ ≤ ε / 2 := by
      have h1 : |(u 0 - c).re| ≤ ε / 4 := by
        have : (u 0 - c).re = (u 0).re - q1 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      have h2 : |(u 0 - c).im| ≤ ε / 4 := by
        have : (u 0 - c).im = (u 0).im - q2 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hs : ∑ k ∈ Finset.range (n + 1), z ^ k * u k - poly ((q1, q2) :: l) z
        = (u 0 - c) + z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z) := by
      rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
      have : ∑ k ∈ Finset.range n, z ^ (k + 1) * u (k + 1)
          = ∑ k ∈ Finset.range n, z * (z ^ k * u (k + 1)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [this, poly, pow_zero, one_mul, hc]
      ring
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    have : ‖z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z)‖ ≤ ε / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hl z hz)
    linarith

/-- A function holomorphic in the unit disc is a limit of rational polynomials on each smaller closed disc. -/
theorem exists_poly_approx {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {C : Set ℂ} (hC : IsCompact C)
    (hCb : C ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) : ∃ l : List (ℚ × ℚ), ∀ z ∈ C, ‖g z - poly l z‖ ≤ ε := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], by simp⟩
  obtain ⟨z1, hz1, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : ‖z1‖ < 1 := mem_ball_zero_iff.1 (hCb hz1)
  set ρ : NNReal := ⟨(‖z1‖ + 1) / 2, by positivity⟩ with hρ
  set ρ' : NNReal := ⟨(‖z1‖ + 3) / 4, by positivity⟩ with hρ'
  have hρv : (ρ : ℝ) = (‖z1‖ + 1) / 2 := rfl
  have hρv' : (ρ' : ℝ) = (‖z1‖ + 3) / 4 := rfl
  have hlt : ρ < ρ' := by
    rw [← NNReal.coe_lt_coe, hρv, hρv']
    linarith
  have hρ0 : 0 < ρ' := by
    rw [← NNReal.coe_pos, hρv']
    positivity
  have hd : DifferentiableOn ℂ g (closedBall 0 ρ') :=
    hg.mono fun z hz => by
      rw [mem_closedBall_zero_iff, hρv'] at hz
      rw [mem_ball_zero_iff]
      linarith
  have hp := hd.hasFPowerSeriesOnBall hρ0
  set p := cauchyPowerSeries g 0 ρ' with hpd
  have hu := hp.tendstoUniformlyOn (r' := ρ) (ENNReal.coe_lt_coe.2 hlt)
  have hev := Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨l, hl⟩ := exists_poly_sum n p.coeff (ε / 2) (half_pos hε)
  refine ⟨l, fun z hz => ?_⟩
  have hzn : ‖z‖ ≤ ‖z1‖ := hmax hz
  have hzb : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hρv]
    linarith
  have h2 := hn z hzb
  rw [zero_add, dist_eq_norm] at h2
  have h3 : p.partialSum n z = ∑ k ∈ Finset.range n, z ^ k * p.coeff k := by
    unfold FormalMultilinearSeries.partialSum
    exact Finset.sum_congr rfl fun k _ => by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  rw [h3] at h2
  have h4 := hl z (hzn.trans h1.le)
  have := norm_sub_le_norm_sub_add_norm_sub (g z) (∑ k ∈ Finset.range n, z ^ k * p.coeff k) (poly l z)
  linarith

/-- A continuous bijection of the ring onto the disc without a compact set, holomorphic and tending to 1 at 1,
sends the outer edge to the circle and the inner edge to the compact set. -/
theorem edges {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKb : K ⊆ ball 0 1) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ann r)) (hi : InjOn k (ann r))
    (him : k '' ann r = ball 0 1 \ K) (hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε := by
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hm1 : ‖m‖ < 1 := mem_ball_zero_iff.1 (hKb hm)
  set g := Function.invFunOn k (ann r) with hg
  have hgc : ContinuousOn g (ball 0 1 \ K) :=
    him ▸ (differentiableOn_invFunOn (isOpen_ann r) hk hi).continuousOn
  have hgk : ∀ z ∈ ann r, g (k z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hcomp : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball 0 1 \ K → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ z ∈ ann r, k z ∈ Q → z ∈ mid r δ := by
    intro Q hQ hQs δ₀ hδ₀
    have hc : IsCompact (g '' Q) := hQ.image_of_continuousOn (hgc.mono hQs)
    have hsub : g '' Q ⊆ ann r := by
      rintro _ ⟨w, hw, rfl⟩
      have : w ∈ k '' ann r := him ▸ hQs hw
      exact Function.invFunOn_mem this
    obtain ⟨δ, hδ, hle, h⟩ := subset_mid hr hc hsub hδ₀
    exact ⟨δ, hδ, hle, fun z hz hzQ => h ⟨k z, hzQ, hgk z hz⟩⟩
  have hsplit : ∀ η : ℝ, ‖m‖ < η → η < 1 → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ z ∈ ann r, 1 - δ < ‖z‖ → η < ‖k z‖) ∧ ∀ z ∈ ann r, ‖z‖ < r + δ → ‖k z‖ < η := by
    intro η hmη hη δ₀ hδ₀
    have hη0 : 0 < η := lt_of_le_of_lt (norm_nonneg _) hmη
    have hS : IsCompact (sphere (0 : ℂ) η) := isCompact_sphere _ _
    have hSs : sphere (0 : ℂ) η ⊆ ball 0 1 \ K := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨mem_ball_zero_iff.2 (hw ▸ hη), fun hwK => ?_⟩
      have h1 : ‖w‖ ≤ ‖m‖ := hmax hwK
      linarith
    obtain ⟨δ, hδ, hle, hmid⟩ := hcomp _ hS hSs (min δ₀ ((1 - r) / 3))
      (lt_min hδ₀ (by linarith))
    have hδr : δ ≤ (1 - r) / 3 := hle.trans (min_le_right _ _)
    refine ⟨δ, hδ, hle.trans (min_le_left _ _), ?_⟩
    set Co : Set ℂ := {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1} with hCo
    set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + δ} with hCi
    have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have hsplit' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ ann r → (∀ z ∈ S, z ∉ mid r δ) →
        (∀ z ∈ S, ‖k z‖ < η) ∨ ∀ z ∈ S, η < ‖k z‖ := by
      intro S hS hSA hSm
      have hc : IsPreconnected (k '' S) := hS.image k (hk.continuousOn.mono hSA)
      have hd : Disjoint {w : ℂ | ‖w‖ < η} {w : ℂ | η < ‖w‖} :=
        disjoint_left.2 fun w (h1 : ‖w‖ < η) (h2 : η < ‖w‖) => lt_irrefl _ (h1.trans h2)
      have hcov : k '' S ⊆ {w : ℂ | ‖w‖ < η} ∪ {w : ℂ | η < ‖w‖} := by
        rintro _ ⟨z, hz, rfl⟩
        rcases lt_trichotomy ‖k z‖ η with h | h | h
        · exact Or.inl h
        · exact absurd (hmid z (hSA hz) (mem_sphere_zero_iff_norm.2 h)) (hSm z hz)
        · exact Or.inr h
      rcases hc.subset_or_subset (isOpen_lt continuous_norm continuous_const)
        (isOpen_lt continuous_const continuous_norm) hd hcov with h | h
      · exact Or.inl fun z hz => h ⟨z, hz, rfl⟩
      · exact Or.inr fun z hz => h ⟨z, hz, rfl⟩
    have hout : ∀ z ∈ Co, η < ‖k z‖ := by
      rcases hsplit' Co (isPreconnected_ring (by linarith)) hCoA
        (fun z hz hzm => absurd hz.1 (not_lt.2 hzm.2)) with h | h
      · exfalso
        have := neBot_one hr
        have h1 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
          hbase.norm.eventually (lt_mem_nhds (by rw [norm_one]; exact hη))
        have h2 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - δ < ‖z‖ :=
          eventually_nhdsWithin_of_eventually_nhds
            (continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1 : ℂ)‖ by rw [norm_one]; linarith)))
        obtain ⟨z, ⟨hz1, hz2⟩, hzA⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact absurd hz1 (not_lt.2 (h z ⟨hz2, hzA.2⟩).le)
      · exact h
    have hin : ∀ z ∈ Ci, ‖k z‖ < η := by
      rcases hsplit' Ci (isPreconnected_ring hr0.le) hCiA
        (fun z hz hzm => absurd hz.2 (not_lt.2 hzm.1)) with h | h
      · exact h
      exfalso
      have hc : IsCompact (k '' mid r δ) :=
        (isCompact_mid r δ hδ).image_of_continuousOn (hk.continuousOn.mono (mid_subset hδ))
      have hsub : ball (0 : ℂ) η \ K ⊆ k '' mid r δ := by
        rintro w ⟨hw, hwK⟩
        rw [mem_ball_zero_iff] at hw
        have : w ∈ k '' ann r := him ▸ ⟨mem_ball_zero_iff.2 (hw.trans hη), hwK⟩
        obtain ⟨z, hz, rfl⟩ := this
        refine ⟨z, ?_, rfl⟩
        by_contra hzm
        have h1 : ¬1 - δ < ‖z‖ := fun h1 => absurd (hout z ⟨h1, hz.2⟩) (not_lt.2 hw.le)
        have h2 : ¬‖z‖ < r + δ := fun h2 => absurd (h z ⟨hz.1, h2⟩) (not_lt.2 hw.le)
        exact hzm ⟨not_lt.1 h2, not_lt.1 h1⟩
      obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hpη : ‖p‖ < η := lt_of_le_of_lt (hmax hp) hmη
      have hcl : p ∈ closure (ball (0 : ℂ) η \ K) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set t := min (ε / 2) ((η - ‖p‖) / 2) with ht
        have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
        have ht1 : t ≤ ε / 2 := min_le_left _ _
        have ht2 : t ≤ (η - ‖p‖) / 2 := min_le_right _ _
        have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        refine ⟨p + t, ⟨?_, fun hpK => ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have := norm_add_le p (t : ℂ)
          rw [htn] at this
          linarith
        · have : (p + (t : ℂ)).re ≤ p.re := hpmax hpK
          rw [Complex.add_re, Complex.ofReal_re] at this
          linarith
        · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, htn]
          linarith
      have := closure_minimal hsub hc.isClosed hcl
      obtain ⟨z, hz, rfl⟩ := this
      have : k z ∈ ball 0 1 \ K := him ▸ mem_image_of_mem k (mid_subset hδ hz)
      exact this.2 hp
    exact ⟨fun z hz h => hout z ⟨h, hz.2⟩, fun z hz h => hin z ⟨hz.1, h⟩⟩
  constructor
  · intro ε hε
    set η := max (1 - ε) ((‖m‖ + 1) / 2) with hη
    have h1 : ‖m‖ < η := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : η < 1 := max_lt (by linarith) (by linarith)
    obtain ⟨δ, hδ, -, ho, -⟩ := hsplit η h1 h2 1 one_pos
    exact ⟨δ, hδ, fun z hz h => lt_of_le_of_lt (le_max_left _ _) (ho z hz h)⟩
  · intro ε hε
    set η := (‖m‖ + 1) / 2 with hη
    have h1 : ‖m‖ < η := by rw [hη]; linarith
    have h2 : η < 1 := by rw [hη]; linarith
    set Q : Set ℂ := closedBall 0 η ∩ {w | ∀ p ∈ K, ε ≤ ‖w - p‖} with hQ
    have hQc : IsCompact Q := by
      refine (isCompact_closedBall _ _).inter_right ?_
      have : {w : ℂ | ∀ p ∈ K, ε ≤ ‖w - p‖} = ⋂ p ∈ K, {w : ℂ | ε ≤ ‖w - p‖} := by
        ext w
        simp
      rw [this]
      exact isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hQs : Q ⊆ ball 0 1 \ K := by
      rintro w ⟨hw, hwf⟩
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hw h2), fun hwK => ?_⟩
      have := hwf w hwK
      rw [sub_self, norm_zero] at this
      linarith
    obtain ⟨d, hd, -, hmid⟩ := hcomp Q hQc hQs 1 one_pos
    obtain ⟨δ, hδ, hle, -, hin⟩ := hsplit η h1 h2 d hd
    refine ⟨δ, hδ, fun z hz h => ?_⟩
    by_contra hcon
    have hQz : k z ∈ Q := by
      refine ⟨mem_closedBall_zero_iff.2 (hin z hz h).le, fun p hp => ?_⟩
      exact not_lt.1 fun h' => hcon ⟨p, hp, h'⟩
    exact absurd h (not_lt.2 ((add_le_add_right hle r).trans (hmid z hz hQz).1))

theorem edge_congr {F G : ℂ → ℂ} {s : ℝ} (h : EqOn F G (strip s)) (y : ℝ) : edge F s y = edge G s y := by
  have : lift F s = lift G s := by
    unfold lift
    congr 1
    funext ζ
    have : (∀ w ∈ strip s, Complex.exp (ζ w) = F w) = ∀ w ∈ strip s, Complex.exp (ζ w) = G w :=
      propext (forall₂_congr fun w hw => by rw [h hw])
    rw [this]
  unfold edge
  rw [this]

/-- The data of a marked cut give a point of the graph, and the right edge is read from its code. -/
theorem exists_code {X : Type*} (a b c : X → Curve) (s : X → ℝ) (x : X) (D m : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) (hs : 0 < s x)
    (h0 : pt 0 ∈ (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hfill : (connectedComponentIn (c x).traceᶜ pole)ᶜ ⊆ region a b x)
    (hfc : IsCompact (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hm : Extended m (pt '' ann (Real.exp (-s x))) (region a b x \ (connectedComponentIn (c x).traceᶜ pole)ᶜ))
    (hbase : Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
      (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1))
    (hfits : ∀ y ∈ Ioo 0 (2 * π), ∃ a' ∈ Ioo 0 (2 * π),
      Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
        (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 (cis a'))) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s ∧ (∀ w : Ball, f w = D (pt (w : ℂ))) ∧
      (∀ z ∈ ann (Real.exp (-s x)), m (pt z) = f (clamp (kfun κ (s x) z))) ∧
      UniformContinuousOn (kfun κ (s x)) (ann (Real.exp (-s x))) := by
  set r := Real.exp (-s x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set U := connectedComponentIn (c x).traceᶜ pole with hU
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  have hstub : (c x).trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  obtain ⟨⟨-, -, hmbij, -, hmd⟩, hmcl⟩ := hm
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  -- the ring map in disc coordinates
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgid
  have hgid' : DifferentiableOn ℂ gi R := hgim ▸ differentiableOn_invFunOn isOpen_ball hgd hgi
  have hgi1 : ∀ w ∈ R, gi w ∈ ball (0 : ℂ) 1 ∧ g (gi w) = w := fun w hw => by
    rw [← hgim] at hw
    exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  set mm : ℂ → ℂ := fun z => value (m (pt z)) with hmm
  set k : ℂ → ℂ := fun z => localCoord (InverseOn D disc) (value (m (pt z))) with hk
  have hmemA : ∀ z ∈ ann r, pt z ∈ pt '' ann r := fun z hz => mem_image_of_mem pt hz
  have hmR : ∀ z ∈ ann r, m (pt z) ∈ region a b x \ Uᶜ := fun z hz => hmbij.mapsTo (hmemA z hz)
  have hptm : ∀ z ∈ ann r, pt (mm z) = m (pt z) := fun z hz => hfinite _ (hmR z hz).1
  have hmmR : ∀ z ∈ ann r, mm z ∈ R := fun z hz => by
    show pt (mm z) ∈ region a b x
    rw [hptm z hz]
    exact (hmR z hz).1
  have hkg : ∀ z ∈ ann r, k z = gi (mm z) := by
    intro z hz
    obtain ⟨hw1, hw2⟩ := hgi1 _ (hmmR z hz)
    have hex : ∃ q, q ∈ disc ∧ D q = m (pt z) :=
      ⟨pt (gi (mm z)), hmemD _ hw1, by rw [← hptg _ hw1, hw2, hptm z hz]⟩
    have hsp : InverseOn D disc (m (pt z)) ∈ disc ∧ D (InverseOn D disc (m (pt z))) = m (pt z) :=
      Classical.epsilon_spec hex
    have he : InverseOn D disc (m (pt z)) = pt (gi (mm z)) :=
      hbij.injOn hsp.1 (hmemD _ hw1) (by rw [hsp.2, ← hptg _ hw1, hw2, hptm z hz])
    show value (InverseOn D disc (pt (mm z))) = gi (mm z)
    rw [hptm z hz, he]
    rfl
  have hkb : ∀ z ∈ ann r, k z ∈ ball (0 : ℂ) 1 := fun z hz => hkg z hz ▸ (hgi1 _ (hmmR z hz)).1
  have hDk : ∀ z ∈ ann r, D (pt (k z)) = m (pt z) := fun z hz => by
    rw [← hptg _ (hkb z hz), hkg z hz, (hgi1 _ (hmmR z hz)).2, hptm z hz]
  have hmmd : DifferentiableOn ℂ mm (ann r) := fun z hz =>
    (hmd z (hmemA z hz) fun h => hpr (h ▸ (hmR z hz).1)).differentiableWithinAt
  have hkd : DifferentiableOn ℂ k (ann r) := (hgid'.comp hmmd hmmR).congr hkg
  have hki : InjOn k (ann r) := by
    intro z hz w hw h
    have : m (pt z) = m (pt w) := by rw [← hDk z hz, ← hDk w hw, h]
    exact OnePoint.coe_injective (hmbij.injOn (hmemA z hz) (hmemA w hw) this)
  set K : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ D (pt z) ∈ Uᶜ} with hKd
  have hKc : IsCompact K := by
    have h1 : IsCompact (pt ⁻¹' Uᶜ) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun q hq => ?_
      exact ⟨value q, hfinite _ (hfill hq)⟩
    have h2 : K = gi '' (pt ⁻¹' Uᶜ) := by
      ext z
      constructor
      · rintro ⟨hz, hzU⟩
        refine ⟨g z, ?_, hgi.leftInvOn_invFunOn hz⟩
        show pt (g z) ∈ Uᶜ
        rwa [hptg z hz]
      · rintro ⟨w, hw, rfl⟩
        have hwR : w ∈ R := hfill hw
        obtain ⟨h3, h4⟩ := hgi1 w hwR
        refine ⟨h3, ?_⟩
        rw [← hptg _ h3, h4]
        exact hw
    rw [h2]
    exact h1.image_of_continuousOn (hgid'.continuousOn.mono fun w hw => hfill hw)
  have hKne : K.Nonempty := ⟨0, mem_ball_self one_pos, by rw [hD0]; exact h0⟩
  have hKb : K ⊆ ball 0 1 := fun z hz => hz.1
  have hkim : k '' ann r = ball 0 1 \ K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hkb z hz, fun h => (hmR z hz).2 ?_⟩
      rw [← hDk z hz]
      exact h.2
    · rintro ⟨hw, hwK⟩
      have : D (pt w) ∈ region a b x \ Uᶜ := ⟨hDR w hw, fun h => hwK ⟨hw, h⟩⟩
      obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hmbij.surjOn this
      refine ⟨z, hz, ?_⟩
      have h1 : D (pt (k z)) = D (pt w) := by rw [hDk z hz, hq]
      exact OnePoint.coe_injective (hbij.injOn (hmemD _ (hkb z hz)) (hmemD w hw) h1)
  -- approach to a point of the outer circle
  have hlim : ∀ (y : ℝ) (v : ℂ),
      Tendsto (fun w : ℂ => k (Complex.exp (w - s x))) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) →
      Tendsto k (𝓝[ann r] (Complex.exp (y * Complex.I))) (𝓝 v) := by
    intro y v h
    set e := Complex.exp (y * Complex.I) with he
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
    set φ : ℂ → ℂ := fun z => (s x : ℂ) + y * Complex.I + Complex.log (z / e) with hφ
    have hφc : Tendsto φ (𝓝 e) (𝓝 ((s x : ℂ) + y * Complex.I)) := by
      have h1 : ContinuousAt (fun z : ℂ => Complex.log (z / e)) e :=
        (continuousAt_id.div_const e).clog (by rw [id, div_self he0]; exact Complex.one_mem_slitPlane)
      have := (h1.tendsto).const_add ((s x : ℂ) + y * Complex.I)
      rwa [div_self he0, Complex.log_one, add_zero] at this
    have hexp : ∀ z : ℂ, z ≠ 0 → Complex.exp (φ z - s x) = z := by
      intro z hz
      have : φ z - s x = y * Complex.I + Complex.log (z / e) := by rw [hφ]; ring
      rw [this, Complex.exp_add, Complex.exp_log (div_ne_zero hz he0), ← he, mul_div_cancel₀ _ he0]
    have hz0 : ∀ z ∈ ann r, z ≠ 0 := fun z hz => ne_zero_of_mem_ann hs hz
    have hφm : ∀ z ∈ ann r, φ z ∈ strip (s x) := by
      intro z hz
      have h1 : (φ z).re = s x + Real.log ‖z‖ := by
        have : ‖z / e‖ = ‖z‖ := by rw [norm_div, hen, div_one]
        simp [hφ, Complex.log_re, hen]
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z hz)
      have h2 : -s x < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzn).2 hz.1
      have h3 : Real.log ‖z‖ < 0 := (Real.log_neg_iff hzn).2 hz.2
      show _ ∈ Ioo 0 (s x)
      rw [h1]
      exact ⟨by linarith, by linarith⟩
    have ht : Tendsto φ (𝓝[ann r] e) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) :=
      tendsto_nhdsWithin_iff.2 ⟨hφc.mono_left nhdsWithin_le_nhds, mem_of_superset self_mem_nhdsWithin hφm⟩
    refine (h.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
    show k (Complex.exp (φ z - s x)) = k z
    rw [hexp z (hz0 z hz)]
  have hk1 : Tendsto k (𝓝[ann r] 1) (𝓝 1) := by
    have h := hlim 0 1 (by simpa using hbase)
    simpa using h
  obtain ⟨hout, hin⟩ := edges hr0 hr1 hKc hKne hKb hkd hki hkim hk1
  -- the code
  have hun : Continuous (unplace (s x)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd)
  have hunA : ∀ p, unplace (s x) p ∈ ann r := fun p => (unplace_spec hs p).1
  set κ : Code := ⟨fun p => k (unplace (s x) p), hkd.continuousOn.comp_continuous hun hunA⟩ with hκ
  have hκv : ∀ p, κ p = k (unplace (s x) p) := fun _ => rfl
  have hkf : EqOn (kfun κ (s x)) k (ann r) := fun z hz => by
    show k (unplace (s x) (place (s x) z)) = k z
    rw [unplace_place hs hz]
  have hsmall : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, (p.1 : ℝ) < 1 / (n + 2) → 1 - δ < ‖unplace (s x) p‖ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / s x from div_pos hδ hs)
    refine ⟨n, fun p hp => ?_⟩
    rw [norm_unplace]
    have h1 : (p.1 : ℝ) < δ / s x :=
      hp.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn)
    rw [lt_div_iff₀ hs] at h1
    have := Real.add_one_le_exp (-s x * p.1)
    linarith
  have hsmall' : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, 1 - 1 / (n + 2) < (p.1 : ℝ) → ‖unplace (s x) p‖ < r + δ := by
    intro δ hδ
    have hc : Tendsto (fun t : ℝ => Real.exp (-s x * (1 - t))) (𝓝 0) (𝓝 r) := by
      have : Continuous fun t : ℝ => Real.exp (-s x * (1 - t)) := by fun_prop
      have h := this.tendsto 0
      rwa [sub_zero, mul_one] at h
    obtain ⟨d, hd, hdb⟩ := Metric.tendsto_nhds_nhds.1 hc δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    refine ⟨n, fun p hp => ?_⟩
    have h2 : (1 : ℝ) / (n + 2) < d :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
    have h3 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have := hdb (x := 1 / (n + 2)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos h3])
    rw [Real.dist_eq] at this
    have h4 := (abs_lt.1 this).2
    rw [norm_unplace]
    have : Real.exp (-s x * p.1) ≤ Real.exp (-s x * (1 - 1 / (n + 2))) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hp.le hs.le
      linarith
    linarith
  have hnear : ∀ p : Dom, ∀ e : ℂ, ‖unplace (s x) p - e‖ ≤ 1 - ‖unplace (s x) p‖ + ‖(p.2 : ℂ) - e‖ := by
    intro p e
    have h1 : ‖unplace (s x) p - (p.2 : ℂ)‖ = 1 - ‖unplace (s x) p‖ := by
      have h2 : ‖unplace (s x) p‖ < 1 := (hunA p).2
      have : unplace (s x) p - (p.2 : ℂ) = ((‖unplace (s x) p‖ - 1 : ℝ) : ℂ) * (p.2 : ℂ) := by
        rw [norm_unplace, unplace]
        push_cast
        ring
      rw [this, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      ring
    have := norm_sub_le_norm_sub_add_norm_sub (unplace (s x) p) (p.2 : ℂ) e
    linarith
  have hfk : ∀ p, f (ret (κ p)) = m (pt (unplace (s x) p)) := by
    intro p
    have h1 : ‖κ p‖ < 1 := by
      rw [hκv]
      exact mem_ball_zero_iff.1 (hkb _ (hunA p))
    rw [hfv, ret_of_mem h1.le, hκv, hDk _ (hunA p)]
  have hann : AnnGood c s x f κ := by
    refine ⟨hs, fun z hz h => hedge z hz (hfill (hstub h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkd.congr hkf
    · intro p q h
      have := hki (hunA p) (hunA q) h
      rw [← (unplace_spec hs p).2, ← (unplace_spec hs q).2, this]
    · intro p
      refine ⟨?_, fun h => ?_⟩
      · rw [hκv]
        exact mem_ball_zero_iff.1 (hkb _ (hunA p))
      · rw [hfk] at h
        exact (hmR _ (hunA p)).2 (hstub h)
    · intro n
      obtain ⟨δ, hδ, h⟩ := hout (1 / (n + 1)) (by positivity)
      obtain ⟨j, hj⟩ := hsmall δ hδ
      exact ⟨j, fun p _ hp => (h _ (hunA p) (hj p hp)).le⟩
    · intro n
      -- near `K` the chart is near the third curve
      have hT : ∃ η > 0, ∀ z ∈ ball (0 : ℂ) 1 \ K, ∀ q ∈ K, ‖z - q‖ < η →
          infDist (D (pt z)) (c x).trace ≤ 1 / (n + 1) := by
        set T : Set Ball := {w | (w : ℂ) ∈ closure (ball (0 : ℂ) 1 \ K) ∧ 1 / (n + 1) ≤ infDist (f w) (c x).trace}
          with hTd
        have hTc : IsCompact T := by
          refine IsClosed.isCompact (IsClosed.inter (isClosed_closure.preimage continuous_subtype_val) ?_)
          exact isClosed_le continuous_const ((continuous_infDist_pt _).comp f.continuous)
        have hTK : ∀ w ∈ T, (w : ℂ) ∉ K := by
          rintro w ⟨hwcl, hwd⟩ hwK
          have hwb : (w : ℂ) ∈ ball (0 : ℂ) 1 := hwK.1
          have hfw : f w = pt (g w) := by rw [hfv, hptg _ hwb]
          have hns : f w ∉ (c x).trace := fun h => by
            rw [infDist_zero_of_mem h] at hwd
            exact absurd hwd (not_le.2 (by positivity))
          have h1 : (pt ⁻¹' (c x).traceᶜ) ∈ 𝓝 (g w) := by
            refine continuous_pt.continuousAt.preimage_mem_nhds ?_
            exact (trace_compact (c x)).1.isClosed.isOpen_compl.mem_nhds (hfw ▸ hns)
          obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.1 h1
          have h2 : ∀ᶠ z in 𝓝 (w : ℂ), g z ∈ ball (g w) d ∧ z ∈ ball (0 : ℂ) 1 := by
            refine Eventually.and ?_ (isOpen_ball.mem_nhds hwb)
            exact (hgd.differentiableAt (isOpen_ball.mem_nhds hwb)).continuousAt.eventually (ball_mem_nhds _ hd)
          obtain ⟨z, hzA, hz2, hz3⟩ := ((mem_closure_iff_frequently.1 hwcl).and_eventually h2).exists
          have hzU : D (pt z) ∈ U := by
            by_contra h
            exact hzA.2 ⟨hz3, h⟩
          have hball : IsPreconnected (pt '' ball (g w) d) :=
            (convex_ball (g w) d).isPreconnected.image _ continuous_pt.continuousOn
          have hsub : pt '' ball (g w) d ⊆ (c x).traceᶜ := by
            rintro _ ⟨v, hv, rfl⟩
            exact hdb hv
          have hzm : D (pt z) ∈ pt '' ball (g w) d := ⟨g z, hz2, hptg z hz3⟩
          have h3 := hball.subset_connectedComponentIn hzm hsub
          rw [← connectedComponentIn_eq hzU] at h3
          have : f w ∈ U := h3 ⟨g w, mem_ball_self hd, hfw.symm⟩
          rw [hfv] at this
          exact hwK.2 this
        rcases T.eq_empty_or_nonempty with he | hne
        · refine ⟨1, one_pos, fun z hz q _ _ => ?_⟩
          have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
          have : (⟨z, hzc⟩ : Ball) ∉ T := by rw [he]; exact notMem_empty _
          exact le_of_lt (not_le.1 fun h => this ⟨subset_closure hz, h⟩)
        have hTv : IsCompact (Subtype.val '' T) := hTc.image continuous_subtype_val
        obtain ⟨η, hη, hηd⟩ : ∃ η > 0, ∀ v ∈ Subtype.val '' T, ∀ q ∈ K, η ≤ ‖v - q‖ := by
          have hpos : ∀ v ∈ Subtype.val '' T, 0 < infDist v K := by
            rintro _ ⟨w, hw, rfl⟩
            exact (hKc.isClosed.notMem_iff_infDist_pos hKne).1 (hTK w hw)
          obtain ⟨v0, hv0, hmin⟩ := hTv.exists_isMinOn (hne.image _) (continuous_infDist_pt K).continuousOn
          refine ⟨_, hpos v0 hv0, fun v hv q hq => ?_⟩
          rw [← dist_eq_norm]
          exact (show infDist v0 K ≤ infDist v K from hmin hv).trans (infDist_le_dist_of_mem hq)
        refine ⟨η, hη, fun z hz q hq hzq => ?_⟩
        have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
        refine le_of_lt (not_le.1 fun h => ?_)
        have hzT : (⟨z, hzc⟩ : Ball) ∈ T := ⟨subset_closure hz, h⟩
        exact absurd hzq (not_lt.2 (hηd z ⟨_, hzT, rfl⟩ q hq))
      obtain ⟨η, hη, hηd⟩ := hT
      obtain ⟨δ, hδ, h⟩ := hin η hη
      obtain ⟨j, hj⟩ := hsmall' δ hδ
      refine ⟨j, fun p _ hp => ?_⟩
      obtain ⟨q, hq, hqd⟩ := h _ (hunA p) (hj p hp)
      have h1 := hηd (k (unplace (s x) p)) (hkim ▸ mem_image_of_mem k (hunA p)) q hq hqd
      rw [hDk _ (hunA p)] at h1
      rwa [hfk]
    · intro n
      have h1 := Metric.tendsto_nhdsWithin_nhds.1 hk1 (1 / (n + 1)) (by positivity)
      obtain ⟨δ, hδ, h⟩ := h1
      obtain ⟨j1, hj1⟩ := hsmall (δ / 2) (half_pos hδ)
      obtain ⟨j2, hj2⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine ⟨max j1 j2, fun p _ hp1 hp2 => ?_⟩
      have hle : ∀ j ≤ max j1 j2, (1 : ℝ) / ((max j1 j2 : ℕ) + 2) ≤ 1 / (j + 2) := fun j hj =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 2)
      have h2 := hj1 p (hp1.trans_le (hle _ (le_max_left _ _)))
      have h3 : ‖(p.2 : ℂ) - 1‖ < δ / 2 :=
        (hp2.trans_le (hle _ (le_max_right _ _))).trans
          (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj2)
      have h4 := hnear p 1
      have h5 : dist (unplace (s x) p) 1 < δ := by
        rw [dist_eq_norm]
        linarith
      have := h (hunA p) h5
      rw [dist_eq_norm] at this
      exact this.le
    · intro j
      by_contra hcon
      push Not at hcon
      choose p _ hp1 hp2 hp3 using fun n : ℕ => hcon n n
      obtain ⟨e, -, φ, hφ, he⟩ := isCompact_univ.tendsto_subseq (x := fun n => ((p n).2 : Circle))
        fun _ => mem_univ _
      have hec : Tendsto (fun n => (((p (φ n)).2 : Circle) : ℂ)) atTop (𝓝 (e : ℂ)) :=
        (continuous_subtype_val.tendsto e).comp he
      have hen : ‖(e : ℂ)‖ = 1 := Circle.norm_coe e
      have he1 : 1 / ((j : ℝ) + 2) ≤ ‖(e : ℂ) - 1‖ :=
        ge_of_tendsto' (hec.sub_const 1).norm fun n => (hp2 (φ n)).le
      have hne1 : (e : ℂ) ≠ 1 := fun h => by
        rw [h, sub_self, norm_zero] at he1
        exact absurd he1 (not_le.2 (by positivity))
      -- the height of `e` on the right edge
      set y := toIocMod Real.two_pi_pos 0 (e : ℂ).arg with hy
      have hye : Complex.exp (y * Complex.I) = e := by
        have h1 : Circle.exp y = e := by
          have : Circle.exp y = Circle.exp (e : ℂ).arg := by
            rw [Circle.exp_eq_exp]
            refine ⟨-toIocDiv Real.two_pi_pos 0 (e : ℂ).arg, ?_⟩
            rw [hy, toIocMod, zsmul_eq_mul]
            push_cast
            ring
          rw [this, Circle.exp_arg]
        rw [← Circle.coe_exp, h1]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h1 := toIocMod_mem_Ioc Real.two_pi_pos 0 (e : ℂ).arg
        rw [zero_add, ← hy] at h1
        refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h => hne1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', ha', hta⟩ := hfits y hyI
      have h1 := hlim y (cis a') hta
      rw [hye] at h1
      have hsn : Tendsto (fun n : ℕ => unplace (s x) (p (φ n))) atTop (𝓝[ann r] (e : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hunA _⟩
        have hu0 : Tendsto (fun n : ℕ => ((p (φ n)).1 : ℝ)) atTop (𝓝 0) :=
          squeeze_zero (fun n => (p (φ n)).1.2.1.le) (fun n => (hp1 (φ n)).le)
            (((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).comp
              hφ.tendsto_atTop |>.congr fun n => by simp only [Function.comp]; push_cast; ring_nf)
        have hr' : Tendsto (fun n : ℕ => ((Real.exp (-s x * (p (φ n)).1) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto (-s x * 0)).comp
            (hu0.const_mul (-s x))
          rw [mul_zero, Function.comp_apply, Real.exp_zero, Complex.ofReal_one] at this
          exact this
        have := hr'.mul hec
        rwa [one_mul] at this
      have h2 : Tendsto (fun n => κ (p (φ n))) atTop (𝓝 1) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => (hp3 (φ n)).le) ?_)
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).congr fun n => rfl
      have h3 : cis a' = 1 := tendsto_nhds_unique (h1.comp hsn) h2
      have h4 : Circle.exp a' = 1 := Circle.ext (by rw [Circle.coe_exp]; exact h3)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h4
      have h5 : (0 : ℝ) < n := by
        have := ha'.1
        rw [hn] at this
        exact pos_of_mul_pos_left this Real.two_pi_pos.le
      have h6 : (n : ℝ) < 1 := by
        have := ha'.2
        rw [hn] at this
        exact lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
      have h7 : (0 : ℤ) < n := by exact_mod_cast h5
      have h8 : n < (1 : ℤ) := by exact_mod_cast h6
      omega
  have hclA : closure (ann r) ⊆ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hAb : ann r ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.2.le
  have hAc : IsCompact (closure (ann r)) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (closure_minimal hAb isClosed_closedBall)
  have hext : ∀ z0 ∈ closure (ann r), ∃ v : ℂ, Tendsto k (𝓝[ann r] z0) (𝓝 v) := by
    intro z0 hz0
    have hz0' := hclA hz0
    have hne : (𝓝[ann r] z0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz0
    by_cases hA : z0 ∈ ann r
    · exact ⟨k z0, ((hkd.differentiableAt ((isOpen_ann r).mem_nhds hA)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds⟩
    rcases hz0'.2.eq_or_lt with h1 | h1
    · -- the outer circle
      by_cases hz1 : z0 = 1
      · exact ⟨1, hz1 ▸ hk1⟩
      set y := toIocMod Real.two_pi_pos 0 z0.arg with hy
      have hye : Complex.exp (y * Complex.I) = z0 := by
        have h2 : Complex.exp (z0.arg * Complex.I) = z0 := by
          have := Complex.norm_mul_exp_arg_mul_I z0
          rwa [h1, Complex.ofReal_one, one_mul] at this
        have h3 : (y : ℂ) * Complex.I
            = z0.arg * Complex.I - (toIocDiv Real.two_pi_pos 0 z0.arg : ℤ) * (2 * π * Complex.I) := by
          rw [hy, toIocMod, zsmul_eq_mul]
          push_cast
          ring
        rw [h3, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, h2]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h2 := toIocMod_mem_Ioc Real.two_pi_pos 0 z0.arg
        rw [zero_add, ← hy] at h2
        refine ⟨h2.1, lt_of_le_of_ne h2.2 fun h => hz1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', -, hta⟩ := hfits y hyI
      have h2 := hlim y (cis a') hta
      rw [hye] at h2
      exact ⟨_, h2⟩
    · -- the inner circle
      have hr0' : ‖z0‖ = r := by
        refine le_antisymm (not_lt.1 fun h => hA ⟨h, h1⟩) hz0'.1
      set v0 : Sph := m (pt z0) with hv0
      have hmz : Tendsto (fun z => m (pt z)) (𝓝[ann r] z0) (𝓝 v0) := by
        have h2 : pt z0 ∈ closure (pt '' ann r) :=
          image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt hz0)
        exact (hmcl _ h2).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(continuous_pt.tendsto z0).mono_left nhdsWithin_le_nhds,
            mem_of_superset self_mem_nhdsWithin fun z hz => subset_closure (mem_image_of_mem pt hz)⟩)
      have hinK : ∀ v : ℂ, MapClusterPt v (𝓝[ann r] z0) k → v ∈ K ∧ D (pt v) = v0 := by
        intro v hv
        have hvK : v ∈ K := by
          rw [← hKc.isClosed.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := hin (ε / 2) (half_pos hε)
          have he : ∀ᶠ z in 𝓝[ann r] z0, z ∈ ann r ∧ ‖z‖ < r + δ :=
            Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
              ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z0‖ < r + δ by rw [hr0']; linarith)))
          have hf : ∃ᶠ z in 𝓝[ann r] z0, k z ∈ ball v (ε / 2) := hv.frequently (ball_mem_nhds v (half_pos hε))
          obtain ⟨z, hz1, hz2⟩ := (hf.and_eventually he).exists
          obtain ⟨p, hp, hpd⟩ := h z hz2.1 hz2.2
          refine ⟨p, hp, ?_⟩
          rw [mem_ball] at hz1
          rw [← dist_eq_norm] at hpd
          have := dist_triangle_left v p (k z)
          linarith
        have hvb : v ∈ ball (0 : ℂ) 1 := hvK.1
        refine ⟨hvK, ?_⟩
        have hc : ContinuousAt (fun w => D (pt w)) v := by
          have h2 : ContinuousOn (fun w => D (pt w)) (ball 0 1) :=
            hDc.comp continuous_pt.continuousOn (fun w hw => hmemD w hw)
          exact h2.continuousAt (isOpen_ball.mem_nhds hvb)
        have h3 : MapClusterPt (D (pt v)) (𝓝[ann r] z0) (fun z => D (pt (k z))) := by
          have h := MapClusterPt.continuousAt_comp (f := fun w => D (pt w)) hc hv
          exact h
        have h4 : MapClusterPt (D (pt v)) (𝓝[ann r] z0) (fun z => m (pt z)) := by
          refine ClusterPt.mono h3 (le_of_eq (Filter.map_congr ?_))
          exact mem_of_superset self_mem_nhdsWithin fun z hz => hDk z hz
        exact eq_of_nhds_neBot (ClusterPt.mono h4 hmz)
      have hmem : ∀ᶠ z in 𝓝[ann r] z0, k z ∈ closedBall (0 : ℂ) 1 :=
        mem_of_superset self_mem_nhdsWithin fun z hz => ball_subset_closedBall (hkb z hz)
      obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt_of_frequently hmem.frequently
      refine ⟨v, (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hmem fun w _ hw => ?_⟩
      obtain ⟨hv1, hv2⟩ := hinK v hv
      obtain ⟨hw1, hw2⟩ := hinK w hw
      have h5 : D (pt w) = D (pt v) := by rw [hv2, hw2]
      exact OnePoint.coe_injective (hbij.injOn (hmemD w hw1.1) (hmemD v hv1.1) h5)
  have huc : UniformContinuousOn k (ann r) := by
    have h1 : ContinuousOn (extendFrom (ann r) k) (closure (ann r)) :=
      continuousOn_extendFrom Subset.rfl hext
    refine (hAc.uniformContinuousOn_of_continuous h1).mono subset_closure |>.congr fun z hz => ?_
    exact extendFrom_eq (subset_closure hz)
      ((hkd.differentiableAt ((isOpen_ann r).mem_nhds hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨f, κ, ⟨hp, hdisk, hann⟩, hfv, fun z hz => ?_, huc.congr hkf.symm⟩
  rw [hkf hz, hfc' _ (mem_ball_zero_iff.1 (hkb z hz)).le, hDk z hz]

end

theorem exists_chart {X : Type*} (a b : X → Curve) (x : X) (D : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) :
    ∃ f : Maps, DiskGood a b x f ∧ ∀ w : Ball, f w = D (pt (w : ℂ)) := by
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  exact ⟨f, hdisk, hfv⟩

end IGBlueprint.Piece.GAMarked

end GA_Marked

section GA_Uniq
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GAUniq
open Set Metric Filter Complex IGBlueprint.Lib.N79_1Ring
open scoped Topology
noncomputable section

structure RingGood (K : Set ℂ) (r : ℝ) (k : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ k (ann r)
  inj : InjOn k (ann r)
  maps : MapsTo k (ann r) (ball 0 1 \ K)
  outer : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖
  inner : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε
  base : Tendsto k (𝓝[ann r] 1) (𝓝 1)

variable {r : ℝ}

/-- The closed ring of width `δ` from both edges. -/
def mid (r δ : ℝ) : Set ℂ := {z | r + δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - δ}

theorem isCompact_mid (r δ : ℝ) (hδ : 0 < δ) : IsCompact (mid r δ) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  linarith [hz.2]

theorem mid_subset {δ : ℝ} (hδ : 0 < δ) : mid r δ ⊆ ann r := fun z hz =>
  ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- A compact part of the ring stays away from both edges. -/
theorem subset_mid (hr : r < 1) {C : Set ℂ} (hC : IsCompact C) (h : C ⊆ ann r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ C ⊆ mid r δ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨δ₀, hδ₀, le_rfl, empty_subset _⟩
  obtain ⟨a, ha, hmin⟩ := hC.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨b, hb, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨min δ₀ (min (‖a‖ - r) (1 - ‖b‖)),
    lt_min hδ₀ (lt_min (sub_pos.2 (h ha).1) (sub_pos.2 (h hb).2)), min_le_left _ _, fun z hz => ?_⟩
  have h1 : min δ₀ (min (‖a‖ - r) (1 - ‖b‖)) ≤ ‖a‖ - r := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : min δ₀ (min (‖a‖ - r) (1 - ‖b‖)) ≤ 1 - ‖b‖ := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : ‖a‖ ≤ ‖z‖ := hmin hz
  have h4 : ‖z‖ ≤ ‖b‖ := hmax hz
  exact ⟨by linarith, by linarith⟩

/-- A connected part of the ring that misses the middle lies near one edge. -/
theorem side {r δ : ℝ} (hrδ : r + δ ≤ 1 - δ) {S : Set ℂ} (hS : IsPreconnected S) (h : ∀ z ∈ S, z ∉ mid r δ) :
    (∀ z ∈ S, ‖z‖ < r + δ) ∨ ∀ z ∈ S, 1 - δ < ‖z‖ := by
  have hd : Disjoint {z : ℂ | ‖z‖ < r + δ} {z : ℂ | 1 - δ < ‖z‖} :=
    disjoint_left.2 fun z h1 h2 => by
      have : ‖z‖ < r + δ := h1
      have : 1 - δ < ‖z‖ := h2
      linarith
  have hcov : S ⊆ {z : ℂ | ‖z‖ < r + δ} ∪ {z : ℂ | 1 - δ < ‖z‖} := fun z hz => by
    rcases lt_or_ge ‖z‖ (r + δ) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (not_le.1 fun h2 => h z hz ⟨h1, h2⟩)
  exact hS.subset_or_subset (isOpen_lt continuous_norm continuous_const)
    (isOpen_lt continuous_const continuous_norm) hd hcov

/-- Points of the ring arbitrarily close to 1. -/
theorem neBot_one (hr : r < 1) : (𝓝[ann r] (1 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  set t := min (ε / 2) (min ((1 - r) / 2) (1 / 2)) with ht
  have h0 : 0 < t := lt_min (half_pos hε) (lt_min (by linarith) (by norm_num))
  have h1 : t ≤ ε / 2 := min_le_left _ _
  have h2 : t ≤ (1 - r) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2' : t ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : ‖((1 - t : ℝ) : ℂ)‖ = |1 - t| := by rw [norm_real, Real.norm_eq_abs]
  refine ⟨((1 - t : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · rw [h3]
    exact lt_of_lt_of_le (show r < 1 - t by linarith) (le_abs_self _)
  · rw [h3, abs_lt]
    constructor <;> linarith
  · have : (1 : ℂ) - ((1 - t : ℝ) : ℂ) = (t : ℂ) := by push_cast; ring
    rw [dist_eq_norm, this, Complex.norm_real, Real.norm_of_nonneg h0.le]
    linarith

variable {K : Set ℂ} {k k' : ℂ → ℂ} {ρ : ℝ}

/-- The image of the ring is closed in the disc without `K` and contains the outer collar. -/
theorem image_spec (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr : r < 1)
    (h : RingGood K r k) :
    closure (k '' ann r) ∩ (ball 0 1 \ K) ⊆ k '' ann r ∧ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} ⊆ k '' ann r := by
  have hcl : closure (k '' ann r) ∩ (ball 0 1 \ K) ⊆ k '' ann r := by
    rintro ζ ⟨hζ, hζ1, hζK⟩
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 hζ
    choose z hz hzw using hw
    have hzb : ∀ n, z n ∈ closedBall (0 : ℂ) 1 := fun n => mem_closedBall_zero_iff.2 (hz n).2.le
    obtain ⟨z0, -, φ, hφ, hzlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hzb
    have hkz : Tendsto (fun n => k (z (φ n))) atTop (𝓝 ζ) := by
      simp only [hzw]
      exact hlim.comp hφ.tendsto_atTop
    have hn : Tendsto (fun n => ‖z (φ n)‖) atTop (𝓝 ‖z0‖) := hzlim.norm
    have h1 : r ≤ ‖z0‖ := ge_of_tendsto' hn fun n => (hz (φ n)).1.le
    have h2 : ‖z0‖ ≤ 1 := le_of_tendsto' hn fun n => (hz (φ n)).2.le
    rw [mem_ball_zero_iff] at hζ1
    rcases h2.lt_or_eq with h2 | h2
    · rcases h1.lt_or_eq with h1 | h1
      · have hz0 : z0 ∈ ann r := ⟨h1, h2⟩
        have hc : Tendsto (fun n => k (z (φ n))) atTop (𝓝 (k z0)) :=
          ((h.holo.differentiableAt ((isOpen_ann r).mem_nhds hz0)).continuousAt.tendsto).comp hzlim
        exact ⟨z0, hz0, tendsto_nhds_unique hc hkz⟩
      · refine absurd ?_ hζK
        rw [← hK.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hin⟩ := h.inner (ε / 2) (half_pos hε)
        have he1 : ∀ᶠ n in atTop, ‖z (φ n)‖ < r + δ := hn.eventually (gt_mem_nhds (by linarith))
        have he2 : ∀ᶠ n in atTop, k (z (φ n)) ∈ ball ζ (ε / 2) := hkz.eventually (ball_mem_nhds _ (half_pos hε))
        obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
        obtain ⟨p, hp, hpd⟩ := hin _ (hz (φ n)) hn1
        rw [mem_ball] at hn2
        rw [← dist_eq_norm] at hpd
        refine ⟨p, hp, ?_⟩
        have := dist_triangle_left ζ p (k (z (φ n)))
        linarith
    · exfalso
      obtain ⟨δ, hδ, hout⟩ := h.outer ((1 - ‖ζ‖) / 2) (by linarith)
      have he1 : ∀ᶠ n in atTop, 1 - δ < ‖z (φ n)‖ := hn.eventually (lt_mem_nhds (by linarith))
      have he2 : ∀ᶠ n in atTop, ‖k (z (φ n))‖ < 1 - (1 - ‖ζ‖) / 2 :=
        hkz.norm.eventually (gt_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
      exact absurd (hout _ (hz (φ n)) hn1) (not_lt.2 hn2.le)
  refine ⟨hcl, ?_⟩
  set U : Set ℂ := {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} with hU
  have hUB : U ⊆ ball 0 1 \ K := fun z hz =>
    ⟨mem_ball_zero_iff.2 hz.2, fun hzK => absurd hz.1 (not_lt.2 (hKρ z hzK))⟩
  have hVo : IsOpen (k '' ann r) := isOpen_image_of_injOn (isOpen_ann r) h.holo h.inj (isOpen_ann r) Subset.rfl
  have hne : (U ∩ k '' ann r).Nonempty := by
    have := neBot_one hr
    have hUev : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), k z ∈ {z : ℂ | ρ < ‖z‖} :=
      h.base.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa using hρ))
    obtain ⟨z, hz1, hz2⟩ := (hUev.and self_mem_nhdsWithin).exists
    exact ⟨k z, ⟨hz1, mem_ball_zero_iff.1 (h.maps hz2).1⟩, z, hz2, rfl⟩
  refine (isPreconnected_ring hρ0).subset_of_closure_inter_subset hVo hne ?_
  rintro ζ ⟨hζ, hζU⟩
  exact hcl ⟨hζ, hUB hζU⟩

/-- Two such maps have the same image. -/
theorem image_eq (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr0 : 0 ≤ r) (hr : r < 1)
    (h : RingGood K r k) (h' : RingGood K r k') : k '' ann r ⊆ k' '' ann r := by
  have s := image_spec hK hρ hρ0 hKρ hr h
  have s' := image_spec hK hρ hρ0 hKρ hr h'
  have hVo' : IsOpen (k' '' ann r) :=
    isOpen_image_of_injOn (isOpen_ann r) h'.holo h'.inj (isOpen_ann r) Subset.rfl
  have hV : IsPreconnected (k '' ann r) :=
    (isPreconnected_ring hr0).image k h.holo.continuousOn
  have hne : (k '' ann r ∩ k' '' ann r).Nonempty := by
    have hm : (((ρ + 1) / 2 : ℝ) : ℂ) ∈ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} := by
      have : ‖(((ρ + 1) / 2 : ℝ) : ℂ)‖ = (ρ + 1) / 2 := by
        rw [norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
    exact ⟨_, s.2 hm, s'.2 hm⟩
  refine hV.subset_of_closure_inter_subset hVo' hne ?_
  rintro ζ ⟨hζ, z, hz, rfl⟩
  exact s'.1 ⟨hζ, h.maps hz⟩

/-- The change of ring variable sends each edge to itself. -/
theorem collar (hr0 : 0 ≤ r) (hr : r < 1) (h : RingGood K r k) (h' : RingGood K r k')
    (him : k '' ann r = k' '' ann r) (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ)
    {f g : ℂ → ℂ} (hf : ∀ z ∈ ann r, f z ∈ ann r ∧ k' (f z) = k z)
    (hg : ∀ z ∈ ann r, g z ∈ ann r ∧ k (g z) = k' z)
    (hfc : ContinuousOn f (ann r)) (hgc : ContinuousOn g (ann r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ann r, (1 - δ < ‖z‖ → 1 - ε < ‖f z‖) ∧ (‖z‖ < r + δ → ‖f z‖ < r + ε) := by
  have hfg : ∀ z ∈ ann r, f (g z) = z := fun z hz =>
    h'.inj (hf _ (hg z hz).1).1 hz (by rw [(hf _ (hg z hz).1).2, (hg z hz).2])
  have hgf : ∀ z ∈ ann r, g (f z) = z := fun z hz =>
    h.inj (hg _ (hf z hz).1).1 hz (by rw [(hg _ (hf z hz).1).2, (hf z hz).2])
  set e := min ε ((1 - r) / 4) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have heε : e ≤ ε := min_le_left _ _
  have her : e ≤ (1 - r) / 4 := min_le_right _ _
  have hgm : IsCompact (g '' mid r e) := (isCompact_mid r e he0).image_of_continuousOn (hgc.mono (mid_subset he0))
  obtain ⟨d, hd0, hde, hdm⟩ := subset_mid hr hgm
    (image_subset_iff.2 fun z hz => (hg z (mid_subset he0 hz)).1) he0
  have hfm : IsCompact (f '' mid r d) := (isCompact_mid r d hd0).image_of_continuousOn (hfc.mono (mid_subset hd0))
  obtain ⟨d2, hd20, hd2e, hd2m⟩ := subset_mid hr hfm
    (image_subset_iff.2 fun z hz => (hf z (mid_subset hd0 hz)).1) he0
  -- the two collars of width `d`
  set Co : Set ℂ := {z | 1 - d < ‖z‖ ∧ ‖z‖ < 1} with hCo
  set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + d} with hCi
  have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hmiss : ∀ z ∈ ann r, z ∉ mid r d → f z ∉ mid r e := fun z hz hzm hfz =>
    hzm (hdm ⟨f z, hfz, hgf z hz⟩)
  have hsCo : IsPreconnected (f '' Co) :=
    (isPreconnected_ring (by linarith)).image f (hfc.mono hCoA)
  have hsCi : IsPreconnected (f '' Ci) := (isPreconnected_ring hr0).image f (hfc.mono hCiA)
  -- near 1 the change of variable is near the outer edge
  have hbase : ∃ z ∈ Co, 1 - e < ‖f z‖ := by
    have hk'm : IsCompact (k' '' mid r e) :=
      (isCompact_mid r e he0).image_of_continuousOn (h'.holo.continuousOn.mono (mid_subset he0))
    obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, ρ ≤ η ∧ η < 1 ∧ ∀ w ∈ k' '' mid r e, ‖w‖ ≤ η := by
      rcases (k' '' mid r e).eq_empty_or_nonempty with hem | hne
      · exact ⟨ρ, le_rfl, hρ, by simp [hem]⟩
      obtain ⟨w0, hw0, hmax⟩ := hk'm.exists_isMaxOn hne continuous_norm.continuousOn
      have h1 : ‖w0‖ < 1 := by
        obtain ⟨x, hx, rfl⟩ := hw0
        exact mem_ball_zero_iff.1 (h'.maps (mid_subset he0 hx)).1
      exact ⟨max ρ ‖w0‖, le_max_left _ _, max_lt hρ h1, fun w hw => (hmax hw).trans (le_max_right _ _)⟩
    set U : Set ℂ := {z : ℂ | η < ‖z‖ ∧ ‖z‖ < 1} with hU
    have hUk : U ⊆ k' '' ann r := fun w hw =>
      (image_spec hK hρ hρ0 hKρ hr h').2 ⟨lt_of_le_of_lt hη0 hw.1, hw.2⟩
    set gi := Function.invFunOn k' (ann r) with hgi
    have hgic : ContinuousOn gi U :=
      (differentiableOn_invFunOn (isOpen_ann r) h'.holo h'.inj).continuousOn.mono hUk
    have hS : IsPreconnected (gi '' U) := (isPreconnected_ring (hρ0.trans hη0)).image gi hgic
    have hSm : ∀ x ∈ gi '' U, x ∉ mid r e := by
      rintro _ ⟨w, hw, rfl⟩ hm
      have hk : k' (gi w) = w := Function.invFunOn_eq (hUk hw)
      exact absurd hw.1 (not_lt.2 (hη.2 w ⟨gi w, hm, hk⟩))
    have := neBot_one hr
    have hnear : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - e < ‖z‖ ∧ z ∈ ann r := by
      refine Eventually.and (eventually_nhdsWithin_of_eventually_nhds ?_) self_mem_nhdsWithin
      exact continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1:ℂ)‖ by rw [norm_one]; linarith))
    have hk'U : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k' z‖ :=
      h'.base.norm.eventually (lt_mem_nhds (show η < ‖(1:ℂ)‖ by rw [norm_one]; exact hη.1))
    obtain ⟨x, ⟨hx1, hxA⟩, hx2⟩ := (hnear.and hk'U).exists
    have hxU : k' x ∈ U := ⟨hx2, mem_ball_zero_iff.1 (h'.maps hxA).1⟩
    have hxS : x ∈ gi '' U := ⟨k' x, hxU, h'.inj.leftInvOn_invFunOn hxA⟩
    have hout : ∀ x ∈ gi '' U, 1 - e < ‖x‖ := by
      rcases side (by linarith) hS hSm with hin | hout
      · exact absurd (hin x hxS) (not_lt.2 (by linarith))
      · exact hout
    have hkU : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
      h.base.norm.eventually (lt_mem_nhds (show η < ‖(1:ℂ)‖ by rw [norm_one]; exact hη.1))
    have hnear' : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - d < ‖z‖ ∧ z ∈ ann r := by
      refine Eventually.and (eventually_nhdsWithin_of_eventually_nhds ?_) self_mem_nhdsWithin
      exact continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1:ℂ)‖ by rw [norm_one]; linarith))
    obtain ⟨z, ⟨hz1, hzA⟩, hz2⟩ := (hnear'.and hkU).exists
    refine ⟨z, ⟨hz1, hzA.2⟩, hout _ ⟨k z, ⟨hz2, mem_ball_zero_iff.1 (h.maps hzA).1⟩, ?_⟩⟩
    rw [← (hf z hzA).2]
    exact h'.inj.leftInvOn_invFunOn (hf z hzA).1
  have hCoS : ∀ x ∈ f '' Co, 1 - e < ‖x‖ := by
    rcases side (r := r) (δ := e) (by linarith) hsCo (by
      rintro _ ⟨z, hz, rfl⟩
      exact hmiss z (hCoA hz) fun hm => absurd hz.1 (not_lt.2 hm.2)) with hin | hout
    · obtain ⟨z, hz, h1⟩ := hbase
      exact absurd (hin _ ⟨z, hz, rfl⟩) (not_lt.2 (by linarith))
    · exact hout
  have hCiS : ∀ x ∈ f '' Ci, ‖x‖ < r + e := by
    rcases side (r := r) (δ := e) (by linarith) hsCi (by
      rintro _ ⟨z, hz, rfl⟩
      exact hmiss z (hCiA hz) fun hm => absurd hz.2 (not_lt.2 hm.1)) with hin | hout
    · exact hin
    exfalso
    set t := r + d2 / 2 with ht
    have htn : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have htA : (t : ℂ) ∈ ann r := ⟨by rw [htn]; linarith, by rw [htn]; linarith⟩
    have hft := hfg _ htA
    have hgt := (hg _ htA).1
    have htl : ‖(t : ℂ)‖ < r + d2 := by rw [htn]; linarith
    by_cases hm : g t ∈ mid r d
    · exact absurd (hd2m ⟨_, hm, hft⟩).1 (not_le.2 htl)
    rcases side (r := r) (δ := d) (by linarith) (isPreconnected_singleton (x := g t))
        (by rintro x rfl; exact hm) with h1 | h1
    · have := hout _ ⟨g t, ⟨hgt.1, h1 _ rfl⟩, hft⟩
      linarith
    · have := hCoS _ ⟨g t, ⟨h1 _ rfl, hgt.2⟩, hft⟩
      linarith
  refine ⟨d, hd0, fun z hz => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · have := hCoS _ ⟨z, ⟨h1, hz.2⟩, rfl⟩
    linarith
  · have := hCiS _ ⟨z, ⟨hz.1, h1⟩, rfl⟩
    linarith

/-- A change of ring variable that keeps both edges does not increase the modulus. -/
theorem norm_le_of_edges (hr0 : 0 < r) {f : ℂ → ℂ} (hf : ∀ z ∈ ann r, f z ∈ ann r)
    (hd : DifferentiableOn ℂ f (ann r))
    (he : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, (1 - δ < ‖z‖ → 1 - ε < ‖f z‖) ∧ (‖z‖ < r + δ → ‖f z‖ < r + ε))
    {z : ℂ} (hz : z ∈ ann r) : ‖f z‖ ≤ ‖z‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := he (ε * r / 2) (by positivity)
  set s := min (min (δ / 2) ((‖z‖ - r) / 2)) (min ((1 - ‖z‖) / 2) (ε * r / 2)) with hs
  have hs0 : 0 < s := lt_min (lt_min (half_pos hδ) (by linarith [hz.1])) (lt_min (by linarith [hz.2]) (by positivity))
  have h1 : s ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : s ≤ (‖z‖ - r) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : s ≤ (1 - ‖z‖) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : s ≤ ε * r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set W : Set ℂ := {w | r + s < ‖w‖ ∧ ‖w‖ < 1 - s} with hW
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hWc : closure W ⊆ mid r s := closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hWb : Bornology.IsBounded W := (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun w hw => by
    rw [mem_closedBall_zero_iff]; linarith [hw.2]
  have hne : ∀ w ∈ ann r, w ≠ 0 := fun w hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hq : DifferentiableOn ℂ (fun w => f w / w) (ann r) := hd.div differentiableOn_id hne
  have hdc : DiffContOnCl ℂ (fun w => f w / w) W :=
    ⟨hq.mono ((subset_closure.trans hWc).trans (mid_subset hs0)),
      hq.continuousOn.mono (hWc.trans (mid_subset hs0))⟩
  have hfr : ∀ w ∈ frontier W, ‖f w / w‖ ≤ 1 + ε := by
    intro w hw
    rw [hWo.frontier_eq] at hw
    have hwm := hWc hw.1
    have hwA := mid_subset hs0 hwm
    have hwn : r < ‖w‖ := hwA.1
    rw [norm_div, div_le_iff₀ (hr0.trans hwn)]
    have hfw := hf w hwA
    have hed : ‖w‖ = r + s ∨ ‖w‖ = 1 - s := by
      by_contra hc
      rw [not_or] at hc
      exact hw.2 ⟨lt_of_le_of_ne hwm.1 (Ne.symm hc.1), lt_of_le_of_ne hwm.2 hc.2⟩
    have hεr : ε * r ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_left hwn.le hε.le
    have : (1 + ε) * ‖w‖ = ‖w‖ + ε * ‖w‖ := by ring
    rw [this]
    rcases hed with hed | hed
    · have := (h w hwA).2 (by linarith)
      linarith
    · have := hfw.2
      linarith
  have hzW : z ∈ closure W := subset_closure ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have := Complex.norm_le_of_forall_mem_frontier_norm_le hWb hdc hfr hzW
  rw [norm_div, div_le_iff₀ (hr0.trans hz.1)] at this
  have h5 : (1 + ε) * ‖z‖ = ‖z‖ + ε * ‖z‖ := by ring
  have h6 : ε * ‖z‖ ≤ ε := mul_le_of_le_one_right hε.le hz.2.le
  linarith

/-- The normalized ring map is unique. -/
theorem RingGood.unique (hK : IsClosed K) (hρ : ρ < 1) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr0 : 0 < r) (hr : r < 1)
    (h : RingGood K r k) (h' : RingGood K r k')
    (honly : ∀ c : ℂ, ‖c‖ = 1 → c ≠ 1 → ¬Tendsto k' (𝓝[ann r] c) (𝓝 1)) : EqOn k k' (ann r) := by
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have him : k '' ann r = k' '' ann r :=
    Subset.antisymm (image_eq hK hρ'1 hρ'0 hKρ' hr0.le hr h h') (image_eq hK hρ'1 hρ'0 hKρ' hr0.le hr h' h)
  set f := fun z => Function.invFunOn k' (ann r) (k z) with hfd
  set g := fun z => Function.invFunOn k (ann r) (k' z) with hgd
  have hf : ∀ z ∈ ann r, f z ∈ ann r ∧ k' (f z) = k z := fun z hz => by
    have : k z ∈ k' '' ann r := him ▸ mem_image_of_mem k hz
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hg : ∀ z ∈ ann r, g z ∈ ann r ∧ k (g z) = k' z := fun z hz => by
    have : k' z ∈ k '' ann r := him ▸ mem_image_of_mem k' hz
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hfdiff : DifferentiableOn ℂ f (ann r) :=
    (differentiableOn_invFunOn (isOpen_ann r) h'.holo h'.inj).comp h.holo
      (fun z hz => him ▸ mem_image_of_mem k hz)
  have hgdiff : DifferentiableOn ℂ g (ann r) :=
    (differentiableOn_invFunOn (isOpen_ann r) h.holo h.inj).comp h'.holo
      (fun z hz => him.symm ▸ mem_image_of_mem k' hz)
  have hfz : ∀ z ∈ ann r, ‖f z‖ ≤ ‖z‖ := fun z hz =>
    norm_le_of_edges hr0 (fun z hz => (hf z hz).1) hfdiff
      (fun ε hε => collar hr0.le hr h h' him hK hρ'1 hρ'0 hKρ' hf hg hfdiff.continuousOn hgdiff.continuousOn hε) hz
  have hgz : ∀ z ∈ ann r, ‖g z‖ ≤ ‖z‖ := fun z hz =>
    norm_le_of_edges hr0 (fun z hz => (hg z hz).1) hgdiff
      (fun ε hε => collar hr0.le hr h' h him.symm hK hρ'1 hρ'0 hKρ' hg hf hgdiff.continuousOn hfdiff.continuousOn hε) hz
  have hgf : ∀ z ∈ ann r, g (f z) = z := fun z hz =>
    h.inj (hg _ (hf z hz).1).1 hz (by rw [(hg _ (hf z hz).1).2, (hf z hz).2])
  have heq : ∀ z ∈ ann r, ‖f z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hfz z hz) (by simpa [hgf z hz] using hgz _ (hf z hz).1)
  have hne : ∀ w ∈ ann r, w ≠ 0 := fun w hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hq : DifferentiableOn ℂ (fun w => f w / w) (ann r) := hfdiff.div differentiableOn_id hne
  have hq1 : ∀ w ∈ ann r, ‖f w / w‖ = 1 := fun w hw => by
    rw [norm_div, heq w hw, div_self (norm_ne_zero_iff.2 (hne w hw))]
  set z0 : ℂ := (((r + 1) / 2 : ℝ) : ℂ) with hz0
  have hz0A : z0 ∈ ann r := by
    have : ‖z0‖ = (r + 1) / 2 := by rw [hz0, norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  have hconst : EqOn (fun w => f w / w) (Function.const ℂ (f z0 / z0)) (ann r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_ring hr0.le) (isOpen_ann r) hq hz0A
      (fun w hw => by simp only [Function.comp, mem_setOf_eq, hq1 w hw, hq1 z0 hz0A, le_refl])
  set c := f z0 / z0 with hc
  have hc1 : ‖c‖ = 1 := hq1 z0 hz0A
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  have hfc : ∀ w ∈ ann r, f w = c * w := fun w hw => by
    have := hconst hw
    simp only [Function.const_apply] at this
    rwa [div_eq_iff (hne w hw)] at this
  have hkk : ∀ w ∈ ann r, k w = k' (c * w) := fun w hw => by rw [← hfc w hw, (hf w hw).2]
  have hc_eq : c = 1 := by
    by_contra hcne
    refine honly c hc1 hcne ?_
    have hrot : ∀ w ∈ ann r, c⁻¹ * w ∈ ann r := fun w hw => by
      have : ‖c⁻¹ * w‖ = ‖w‖ := by rw [norm_mul, norm_inv, hc1, inv_one, one_mul]
      exact ⟨by rw [this]; exact hw.1, by rw [this]; exact hw.2⟩
    have ht : Tendsto (fun w => c⁻¹ * w) (𝓝[ann r] c) (𝓝[ann r] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin hrot⟩
      have : Tendsto (fun w => c⁻¹ * w) (𝓝 c) (𝓝 (c⁻¹ * c)) := (continuous_const_mul c⁻¹).tendsto c
      rw [inv_mul_cancel₀ hc0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (h.base.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
    show k (c⁻¹ * w) = k' w
    rw [hkk _ (hrot w hw), mul_inv_cancel_left₀ hc0]
  intro w hw
  rw [hkk w hw, hc_eq, one_mul]

end
end IGBlueprint.Piece.GAUniq

end GA_Uniq

section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology

/-- The clause of `marked` with the ray, for a cut that has all the other clauses, is an analytic condition on the cut.
Used by c3 (`GrowthAnalytic` of 79.1, for the grown cut) and by s3 (`GoodBorel` of the selector). -/
def RayAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Set (AnnularCut × Y)), MeasurableSet Q ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ((∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e) ↔ ∃ y, (I, y) ∈ Q)

/-- The part of `lineBefore` that does not read the field. -/
def basicLine (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- PIECE: on a marked cut, "`J` is the cut grown along `A` to level `s`" is an analytic relation. -/
def GrowthAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (Q : Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Y)), MeasurableSet Q ∧
    ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → basicLine I A →
      (I.growthCut A s J ↔ ∃ y, ((((I, s), A), J), y) ∈ Q)

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### Standard Borel structure of the cuts -/

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation :=
  IGBlueprint.Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace OuterObservation := outer_standard

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut :=
  IGBlueprint.Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace AnnularCut := cut_standard

theorem measurable_cut :
    Measurable (fun J : AnnularCut => (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) :=
  comap_measurable _

theorem measurable_outer_data : Measurable
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) :=
  comap_measurable _

def ga (x : AnnularCut) : Curve := x.outer.paths.1
def gb (x : AnnularCut) : Curve := x.outer.paths.2
def gc (x : AnnularCut) : Curve := x.stub
def gs (x : AnnularCut) : ℝ := x.modulus

theorem measurable_outer : Measurable (fun J : AnnularCut => J.outer) := measurable_cut.fst
theorem measurable_gc : Measurable gc := measurable_cut.snd.fst
theorem measurable_time : Measurable (fun J : AnnularCut => J.time) := measurable_cut.snd.snd.fst
theorem measurable_gs : Measurable gs := measurable_cut.snd.snd.snd.fst
theorem measurable_driver : Measurable (fun J : AnnularCut => J.driver) := measurable_cut.snd.snd.snd.snd.fst
theorem measurable_force : Measurable (fun J : AnnularCut => J.force) := measurable_cut.snd.snd.snd.snd.snd
theorem measurable_ga : Measurable ga := (measurable_outer_data.fst.comp measurable_outer).fst
theorem measurable_gb : Measurable gb := (measurable_outer_data.fst.comp measurable_outer).snd

/-- The graph of the two ring maps over a cut. -/
abbrev Gr : Set (AnnularCut × Maps × Code) := Graph ga gb gc gs

theorem measurableSet_Gr : MeasurableSet Gr :=
  GARing.measurableSet_graph measurable_ga measurable_gb measurable_gc measurable_gs

/-! ### Curves -/

theorem finish_mem_trace (A : Curve) : A.finish ∈ A.trace := ⟨1, unitInterval.one_mem, rfl⟩

theorem start_mem_trace (A : Curve) : A.start ∈ A.trace := ⟨0, unitInterval.zero_mem, rfl⟩

theorem isPreconnected_trace (A : Curve) : IsPreconnected A.trace := by
  rw [trace_eq]
  exact isPreconnected_Icc.image _ (continuous_run A).continuousOn

theorem isClosed_trace (A : Curve) : IsClosed A.trace := (isCompact_trace A).isClosed

theorem prefix_start (e : PlaneRay) (he : e.generated) (T : ℝ) : (e.prefixTo T).start = pt 0 := by
  have hcont : ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t)))
      unitInterval := by
    intro t ht
    obtain ⟨h0, -, hη, -⟩ := he T
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have hval : (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) 0 = pt 0 :=
        if_pos le_rfl
      unfold ContinuousWithinAt
      rw [hval]
      refine Tendsto.if ?_ ?_
      · exact tendsto_const_nhds
      · have h1 : Tendsto (fun t : ℝ => T + Real.log t) (𝓝[unitInterval] 0 ⊓ 𝓟 {t | ¬t ≤ 0}) atBot := by
          refine tendsto_atBot_add_const_left _ T (Real.tendsto_log_nhdsGT_zero.mono_left ?_)
          refine le_inf (inf_le_left.trans nhdsWithin_le_nhds) (inf_le_right.trans ?_)
          exact principal_mono.2 fun t ht => not_le.1 ht
        exact (continuous_pt.tendsto 0).comp (h0.comp h1)
    · have hmaps : MapsTo (fun u : ℝ => T + Real.log u) (unitInterval ∩ Ioi 0) (Iic T) := by
        intro u hu
        have := Real.log_nonpos (le_of_lt hu.2) hu.1.2
        simp only [mem_Iic]
        linarith
      have hl : ContinuousWithinAt (fun u : ℝ => T + Real.log u) (unitInterval ∩ Ioi 0) t :=
        (continuousAt_const.add (Real.continuousAt_log h.ne')).continuousWithinAt
      have h1 : ContinuousWithinAt (fun u : ℝ => pt (e.η (T + Real.log u))) (unitInterval ∩ Ioi 0) t :=
        continuous_pt.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (f := fun u : ℝ => T + Real.log u) (hη _ (hmaps ⟨ht, h⟩)) hl hmaps)
      have h2 : ContinuousWithinAt (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t)))
          (unitInterval ∩ Ioi 0) t :=
        h1.congr (fun u hu => if_neg (not_le.2 hu.2)) (if_neg (not_le.2 h))
      exact (continuousWithinAt_inter (isOpen_Ioi.mem_nhds h)).1 h2
  have := IGBlueprint.Lib.N4_3Rep.start_ofFun hcont
  exact this.trans (if_pos le_rfl)

/-! ### From the code to the ring map of a cut -/

theorem continuousOn_clamp : ContinuousOn clamp (closedBall (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_restrict]
  have : (closedBall (0 : ℂ) 1).domRestrict clamp = id := by
    funext z
    exact Subtype.ext (clamp_of_mem z.2)
  rw [this]
  exact continuous_id

theorem continuousOn_G (f : Maps) : ContinuousOn (fun w => f (clamp w)) (closedBall (0 : ℂ) 1) :=
  f.continuous.comp_continuousOn continuousOn_clamp

theorem mem_closure_of_not_mem {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {F : Set X} (hF : IsOpen F) {x q : X} (h : q ∈ closure (connectedComponentIn F x))
    (hq : q ∈ F) : q ∈ connectedComponentIn F x := by
  have hN : IsOpen (connectedComponentIn F q) := hF.connectedComponentIn
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h _ hN (mem_connectedComponentIn hq)
  rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
  exact mem_connectedComponentIn hq

theorem pt_isOpenMap : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap

/-- What the code of a cut gives about the cut. -/
structure Built (x : AnnularCut) (f : Maps) (κ : Code) (m : SphereMap) : Prop where
  ext : Extended m (pt '' ann (Real.exp (-x.modulus))) x.region
  val : ∀ z ∈ ann (Real.exp (-x.modulus)), m (pt z) = f (clamp (kfun κ x.modulus z))
  out : ∀ z ∉ closure (pt '' ann (Real.exp (-x.modulus))), m z = pole

theorem ring_reverse (x : AnnularCut) (f : Maps) (κ : Code) (hG : (x, f, κ) ∈ Gr)
    (h1 : x.outer.paths.1.finish = pole) (h2 : x.outer.paths.2.finish = pole)
    (hst : x.stub.start = pt 0) (hdisj : Disjoint x.stub.trace (cut ga gb x))
    (huc : UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus)))) :
    x.fill ⊆ x.outer.region ∧ IsCompact x.fill ∧ (∃ m, Built x f κ m) ∧
      x.region = (fun w => f (clamp w)) '' (kfun κ x.modulus '' ann (Real.exp (-x.modulus))) := by
  obtain ⟨hp, hdk, han⟩ := hG
  change pole ∈ cut ga gb x at hp
  change DiskGood ga gb x f at hdk
  change AnnGood gc gs x f κ at han
  have hs : 0 < x.modulus := han.pos
  set r : ℝ := Real.exp (-x.modulus) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set k : ℂ → ℂ := kfun κ x.modulus with hk
  set U := connectedComponentIn x.stub.traceᶜ pole with hU
  have hfill : x.fill = Uᶜ := rfl
  have hreg : x.outer.region = region ga gb x := rfl
  have hcutcl : IsClosed (cut ga gb x) := isClosed_cut x
  have hcutpre : IsPreconnected (cut ga gb x) :=
    IsPreconnected.union pole (h1 ▸ finish_mem_trace _) (h2 ▸ finish_mem_trace _)
      (isPreconnected_trace _) (isPreconnected_trace _)
  have hpns : pole ∉ x.stub.trace := fun h => disjoint_left.1 hdisj h hp
  have hcutU : cut ga gb x ⊆ U :=
    hcutpre.subset_connectedComponentIn hp fun q hq hqs => disjoint_left.1 hdisj hqs hq
  have hstubfill : x.stub.trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  have h0stub : pt 0 ∈ x.stub.trace := hst ▸ start_mem_trace _
  have hUo : IsOpen U := (isClosed_trace _).isOpen_compl.connectedComponentIn
  have hfc : IsCompact x.fill := hfill ▸ hUo.isClosed_compl.isCompact
  have hfillconn : IsConnected Uᶜ :=
    IGBlueprint.Lib.SphereTopology.isConnected_compl_of_isComp (C := x.stub.trace) (U := U)
      (isClosed_trace _) ⟨⟨_, h0stub⟩, isPreconnected_trace _⟩ ⟨pole, hpns, rfl⟩
  have hfillsub : x.fill ⊆ x.outer.region := by
    rw [hfill, hreg]
    exact hfillconn.isPreconnected.subset_connectedComponentIn (hstubfill h0stub)
      fun q hq hqc => hq (hcutU hqc)
  refine ⟨hfillsub, hfc, ?_⟩
  -- the ring map `k` and its image
  obtain ⟨ρ, hρ, hKρ, hring⟩ := ringGood han
  change RingGood (K gc x f) r k at hring
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K gc x f, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have hKcl : IsClosed (K gc x f) := (isCompact_K gc x f).isClosed
  have hspec := image_spec hKcl hρ'1 hρ'0 hKρ' hr1 hring
  set C : Set ℂ := k '' ann r with hC
  have hCb : C ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hring.maps hz).1
  have hCK : ∀ w ∈ C, w ∉ K gc x f := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hring.maps hz).2
  set G : ℂ → Sph := fun w => f (clamp w) with hGdef
  have hGpt : ∀ w ∈ ball (0 : ℂ) 1, G w = pt (fval f w) := fun w hw => (pt_fval hp hdk hw).symm
  have hGim : G '' ball 0 1 = region ga gb x := by
    rw [← image_disc hp hdk, image_image]
    exact image_congr hGpt
  have hfd := differentiableOn_fval hp hdk
  have hfi := injOn_fval hp hdk
  have hGi : InjOn G (ball 0 1) := by
    intro a ha b hb h
    rw [hGpt a ha, hGpt b hb] at h
    exact hfi ha hb (OnePoint.coe_injective h)
  have hann : IsOpen (ann r) := isOpen_ann r
  have hkd : DifferentiableOn ℂ k (ann r) := hring.holo
  have hCo : IsOpen C := isOpen_image_of_injOn hann hkd hring.inj hann Subset.rfl
  have hGopen : ∀ W : Set ℂ, IsOpen W → W ⊆ ball 0 1 → IsOpen (G '' W) := by
    intro W hW hWb
    have : G '' W = pt '' (fval f '' W) := by
      rw [image_image]
      exact image_congr fun w hw => hGpt w (hWb hw)
    rw [this]
    exact pt_isOpenMap _ (isOpen_image_of_injOn isOpen_ball hfd hfi hW hWb)
  have hregcl : IsClosed (cut ga gb x) := hcutcl
  have hrego : IsOpen (region ga gb x) := isOpen_region hp
  have hfront : ∀ q ∈ closure (region ga gb x), q ∉ region ga gb x → q ∈ cut ga gb x := by
    intro q hq hqn
    by_contra h
    exact hqn (mem_closure_of_not_mem hcutcl.isOpen_compl hq h)
  have hGcont := continuousOn_G f
  have hGCsubR : G '' C ⊆ region ga gb x := hGim ▸ image_mono hCb
  have hGCstub : G '' C ⊆ x.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩ h
    exact hCK w hw ⟨ball_subset_closedBall (hCb hw), h⟩
  have hGCpre : IsPreconnected (G '' C) := by
    refine (IsPreconnected.image ?_ k hkd.continuousOn).image G
      (hGcont.mono (hCb.trans ball_subset_closedBall))
    exact isPreconnected_ring hr0.le
  have hGCU : G '' C ⊆ U := by
    have h1mem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h1cl : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact h1mem
    have hG1 : G 1 ∈ closure (region ga gb x) := by
      rw [← hGim]
      exact ((hGcont 1 h1mem).mono ball_subset_closedBall).mem_closure_image h1cl
    have hG1n : G 1 ∉ region ga gb x :=
      hdk.edge (clamp 1) (by rw [clamp_of_mem h1mem]; exact norm_one)
    have hG1U : G 1 ∈ U := hcutU (hfront _ hG1 hG1n)
    have hev : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] 1, G w ∈ U :=
      (hGcont 1 h1mem).preimage_mem_nhdsWithin (hUo.mem_nhds hG1U)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set t : ℝ := max (1 - ε / 2) ((ρ' + 1) / 2) with ht
    have ht1 : t < 1 := max_lt (by linarith) (by linarith)
    have htρ : ρ' < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht0 : 0 ≤ t := hρ'0.trans htρ.le
    have htε : 1 - ε < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
    have htC : (t : ℂ) ∈ C := hspec.2 ⟨htn.symm ▸ htρ, htn.symm ▸ ht1⟩
    have htU : G t ∈ U := by
      refine hεU ⟨?_, mem_closedBall_zero_iff.2 (htn.symm ▸ ht1.le)⟩
      have : (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [mem_ball, dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have := hGCpre.subset_connectedComponentIn (mem_image_of_mem G htC) hGCstub
    rwa [← connectedComponentIn_eq htU] at this
  have hRUG : region ga gb x ∩ U ⊆ G '' C := by
    rintro q ⟨hqR, hqU⟩
    have hRUo : IsOpen (region ga gb x ∩ U) := hrego.inter hUo
    set W := connectedComponentIn (region ga gb x ∩ U) q with hW
    have hWo : IsOpen W := hRUo.connectedComponentIn
    have hqW : q ∈ W := mem_connectedComponentIn ⟨hqR, hqU⟩
    have hWsub : W ⊆ region ga gb x ∩ U := connectedComponentIn_subset _ _
    have hpoleU : pole ∈ U := mem_connectedComponentIn hpns
    have hpoleR : pole ∉ region ga gb x := fun h => (connectedComponentIn_subset _ _ h) hp
    have hex : ∃ p ∈ U, p ∈ closure W ∧ p ∉ W := by
      by_contra h
      push Not at h
      have hcov : U ⊆ W ∪ (closure W)ᶜ := fun p hpU => by
        by_cases hc : p ∈ closure W
        · exact Or.inl (h p hpU hc)
        · exact Or.inr hc
      have := isPreconnected_connectedComponentIn.subset_left_of_subset_union (s := U) hWo
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcov
        ⟨q, hqU, hqW⟩
      exact hpoleR (hWsub (this hpoleU)).1
    obtain ⟨p, hpU, hpcl, hpW⟩ := hex
    have hpR : p ∉ region ga gb x := by
      intro hpR
      exact hpW (mem_closure_of_not_mem hRUo hpcl ⟨hpR, hpU⟩)
    have hcpt : IsCompact (G '' closedBall 0 ρ') :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (hGcont.mono (closedBall_subset_closedBall hρ'1.le))
    have hpn : p ∉ G '' closedBall 0 ρ' := fun h => by
      refine hpR (hGim ▸ ?_)
      exact image_mono (closedBall_subset_ball hρ'1) h
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hpcl _ hcpt.isClosed.isOpen_compl hpn
    have hmeet : (W ∩ G '' C).Nonempty := by
      have hzR := (hWsub hz2).1
      rw [← hGim] at hzR
      obtain ⟨w, hw, rfl⟩ := hzR
      refine ⟨_, hz2, mem_image_of_mem G (hspec.2 ⟨?_, mem_ball_zero_iff.1 hw⟩)⟩
      by_contra h
      exact hz1 (mem_image_of_mem G (mem_closedBall_zero_iff.2 (not_lt.1 h)))
    have hWGC : W ⊆ G '' C := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        (hGopen C hCo hCb) hmeet ?_
      rintro q' ⟨hq'cl, hq'W⟩
      have hq'R := (hWsub hq'W).1
      rw [← hGim] at hq'R
      obtain ⟨w0, hw0, rfl⟩ := hq'R
      refine mem_image_of_mem G (hspec.1 ⟨?_, hw0, fun hK => ?_⟩)
      · refine mem_closure_iff.2 fun N hN hw0N => ?_
        have hNo := hGopen (N ∩ ball 0 1) (hN.inter isOpen_ball) inter_subset_right
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hq'cl _ hNo
          (mem_image_of_mem G ⟨hw0N, hw0⟩)
        obtain ⟨a, ha, rfl⟩ := hy1
        obtain ⟨b, hb, hab⟩ := hy2
        have := hGi (hCb hb) ha.2 hab
        exact ⟨a, ha.1, this ▸ hb⟩
      · exact (connectedComponentIn_subset _ _ (hWsub hq'W).2) hK.2
    exact hWGC hqW
  have hxreg : x.region = G '' C := by
    have : x.region = region ga gb x ∩ U := by
      show x.outer.region \ x.fill = _
      rw [hfill, hreg, Set.sdiff_compl]
    rw [this]
    exact Subset.antisymm hRUG (subset_inter hGCsubR hGCU)
  refine ⟨?_, hxreg⟩
  -- the extension to the closed ring
  set kb : ℂ → ℂ := extendFrom (ann r) k with hkb
  have hlim : ∀ z ∈ closure (ann r), ∃ y, Tendsto k (𝓝[ann r] z) (𝓝 y) := by
    intro z hz
    have : (𝓝[ann r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    have hc : Cauchy (𝓝[ann r] z) := cauchy_nhds.mono nhdsWithin_le_nhds
    have hm : Cauchy (map k (𝓝[ann r] z)) := hc.map_of_le huc inf_le_right
    exact CompleteSpace.complete hm
  have hkbc : ContinuousOn kb (closure (ann r)) := continuousOn_extendFrom Subset.rfl hlim
  have hkbk : ∀ z ∈ ann r, kb z = k z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hkd.continuousOn z hz)
  have hkbB : MapsTo kb (closure (ann r)) (closedBall 0 1) := by
    intro z hz
    have : (𝓝[ann r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    obtain ⟨y, hy⟩ := hlim z hz
    have he : kb z = y := extendFrom_eq hz hy
    rw [he]
    refine isClosed_closedBall.mem_of_tendsto hy (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
    exact ball_subset_closedBall (hring.maps hw).1
  set m : SphereMap := fun q => if q ∈ pt '' closure (ann r) then f (clamp (kb (value q))) else pole
    with hm
  have hmpt : ∀ z ∈ closure (ann r), m (pt z) = G (kb z) := fun z hz => by
    show (if pt z ∈ pt '' closure (ann r) then _ else _) = _
    rw [if_pos (mem_image_of_mem pt hz)]
    rfl
  have hmann : ∀ z ∈ ann r, m (pt z) = G (k z) := fun z hz => by
    rw [hmpt z (subset_closure hz), hkbk z hz]
  have hccl : IsCompact (closure (ann r)) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => ?_) isClosed_closedBall)
    exact mem_closedBall_zero_iff.2 hz.2.le
  have hptcl : closure (pt '' ann r) ⊆ pt '' closure (ann r) :=
    closure_minimal (image_mono subset_closure) (hccl.image continuous_pt).isClosed
  have hmcont : ContinuousOn m (pt '' closure (ann r)) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 ?_
    refine (hGcont.comp hkbc hkbB).congr fun z hz => ?_
    exact hmpt z hz
  have hringne : (ann r).Nonempty := by
    refine ⟨(((r + 1) / 2 : ℝ) : ℂ), ?_⟩
    have : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  have hmim : m '' (pt '' ann r) = G '' C := by
    rw [image_image, hC, image_image]
    exact image_congr hmann
  refine ⟨m, ⟨⟨?_, ?_, ?_, hmcont.mono ((image_mono subset_closure)), ?_⟩, hmcont.mono hptcl⟩,
    hmann, ?_⟩
  · exact ⟨pt_isOpenMap _ hann, (hringne.image pt), (isPreconnected_ring hr0.le).image _
      continuous_pt.continuousOn⟩
  · rw [hxreg]
    exact ⟨hGopen C hCo hCb, (hringne.image k).image G, hGCpre⟩
  · rw [hxreg, ← hmim]
    refine InjOn.bijOn_image ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hmann a ha, hmann b hb] at h
    exact congrArg pt (hring.inj ha hb (hGi (hring.maps ha).1 (hring.maps hb).1 h))
  · intro z hz _
    have hz' : z ∈ ann r := by
      obtain ⟨a, ha, h⟩ := hz
      exact OnePoint.coe_injective h ▸ ha
    have heq : localCoord m =ᶠ[𝓝 z] fval f ∘ k := by
      filter_upwards [hann.mem_nhds hz'] with w hw
      show value (m (pt w)) = fval f (k w)
      rw [hmann w hw]
      rfl
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    exact (hfd.differentiableAt (isOpen_ball.mem_nhds (hring.maps hz').1)).comp z
      (hkd.differentiableAt (hann.mem_nhds hz'))
  · intro z hz
    exact if_neg fun h => hz (by
      obtain ⟨a, ha, rfl⟩ := h
      exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt ha))

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem pole_mem_cut {x : AnnularCut} (h : x.outer.good) : pole ∈ cut ga gb x :=
  Or.inl (h.1 ▸ finish_mem_trace x.outer.paths.1)

/-- The chart of the outer domain, read on the closed disc. -/
theorem chart_data {x : AnnularCut} (h : x.outer.good) :
    ∃ f : Maps, DiskGood ga gb x f ∧ ∀ w : Ball, f w = x.outer.diskChart (pt (w : ℂ)) :=
  GAMarked.exists_chart ga gb x x.outer.diskChart (pole_mem_cut h) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1

/-- The points of the ring which approach the tip. -/
noncomputable def tipSeq (s d : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((d : ℂ) * Complex.I + ((s / (n + 2) : ℝ) : ℂ) - (s : ℂ))

theorem measurable_tipSeq (n : ℕ) : Measurable fun q : ℝ × ℝ => tipSeq q.1 q.2 n := by
  have h : Continuous fun q : ℝ × ℝ => tipSeq q.1 q.2 n := by
    unfold tipSeq
    fun_prop
  exact h.measurable

theorem tipSeq_mem {s d : ℝ} (hs : 0 < s) (n : ℕ) : tipSeq s d n ∈ ann (Real.exp (-s)) := by
  have hn : ‖tipSeq s d n‖ = Real.exp (s / (n + 2) - s) := by
    rw [tipSeq, Complex.norm_exp]
    congr 1
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add,
      Complex.ofReal_re, Complex.ofReal_re]
  have h1 : 0 < s / (n + 2) := div_pos hs (by positivity)
  have h2 : s / (n + 2) < s := div_lt_self hs (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  refine ⟨?_, ?_⟩
  · rw [hn]
    exact Real.exp_lt_exp.2 (by linarith)
  · rw [hn]
    exact Real.exp_lt_one_iff.2 (by linarith)

theorem tipSeq_tendsto (s d : ℝ) :
    Tendsto (tipSeq s d) atTop (𝓝 (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) := by
  have h0 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => (((s / (n + 2) : ℝ)) : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h0
  have h2 := (((tendsto_const_nhds (x := (d : ℂ) * Complex.I)).add h1).sub
    (tendsto_const_nhds (x := (s : ℂ)))).cexp
  rw [add_zero] at h2
  exact h2

/-- A map continuous on the closed ring is read at the tip along the sequence. -/
theorem tip_limit {s d : ℝ} (hs : 0 < s) {m : SphereMap}
    (hm : ContinuousOn m (closure (pt '' ann (Real.exp (-s))))) :
    Tendsto (fun n => m (pt (tipSeq s d n))) atTop
      (𝓝 (m (pt (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))))) := by
  have h1 : Tendsto (fun n => pt (tipSeq s d n)) atTop
      (𝓝[pt '' ann (Real.exp (-s))] pt (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_pt.tendsto _).comp (tipSeq_tendsto s d),
      Eventually.of_forall fun n => mem_image_of_mem pt (tipSeq_mem hs n)⟩
  have h2 : pt (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ))) ∈ closure (pt '' ann (Real.exp (-s))) :=
    mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 h1).1 (tendsto_nhdsWithin_iff.1 h1).2
  exact ((hm _ h2).mono subset_closure).tendsto.comp h1

theorem ring_forward (x : AnnularCut) (hm : x.marked) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Gr ∧
      (∀ z ∈ ann (Real.exp (-x.modulus)), x.map (pt z) = f (clamp (kfun κ x.modulus z))) ∧
      UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus))) ∧
      Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
        (𝓝 x.stub.finish) ∧
      x.stub.start = pt 0 ∧ Disjoint x.stub.trace (cut ga gb x) := by
  obtain ⟨hgood, hfill, hfc, hs, hext, htip, -, ⟨e, he, hstub, -⟩, hfit⟩ := hm
  have hst : x.stub.start = pt 0 := by
    rw [hstub]
    exact prefix_start e he _
  have h0fill : pt 0 ∈ x.fill := fun h => by
    have h0 : pt 0 ∈ x.stub.trace := hst ▸ start_mem_trace _
    exact (connectedComponentIn_subset _ _ h) h0
  obtain ⟨f, κ, hG, -, hval, huc⟩ := GAMarked.exists_code ga gb gc gs x x.outer.diskChart x.map
    (pole_mem_cut hgood) hgood.2.2.1 hgood.2.2.2.1 hgood.2.2.2.2.1 hgood.2.2.2.2.2.1 hs h0fill
    hfill hfc hext hfit.1 hfit.2.2
  refine ⟨f, κ, hG, hval, huc, ?_, hst, ?_⟩
  · have := tip_limit hs (d := x.driver) (m := x.map) hext.2
    have h2 : x.map (pt (Complex.exp ((x.driver : ℂ) * Complex.I - (x.modulus : ℂ)))) =
        x.stub.finish := htip
    rw [h2] at this
    exact this.congr fun n => hval _ (tipSeq_mem hs n)
  · refine disjoint_left.2 fun q hq hqc => ?_
    have h1 : q ∈ x.fill := fun h => (connectedComponentIn_subset _ _ h) hq
    exact (connectedComponentIn_subset _ _ (hfill h1)) hqc

/-! ### The ring map chosen by `AnnularCut.map` is the one of the code -/

/-- The property which `AnnularCut.map` asks for. -/
noncomputable def mapProp (x : AnnularCut) (f : SphereMap) : Prop :=
  Extended f (pt '' AnnularCut.ring x.modulus) x.region ∧
    Tendsto (fun w : ℂ => localCoord (InverseOn x.outer.diskChart disc)
        (value (f (pt (Complex.exp (w - (x.modulus : ℂ)))))))
      (𝓝[x.openStrip] (x.modulus : ℂ)) (𝓝 1) ∧
    ∀ z ∉ closure (pt '' AnnularCut.ring x.modulus), f z = pole

theorem map_eq_epsilon (x : AnnularCut) : x.map = Classical.epsilon (mapProp x) := rfl

theorem inverse_disc {D : SphereMap} {U : Region} (hD : Extended D disc U) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : InverseOn D disc (D (pt w)) = pt w := by
  have hmem : pt w ∈ disc := by
    unfold disc
    exact mem_image_of_mem pt hw
  have h : ∃ y, y ∈ disc ∧ D y = D (pt w) := ⟨pt w, hmem, rfl⟩
  have := Classical.epsilon_spec h
  exact hD.1.2.2.1.injOn this.1 hmem this.2

theorem strip_to_ring {s y : ℝ} (hs : 0 < s) :
    Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ)))
      (𝓝[strip s] ((s : ℂ) + y * Complex.I))
      (𝓝[ann (Real.exp (-s))] Complex.exp (y * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin fun w hw => ?_⟩
  · have h : Continuous fun w : ℂ => Complex.exp (w - (s : ℂ)) := by fun_prop
    have h2 := h.tendsto ((s : ℂ) + y * Complex.I)
    rw [add_sub_cancel_left] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [hn]
      exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [hn]
      exact Real.exp_lt_one_iff.2 (by linarith [hw.2])

theorem ring_to_strip {s : ℝ} (hs : 0 < s) :
    Tendsto (fun z : ℂ => (s : ℂ) + Complex.log z) (𝓝[ann (Real.exp (-s))] 1)
      (𝓝[strip s] (s : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin fun z hz => ?_⟩
  · have h : ContinuousAt (fun z : ℂ => (s : ℂ) + Complex.log z) 1 :=
      continuousAt_const.add (continuousAt_clog Complex.one_mem_slitPlane)
    have h2 := h.tendsto
    rw [Complex.log_one, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz.1
    have h1 : -s < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt h0).2 hz.1
    have h2 : Real.log ‖z‖ < 0 := Real.log_neg h0 hz.2
    have h3 : ((s : ℂ) + Complex.log z).re = s + Real.log ‖z‖ := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.log_re]
    show ((s : ℂ) + Complex.log z).re ∈ Ioo 0 s
    rw [h3]
    exact ⟨by linarith, by linarith⟩

theorem ring_marked_pre (x : AnnularCut) (f : Maps) (κ : Code) (hG : (x, f, κ) ∈ Gr)
    (hgood : x.outer.good) (hst : x.stub.start = pt 0) (hdisj : Disjoint x.stub.trace (cut ga gb x))
    (huc : UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus))))
    (htip : Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
      (𝓝 x.stub.finish)) :
    x.fill ⊆ x.outer.region ∧ IsCompact x.fill ∧ 0 < x.modulus ∧
      Extended x.map (pt '' AnnularCut.ring x.modulus) x.region ∧
      x.logPoint (x.driver * Complex.I) = x.stub.finish ∧ x.fits ∧
      (∀ z ∈ ann (Real.exp (-x.modulus)), x.map (pt z) = f (clamp (kfun κ x.modulus z))) := by
  obtain ⟨hfill, hfc, ⟨m, hB⟩, hxreg⟩ := ring_reverse x f κ hG hgood.1 hgood.2.1 hst hdisj huc
  obtain ⟨hp, hdk, han⟩ := hG
  change pole ∈ cut ga gb x at hp
  change DiskGood ga gb x f at hdk
  change AnnGood gc gs x f κ at han
  have hs : 0 < x.modulus := han.pos
  set s : ℝ := x.modulus with hsx
  set r : ℝ := Real.exp (-s) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set k : ℂ → ℂ := kfun κ s with hk
  set D := x.outer.diskChart with hD
  have hDe : Extended D disc (region ga gb x) := hgood.2.2.2.1
  have hfD : ∀ w : Ball, f w = D (pt (w : ℂ)) := by
    obtain ⟨g, hg, hgD⟩ := chart_data hgood
    rw [diskGood_unique hp hdk hg]
    exact hgD
  have hGD : ∀ w ∈ ball (0 : ℂ) 1, f (clamp w) = D (pt w) := fun w hw => by
    rw [hfD, clamp_of_mem (ball_subset_closedBall hw)]
  have hGpt : ∀ w ∈ ball (0 : ℂ) 1, f (clamp w) = pt (fval f w) := fun w hw =>
    (pt_fval hp hdk hw).symm
  have hfd := differentiableOn_fval hp hdk
  have hfi := injOn_fval hp hdk
  have hGi : InjOn (fun w => f (clamp w)) (ball 0 1) := by
    intro a ha b hb h
    simp only [hGpt a ha, hGpt b hb] at h
    exact hfi ha hb (OnePoint.coe_injective h)
  obtain ⟨ρ, hρ, hKρ, hring⟩ := ringGood han
  change RingGood (K gc x f) r k at hring
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K gc x f, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have hspec := image_spec (isCompact_K gc x f).isClosed hρ'1 hρ'0 hKρ' hr1 hring
  set C : Set ℂ := k '' ann r with hC
  have hCb : C ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hring.maps hz).1
  have hCo : IsOpen C := isOpen_image_of_injOn (isOpen_ann _) hring.holo hring.inj (isOpen_ann _) Subset.rfl
  -- the hole of the ring map
  set H : Set ℂ := closedBall 0 ρ' \ C with hH
  have hHC : ball (0 : ℂ) 1 \ H = C := by
    refine Subset.antisymm (fun w hw => ?_) fun w hw => ⟨hCb hw, fun h => h.2 hw⟩
    by_contra hwC
    refine hw.2 ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun h => ?_), hwC⟩
    exact hwC (hspec.2 ⟨h, mem_ball_zero_iff.1 hw.1⟩)
  have hHc : IsCompact H := (isCompact_closedBall _ _).diff hCo
  have h0K : (0 : ℂ) ∈ K gc x f := by
    refine ⟨mem_closedBall_self zero_le_one, ?_⟩
    rw [hdk.zero]
    exact hst ▸ start_mem_trace _
  have hHne : H.Nonempty := by
    refine ⟨0, mem_closedBall_self hρ'0, fun h => ?_⟩
    obtain ⟨z, hz, h0⟩ := h
    exact (hring.maps hz).2 (h0 ▸ h0K)
  have hHb : H ⊆ ball 0 1 := sdiff_subset.trans (closedBall_subset_ball hρ'1)
  have hHρ : ∀ p ∈ H, ‖p‖ ≤ ρ' := fun p hp => mem_closedBall_zero_iff.1 hp.1
  have hmk : ∀ z ∈ ann r, m (pt z) = D (pt (k z)) := fun z hz => by
    rw [hB.val z hz, hGD _ (hring.maps hz).1]
  have hinv : ∀ z ∈ ann r, localCoord (InverseOn D disc) (value (m (pt z))) = k z := by
    intro z hz
    have hkz := (hring.maps hz).1
    have h1 : pt (value (m (pt z))) = D (pt (k z)) := by
      rw [hB.val z hz, hGpt _ hkz]
      show pt (fval f (k z)) = D (pt (k z))
      rw [← hGpt _ hkz, hGD _ hkz]
    show value (InverseOn D disc (pt (value (m (pt z))))) = k z
    rw [h1, inverse_disc hDe hkz]
    rfl
  have hPm : mapProp x m := by
    refine ⟨hB.ext, ?_, hB.out⟩
    have h1 := strip_to_ring (y := 0) hs
    rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero] at h1
    refine (hring.base.comp h1).congr' ?_
    refine mem_of_superset self_mem_nhdsWithin fun w hw => ?_
    have hz : Complex.exp (w - (s : ℂ)) ∈ ann r := by
      have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      have hw' : w.re ∈ Ioo 0 s := hw
      exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith [hw'.1]),
        by rw [hn]; exact Real.exp_lt_one_iff.2 (by linarith [hw'.2])⟩
    exact (hinv _ hz).symm
  have hmap : m = x.map := by
    have hP' : mapProp x x.map := by
      rw [map_eq_epsilon]
      exact Classical.epsilon_spec ⟨m, hPm⟩
    set m' := x.map with hm'
    obtain ⟨⟨hext', hcl'⟩, hbase', hout'⟩ := hP'
    change IsUniformization m' (pt '' ann r) x.region at hext'
    change ContinuousOn m' (closure (pt '' ann r)) at hcl'
    obtain ⟨-, -, hbij', -, hdiff'⟩ := hext'
    set k' : ℂ → ℂ := fun z => Function.invFunOn (fval f) (ball 0 1) (value (m' (pt z))) with hk'
    have hk'spec : ∀ z ∈ ann r, k' z ∈ C ∧ f (clamp (k' z)) = m' (pt z) ∧
        value (m' (pt z)) ∈ fval f '' ball 0 1 := by
      intro z hz
      have h1 : m' (pt z) ∈ x.region := hbij'.mapsTo (mem_image_of_mem pt hz)
      rw [hxreg] at h1
      obtain ⟨w, hw, hwm⟩ := h1
      have hwb := hCb hw
      have hv : value (m' (pt z)) = fval f w := by
        rw [← hwm]
        rfl
      have h2 : k' z = w := by
        show Function.invFunOn (fval f) (ball 0 1) (value (m' (pt z))) = w
        rw [hv]
        exact hfi.leftInvOn_invFunOn hwb
      rw [h2]
      exact ⟨hw, hwm, w, hwb, hv.symm⟩
    have hk'C : ∀ z ∈ ann r, k' z ∈ C := fun z hz => (hk'spec z hz).1
    have hk'holo : DifferentiableOn ℂ k' (ann r) := by
      have h1 : DifferentiableOn ℂ (localCoord m') (ann r) := by
        intro z hz
        refine (hdiff' z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
        rw [← (hk'spec z hz).2.1, hGpt _ (hCb (hk'C z hz))]
        exact OnePoint.coe_ne_infty _
      exact (differentiableOn_invFunOn isOpen_ball hfd hfi).comp h1 fun z hz => (hk'spec z hz).2.2
    have hk'inj : InjOn k' (ann r) := by
      intro a ha b hb h
      have h1 : m' (pt a) = m' (pt b) := by
        rw [← (hk'spec a ha).2.1, ← (hk'spec b hb).2.1, h]
      exact OnePoint.coe_injective
        (hbij'.injOn (mem_image_of_mem pt ha) (mem_image_of_mem pt hb) h1)
    have hk'im : k' '' ann r = C := by
      refine Subset.antisymm (image_subset_iff.2 hk'C) fun w hw => ?_
      have h1 : f (clamp w) ∈ x.region := by
        rw [hxreg]
        exact mem_image_of_mem (fun w => f (clamp w)) hw
      obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := hbij'.surjOn h1
      exact ⟨z, hz, hGi (hCb (hk'C z hz)) (hCb hw) ((hk'spec z hz).2.1.trans h2)⟩
    have hk'base : Tendsto k' (𝓝[ann r] 1) (𝓝 1) := by
      refine (hbase'.comp (ring_to_strip hs)).congr' (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hr0.trans hz.1)
      have h1 : Complex.exp ((s : ℂ) + Complex.log z - (s : ℂ)) = z := by
        rw [add_sub_cancel_left, Complex.exp_log hz0]
      show localCoord (InverseOn D disc)
        (value (m' (pt (Complex.exp ((s : ℂ) + Complex.log z - (s : ℂ)))))) = k' z
      rw [h1]
      have hkz := hCb (hk'C z hz)
      have h2 : pt (value (m' (pt z))) = D (pt (k' z)) := by
        rw [← (hk'spec z hz).2.1, hGpt _ hkz]
        show pt (fval f (k' z)) = D (pt (k' z))
        rw [← hGpt _ hkz, hGD _ hkz]
      show value (InverseOn D disc (pt (value (m' (pt z))))) = k' z
      rw [h2, inverse_disc hDe hkz]
      rfl
    have hgoodk : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ann r) → InjOn g (ann r) → g '' ann r = C →
        Tendsto g (𝓝[ann r] 1) (𝓝 1) → GAUniq.RingGood H r g := by
      intro g hgh hgi hgim hgb
      have him : g '' ann r = ball 0 1 \ H := hgim.trans hHC.symm
      obtain ⟨ho, hi⟩ := GAMarked.edges hr0 hr1 hHc hHne hHb hgh hgi him hgb
      exact ⟨hgh, hgi, fun z hz => him ▸ mem_image_of_mem g hz, ho, hi, hgb⟩
    have heq : EqOn k' k (ann r) :=
      GAUniq.RingGood.unique hHc.isClosed hρ'1 hHρ hr0 hr1 (hgoodk k' hk'holo hk'inj hk'im hk'base)
        (hgoodk k hring.holo hring.inj rfl hring.base) hring.only
    have h1 : EqOn m m' (pt '' ann r) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hB.val z hz, ← (hk'spec z hz).2.1, heq hz]
    have h2 : EqOn m m' (closure (pt '' ann r)) :=
      h1.of_subset_closure hB.ext.2 hcl' subset_closure Subset.rfl
    funext q
    by_cases hq : q ∈ closure (pt '' ann r)
    · exact h2 hq
    · rw [hB.out q hq]
      exact (hout' q hq).symm
  have hval : ∀ z ∈ ann r, x.map (pt z) = f (clamp (k z)) := fun z hz => by
    rw [← hmap]
    exact hB.val z hz
  have hP : mapProp x x.map := hmap ▸ hPm
  refine ⟨hfill, hfc, hs, hP.1, ?_, ⟨hP.2.1, hP.2.2, fun y hy => ?_⟩, hval⟩
  · show x.map (pt (Complex.exp ((x.driver : ℂ) * Complex.I - (s : ℂ)))) = x.stub.finish
    have h1 := tip_limit hs (d := x.driver) (m := x.map) hP.1.2
    exact tendsto_nhds_unique h1 (htip.congr fun n => (hval _ (tipSeq_mem hs n)).symm)
  · set c : ℂ := Complex.exp ((y : ℂ) * Complex.I) with hc
    have hcn : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I y
    have hc1 : c ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      have h2 : y = n * (2 * π) := by
        have := congrArg Complex.im hn
        simpa using this
      have h3 : (0 : ℝ) < n * (2 * π) := h2 ▸ hy.1
      have h4 : (n : ℝ) * (2 * π) < 1 * (2 * π) := by
        rw [one_mul, ← h2]
        exact hy.2
      have h5 : (0 : ℝ) < n := pos_of_mul_pos_left h3 (by positivity)
      have h6 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h4 (by positivity)
      have h7 : 0 < n := by exact_mod_cast h5
      have h8 : n < 1 := by exact_mod_cast h6
      omega
    have hccl : c ∈ closure (ann r) := by
      have h1 := strip_to_ring (y := y) hs
      have : (𝓝[strip s] ((s : ℂ) + y * Complex.I)).NeBot := by
        have h2 : (s : ℂ) + y * Complex.I ∈ closure (strip s) := by
          have h3 : strip s = Ioo 0 s ×ℂ univ := by
            ext w
            simp [Lib.N79_1Edge.strip, Complex.mem_reProdIm]
          rw [h3, Complex.closure_reProdIm, closure_Ioo hs.ne, closure_univ,
            Complex.mem_reProdIm]
          simp [hs.le]
        exact mem_closure_iff_nhdsWithin_neBot.1 h2
      exact mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 h1).1 (tendsto_nhdsWithin_iff.1 h1).2
    have : (𝓝[ann r] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hccl
    obtain ⟨u, hu⟩ : ∃ u, Tendsto k (𝓝[ann r] c) (𝓝 u) := by
      have h1 : Cauchy (𝓝[ann r] c) := cauchy_nhds.mono nhdsWithin_le_nhds
      exact CompleteSpace.complete (h1.map_of_le huc inf_le_right)
    have hun : ‖u‖ = 1 := by
      refine le_antisymm ?_ (not_lt.1 fun h => ?_)
      · refine le_of_tendsto hu.norm (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
        exact (mem_ball_zero_iff.1 (hring.maps hz).1).le
      · obtain ⟨δ, hδ, ho⟩ := hring.outer ((1 - ‖u‖) / 2) (by linarith)
        have h1 : ∀ᶠ z in 𝓝[ann r] c, z ∈ ann r ∧ 1 - δ < ‖z‖ :=
          Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
            ((isOpen_lt continuous_const continuous_norm).mem_nhds (show 1 - δ < ‖c‖ by rw [hcn]; linarith)))
        have h2 : 1 - (1 - ‖u‖) / 2 ≤ ‖u‖ :=
          ge_of_tendsto hu.norm (h1.mono fun z hz => (ho z hz.1 hz.2).le)
        linarith
    have hu1 : u ≠ 1 := fun h => hring.only c hcn hc1 (h ▸ hu)
    have huexp : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
      have := Complex.norm_mul_exp_arg_mul_I u
      rwa [hun, Complex.ofReal_one, one_mul] at this
    have harg : u.arg ≠ 0 := fun h => by
      rw [h, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at huexp
      exact hu1 huexp.symm
    have hlim : Tendsto x.diskLog (𝓝[x.openStrip] ((x.modulus : ℂ) + y * Complex.I)) (𝓝 u) := by
      refine (hu.comp (strip_to_ring (y := y) hs)).congr'
        (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
      have hw' : w.re ∈ Ioo 0 s := hw
      have hz : Complex.exp (w - (s : ℂ)) ∈ ann r := by
        have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
          rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
        exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith [hw'.1]),
          by rw [hn]; exact Real.exp_lt_one_iff.2 (by linarith [hw'.2])⟩
      show k (Complex.exp (w - (s : ℂ))) =
        localCoord (InverseOn D disc) (value (x.map (pt (Complex.exp (w - (s : ℂ))))))
      rw [← hmap]
      exact (hinv _ hz).symm
    have hπ := Real.pi_pos
    have h2π : fullTurn = 2 * π := rfl
    have hlo := Complex.neg_pi_lt_arg u
    have hhi := Complex.arg_le_pi u
    rcases lt_or_gt_of_ne harg with h | h
    · refine ⟨u.arg + 2 * π, ⟨by linarith, by rw [h2π]; linarith⟩, ?_⟩
      have h1 : cis (u.arg + 2 * π) = u := by
        unfold cis
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, huexp]
        push_cast
        rw [Complex.exp_two_pi_mul_I, mul_one]
      rw [h1]
      exact hlim
    · refine ⟨u.arg, ⟨h, by rw [h2π]; linarith⟩, ?_⟩
      have h1 : cis u.arg = u := huexp
      rw [h1]
      exact hlim

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### Dense sequences -/

theorem of_denseSeq {X : Type*} [TopologicalSpace X] [SeparableSpace X] [Nonempty X] {U T : Set X}
    (hU : IsOpen U) (hT : IsClosed T) (h : ∀ n, denseSeq X n ∈ U → denseSeq X n ∈ T) : U ⊆ T := by
  refine ((denseRange_denseSeq X).open_subset_closure_inter hU).trans (closure_minimal ?_ hT)
  rintro x ⟨hx, n, rfl⟩
  exact h n hx

/-! ### The strip in coordinates -/

instance : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace

instance : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩

abbrev Dom2 := Ioo (0 : ℝ) 1 × ℝ
abbrev PhiC := C(Dom2, ℂ)

noncomputable def wOf (s : ℝ) (p : Dom2) : ℂ := (((p.1 : ℝ) * s : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I

noncomputable def qOf (s : ℝ) (w : ℂ) : Dom2 := (proj (w.re / s), w.im)

theorem wOf_re (s : ℝ) (p : Dom2) : (wOf s p).re = (p.1 : ℝ) * s := by
  simp [wOf]

theorem wOf_im (s : ℝ) (p : Dom2) : (wOf s p).im = p.2 := by
  simp [wOf]

theorem continuous_wOf (s : ℝ) : Continuous (wOf s) := by
  unfold wOf
  fun_prop

theorem wOf_mem {s : ℝ} (hs : 0 < s) (p : Dom2) : wOf s p ∈ strip s := by
  show (wOf s p).re ∈ Ioo 0 s
  rw [wOf_re]
  exact ⟨mul_pos p.1.2.1 hs, mul_lt_of_lt_one_left hs p.1.2.2⟩

theorem div_mem {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ strip s) : w.re / s ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hw.1 hs, (div_lt_one hs).2 hw.2⟩

theorem wOf_qOf {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ strip s) : wOf s (qOf s w) = w := by
  have h : ((qOf s w).1 : ℝ) = w.re / s := proj_of_mem (div_mem hs hw)
  apply Complex.ext
  · rw [wOf_re, h, div_mul_cancel₀ _ hs.ne']
  · rw [wOf_im]
    rfl

theorem qOf_wOf {s : ℝ} (hs : 0 < s) (p : Dom2) : qOf s (wOf s p) = p := by
  refine Prod.ext (Subtype.ext ?_) (wOf_im s p)
  have h : (wOf s p).re / s = (p.1 : ℝ) := by rw [wOf_re, mul_div_cancel_right₀ _ hs.ne']
  show (proj ((wOf s p).re / s) : ℝ) = p.1
  rw [h, proj_of_mem p.1.2]

theorem continuousOn_qOf {s : ℝ} (hs : 0 < s) : ContinuousOn (qOf s) (strip s) := by
  refine ContinuousOn.prodMk ?_ Complex.continuous_im.continuousOn
  rw [continuousOn_iff_continuous_restrict]
  have h : (strip s).domRestrict (fun w => proj (w.re / s)) =
      fun w : strip s => (⟨(w : ℂ).re / s, div_mem hs w.2⟩ : Ioo (0 : ℝ) 1) := by
    funext w
    exact Subtype.ext (proj_of_mem (div_mem hs w.2))
  rw [h]
  exact ((Complex.continuous_re.comp continuous_subtype_val).div_const s).subtype_mk _

theorem isOpen_strip (s : ℝ) : IsOpen (strip s) := isOpen_Ioo.preimage Complex.continuous_re

theorem neBot_strip {s : ℝ} (hs : 0 < s) {c : ℂ} (hc : c.re ∈ Icc 0 s) : (𝓝[strip s] c).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h : strip s = Ioo 0 s ×ℂ univ := by
    ext w
    simp [Lib.N79_1Edge.strip, Complex.mem_reProdIm]
  rw [h, Complex.closure_reProdIm, closure_Ioo hs.ne, closure_univ, Complex.mem_reProdIm]
  exact ⟨hc, mem_univ _⟩

/-! ### Limits along the strip as Borel conditions -/

noncomputable def Near (s : ℝ) (Φ : PhiC) (c g : ℂ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i : ℕ, ‖wOf s (denseSeq Dom2 i) - c‖ < 1 / (n + 1) →
    ‖Φ (denseSeq Dom2 i) - g‖ ≤ 1 / (m + 1)

theorem near_iff {s : ℝ} (hs : 0 < s) {Φ : ℂ → ℂ} {Φc : PhiC} (h : ∀ p, Φc p = Φ (wOf s p))
    (c g : ℂ) : Tendsto Φ (𝓝[strip s] c) (𝓝 g) ↔ Near s Φc c g := by
  constructor
  · intro ht m
    obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht (1 / (m + 1)) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n, fun i hi => ?_⟩
    have := hd (wOf_mem hs (denseSeq Dom2 i)) (by rw [dist_eq_norm]; exact hi.trans hn)
    rw [h, ← dist_eq_norm]
    exact this.le
  · intro hN
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := hN m
    refine ⟨1 / (n + 1), by positivity, fun {w} hw hd => ?_⟩
    have hsub : {p : Dom2 | ‖wOf s p - c‖ < 1 / (n + 1)} ⊆ {p : Dom2 | ‖Φc p - g‖ ≤ 1 / (m + 1)} :=
      of_denseSeq (isOpen_lt ((continuous_wOf s).sub continuous_const).norm continuous_const)
        (isClosed_le (Φc.continuous.sub continuous_const).norm continuous_const) hn
    have h1 : qOf s w ∈ {p : Dom2 | ‖wOf s p - c‖ < 1 / (n + 1)} := by
      show ‖wOf s (qOf s w) - c‖ < 1 / (n + 1)
      rw [wOf_qOf hs hw, ← dist_eq_norm]
      exact hd
    have h2 : ‖Φc (qOf s w) - g‖ ≤ 1 / (m + 1) := hsub h1
    rw [h, wOf_qOf hs hw, ← dist_eq_norm] at h2
    exact h2.trans_lt hm

noncomputable def segd (a b : ℝ) (w : ℂ) : ℝ := ‖w - ((max a (min w.im b) : ℝ) : ℂ) * Complex.I‖

theorem continuous_segd (a b : ℝ) : Continuous (segd a b) := by
  unfold segd
  fun_prop

theorem segd_on {a b y : ℝ} (hy : y ∈ Icc a b) : segd a b ((y : ℂ) * Complex.I) = 0 := by
  have h : ((y : ℂ) * Complex.I).im = y := by simp
  rw [segd, h, min_eq_left hy.2, max_eq_right hy.1, sub_self, norm_zero]

noncomputable def SegU (s a b : ℝ) (Φ : PhiC) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i j : ℕ, segd a b (wOf s (denseSeq Dom2 i)) < 1 / (n + 1) →
    segd a b (wOf s (denseSeq Dom2 j)) < 1 / (n + 1) →
    ‖wOf s (denseSeq Dom2 i) - wOf s (denseSeq Dom2 j)‖ < 1 / (n + 1) →
    ‖Φ (denseSeq Dom2 i) - Φ (denseSeq Dom2 j)‖ ≤ 1 / (m + 1)

noncomputable def SegV (s a b : ℝ) (Φ : PhiC) (dT : Sph → ℝ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i : ℕ, segd a b (wOf s (denseSeq Dom2 i)) < 1 / (n + 1) →
    dT (pt (Φ (denseSeq Dom2 i))) ≤ 1 / (m + 1)

theorem seg_iff {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) {Φ : ℂ → ℂ} {Φc : PhiC}
    (h : ∀ p, Φc p = Φ (wOf s p)) (hΦ : ContinuousOn Φ (strip s)) {dT : Sph → ℝ} (hdc : Continuous dT)
    {Tr : Set Sph} (h0 : ∀ q, dT q = 0 ↔ q ∈ Tr) (hle : ∀ q, ∀ q' ∈ Tr, dT q ≤ dist q q')
    (hnn : ∀ q, 0 ≤ dT q) :
    (∀ y ∈ Icc a b, ∃ z, pt z ∈ Tr ∧ Tendsto Φ (𝓝[strip s] (y * Complex.I)) (𝓝 z)) ↔
      SegU s a b Φc ∧ SegV s a b Φc dT := by
  have hΦq : ∀ w ∈ strip s, Φc (qOf s w) = Φ w := fun w hw => by rw [h, wOf_qOf hs hw]
  constructor
  · intro H
    have key : ∀ m : ℕ, ∃ n : ℕ, ∀ w ∈ strip s, segd a b w < 1 / (n + 1) →
        dT (pt (Φ w)) ≤ 1 / (m + 1) ∧ ∀ w' ∈ strip s, ‖w - w'‖ < 1 / (n + 1) →
          ‖Φ w - Φ w'‖ ≤ 1 / (m + 1) := by
      intro m
      set ε : ℝ := 1 / (m + 1) with hε
      have hε0 : 0 < ε := by positivity
      have hloc : ∀ y ∈ Icc a b, ∃ δ > 0, ∃ z, pt z ∈ Tr ∧ ∀ w ∈ strip s,
          ‖w - (y : ℂ) * Complex.I‖ < δ → ‖Φ w - z‖ < ε / 2 ∧ dist (pt (Φ w)) (pt z) < ε := by
        intro y hy
        obtain ⟨z, hz, ht⟩ := H y hy
        have h1 : ∀ᶠ w in 𝓝[strip s] ((y : ℂ) * Complex.I), dist (Φ w) z < ε / 2 :=
          Metric.tendsto_nhds.1 ht _ (half_pos hε0)
        have h2 : ∀ᶠ w in 𝓝[strip s] ((y : ℂ) * Complex.I), dist (pt (Φ w)) (pt z) < ε :=
          Metric.tendsto_nhds.1 ((continuous_pt.tendsto z).comp ht) _ hε0
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
        refine ⟨δ, hδ, z, hz, fun w hw hd => ?_⟩
        have := hsub ⟨mem_ball_iff_norm.2 hd, hw⟩
        exact ⟨by rw [← dist_eq_norm]; exact this.1, this.2⟩
      choose! δ hδ z hz hd using hloc
      obtain ⟨t, ht, hcov⟩ := isCompact_Icc.elim_nhds_subcover (fun y => ball y (δ y / 4))
        fun y hy => ball_mem_nhds y (by have := hδ y hy; linarith)
      have htne : t.Nonempty := by
        have := hcov (left_mem_Icc.2 hab)
        obtain ⟨y, hy⟩ := mem_iUnion.1 this
        obtain ⟨hyt, -⟩ := mem_iUnion.1 hy
        exact ⟨y, hyt⟩
      set δ0 := t.inf' htne (fun y => δ y / 4) with hδ0
      have hδ0pos : 0 < δ0 := (Finset.lt_inf'_iff htne).2 fun y hy => by
        have := hδ y (ht y hy)
        linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ0pos
      refine ⟨n, fun w hw hseg => ?_⟩
      set y0 := max a (min w.im b) with hy0
      have hy0m : y0 ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
      obtain ⟨y, hy⟩ := mem_iUnion.1 (hcov hy0m)
      obtain ⟨hyt, hyb⟩ := mem_iUnion.1 hy
      have hym := ht y hyt
      have hδy := hδ y hym
      have hδle : δ0 ≤ δ y / 4 := Finset.inf'_le _ hyt
      have hw1 : ‖w - (y : ℂ) * Complex.I‖ < δ y / 2 := by
        have h1 : ‖w - (y0 : ℂ) * Complex.I‖ < δ0 := hseg.trans hn
        have h2 : ‖(y0 : ℂ) * Complex.I - (y : ℂ) * Complex.I‖ < δ y / 4 := by
          rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, ← Real.dist_eq]
          exact hyb
        have h3 := norm_sub_le_norm_sub_add_norm_sub w ((y0 : ℂ) * Complex.I) ((y : ℂ) * Complex.I)
        linarith
      have h1 := hd y hym w hw (by linarith)
      refine ⟨(hle _ _ (hz y hym)).trans h1.2.le, fun w' hw' hww => ?_⟩
      have h2 : ‖w' - (y : ℂ) * Complex.I‖ < δ y := by
        have h3 := norm_sub_le_norm_sub_add_norm_sub w' w ((y : ℂ) * Complex.I)
        rw [norm_sub_rev w' w] at h3
        have h4 := hww.trans hn
        linarith
      have h3 := (hd y hym w' hw' h2).1
      have h4 := norm_sub_le_norm_sub_add_norm_sub (Φ w) (z y) (Φ w')
      rw [norm_sub_rev (z y)] at h4
      linarith [h1.1]
    constructor
    · intro m
      obtain ⟨n, hn⟩ := key m
      refine ⟨n, fun i j hi _ hij => ?_⟩
      rw [h, h]
      exact (hn _ (wOf_mem hs _) hi).2 _ (wOf_mem hs _) hij
    · intro m
      obtain ⟨n, hn⟩ := key m
      refine ⟨n, fun i hi => ?_⟩
      rw [h]
      exact (hn _ (wOf_mem hs _) hi).1
  · rintro ⟨HU, HV⟩ y hy
    set c : ℂ := (y : ℂ) * Complex.I with hc
    have : (𝓝[strip s] c).NeBot := neBot_strip hs (by simp [hc, hs.le])
    have hseg : ∀ n : ℕ, ∀ᶠ w in 𝓝[strip s] c, w ∈ strip s ∧ segd a b w < 1 / (n + 1) ∧
        ‖w - c‖ < 1 / (n + 1) / 2 := by
      intro n
      have h1 : ∀ᶠ w in 𝓝 c, segd a b w < 1 / (n + 1) := by
        refine (continuous_segd a b).continuousAt.eventually_lt_const ?_
        rw [hc, segd_on hy]
        positivity
      have h2 : ∀ᶠ w in 𝓝 c, ‖w - c‖ < 1 / (n + 1) / 2 := by
        filter_upwards [ball_mem_nhds c (show (0 : ℝ) < 1 / (n + 1) / 2 by positivity)] with w hw
        exact mem_ball_iff_norm.1 hw
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.and h2)] with w hw h12
      exact ⟨hw, h12⟩
    have hU : ∀ m n : ℕ, (∀ i j : ℕ, segd a b (wOf s (denseSeq Dom2 i)) < 1 / (n + 1) →
        segd a b (wOf s (denseSeq Dom2 j)) < 1 / (n + 1) →
        ‖wOf s (denseSeq Dom2 i) - wOf s (denseSeq Dom2 j)‖ < 1 / (n + 1) →
        ‖Φc (denseSeq Dom2 i) - Φc (denseSeq Dom2 j)‖ ≤ 1 / (m + 1)) →
        ∀ w ∈ strip s, ∀ w' ∈ strip s, segd a b w < 1 / (n + 1) → segd a b w' < 1 / (n + 1) →
          ‖w - w'‖ < 1 / (n + 1) → ‖Φ w - Φ w'‖ ≤ 1 / (m + 1) := by
      intro m n hn w hw w' hw' h1 h2 h3
      set U : Set (Dom2 × Dom2) := {p | segd a b (wOf s p.1) < 1 / (n + 1) ∧
        segd a b (wOf s p.2) < 1 / (n + 1) ∧ ‖wOf s p.1 - wOf s p.2‖ < 1 / (n + 1)} with hUd
      set T : Set (Dom2 × Dom2) := {p | ‖Φc p.1 - Φc p.2‖ ≤ 1 / (m + 1)} with hTd
      have c1 : Continuous fun p : Dom2 × Dom2 => wOf s p.1 := (continuous_wOf s).comp continuous_fst
      have c2 : Continuous fun p : Dom2 × Dom2 => wOf s p.2 := (continuous_wOf s).comp continuous_snd
      have hUo : IsOpen U :=
        (isOpen_lt ((continuous_segd a b).comp c1) continuous_const).inter
          ((isOpen_lt ((continuous_segd a b).comp c2) continuous_const).inter
            (isOpen_lt (c1.sub c2).norm continuous_const))
      have hTc : IsClosed T := isClosed_le ((Φc.continuous.comp continuous_fst).sub
        (Φc.continuous.comp continuous_snd)).norm continuous_const
      have hsub : U ⊆ T := by
        have hd := (denseRange_denseSeq Dom2).prodMap (denseRange_denseSeq Dom2)
        refine (hd.open_subset_closure_inter hUo).trans (closure_minimal ?_ hTc)
        rintro _ ⟨hx, ⟨i, j⟩, rfl⟩
        exact hn i j hx.1 hx.2.1 hx.2.2
      have hm : (qOf s w, qOf s w') ∈ U := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [wOf_qOf hs hw, wOf_qOf hs hw'] <;> assumption
      have := hsub hm
      change ‖Φc (qOf s w) - Φc (qOf s w')‖ ≤ 1 / (m + 1) at this
      rwa [hΦq w hw, hΦq w' hw'] at this
    have hcauchy : Cauchy (map Φ (𝓝[strip s] c)) := by
      refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn⟩ := HU m
      refine ⟨_, image_mem_map (hseg n), ?_⟩
      rintro _ ⟨w, ⟨hw, h1, h1'⟩, rfl⟩ _ ⟨w', ⟨hw', h2, h2'⟩, rfl⟩
      have h3 : ‖w - w'‖ < 1 / (n + 1) := by
        have := norm_sub_le_norm_sub_add_norm_sub w c w'
        rw [norm_sub_rev c w'] at this
        linarith
      rw [dist_eq_norm]
      exact (hU m n hn w hw w' hw' h1 h2 h3).trans_lt hm
    obtain ⟨z, hz⟩ := CompleteSpace.complete hcauchy
    have hz' : Tendsto Φ (𝓝[strip s] c) (𝓝 z) := hz
    refine ⟨z, (h0 _).1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hnn _)), hz'⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := HV m
    have hsub : {p : Dom2 | segd a b (wOf s p) < 1 / (n + 1)} ⊆
        {p : Dom2 | dT (pt (Φc p)) ≤ 1 / (m + 1)} :=
      of_denseSeq (isOpen_lt ((continuous_segd a b).comp (continuous_wOf s)) continuous_const)
        (isClosed_le (hdc.comp (continuous_pt.comp Φc.continuous)) continuous_const) hn
    have hlim : Tendsto (fun w => dT (pt (Φ w))) (𝓝[strip s] c) (𝓝 (dT (pt z))) :=
      ((hdc.comp continuous_pt).tendsto z).comp hz'
    have hbound : dT (pt z) ≤ 1 / (m + 1) := by
      refine le_of_tendsto hlim ((hseg n).mono fun w hw => ?_)
      have h1 : qOf s w ∈ {p : Dom2 | segd a b (wOf s p) < 1 / (n + 1)} := by
        show segd a b (wOf s (qOf s w)) < 1 / (n + 1)
        rw [wOf_qOf hs hw.1]
        exact hw.2.1
      have h2 : dT (pt (Φc (qOf s w))) ≤ 1 / (m + 1) := hsub h1
      rwa [hΦq w hw.1] at h2
    linarith

/-! ### Traces of the two sides -/

noncomputable def dTwo (c c' : unitInterval → Sph) (q : Sph) : ℝ := min (infDist q (range c)) (infDist q (range c'))

theorem dTwo_continuous (c c' : unitInterval → Sph) : Continuous (dTwo c c') :=
  (continuous_infDist_pt _).min (continuous_infDist_pt _)

theorem dTwo_nonneg (c c' : unitInterval → Sph) (q : Sph) : 0 ≤ dTwo c c' q :=
  le_min infDist_nonneg infDist_nonneg

theorem dTwo_le (c c' : unitInterval → Sph) (q q' : Sph) (h : q' ∈ range c ∪ range c') :
    dTwo c c' q ≤ dist q q' := by
  rcases h with h | h
  · exact (min_le_left _ _).trans (infDist_le_dist_of_mem h)
  · exact (min_le_right _ _).trans (infDist_le_dist_of_mem h)

theorem dTwo_zero {c c' : unitInterval → Sph} (hc : Continuous c) (hc' : Continuous c') (q : Sph) :
    dTwo c c' q = 0 ↔ q ∈ range c ∪ range c' := by
  have h1 : q ∈ range c ↔ infDist q (range c) = 0 :=
    (isCompact_range hc).isClosed.mem_iff_infDist_zero (range_nonempty c)
  have h2 : q ∈ range c' ↔ infDist q (range c') = 0 :=
    (isCompact_range hc').isClosed.mem_iff_infDist_zero (range_nonempty c')
  rw [mem_union, h1, h2, dTwo]
  have a := infDist_nonneg (x := q) (s := range c)
  have b := infDist_nonneg (x := q) (s := range c')
  constructor
  · intro h
    rcases le_total (infDist q (range c)) (infDist q (range c')) with h3 | h3
    · exact Or.inl (by rwa [min_eq_left h3] at h)
    · exact Or.inr (by rwa [min_eq_right h3] at h)
  · rintro (h | h)
    · rw [h, min_eq_left b]
    · rw [h, min_eq_right a]

theorem infDist_range_eq {c : unitInterval → Sph} (hc : Continuous c) (q : Sph) :
    infDist q (range c) = ⨅ n : ℕ, dist q (c (denseSeq unitInterval n)) := by
  have hbdd : BddBelow (range fun n : ℕ => dist q (c (denseSeq unitInterval n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem (mem_range_self _)) ?_
  refine (le_infDist (range_nonempty c)).2 ?_
  rintro _ ⟨u, rfl⟩
  have hsub : (univ : Set unitInterval) ⊆
      {v | (⨅ n : ℕ, dist q (c (denseSeq unitInterval n))) ≤ dist q (c v)} :=
    of_denseSeq isOpen_univ (isClosed_le continuous_const (continuous_const.dist hc))
      fun n _ => ciInf_le hbdd n
  exact hsub (mem_univ u)

theorem finish_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    (Curve.ofFun F).finish = F 1 := by
  have h : Curve.ofFun F = Curve.ofRaw ⟨unitInterval.restrict F, hF.restrict⟩ :=
    IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
  rw [h, IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
  rfl

theorem finish_map (c : Curve) {g : Sph → Sph} (hg : Continuous g) : (c.map g).finish = g c.finish :=
  finish_ofFun (hg.comp (continuous_run c)).continuousOn

theorem start_map (c : Curve) {g : Sph → Sph} (hg : Continuous g) : (c.map g).start = g c.start :=
  IGBlueprint.Lib.N4_3Rep.start_ofFun (hg.comp (continuous_run c)).continuousOn

theorem trace_join {a b : Curve} (h : a.finish = b.start) : (a.join b).trace = a.trace ∪ b.trace := by
  rw [IGBlueprint.Lib.N1_1J.join_eq,
    IGBlueprint.Lib.N30_2Trace.trace_ofFun (IGBlueprint.Lib.N1_1J.continuous_joinF h).continuousOn]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨t, ht, rfl⟩
    unfold IGBlueprint.Lib.N1_1J.joinF
    split_ifs with h1
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    unfold IGBlueprint.Lib.N1_1J.joinF
    rw [if_pos (by linarith [hu.2])]
    congr 1
    ring
  · rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold IGBlueprint.Lib.N1_1J.joinF
      rw [if_pos le_rfl, ← h0]
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1]
      exact h
    · refine ⟨(u + 1) / 2, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
      unfold IGBlueprint.Lib.N1_1J.joinF
      rw [if_neg (by linarith)]
      congr 1
      ring

noncomputable def side1 (I : AnnularCut) (t : unitInterval) : Sph :=
  pt (((I.force + (t : ℝ) * (I.driver - I.force) : ℝ) : ℂ) * Complex.I)

noncomputable def side3 (I : AnnularCut) (t : unitInterval) : Sph :=
  pt (((I.force + (t : ℝ) * (I.driver + fullTurn - I.force) : ℝ) : ℂ) * Complex.I)

noncomputable def side2 (A : Curve) (T : ℝ) (t : unitInterval) : Sph := A.run (T * t)

noncomputable def side4 (A : Curve) (T : ℝ) (t : unitInterval) : Sph := atInfinity (deck 1) (A.run (T * t))

theorem continuous_mulI : Continuous (atInfinity fun z : ℂ => z * Complex.I) :=
  (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous

theorem continuous_deck1 : Continuous (atInfinity (deck 1)) :=
  (Homeomorph.addRight ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I)).onePointCongr.continuous

theorem continuous_side1 (I : AnnularCut) : Continuous (side1 I) := by
  refine continuous_pt.comp ?_
  fun_prop

theorem continuous_side3 (I : AnnularCut) : Continuous (side3 I) := by
  refine continuous_pt.comp ?_
  fun_prop

theorem continuous_side2 (A : Curve) (T : ℝ) : Continuous (side2 A T) :=
  (continuous_run A).comp (continuous_const.mul continuous_subtype_val)

theorem continuous_side4 (A : Curve) (T : ℝ) : Continuous (side4 A T) :=
  continuous_deck1.comp (continuous_side2 A T)

theorem line_side (x y : ℝ) :
    ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace =
      range (fun t : unitInterval => pt (((x + (t : ℝ) * (y - x) : ℝ) : ℂ) * Complex.I)) ∧
    ((linePiece x y).map (atInfinity fun z => z * Complex.I)).finish = pt ((y : ℂ) * Complex.I) := by
  have hF : ContinuousOn (fun t : ℝ => realPt (x + t * (y - x))) unitInterval := by
    refine (continuous_pt.comp ?_).continuousOn
    fun_prop
  refine ⟨?_, ?_⟩
  · rw [IGBlueprint.Lib.N30_2Trace.trace_map _ continuous_mulI, linePiece,
      IGBlueprint.Lib.N30_2Trace.trace_ofFun hF, image_image, image_eq_range]
    rfl
  · rw [finish_map _ continuous_mulI, linePiece, finish_ofFun hF]
    have h : x + 1 * (y - x) = y := by ring
    rw [h]
    rfl

theorem part_trace_side (A : Curve) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (A.part 0 T).trace = range (side2 A T) := by
  rw [IGBlueprint.Lib.N15_1.trace_part A le_rfl hT0 hT1]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hT0 with h | h
    · have : u = 0 := le_antisymm (h ▸ hu.2) hu.1
      exact ⟨0, by simp [side2, this]⟩
    · refine ⟨⟨u / T, div_nonneg hu.1 hT0, (div_le_one h).2 hu.2⟩, ?_⟩
      show A.run (T * (u / T)) = A.run u
      rw [mul_div_cancel₀ _ h.ne']
  · rintro _ ⟨t, rfl⟩
    exact ⟨T * t, ⟨mul_nonneg hT0 t.2.1, mul_le_of_le_one_right hT0 t.2.2⟩, rfl⟩

theorem piece_traces (I : AnnularCut) (A : Curve) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hA : A.start = pt ((I.driver : ℂ) * Complex.I)) :
    (I.pieces (A.part 0 T) true).1.trace = range (side1 I) ∪ range (side2 A T) ∧
      (I.pieces (A.part 0 T) true).2.trace = range (side3 I) ∪ range (side4 A T) := by
  have hstart : (A.part 0 T).start = pt ((I.driver : ℂ) * Complex.I) := by
    rw [IGBlueprint.Lib.N1_1J.part_start]
    exact hA
  have h1 := line_side I.force I.driver
  have h3 := line_side I.force (I.driver + fullTurn)
  have j1 : ((linePiece I.force I.driver).map (atInfinity fun z => z * Complex.I)).finish =
      (A.part 0 T).start := h1.2.trans hstart.symm
  have j3 : ((linePiece I.force (I.driver + fullTurn)).map
      (atInfinity fun z => z * Complex.I)).finish = (liftShift (A.part 0 T) 1).start := by
    rw [h3.2]
    show _ = ((A.part 0 T).map (atInfinity (deck 1))).start
    rw [start_map _ continuous_deck1, hstart]
    show _ = pt (deck 1 ((I.driver : ℂ) * Complex.I))
    congr 1
    unfold deck
    push_cast
    ring
  have e1 : (I.pieces (A.part 0 T) true).1 =
      ((linePiece I.force I.driver).map (atInfinity fun z => z * Complex.I)).join (A.part 0 T) := rfl
  have e2 : (I.pieces (A.part 0 T) true).2 =
      ((linePiece I.force (I.driver + fullTurn)).map (atInfinity fun z => z * Complex.I)).join
        (liftShift (A.part 0 T) 1) := rfl
  refine ⟨?_, ?_⟩
  · rw [e1, trace_join j1, h1.1, part_trace_side A hT0 hT1]
    rfl
  · rw [e2, trace_join j3, h3.1]
    congr 1
    show ((A.part 0 T).map (atInfinity (deck 1))).trace = _
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ continuous_deck1, part_trace_side A hT0 hT1,
      ← range_comp]
    rfl

/-! ### The logarithmic coordinate of a marked cut -/

noncomputable def shiftIn (s : ℝ) (w : ℂ) (m : ℕ) : ℂ := w + (((s - w.re) / (m + 2) : ℝ) : ℂ)

theorem shiftIn_tendsto (s : ℝ) (w : ℂ) : Tendsto (shiftIn s w) atTop (𝓝 w) := by
  have h0 : Tendsto (fun n : ℕ => (s - w.re) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp h0
  have h2 := (tendsto_const_nhds (x := w)).add h1
  rw [Complex.ofReal_zero, add_zero] at h2
  exact h2

theorem shiftIn_mem {s : ℝ} {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re < s) (m : ℕ) :
    shiftIn s w m ∈ strip s := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : 0 < (s - w.re) / (m + 2) := div_pos (by linarith) (by linarith)
  have h3 : (s - w.re) / (m + 2) < s - w.re := div_lt_self (by linarith) (by linarith)
  show (shiftIn s w m).re ∈ Ioo 0 s
  have h4 : (shiftIn s w m).re = w.re + (s - w.re) / (m + 2) := by
    simp only [shiftIn, Complex.add_re, Complex.ofReal_re]
  rw [h4]
  exact ⟨by linarith, by linarith⟩

theorem exp_mem_ann {s : ℝ} {w : ℂ} (hw : w ∈ strip s) :
    Complex.exp (w - (s : ℂ)) ∈ ann (Real.exp (-s)) := by
  have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  have h1 : 0 < w.re := hw.1
  have h2 : w.re < s := hw.2
  exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith),
    by rw [hn]; exact Real.exp_lt_one_iff.2 (by linarith)⟩

theorem exp_shift_within {s : ℝ} {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re < s) :
    Tendsto (fun m => pt (Complex.exp (shiftIn s w m - (s : ℂ)))) atTop
      (𝓝[pt '' ann (Real.exp (-s))] pt (Complex.exp (w - (s : ℂ)))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m =>
    mem_image_of_mem pt (exp_mem_ann (shiftIn_mem h0 h1 m))⟩
  have h : Continuous fun z : ℂ => pt (Complex.exp (z - (s : ℂ))) := by
    refine continuous_pt.comp ?_
    fun_prop
  exact (h.tendsto w).comp (shiftIn_tendsto s w)

theorem logPoint_facts (I : AnnularCut) (hI : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus))))) :
    ContinuousOn I.logPoint {w : ℂ | 0 ≤ w.re ∧ w.re < I.modulus} ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re < I.modulus →
        Tendsto (fun m => I.logPoint (shiftIn I.modulus w m)) atTop (𝓝 (I.logPoint w)) := by
  have hmem : ∀ w : ℂ, 0 ≤ w.re → w.re < I.modulus →
      pt (Complex.exp (w - (I.modulus : ℂ))) ∈ closure (pt '' ann (Real.exp (-I.modulus))) :=
    fun w h0 h1 => mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 (exp_shift_within h0 h1)).1
      (tendsto_nhdsWithin_iff.1 (exp_shift_within h0 h1)).2
  refine ⟨?_, fun w h0 h1 => ?_⟩
  · have h : Continuous fun z : ℂ => pt (Complex.exp (z - (I.modulus : ℂ))) := by
      refine continuous_pt.comp ?_
      fun_prop
    exact hI.comp h.continuousOn fun w hw => hmem w hw.1 hw.2
  · exact ((hI _ (hmem w h0 h1)).mono subset_closure).tendsto.comp (exp_shift_within h0 h1)

/-! ### The Borel conditions -/

noncomputable def UCk (κ : Code) (s : ℝ) : Prop :=
  ∀ n : ℕ, ∃ i : ℕ, ∀ a b : ℕ,
    ‖unplace s (denseSeq Dom a) - unplace s (denseSeq Dom b)‖ < 1 / (i + 1) →
      ‖κ (denseSeq Dom a) - κ (denseSeq Dom b)‖ ≤ 1 / (n + 1)

theorem uc_iff {κ : Code} {s : ℝ} (hs : 0 < s) :
    UniformContinuousOn (kfun κ s) (ann (Real.exp (-s))) ↔ UCk κ s := by
  have hcu : Continuous (unplace s) := by
    unfold unplace
    fun_prop
  have hk : ∀ p : Dom, kfun κ s (unplace s p) = κ p := fun p => by
    unfold kfun
    rw [(unplace_spec hs p).2]
  constructor
  · intro h n
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 h (1 / (n + 1)) (by positivity)
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
    refine ⟨i, fun a b hab => ?_⟩
    have := hd _ (unplace_spec hs (denseSeq Dom a)).1 _ (unplace_spec hs (denseSeq Dom b)).1
      (by rw [dist_eq_norm]; exact hab.trans hi)
    rw [hk, hk, dist_eq_norm] at this
    exact this.le
  · intro h
    refine Metric.uniformContinuousOn_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, hi⟩ := h n
    refine ⟨1 / (i + 1), by positivity, fun z hz z' hz' hd => ?_⟩
    set U : Set (Dom × Dom) := {p | ‖unplace s p.1 - unplace s p.2‖ < 1 / (i + 1)} with hUd
    set T : Set (Dom × Dom) := {p | ‖κ p.1 - κ p.2‖ ≤ 1 / (n + 1)} with hTd
    have hUo : IsOpen U :=
      isOpen_lt ((hcu.comp continuous_fst).sub (hcu.comp continuous_snd)).norm continuous_const
    have hTc : IsClosed T := isClosed_le
      ((κ.continuous.comp continuous_fst).sub (κ.continuous.comp continuous_snd)).norm
      continuous_const
    have hsub : U ⊆ T := by
      have hdd := (denseRange_denseSeq Dom).prodMap (denseRange_denseSeq Dom)
      refine (hdd.open_subset_closure_inter hUo).trans (closure_minimal ?_ hTc)
      rintro _ ⟨hx, ⟨a, b⟩, rfl⟩
      exact hi a b hx
    have hm : (place s z, place s z') ∈ U := by
      show ‖unplace s (place s z) - unplace s (place s z')‖ < 1 / (i + 1)
      rw [unplace_place hs hz, unplace_place hs hz', ← dist_eq_norm]
      exact hd
    have h2 : ‖κ (place s z) - κ (place s z')‖ ≤ 1 / (n + 1) := hsub hm
    rw [dist_eq_norm]
    exact h2.trans_lt hn

theorem disjoint_iff_far (x : AnnularCut) :
    Disjoint x.stub.trace (cut ga gb x) ↔ ∃ n : ℕ, ∀ i : ℕ,
      1 / ((n : ℝ) + 1) ≤ infDist ((ga x).run (denseSeq unitInterval i)) x.stub.trace ∧
      1 / ((n : ℝ) + 1) ≤ infDist ((gb x).run (denseSeq unitInterval i)) x.stub.trace := by
  have hne : x.stub.trace.Nonempty := ⟨_, start_mem_trace _⟩
  constructor
  · intro h
    have hc : IsCompact (cut ga gb x) := (isCompact_trace _).union (isCompact_trace _)
    have hcne : (cut ga gb x).Nonempty := ⟨_, Or.inl (start_mem_trace (ga x))⟩
    obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn hcne (continuous_infDist_pt x.stub.trace).continuousOn
    have hpos : 0 < infDist q x.stub.trace :=
      ((isClosed_trace x.stub).notMem_iff_infDist_pos hne).1 fun h' => disjoint_left.1 h h' hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hrun : ∀ (A : Curve) (i : ℕ), A.run (denseSeq unitInterval i) ∈ A.trace := fun A i =>
      ⟨_, (denseSeq unitInterval i).2, rfl⟩
    exact ⟨n, fun i => ⟨hn.le.trans (hmin (Or.inl (hrun _ i))), hn.le.trans (hmin (Or.inr (hrun _ i)))⟩⟩
  · rintro ⟨n, hn⟩
    have key : ∀ A : Curve, (∀ i : ℕ, 1 / ((n : ℝ) + 1) ≤
        infDist (A.run (denseSeq unitInterval i)) x.stub.trace) → ∀ q ∈ A.trace, q ∉ x.stub.trace := by
      intro A hA q hq hqs
      obtain ⟨u, hu, rfl⟩ := hq
      obtain ⟨v, rfl⟩ : ∃ v : unitInterval, (v : ℝ) = u := ⟨⟨u, hu⟩, rfl⟩
      have hsub : (univ : Set unitInterval) ⊆
          {v : unitInterval | 1 / ((n : ℝ) + 1) ≤ infDist (A.run v) x.stub.trace} :=
        of_denseSeq isOpen_univ (isClosed_le continuous_const ((continuous_infDist_pt _).comp
          ((continuous_run A).comp continuous_subtype_val))) fun i _ => hA i
      have h1 : 1 / ((n : ℝ) + 1) ≤ infDist (A.run v) x.stub.trace := by
        have := hsub (mem_univ v)
        exact this
      rw [infDist_zero_of_mem hqs] at h1
      exact absurd h1 (not_le.2 (by positivity))
    refine disjoint_left.2 fun q hqs hq => ?_
    rcases hq with hq | hq
    · exact key _ (fun i => (hn i).1) q hq hqs
    · exact key _ (fun i => (hn i).2) q hq hqs

/-- The conditions on the code of a cut under which the cut is marked, apart from the ray. -/
noncomputable def CondE (x : AnnularCut) (f : Maps) (κ : Code) : Prop :=
  x.stub.start = pt 0 ∧
  (∃ n : ℕ, ∀ i : ℕ,
    1 / ((n : ℝ) + 1) ≤ infDist ((ga x).run (denseSeq unitInterval i)) x.stub.trace ∧
    1 / ((n : ℝ) + 1) ≤ infDist ((gb x).run (denseSeq unitInterval i)) x.stub.trace) ∧
  UCk κ x.modulus ∧
  Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
    (𝓝 x.stub.finish) ∧
  x.force - x.driver ∈ Icc 0 fullTurn

/-- The logarithmic coordinate read from a code. -/
noncomputable def logCode (f : Maps) (κ : Code) (s : ℝ) (z : ℂ) : Sph :=
  f (clamp (kfun κ s (Complex.exp (z - (s : ℂ)))))

noncomputable def box (k : ℕ) : Set Dom2 :=
  {p | 1 / ((k : ℝ) + 3) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 - 1 / ((k : ℝ) + 3) ∧ |p.2| < k + 1}

/-- The stub of the new cut and the parameter at which the line is stopped. -/
noncomputable def CondG (I : AnnularCut) (A : Curve) (J : AnnularCut) (t0 T : ℝ) (G : RawCurve)
    (fI : Maps) (κI : Code) : Prop :=
  t0 ∈ Icc (0 : ℝ) 1 ∧ J.stub.part 0 t0 = I.stub ∧ I.stub ≠ J.stub ∧ T ∈ Ioo (0 : ℝ) 1 ∧
  (∀ n : ℕ, Tendsto (fun m => logCode fI κI I.modulus
      (shiftIn I.modulus (value (A.run (T * (denseSeq unitInterval n : ℝ)))) m)) atTop
    (𝓝 (G (denseSeq unitInterval n)))) ∧
  J.stub = I.stub.join (Curve.ofRaw G)

/-- The strip map. -/
noncomputable def CondP (I : AnnularCut) (A : Curve) (J : AnnularCut) (T : ℝ) (Φ : PhiC)
    (fI : Maps) (κI : Code) (fJ : Maps) (κJ : Code) : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, ∀ i : ℕ, denseSeq Dom2 i ∈ box k →
    (Φ (denseSeq Dom2 i)).re ∈ Icc (I.modulus / (n + 2)) (I.modulus - I.modulus / (n + 2))) ∧
  (∀ i : ℕ, logCode fI κI I.modulus (Φ (denseSeq Dom2 i)) =
    logCode fJ κJ J.modulus (wOf J.modulus (denseSeq Dom2 i))) ∧
  Near J.modulus Φ (J.modulus : ℂ) (I.modulus : ℂ) ∧
  Near J.modulus Φ ((J.driver : ℂ) * Complex.I) (value (A.run T)) ∧
  (SegU J.modulus J.driver J.force Φ ∧
    SegV J.modulus J.driver J.force Φ (dTwo (side1 I) (side2 A T))) ∧
  (SegU J.modulus J.force (J.driver + fullTurn) Φ ∧
    SegV J.modulus J.force (J.driver + fullTurn) Φ (dTwo (side3 I) (side4 A T)))

theorem isOpen_box (k : ℕ) : IsOpen (box k) := by
  have h1 : Continuous fun p : Dom2 => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const))

theorem exists_box (p : Dom2) : ∃ k : ℕ, p ∈ box k := by
  have h0 : 0 < min (p.1 : ℝ) (1 - p.1) := lt_min p.1.2.1 (by linarith [p.1.2.2])
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  obtain ⟨m, hm⟩ := exists_nat_gt |p.2|
  refine ⟨max n m, ?_⟩
  have h1 : (n : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_left n m
  have h2 : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
  have h3 : 1 / (((max n m : ℕ) : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 := h3.trans_lt hn
  have h5 := h4.trans_le (min_le_left _ _)
  have h6 := h4.trans_le (min_le_right _ _)
  exact ⟨h5, by linarith, by linarith⟩

theorem inside_iff {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {Φ : ℂ → ℂ} {Φc : PhiC}
    (h : ∀ p, Φc p = Φ (wOf s p)) (hΦ : ContinuousOn Φ (strip s)) :
    (∀ w ∈ strip s, Φ w ∈ strip s') ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ i : ℕ, denseSeq Dom2 i ∈ box k →
      (Φc (denseSeq Dom2 i)).re ∈ Icc (s' / (n + 2)) (s' - s' / (n + 2)) := by
  constructor
  · intro H k
    set a : ℝ := 1 / ((k : ℝ) + 3) with ha
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 - a := by
      have : a ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    set C : Set ℂ := Icc (a * s) ((1 - a) * s) ×ℂ Icc (-((k : ℝ) + 1)) (k + 1) with hC
    have hCc : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
    have hCs : C ⊆ strip s := by
      intro w hw
      obtain ⟨⟨h1, h2⟩, -⟩ := hw
      have h3 : 0 < a * s := mul_pos ha0 hs
      have h4 : (1 - a) * s < s := mul_lt_of_lt_one_left hs (by linarith)
      exact ⟨h3.trans_le h1, h2.trans_lt h4⟩
    have hCne : C.Nonempty := by
      refine ⟨((a * s : ℝ) : ℂ), ?_, ?_⟩
      · rw [mem_preimage, Complex.ofReal_re]
        exact ⟨le_rfl, mul_le_mul_of_nonneg_right ha1.le hs.le⟩
      · rw [mem_preimage, Complex.ofReal_im]
        exact ⟨by linarith, by linarith⟩
    have hre : ContinuousOn (fun w => (Φ w).re) C :=
      Complex.continuous_re.comp_continuousOn (hΦ.mono hCs)
    obtain ⟨w1, hw1, hmin⟩ := hCc.exists_isMinOn hCne hre
    obtain ⟨w2, hw2, hmax⟩ := hCc.exists_isMaxOn hCne hre
    have m1 := H w1 (hCs hw1)
    have m2 := H w2 (hCs hw2)
    set δ := min (Φ w1).re (s' - (Φ w2).re) with hδ
    have hδ0 : 0 < δ := lt_min m1.1 (sub_pos.2 m2.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hδ0 hs')
    refine ⟨n, fun i hi => ?_⟩
    have hmem : wOf s (denseSeq Dom2 i) ∈ C := by
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, wOf_re]
        exact ⟨mul_le_mul_of_nonneg_right hi.1.le hs.le, mul_le_mul_of_nonneg_right hi.2.1.le hs.le⟩
      · rw [mem_preimage, wOf_im]
        exact abs_le.1 hi.2.2.le
    have hsmall : s' / (n + 2) ≤ δ := by
      have h1 : s' / ((n : ℝ) + 2) ≤ s' * (1 / ((n : ℝ) + 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hs'.le (by positivity) (by linarith)
      have h2 : s' * (1 / ((n : ℝ) + 1)) ≤ s' * (δ / s') := mul_le_mul_of_nonneg_left hn.le hs'.le
      rw [mul_div_cancel₀ _ hs'.ne'] at h2
      exact h1.trans h2
    have l1 : (Φ w1).re ≤ (Φ (wOf s (denseSeq Dom2 i))).re := hmin hmem
    have l2 : (Φ (wOf s (denseSeq Dom2 i))).re ≤ (Φ w2).re := hmax hmem
    have d1 : δ ≤ (Φ w1).re := min_le_left _ _
    have d2 : δ ≤ s' - (Φ w2).re := min_le_right _ _
    rw [h]
    exact ⟨by linarith, by linarith⟩
  · intro H w hw
    obtain ⟨k, hk⟩ := exists_box (qOf s w)
    obtain ⟨n, hn⟩ := H k
    have hsub : box k ⊆ {p | (Φc p).re ∈ Icc (s' / (n + 2)) (s' - s' / (n + 2))} :=
      of_denseSeq (isOpen_box k) (isClosed_Icc.preimage (Complex.continuous_re.comp Φc.continuous)) hn
    have h1 : (Φc (qOf s w)).re ∈ Icc (s' / (n + 2)) (s' - s' / (n + 2)) := hsub hk
    rw [h, wOf_qOf hs hw] at h1
    have h2 : 0 < s' / ((n : ℝ) + 2) := div_pos hs' (by positivity)
    exact ⟨h2.trans_le h1.1, lt_of_le_of_lt h1.2 (by linarith)⟩

/-! ### Measurability -/

theorem measurable_clamp : Measurable clamp := by
  have h : clamp = fun z => (⟨if z ∈ closedBall (0 : ℂ) 1 then z else 0, by
      split_ifs with hz
      · exact hz
      · exact mem_closedBall_self zero_le_one⟩ : Ball) := by
    funext z
    unfold clamp
    split_ifs <;> rfl
  rw [h]
  exact (Measurable.ite isClosed_closedBall.measurableSet measurable_id measurable_const).subtype_mk

theorem measurable_proj : Measurable proj := by
  have h : proj = fun u => (⟨if u ∈ Ioo (0 : ℝ) 1 then u else 1 / 2, by
      split_ifs with hu
      · exact hu
      · exact ⟨by norm_num, by norm_num⟩⟩ : Ioo (0 : ℝ) 1) := by
    funext u
    unfold proj
    split_ifs <;> rfl
  rw [h]
  exact (Measurable.ite measurableSet_Ioo measurable_id measurable_const).subtype_mk

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_fclamp {f : Ω → Maps} {z : Ω → ℂ} (hf : Measurable f) (hz : Measurable z) :
    Measurable fun ω => f ω (clamp (z ω)) := by
  have := maps_standard
  have h : Measurable fun p : Maps × Ball => p.1 p.2 := continuous_eval.measurable
  exact h.comp (hf.prodMk (measurable_clamp.comp hz))

theorem measurable_kfun {κ : Ω → Code} {s : Ω → ℝ} {z : Ω → ℂ} (hκ : Measurable κ)
    (hs : Measurable s) (hz : Measurable z) : Measurable fun ω => kfun (κ ω) (s ω) (z ω) := by
  have := code_standard
  have h : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
  have hp : Measurable fun ω => place (s ω) (z ω) := by
    refine Measurable.prodMk (measurable_proj.comp ?_) ?_
    · exact ((Real.measurable_log.comp hz.norm).neg).div hs
    · exact Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp hz)
  exact h.comp (hκ.prodMk hp)

theorem measurable_logCode {f : Ω → Maps} {κ : Ω → Code} {s : Ω → ℝ} {z : Ω → ℂ}
    (hf : Measurable f) (hκ : Measurable κ) (hs : Measurable s) (hz : Measurable z) :
    Measurable fun ω => logCode (f ω) (κ ω) (s ω) (z ω) :=
  measurable_fclamp hf (measurable_kfun hκ hs
    (Complex.measurable_exp.comp (hz.sub (Complex.measurable_ofReal.comp hs))))

theorem measurable_run {A : Ω → Curve} {t : Ω → ℝ} (hA : Measurable A) (ht : Measurable t) :
    Measurable fun ω => (A ω).run (t ω) := by
  have h : Measurable fun p : RawCurve × unitInterval => p.1 p.2 := continuous_eval.measurable
  have e : (fun ω => (A ω).run (t ω)) =
      fun ω => (A ω).rep (projIcc 0 1 zero_le_one (t ω)) := by
    funext ω
    rw [run_eq]
  rw [e]
  have h1 : Measurable fun ω => (A ω).rep :=
    IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp hA
  have h2 : Measurable fun ω => projIcc (0 : ℝ) 1 zero_le_one (t ω) :=
    continuous_projIcc.measurable.comp ht
  exact h.comp (h1.prodMk h2)

theorem measurable_value : Measurable value := by
  refine measurable_of_measurable_on_compl_singleton pole ?_
  refine Continuous.measurable ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨q, hq⟩
  induction q using OnePoint.rec with
  | infty => exact (hq rfl).elim
  | coe z =>
    have h : ContinuousAt value (pt z) := by
      rw [pt, OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact ContinuousAt.comp (f := Subtype.val) (x := ⟨pt z, hq⟩) h continuousAt_subtype_val

theorem measurableSet_CondE {x : Ω → AnnularCut} {f : Ω → Maps} {κ : Ω → Code} (hx : Measurable x)
    (hf : Measurable f) (hκ : Measurable κ) : MeasurableSet {ω | CondE (x ω) (f ω) (κ ω)} := by
  have := maps_standard
  have := code_standard
  have hstub : Measurable fun ω => (x ω).stub := measurable_gc.comp hx
  have hs : Measurable fun ω => (x ω).modulus := measurable_gs.comp hx
  have hd : Measurable fun ω => (x ω).driver := measurable_driver.comp hx
  have hfo : Measurable fun ω => (x ω).force := measurable_force.comp hx
  have hst : Measurable fun ω => (x ω).stub.start := measurable_run hstub measurable_const
  have hfin : Measurable fun ω => (x ω).stub.finish := measurable_run hstub measurable_const
  have h1 : MeasurableSet {ω | (x ω).stub.start = pt 0} :=
    measurableSet_eq_fun hst measurable_const
  have h2 : MeasurableSet {ω | ∃ n : ℕ, ∀ i : ℕ,
      1 / ((n : ℝ) + 1) ≤ infDist ((ga (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace ∧
      1 / ((n : ℝ) + 1) ≤ infDist ((gb (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace} := by
    have e : ∀ (g : AnnularCut → Curve), Measurable g → ∀ i : ℕ, Measurable fun ω =>
        infDist ((g (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace := fun g hg i =>
      measurable_dist_trace hstub (measurable_run (hg.comp hx) measurable_const)
    refine measurableSet_setOf.2 (Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.and ?_ ?_)
    · exact measurableSet_setOf.1 (measurableSet_le measurable_const (e ga measurable_ga i))
    · exact measurableSet_setOf.1 (measurableSet_le measurable_const (e gb measurable_gb i))
  have h3 : MeasurableSet {ω | UCk (κ ω) (x ω).modulus} := by
    have hk : ∀ a : ℕ, Measurable fun ω => κ ω (denseSeq Dom a) := fun a =>
      (ContinuousEvalConst.continuous_eval_const _).measurable.comp hκ
    have hu : ∀ a : ℕ, Measurable fun ω => unplace (x ω).modulus (denseSeq Dom a) := by
      intro a
      have h : Continuous fun s : ℝ => unplace s (denseSeq Dom a) := by
        unfold unplace
        fun_prop
      exact h.measurable.comp hs
    refine measurableSet_setOf.2 (Measurable.forall fun n => Measurable.exists fun i =>
      Measurable.forall fun a => Measurable.forall fun b => Measurable.imp ?_ ?_)
    · exact measurableSet_setOf.1 (measurableSet_lt ((hu a).sub (hu b)).norm measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_le ((hk a).sub (hk b)).norm measurable_const)
  have h4 : MeasurableSet {ω | Tendsto (fun n => f ω (clamp (kfun (κ ω) (x ω).modulus
      (tipSeq (x ω).modulus (x ω).driver n)))) atTop (𝓝 (x ω).stub.finish)} := by
    have : CompleteSpace Sph := complete_of_compact
    refine measurableSet_tendsto_fun (fun n => measurable_fclamp hf (measurable_kfun hκ hs ?_)) hfin
    exact (measurable_tipSeq n).comp (hs.prodMk hd)
  have h5 : MeasurableSet {ω | (x ω).force - (x ω).driver ∈ Icc 0 fullTurn} :=
    (hfo.sub hd) measurableSet_Icc
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

theorem measurableSet_CondG {I J : Ω → AnnularCut} {A : Ω → Curve} {t0 T : Ω → ℝ}
    {G : Ω → RawCurve} {fI : Ω → Maps} {κI : Ω → Code} (hI : Measurable I) (hA : Measurable A)
    (hJ : Measurable J) (ht0 : Measurable t0) (hT : Measurable T) (hG : Measurable G)
    (hf : Measurable fI) (hκ : Measurable κI) :
    MeasurableSet {ω | CondG (I ω) (A ω) (J ω) (t0 ω) (T ω) (G ω) (fI ω) (κI ω)} := by
  have : CompleteSpace Sph := complete_of_compact
  have hIs : Measurable fun ω => (I ω).stub := measurable_gc.comp hI
  have hJs : Measurable fun ω => (J ω).stub := measurable_gc.comp hJ
  have hs : Measurable fun ω => (I ω).modulus := measurable_gs.comp hI
  have h1 : MeasurableSet {ω | t0 ω ∈ Icc (0 : ℝ) 1} := ht0 measurableSet_Icc
  have h2 : MeasurableSet {ω | (J ω).stub.part 0 (t0 ω) = (I ω).stub} :=
    measurableSet_eq_fun (IGBlueprint.Lib.CurveMeas.measurable_part.comp
      (hJs.prodMk (measurable_const.prodMk ht0))) hIs
  have h3 : MeasurableSet {ω | (I ω).stub ≠ (J ω).stub} := (measurableSet_eq_fun hIs hJs).compl
  have h4 : MeasurableSet {ω | T ω ∈ Ioo (0 : ℝ) 1} := hT measurableSet_Ioo
  have h5 : MeasurableSet {ω | ∀ n : ℕ, Tendsto (fun m => logCode (fI ω) (κI ω) (I ω).modulus
      (shiftIn (I ω).modulus (value ((A ω).run (T ω * (denseSeq unitInterval n : ℝ)))) m)) atTop
      (𝓝 (G ω (denseSeq unitInterval n)))} := by
    refine measurableSet_setOf.2 (Measurable.forall fun n => measurableSet_setOf.1 ?_)
    have hw : Measurable fun ω => value ((A ω).run (T ω * (denseSeq unitInterval n : ℝ))) :=
      measurable_value.comp (measurable_run hA (hT.mul_const _))
    refine measurableSet_tendsto_fun (fun m => measurable_logCode hf hκ hs ?_)
      ((ContinuousEvalConst.continuous_eval_const _).measurable.comp hG)
    exact hw.add (Complex.measurable_ofReal.comp
      ((hs.sub (Complex.measurable_re.comp hw)).div_const _))
  have h6 : MeasurableSet {ω | (J ω).stub = (I ω).stub.join (Curve.ofRaw (G ω))} :=
    measurableSet_eq_fun hJs (IGBlueprint.Lib.CurveMeas.measurable_join.comp
      (hIs.prodMk (IGBlueprint.Lib.CurveBorel.continuous_ofRaw.measurable.comp hG)))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem measurableSet_Near {s : Ω → ℝ} {Φ : Ω → PhiC} {c g : Ω → ℂ} (hs : Measurable s)
    (hΦ : Measurable Φ) (hc : Measurable c) (hg : Measurable g) :
    MeasurableSet {ω | Near (s ω) (Φ ω) (c ω) (g ω)} := by
  have hv : ∀ p : Dom2, Measurable fun ω => Φ ω p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hΦ
  have hw : ∀ p : Dom2, Measurable fun ω => wOf (s ω) p := by
    intro p
    have h : Continuous fun s : ℝ => wOf s p := by
      unfold wOf
      fun_prop
    exact h.measurable.comp hs
  refine measurableSet_setOf.2 (Measurable.forall fun m => Measurable.exists fun n =>
    Measurable.forall fun i => Measurable.imp ?_ ?_)
  · exact measurableSet_setOf.1 (measurableSet_lt ((hw _).sub hc).norm measurable_const)
  · exact measurableSet_setOf.1 (measurableSet_le ((hv _).sub hg).norm measurable_const)

theorem measurable_segd {a b : Ω → ℝ} {w : Ω → ℂ} (ha : Measurable a) (hb : Measurable b)
    (hw : Measurable w) : Measurable fun ω => segd (a ω) (b ω) (w ω) := by
  have h : Continuous fun p : ℝ × ℝ × ℂ => segd p.1 p.2.1 p.2.2 := by
    unfold segd
    fun_prop
  exact h.measurable.comp (ha.prodMk (hb.prodMk hw))

theorem measurableSet_Seg {s a b : Ω → ℝ} {Φ : Ω → PhiC} {c c' : Ω → unitInterval → Sph}
    (hs : Measurable s) (ha : Measurable a) (hb : Measurable b) (hΦ : Measurable Φ)
    (hc : ∀ t, Measurable fun ω => c ω t) (hc' : ∀ t, Measurable fun ω => c' ω t)
    (hcc : ∀ ω, Continuous (c ω)) (hcc' : ∀ ω, Continuous (c' ω)) :
    MeasurableSet {ω | SegU (s ω) (a ω) (b ω) (Φ ω) ∧
      SegV (s ω) (a ω) (b ω) (Φ ω) (dTwo (c ω) (c' ω))} := by
  have hv : ∀ p : Dom2, Measurable fun ω => Φ ω p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hΦ
  have hw : ∀ p : Dom2, Measurable fun ω => wOf (s ω) p := by
    intro p
    have h : Continuous fun s : ℝ => wOf s p := by
      unfold wOf
      fun_prop
    exact h.measurable.comp hs
  have hsd : ∀ p : Dom2, Measurable fun ω => segd (a ω) (b ω) (wOf (s ω) p) := fun p =>
    measurable_segd ha hb (hw p)
  have hdist : ∀ (c : Ω → unitInterval → Sph), (∀ t, Measurable fun ω => c ω t) →
      (∀ ω, Continuous (c ω)) → ∀ p : Dom2,
      Measurable fun ω => infDist (pt (Φ ω p)) (range (c ω)) := by
    intro c hc hcc p
    have e : (fun ω => infDist (pt (Φ ω p)) (range (c ω))) =
        fun ω => ⨅ n : ℕ, dist (pt (Φ ω p)) (c ω (denseSeq unitInterval n)) := by
      funext ω
      exact infDist_range_eq (hcc ω) _
    rw [e]
    exact Measurable.iInf fun n => (continuous_pt.measurable.comp (hv p)).dist (hc _)
  refine measurableSet_setOf.2 (Measurable.and ?_ ?_)
  · refine Measurable.forall fun m => Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.forall fun j => Measurable.imp ?_ (Measurable.imp ?_ (Measurable.imp ?_ ?_))
    · exact measurableSet_setOf.1 (measurableSet_lt (hsd _) measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_lt (hsd _) measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_lt ((hw _).sub (hw _)).norm measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_le ((hv _).sub (hv _)).norm measurable_const)
  · refine Measurable.forall fun m => Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.imp ?_ ?_
    · exact measurableSet_setOf.1 (measurableSet_lt (hsd _) measurable_const)
    · exact measurableSet_setOf.1
        (measurableSet_le ((hdist c hc hcc _).min (hdist c' hc' hcc' _)) measurable_const)

theorem measurableSet_CondP {I J : Ω → AnnularCut} {A : Ω → Curve} {T : Ω → ℝ} {Φ : Ω → PhiC}
    {fI fJ : Ω → Maps} {κI κJ : Ω → Code} (hI : Measurable I) (hA : Measurable A)
    (hJ : Measurable J) (hT : Measurable T) (hΦ : Measurable Φ) (hfI : Measurable fI)
    (hκI : Measurable κI) (hfJ : Measurable fJ) (hκJ : Measurable κJ) :
    MeasurableSet {ω | CondP (I ω) (A ω) (J ω) (T ω) (Φ ω) (fI ω) (κI ω) (fJ ω) (κJ ω)} := by
  have : CompleteSpace Sph := complete_of_compact
  have hsI : Measurable fun ω => (I ω).modulus := measurable_gs.comp hI
  have hsJ : Measurable fun ω => (J ω).modulus := measurable_gs.comp hJ
  have hdI : Measurable fun ω => (I ω).driver := measurable_driver.comp hI
  have hfoI : Measurable fun ω => (I ω).force := measurable_force.comp hI
  have hdJ : Measurable fun ω => (J ω).driver := measurable_driver.comp hJ
  have hfoJ : Measurable fun ω => (J ω).force := measurable_force.comp hJ
  have hv : ∀ p : Dom2, Measurable fun ω => Φ ω p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hΦ
  have h1 : MeasurableSet {ω | ∀ k : ℕ, ∃ n : ℕ, ∀ i : ℕ, denseSeq Dom2 i ∈ box k →
      (Φ ω (denseSeq Dom2 i)).re ∈
        Icc ((I ω).modulus / (n + 2)) ((I ω).modulus - (I ω).modulus / (n + 2))} := by
    refine measurableSet_setOf.2 (Measurable.forall fun k => Measurable.exists fun n =>
      Measurable.forall fun i => Measurable.imp measurable_const (Measurable.and ?_ ?_))
    · exact measurableSet_setOf.1
        (measurableSet_le (hsI.div_const _) (Complex.measurable_re.comp (hv _)))
    · exact measurableSet_setOf.1
        (measurableSet_le (Complex.measurable_re.comp (hv _)) (hsI.sub (hsI.div_const _)))
  have hw : ∀ p : Dom2, Measurable fun ω => wOf (J ω).modulus p := by
    intro p
    have h : Continuous fun s : ℝ => wOf s p := by
      unfold wOf
      fun_prop
    exact h.measurable.comp hsJ
  have h2 : MeasurableSet {ω | ∀ i : ℕ, logCode (fI ω) (κI ω) (I ω).modulus (Φ ω (denseSeq Dom2 i)) =
      logCode (fJ ω) (κJ ω) (J ω).modulus (wOf (J ω).modulus (denseSeq Dom2 i))} := by
    refine measurableSet_setOf.2 (Measurable.forall fun i => measurableSet_setOf.1 ?_)
    exact measurableSet_eq_fun (measurable_logCode hfI hκI hsI (hv _))
      (measurable_logCode hfJ hκJ hsJ (hw _))
  have h3 := measurableSet_Near (c := fun ω => ((J ω).modulus : ℂ))
    (g := fun ω => ((I ω).modulus : ℂ)) hsJ hΦ (Complex.measurable_ofReal.comp hsJ)
    (Complex.measurable_ofReal.comp hsI)
  have h4 := measurableSet_Near (c := fun ω => ((J ω).driver : ℂ) * Complex.I)
    (g := fun ω => value ((A ω).run (T ω))) hsJ hΦ
    ((Complex.measurable_ofReal.comp hdJ).mul_const _)
    (measurable_value.comp (measurable_run hA hT))
  have hside : ∀ (e : Ω → ℝ), Measurable e → ∀ t : unitInterval, Measurable fun ω =>
      pt ((((I ω).force + (t : ℝ) * (e ω - (I ω).force) : ℝ) : ℂ) * Complex.I) := by
    intro e he t
    refine continuous_pt.measurable.comp ((Complex.measurable_ofReal.comp ?_).mul_const _)
    exact hfoI.add ((he.sub hfoI).const_mul _)
  have h5 := measurableSet_Seg (c := fun ω => side1 (I ω)) (c' := fun ω => side2 (A ω) (T ω))
    hsJ hdJ hfoJ hΦ (hside _ hdI) (fun t => measurable_run hA (hT.mul_const _))
    (fun ω => continuous_side1 _) (fun ω => continuous_side2 _ _)
  have h6 := measurableSet_Seg (c := fun ω => side3 (I ω)) (c' := fun ω => side4 (A ω) (T ω))
    (b := fun ω => (J ω).driver + fullTurn) hsJ hfoJ (hdJ.add_const _) hΦ
    (hside _ (hdI.add_const _))
    (fun t => continuous_deck1.measurable.comp (measurable_run hA (hT.mul_const _)))
    (fun ω => continuous_side3 _) (fun ω => continuous_side4 _ _)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### The data of the witness and the conditions on them -/

noncomputable def QCond {Yr : Type} (Qr : Set (AnnularCut × Yr)) (I J : AnnularCut) (s : ℝ) (A : Curve) (yR : Yr)
    (t0 T : ℝ) (G : RawCurve) (Φ : PhiC) (fI : Maps) (κI : Code) (fJ : Maps) (κJ : Code) : Prop :=
  J.outer = I.outer ∧ J.modulus = s ∧ I.time < J.time ∧ (J, yR) ∈ Qr ∧
  (I, fI, κI) ∈ Gr ∧ (J, fJ, κJ) ∈ Gr ∧ CondE J fJ κJ ∧ CondG I A J t0 T G fI κI ∧
  CondP I A J T Φ fI κI fJ κJ

abbrev Wit (Yr : Type) := Yr × ℝ × ℝ × RawCurve × PhiC × (Maps × Code) × (Maps × Code)

noncomputable def QSet {Yr : Type} (Qr : Set (AnnularCut × Yr)) :
    Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr) :=
  {p | QCond Qr p.1.1.1.1 p.1.2 p.1.1.1.2 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 p.2.2.2.2.2.2.1.1 p.2.2.2.2.2.2.1.2 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2}

theorem measurableSet_QSet {Yr : Type} [MeasurableSpace Yr] {Qr : Set (AnnularCut × Yr)}
    (hQr : MeasurableSet Qr) : MeasurableSet (QSet Qr) := by
  have := maps_standard
  have := code_standard
  have mI : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.1.1.1 :=
    measurable_fst.fst.fst.fst
  have ms : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.1.1.2 :=
    measurable_fst.fst.fst.snd
  have mA : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.1.2 :=
    measurable_fst.fst.snd
  have mJ : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.2 :=
    measurable_fst.snd
  have myR : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.1 :=
    measurable_snd.fst
  have mt0 : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.2.1 :=
    measurable_snd.snd.fst
  have mT : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.2.2.1 :=
    measurable_snd.snd.snd.fst
  have mG : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.2.2.2.1 :=
    measurable_snd.snd.snd.snd.fst
  have mΦ : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr =>
      p.2.2.2.2.2.1 := measurable_snd.snd.snd.snd.snd.fst
  have mfg : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr =>
      p.2.2.2.2.2.2 := measurable_snd.snd.snd.snd.snd.snd
  have mfI := mfg.fst.fst
  have mκI := mfg.fst.snd
  have mfJ := mfg.snd.fst
  have mκJ := mfg.snd.snd
  have h1 := measurableSet_eq_fun (measurable_outer.comp mJ) (measurable_outer.comp mI)
  have h2 := measurableSet_eq_fun (measurable_gs.comp mJ) ms
  have h3 := measurableSet_lt (measurable_time.comp mI) (measurable_time.comp mJ)
  have h4 := (mJ.prodMk myR) hQr
  have h5 := (mI.prodMk (mfI.prodMk mκI)) measurableSet_Gr
  have h6 := (mJ.prodMk (mfJ.prodMk mκJ)) measurableSet_Gr
  have h7 := measurableSet_CondE mJ mfJ mκJ
  have h8 := measurableSet_CondG mI mA mJ mt0 mT mG mfI mκI
  have h9 := measurableSet_CondP mI mA mJ mT mΦ mfI mκI mfJ mκJ
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter h9)))))))

/-! ### Facts on a marked cut and a line -/

theorem continuousAt_value (z : ℂ) : ContinuousAt value (pt z) := by
  rw [pt, OnePoint.continuousAt_coe]
  exact continuousAt_id

theorem logPoint_strip {I : AnnularCut} {f : Maps} {κ : Code}
    (hval : ∀ z ∈ ann (Real.exp (-I.modulus)), I.map (pt z) = f (clamp (kfun κ I.modulus z)))
    {w : ℂ} (hw : w ∈ strip I.modulus) : I.logPoint w = logCode f κ I.modulus w :=
  hval _ (exp_mem_ann hw)

theorem logCode_tendsto {I : AnnularCut} {f : Maps} {κ : Code}
    (hcont : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus)))))
    (hval : ∀ z ∈ ann (Real.exp (-I.modulus)), I.map (pt z) = f (clamp (kfun κ I.modulus z)))
    {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re < I.modulus) :
    Tendsto (fun m => logCode f κ I.modulus (shiftIn I.modulus w m)) atTop (𝓝 (I.logPoint w)) :=
  ((logPoint_facts I hcont).2 w h0 h1).congr fun m => logPoint_strip hval (shiftIn_mem h0 h1 m)

theorem line_points {I : AnnularCut} {A : Curve} (hs : 0 < I.modulus) (hA : basicLine I A) :
    ∀ q ∈ A.trace, q = pt (value q) ∧ 0 ≤ (value q).re ∧ (value q).re < I.modulus := by
  intro q hq
  rcases hA.2.2.2 hq with h | h
  · obtain ⟨z, hz, rfl⟩ := h
    have hz' : z.re ∈ Ioo 0 I.modulus := hz
    exact ⟨rfl, hz'.1.le, hz'.2⟩
  · obtain ⟨z, hz, rfl⟩ := h
    have hz' : z.re = 0 := hz
    have h1 : (value (pt z)).re = 0 := hz'
    exact ⟨rfl, h1.symm ▸ le_rfl, h1.symm ▸ hs⟩

theorem line_log_continuous {I : AnnularCut} {A : Curve}
    (hcont : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus))))) (hs : 0 < I.modulus)
    (hA : basicLine I A) : ContinuousOn (I.logPoint ∘ value) A.trace := by
  refine (logPoint_facts I hcont).1.comp (fun q hq => ?_) fun q hq =>
    ⟨(line_points hs hA q hq).2.1, (line_points hs hA q hq).2.2⟩
  have h := continuousAt_value (value q)
  rw [← (line_points hs hA q hq).1] at h
  exact h.continuousWithinAt

theorem run_mem_trace (A : Curve) {u : ℝ} (hu : u ∈ unitInterval) : A.run u ∈ A.trace :=
  ⟨u, hu, rfl⟩

/-- The raw curve of the image of the line up to the parameter `T`. -/
theorem map_part {A : Curve} {g : Sph → Sph} (hg : ContinuousOn g A.trace) {T : ℝ}
    (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∃ G : RawCurve, (∀ u : unitInterval, G u = g (A.run (T * u))) ∧
      (A.part 0 T).map g = Curve.ofRaw G := by
  have hmem : ∀ u : unitInterval, T * (u : ℝ) ∈ unitInterval := fun u =>
    ⟨mul_nonneg hT.1.le u.2.1, mul_le_one₀ hT.2.le u.2.1 u.2.2⟩
  set p : RawCurve := IGBlueprint.Lib.CurveMeas.partOf A.rep 0 T with hpdef
  have hp : ∀ u : unitInterval, p u = A.run (T * (u : ℝ)) := by
    intro u
    rw [run_eq]
    show A.rep (IGBlueprint.Lib.CurveMeas.aff 0 T u) = A.rep (projIcc 0 1 _ (T * (u : ℝ)))
    unfold IGBlueprint.Lib.CurveMeas.aff
    rw [zero_add, sub_zero]
  have hpK : ∀ u, p u ∈ A.trace := fun u => by
    rw [hp]
    exact run_mem_trace A (hmem u)
  refine ⟨IGBlueprint.Lib.N17_2Chart.comp g p hg hpK, fun u => ?_, ?_⟩
  · rw [IGBlueprint.Lib.N17_2Chart.comp_apply, hp]
  · rw [IGBlueprint.Lib.CurveMeas.part_eq_partOf]
    exact IGBlueprint.Lib.N17_2Chart.map_ofRaw (isCompact_trace A) hpK hg

theorem finish_part (A : Curve) (a b : ℝ) : (A.part a b).finish = A.run b := by
  have h : ContinuousOn (fun s : ℝ => A.run (a + (b - a) * s)) unitInterval :=
    ((continuous_run A).comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  show (Curve.ofFun fun s => A.run (a + (b - a) * s)).finish = A.run b
  rw [finish_ofFun h]
  congr 1
  ring

theorem eq_of_denseSeq {G G' : RawCurve}
    (h : ∀ n : ℕ, G (denseSeq unitInterval n) = G' (denseSeq unitInterval n)) : G = G' := by
  have h1 : (G : unitInterval → Sph) = G' := by
    refine Continuous.ext_on (denseRange_denseSeq unitInterval) G.continuous G'.continuous ?_
    rintro _ ⟨n, rfl⟩
    exact h n
  exact DFunLike.coe_injective h1

theorem raw_standard : StandardBorelSpace RawCurve := by
  have : CompleteSpace Sph := complete_of_compact
  infer_instance

theorem phi_standard : StandardBorelSpace PhiC := by
  infer_instance

/-! ### The piece -/

theorem growthAnalytic (hR : RayAnalytic) : GrowthAnalytic := by
  obtain ⟨Yr, mYr, sYr, Qr, hQr, hR'⟩ := hR
  have := maps_standard
  have := code_standard
  have : CompleteSpace Sph := complete_of_compact
  have := raw_standard
  have := phi_standard
  refine ⟨Wit Yr, inferInstance, inferInstance, QSet Qr, measurableSet_QSet hQr, ?_⟩
  intro I J s A hI hA
  obtain ⟨fI, κI, hGI, hvalI, -, -, -, -⟩ := ring_forward I hI
  have hsI : 0 < I.modulus := hI.2.2.2.1
  have hcontI : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus)))) :=
    hI.2.2.2.2.1.2
  have hgc : ContinuousOn (I.logPoint ∘ value) A.trace := line_log_continuous hcontI hsI hA
  have hAstart : A.start = pt ((I.driver : ℂ) * Complex.I) := hA.2.1
  have hlim : ∀ q ∈ A.trace, Tendsto
      (fun m => logCode fI κI I.modulus (shiftIn I.modulus (value q) m)) atTop
      (𝓝 ((I.logPoint ∘ value) q)) := fun q hq =>
    logCode_tendsto hcontI hvalI (line_points hsI hA q hq).2.1 (line_points hsI hA q hq).2.2
  constructor
  · rintro ⟨hout, hJ, hmod, htime, hsp, T, hT, hstub, Φ, hΦc, hΦm, hend, htip, hfirst, hsecond⟩
    obtain ⟨fJ, κJ, hGJ, hvalJ, hucJ, htipJ, hstJ, hdisjJ⟩ := ring_forward J hJ
    have hsJ : 0 < J.modulus := hJ.2.2.2.1
    obtain ⟨yR, hyR⟩ := (hR' J hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
      hJ.2.2.2.2.2.2.1 hJ.2.2.2.2.2.2.2.2).1 hJ.2.2.2.2.2.2.2.1
    obtain ⟨⟨t0, ht0, hpart⟩, hne⟩ := hsp
    obtain ⟨G, hG, hmap⟩ := map_part hgc hT
    set Φc : PhiC := ⟨fun p => Φ (wOf J.modulus p),
      hΦc.comp_continuous (continuous_wOf _) fun p => wOf_mem hsJ p⟩ with hΦcdef
    have h : ∀ p, Φc p = Φ (wOf J.modulus p) := fun p => rfl
    have hE : CondE J fJ κJ := ⟨hstJ, (disjoint_iff_far J).1 hdisjJ, (uc_iff hsJ).1 hucJ, htipJ,
      hJ.2.2.2.2.2.2.1⟩
    have hCG : CondG I A J t0 T G fI κI := by
      refine ⟨ht0, hpart, hne, hT, fun n => ?_, hstub.trans (congrArg _ hmap)⟩
      rw [hG]
      exact hlim _ (run_mem_trace A ⟨mul_nonneg hT.1.le (denseSeq unitInterval n).2.1,
        mul_le_one₀ hT.2.le (denseSeq unitInterval n).2.1 (denseSeq unitInterval n).2.2⟩)
    have hCP : CondP I A J T Φc fI κI fJ κJ := by
      refine ⟨(inside_iff hsJ hsI h hΦc).1 fun w hw => (hΦm w hw).1, fun i => ?_,
        (near_iff hsJ h _ _).1 hend, ?_, ?_, ?_⟩
      · have hw := wOf_mem hsJ (denseSeq Dom2 i)
        have h1 := hΦm _ hw
        rw [h, ← logPoint_strip hvalI h1.1, ← logPoint_strip hvalJ hw]
        exact h1.2
      · have h1 := htip
        rw [finish_part] at h1
        exact (near_iff hsJ h _ _).1 h1
      · have htr := (piece_traces I A hT.1.le hT.2.le hAstart).1
        rw [htr] at hfirst
        exact (seg_iff hsJ (sub_nonneg.1 hJ.2.2.2.2.2.2.1.1) h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side1 I) (continuous_side2 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).1 hfirst
      · have htr := (piece_traces I A hT.1.le hT.2.le hAstart).2
        rw [htr] at hsecond
        have hab : J.force ≤ J.driver + fullTurn := by
          have := hJ.2.2.2.2.2.2.1.2
          linarith
        exact (seg_iff hsJ hab h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side3 I) (continuous_side4 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).1 hsecond
    exact ⟨(yR, t0, T, G, Φc, (fI, κI), (fJ, κJ)),
      ⟨hout, hmod, htime, hyR, hGI, hGJ, hE, hCG, hCP⟩⟩
  · rintro ⟨⟨yR, t0, T, G, Φc, ⟨fI', κI'⟩, ⟨fJ, κJ⟩⟩, hq⟩
    obtain ⟨hout, hmod, htime, hyR, hGI', hGJ, hE, hCG, hCP⟩ :
        QCond Qr I J s A yR t0 T G Φc fI' κI' fJ κJ := hq
    have hfEq : fI' = fI := diskGood_unique hGI'.1 hGI'.2.1 hGI.2.1
    subst hfEq
    have hκEq : κI' = κI := annGood_unique hGI'.2.2 hGI.2.2
    subst hκEq
    obtain ⟨hst, hfar, huck, htipk, hforce⟩ := hE
    obtain ⟨ht0, hpart, hne, hT, hγ, hstub⟩ := hCG
    obtain ⟨hin, heq, hend, htip, hfirst, hsecond⟩ := hCP
    have hsJ : 0 < J.modulus := hGJ.2.2.pos
    have hgood : J.outer.good := hout ▸ hI.1
    obtain ⟨hfill, hfc, hs', hext, hlp, hfit, hvalJ⟩ := ring_marked_pre J fJ κJ hGJ hgood hst
      ((disjoint_iff_far J).2 hfar) ((uc_iff hsJ).2 huck) htipk
    have hray := (hR' J hgood hfill hfc hs' hext hlp hforce hfit).2 ⟨yR, hyR⟩
    have hJ : J.marked := ⟨hgood, hfill, hfc, hs', hext, hlp, hforce, hray, hfit⟩
    obtain ⟨G0, hG0, hmap⟩ := map_part hgc hT
    have hGeq : G = G0 := by
      refine eq_of_denseSeq fun n => ?_
      rw [hG0]
      exact tendsto_nhds_unique (hγ n) (hlim _ (run_mem_trace A
        ⟨mul_nonneg hT.1.le (denseSeq unitInterval n).2.1,
          mul_le_one₀ hT.2.le (denseSeq unitInterval n).2.1 (denseSeq unitInterval n).2.2⟩))
    set Φ : ℂ → ℂ := fun w => Φc (qOf J.modulus w) with hΦdef
    have hΦc : ContinuousOn Φ (strip J.modulus) :=
      Φc.continuous.comp_continuousOn (continuousOn_qOf hsJ)
    have h : ∀ p, Φc p = Φ (wOf J.modulus p) := fun p => by
      show Φc p = Φc (qOf J.modulus (wOf J.modulus p))
      rw [qOf_wOf hsJ]
    have hins : ∀ w ∈ strip J.modulus, Φ w ∈ strip I.modulus :=
      (inside_iff hsJ hsI h hΦc).2 hin
    have hcontJ : ContinuousOn J.map (closure (pt '' ann (Real.exp (-J.modulus)))) := hext.2
    have hsub : ∀ (K : AnnularCut), strip K.modulus ⊆ {w : ℂ | 0 ≤ w.re ∧ w.re < K.modulus} :=
      fun K w hw => ⟨le_of_lt hw.1, hw.2⟩
    have hlog : ∀ w ∈ strip J.modulus, I.logPoint (Φ w) = J.logPoint w := by
      intro w hw
      have c1 : Continuous fun p : Dom2 => I.logPoint (Φc p) := by
        refine ((logPoint_facts I hcontI).1.mono (hsub I)).comp_continuous Φc.continuous fun p => ?_
        rw [h]
        exact hins _ (wOf_mem hsJ p)
      have c2 : Continuous fun p : Dom2 => J.logPoint (wOf J.modulus p) :=
        ((logPoint_facts J hcontJ).1.mono (hsub J)).comp_continuous (continuous_wOf _)
          fun p => wOf_mem hsJ p
      have hall : (univ : Set Dom2) ⊆
          {p | I.logPoint (Φc p) = J.logPoint (wOf J.modulus p)} := by
        refine of_denseSeq isOpen_univ (isClosed_eq c1 c2) fun i _ => ?_
        have h1 : Φc (denseSeq Dom2 i) ∈ strip I.modulus := by
          rw [h]
          exact hins _ (wOf_mem hsJ _)
        show I.logPoint (Φc (denseSeq Dom2 i)) = J.logPoint (wOf J.modulus (denseSeq Dom2 i))
        rw [logPoint_strip hvalI h1, logPoint_strip hvalJ (wOf_mem hsJ _)]
        exact heq i
      have h2 : I.logPoint (Φc (qOf J.modulus w)) = J.logPoint (wOf J.modulus (qOf J.modulus w)) :=
        hall (mem_univ _)
      rwa [wOf_qOf hsJ hw] at h2
    have hgrown : I.grownAlong (A.part 0 T) J := by
      refine ⟨Φ, hΦc, fun w hw => ⟨hins w hw, hlog w hw⟩, (near_iff hsJ h _ _).2 hend, ?_, ?_, ?_⟩
      · rw [finish_part]
        exact (near_iff hsJ h _ _).2 htip
      · rw [(piece_traces I A hT.1.le hT.2.le hAstart).1]
        exact (seg_iff hsJ (sub_nonneg.1 hforce.1) h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side1 I) (continuous_side2 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).2 hfirst
      · rw [(piece_traces I A hT.1.le hT.2.le hAstart).2]
        have hab : J.force ≤ J.driver + fullTurn := by
          have := hforce.2
          linarith
        exact (seg_iff hsJ hab h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side3 I) (continuous_side4 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).2 hsecond
    refine ⟨hout, hJ, hmod, htime, ⟨⟨t0, ht0, hpart⟩, hne⟩, T, hT, ?_, hgrown⟩
    rw [hstub, hGeq, ← hmap]

end IGBlueprint.Piece
end Piece

end Part_GrowthAnalytic

section Part_Final
set_option autoImplicit false
noncomputable section

namespace IGBlueprint.QMeas

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Real

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric

theorem measurable_value79 : Measurable (value : Sph → ℂ) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have e : (value : Sph → ℂ) ⁻¹' U = OnePoint.some '' U ∪ ({OnePoint.infty} ∩ {_p | (0:ℂ) ∈ U}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [value]
    | coe z => simp [value]
  rw [e]
  refine ((OnePoint.isOpen_image_coe.2 hU).measurableSet).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact isClosed_singleton.measurableSet

theorem value_pt79 (w : ℂ) : value (pt w) = w := rfl

theorem pt_value79 {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

theorem measurable_cut : Measurable (fun J : AnnularCut =>
    (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) := comap_measurable _

theorem cut_stub : Measurable (fun J : AnnularCut => J.stub) := measurable_cut.snd.fst
theorem cut_modulus : Measurable (fun J : AnnularCut => J.modulus) := measurable_cut.snd.snd.snd.fst
theorem cut_driver : Measurable (fun J : AnnularCut => J.driver) := measurable_cut.snd.snd.snd.snd.fst
theorem cut_force : Measurable (fun J : AnnularCut => J.force) := measurable_cut.snd.snd.snd.snd.snd

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation :=
  Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace OuterObservation := outer_standard

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut :=
  Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace AnnularCut := cut_standard

/-- The part of `lineBefore` that does not read the field. -/
def basicLine (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- PIECE: on a marked cut, "`J` is the cut grown along `A` to level `s`" is an analytic relation. -/
def GrowthAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (Q : Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Y)), MeasurableSet Q ∧
    ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → basicLine I A →
      (I.growthCut A s J ↔ ∃ y, ((((I, s), A), J), y) ∈ Q)

theorem measurableSet_basicLine : ∃ M : Set (AnnularCut × Curve), MeasurableSet M ∧
    ∀ I A, 0 < I.modulus → ((I, A) ∈ M ↔ basicLine I A) := by
  set Z := AnnularCut × Curve
  have hrun : ∀ t : ℝ, Measurable fun q : Z => q.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  have hmod : Measurable fun q : Z => q.1.modulus := cut_modulus.comp measurable_fst
  have hre : ∀ t : ℝ, Measurable fun q : Z => (value (q.2.run t)).re := fun t =>
    Complex.measurable_re.comp (measurable_value79.comp (hrun t))
  have hstart : Measurable fun q : Z => q.1.start false :=
    OnePoint.continuous_coe.measurable.comp
      ((Complex.measurable_ofReal.comp (cut_driver.comp measurable_fst)).mul_const _)
  have htr : MeasurableSet {q : Z | pole ∈ q.2.trace} :=
    measurable_snd (N15_3.measurableSet_mem_trace' pole)
  obtain ⟨DQ, hDQ, hDQd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  refine ⟨{q | q.2.Simple} ∩ {q | q.2.run 0 = q.1.start false} ∩
    ({q | q.2.run 1 ≠ pole} ∩ {q | 0 < (value (q.2.run 1)).re} ∩ {q | (value (q.2.run 1)).re < q.1.modulus}) ∩
    ({q | pole ∈ q.2.trace}ᶜ ∩ ⋃ r : ℚ, ({q : Z | (r : ℝ) < q.1.modulus} ∩ ⋂ t ∈ DQ,
      {q : Z | 0 ≤ (value (q.2.run (t : ℝ))).re ∧ (value (q.2.run (t : ℝ))).re ≤ r})), ?_, fun I A hm => ?_⟩
  · refine (((measurable_snd N15_6P.measurableSet_simple).inter (measurableSet_eq_fun (hrun 0) hstart)).inter
      ((((hrun 1) (measurableSet_singleton pole)).compl.inter (measurableSet_lt measurable_const (hre 1))).inter
        (measurableSet_lt (hre 1) hmod))).inter (htr.compl.inter (MeasurableSet.iUnion fun r => ?_))
    exact (measurableSet_lt measurable_const hmod).inter (MeasurableSet.biInter hDQ fun t _ =>
      (measurableSet_le measurable_const (hre t)).inter (measurableSet_le (hre t) measurable_const))
  have hfin : A.finish ∈ I.strip ↔
      A.run 1 ≠ pole ∧ 0 < (value (A.run 1)).re ∧ (value (A.run 1)).re < I.modulus := by
    constructor
    · rintro ⟨w, hw, he⟩
      change A.run 1 ≠ pole ∧ 0 < (value A.finish).re ∧ (value A.finish).re < I.modulus
      change A.finish ≠ pole ∧ _
      rw [← he, value_pt79]
      exact ⟨OnePoint.coe_ne_infty _, hw.1, hw.2⟩
    · rintro ⟨hn, h0, h1⟩
      exact ⟨value A.finish, ⟨h0, h1⟩, pt_value79 hn⟩
  have htrace : A.trace ⊆ I.strip ∪ I.base ↔ pole ∉ A.trace ∧ ∃ r : ℚ, (r : ℝ) < I.modulus ∧
      ∀ t ∈ DQ, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re ≤ r := by
    have hc : pole ∉ A.trace → Continuous fun t : unitInterval => (value (A.run (t : ℝ))).re := by
      intro hp
      have hn : ∀ t : unitInterval, A.run (t : ℝ) ≠ pole := fun t h' => hp ⟨t, t.2, h'⟩
      refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
      have h1 : ContinuousAt (fun t : unitInterval => A.run (t : ℝ)) t :=
        ((N17_2Window.continuous_run A).comp continuous_subtype_val).continuousAt
      have h2 : ContinuousAt value (A.run (t : ℝ)) := by
        rw [← pt_value79 (hn t)]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact ContinuousAt.comp (f := fun t : unitInterval => A.run (t : ℝ)) h2 h1
    constructor
    · intro h
      have hp : pole ∉ A.trace := fun hp => by
        rcases h hp with ⟨w, -, he⟩ | ⟨w, -, he⟩ <;> exact OnePoint.coe_ne_infty _ he
      have hb : ∀ t : unitInterval, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re < I.modulus := by
        intro t
        have hmem : A.run (t : ℝ) ∈ A.trace := mem_image_of_mem _ t.2
        rcases h hmem with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
        all_goals rw [← he, value_pt79]
        · exact ⟨hw.1.le, hw.2⟩
        · exact ⟨le_of_eq hw.symm, lt_of_eq_of_lt hw hm⟩
      obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc hp).continuousOn
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (hb t₀).2
      exact ⟨hp, r, hr2, fun t _ => ⟨(hb t).1, (ht₀ (mem_univ t)).trans hr1.le⟩⟩
    · rintro ⟨hp, r, hr, h⟩
      have hcl : IsClosed {t : unitInterval | 0 ≤ (value (A.run (t : ℝ))).re ∧
          (value (A.run (t : ℝ))).re ≤ (r : ℝ)} :=
        (isClosed_le continuous_const (hc hp)).inter (isClosed_le (hc hp) continuous_const)
      rintro _ ⟨t, ht, rfl⟩
      have h3 := (hcl.closure_subset_iff.2 fun d hd => h d hd) (hDQd ⟨t, ht⟩)
      have h4 := pt_value79 (x := A.run t) (fun h' => hp ⟨t, ht, h'⟩)
      rcases h3.1.eq_or_lt with h0 | h0
      · exact Or.inr ⟨_, h0.symm, h4⟩
      · exact Or.inl ⟨_, ⟨h0, h3.2.trans_lt hr⟩, h4⟩
  unfold basicLine
  rw [hfin, htrace]
  simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩
    exact ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
  · rintro ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩

end IGBlueprint.QMeas

namespace IGBlueprint.Cut79

open IGBlueprint IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.QMeas IGBlueprint.Lib
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [local instance] N24_5.sph_borel'

/-- a function that is fixed by a measurable map on a Borel set factors through it, measurably -/
theorem exists_measurable_of_analytic79 {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {B : Set β} (hB : MeasurableSet B) (pr : β → α) (hpr : Measurable pr) (f : β → ℝ)
    (hf : Measurable f) (huniq : ∀ b ∈ B, ∀ b' ∈ B, pr b = pr b' → f b = f b') :
    ∃ g : α → ℝ, Measurable g ∧ ∀ b ∈ B, g (pr b) = f b := by
  classical
  letI := upgradeStandardBorel α
  have hsep : ∀ q : ℚ, ∃ U : Set α, pr '' (B ∩ {b | f b < q}) ⊆ U ∧
      Disjoint (pr '' (B ∩ {b | (q : ℝ) ≤ f b})) U ∧ MeasurableSet U := by
    intro q
    have h1 : AnalyticSet (pr '' (B ∩ {b | f b < q})) :=
      (hB.inter (measurableSet_lt hf measurable_const)).analyticSet_image hpr
    have h2 : AnalyticSet (pr '' (B ∩ {b | (q : ℝ) ≤ f b})) :=
      (hB.inter (measurableSet_le measurable_const hf)).analyticSet_image hpr
    refine h1.measurablySeparable h2 ?_
    rw [disjoint_left]
    rintro a ⟨b, ⟨hb, hq⟩, rfl⟩ ⟨b', ⟨hb', hq'⟩, e⟩
    rw [mem_setOf_eq, huniq b' hb' b hb e] at hq'
    exact absurd (lt_of_lt_of_le hq hq') (lt_irrefl _)
  choose U h1 h2 h3 using hsep
  set g : α → EReal := fun c => ⨅ q : ℚ, if c ∈ U q then ((q : ℝ) : EReal) else ⊤ with hg
  refine ⟨fun c => (g c).toReal, ?_, fun b hb => ?_⟩
  · exact (Measurable.iInf fun q => Measurable.ite (h3 q) measurable_const measurable_const).ereal_toReal
  have : g (pr b) = (f b : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hy
      refine le_trans (iInf_le _ q) ?_
      have : pr b ∈ U q := h1 q (mem_image_of_mem _ ⟨hb, EReal.coe_lt_coe_iff.1 hq1⟩)
      simp only [this, if_true]
      exact hq2.le
    · split_ifs with h
      · refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun hlt => ?_)
        exact disjoint_left.1 (h2 q) (mem_image_of_mem _ ⟨hb, hlt.le⟩) h
      · exact le_top
  show (g (pr b)).toReal = f b
  rw [this, EReal.toReal_coe]

theorem measurableSet_inner79 : MeasurableSet {A : Curve | Inner A} := by
  have hre : ∀ t : ℝ, Measurable fun A : Curve => (value (A.run t)).re := fun t =>
    Complex.measurable_re.comp (measurable_value79.comp
      (N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_id)))
  have e : {A : Curve | Inner A} = ⋂ a : ℚ, ⋂ b : ℚ, ⋂ (_ : 0 ≤ a), ⋂ (_ : a < b), ⋂ (_ : b ≤ 1),
      ⋃ c : ℚ, {A : Curve | a < c ∧ c < b ∧ 0 < (value (A.run c)).re} := by
    ext A
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    rfl
  rw [e]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun c =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (hre _)))

/-- the inner times of a part of a line are dense if those of the line are -/
theorem dense_part79 {A : Curve} (h : Inner A) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c, u < c ∧ c < v ∧ 0 < (value ((A.part 0 T).run c)).re := by
  intro u v hu huv hv
  have hT' : T ∈ unitInterval := ⟨hT.1.le, hT.2.le⟩
  obtain ⟨c, h1, h2, h3⟩ := h.real (u := T * u) (v := T * v) (mul_nonneg hT.1.le hu)
    (mul_lt_mul_of_pos_left huv hT.1) (by nlinarith [hT.2, hT.1])
  refine ⟨c / T, (lt_div_iff₀ hT.1).2 (by linarith), (div_lt_iff₀ hT.1).2 (by linarith), ?_⟩
  have hc : c / T ∈ unitInterval := ⟨div_nonneg (le_trans (mul_nonneg hT.1.le hu) h1.le) hT.1.le,
    (div_le_one hT.1).2 (le_trans h2.le (by nlinarith [hT.1]))⟩
  have e : (A.part 0 T).run (c / T) = A.run c := by
    have a := N17_2Chart.run_coe (A.part 0 T) ⟨c / T, hc⟩
    have b := N17_2Chart.run_coe A (N1_1.scaleI ⟨T, hT'⟩ ⟨c / T, hc⟩)
    have e' : (N1_1.scaleI ⟨T, hT'⟩ ⟨c / T, hc⟩ : ℝ) = c := mul_div_cancel₀ c hT.1.ne'
    rw [e'] at b
    rw [b]
    refine a.trans ?_
    rw [N1_1.rep_part A hT']
    rfl
  rw [e]; exact h3

/-- on a marked cut, a grown cut is fixed by its stub -/
theorem same_growth79 (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (s : ℝ) (A A' : Curve) (J J' : AnnularCut)
    (hA : basicLine I A) (hA' : basicLine I A') (hN : Inner A) (hN' : Inner A')
    (hg : I.growthCut A s J) (hg' : I.growthCut A' s J') (hst : J.stub = J'.stub) : J = J' := by
  obtain ⟨ho, hm, hmod, -, -, T, hT, hstub, hg⟩ := hg
  obtain ⟨ho', hm', hmod', -, -, T', hT', hstub', hg'⟩ := hg'
  obtain ⟨l1, l2, l3, -, l5, -, l7, -, l9, l10⟩ := IGBlueprint.QGrow.line_facts I J A T hI hA hT hstub
  obtain ⟨r1, -, r3, -, r5, -, r7, -, r9, r10⟩ := IGBlueprint.QGrow.line_facts I J' A' T' hI hA' hT' hstub'
  have r2 := (IGBlueprint.QGrow.line_facts I J' A' T' hI hA' hT' hstub').2.1
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have hM : I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) =
      I.stub.join ((A'.part 0 T').map (I.logPoint ∘ value)) := hstub.symm.trans (hst.trans hstub')
  have hL : 0 < N1_1.Lc (I.stub.join ((A.part 0 T).map (I.logPoint ∘ value))) := by
    rw [← hstub]
    obtain ⟨e, he1, he2⟩ := hm.2.2.2.2.2.2.2.1
    rw [he2.1]
    exact Lc_pos79 (prefix_nontrivial79 he1 _)
  have hMM := join_left_cancel79 l10 r10 hL hM
  have hB : (A.part 0 T).Simple := fun a ha b hb e => l2 ha hb (congrArg value e)
  have hB' : (A'.part 0 T').Simple := fun a ha b hb e => r2 ha hb (congrArg value e)
  have hinj : ∀ w ∈ IGBlueprint.Lib.N79_1RingEdge.strip I.modulus, ∀ w' : ℂ, w'.re ∈ Ico 0 I.modulus →
      I.logPoint w' = I.logPoint w → ∃ n : ℤ, w' = w + n * IGBlueprint.Lib.N79_1RingEdge.τ := by
    intro w hw w' hw' e
    by_cases h0 : w'.re = 0
    · have h1 : I.logPoint w' ∈ I.stub.trace := sI.edge w' h0
      rw [e] at h1
      have h2 : I.stub.trace ⊆ I.fill := fun q hq h => connectedComponentIn_subset _ _ h hq
      exact absurd (h2 h1) (sI.mem w hw).2
    · exact (sI.inj w hw w' ⟨lt_of_le_of_ne hw'.1 (Ne.symm h0), hw'.2⟩).1 (congrArg value e.symm)
  have hBB : A.part 0 T = A'.part 0 T' :=
    lift_unique79 (g := I.logPoint) hB hB' l1 r1 l3 r3 l5 r5 (l7.trans r7.symm) l9 r9 hinj
      (dense_part79 hN hT) (dense_part79 hN' hT') hMM
  rw [← hBB] at hg' hstub'
  have htime : J.time = J'.time := by
    obtain ⟨e, he1, he2⟩ := hm.2.2.2.2.2.2.2.1
    obtain ⟨e', he1', he2'⟩ := hm'.2.2.2.2.2.2.2.1
    exact IGBlueprint.QGrow.time_det e e' _ _ he1 he1' (he2.1.symm.trans (hst.trans he2'.1))
  have hf := hm.2.2.2.2.2.2.1
  have hf' := hm'.2.2.2.2.2.2.1
  have hJm : 0 < J.modulus := hm.2.2.2.1
  have houter : J.outer = J'.outer := ho.trans ho'.symm
  have hmods : J.modulus = J'.modulus := hmod.trans hmod'.symm
  obtain ⟨o, st, t, md, d, f⟩ := J
  obtain ⟨o', st', t', md', d', f'⟩ := J'
  dsimp only at houter hst htime hmods
  subst houter hst htime hmods
  obtain ⟨Φ, c1, v1, m1, d1, a1, b1⟩ := hg
  obtain ⟨Φ', c2, v2, m2, d2, a2, b2⟩ := hg'
  have hEq := IGBlueprint.QGrow.phi_unique I ⟨o, st, t, md, d, f⟩ hI hJm Φ Φ' c1 c2 v1 v2 m1 m2
  have tr : ∀ (x : ℂ) (l : Filter ℂ), Tendsto Φ' (𝓝[AnnularCut.openStrip ⟨o, st, t, md, d, f⟩] x) l →
      Tendsto Φ (𝓝[AnnularCut.openStrip ⟨o, st, t, md, d, f⟩] x) l := fun x l h =>
    h.congr' (eventually_nhdsWithin_of_forall fun z hz => (hEq hz).symm)
  have hdd : d = d' := IGBlueprint.QGrow.tip_one I ⟨o, st, t, md, d, f⟩ A T Φ d d' hI hA hT hm ho hstub c1 v1 m1 d1
    (tr _ _ d2)
  subst hdd
  have hff : f = f' := by
    refine IGBlueprint.QGrow.force_one I ⟨o, st, t, md, d, f⟩ A T Φ f f' hI hsep hA hT hm ho hstub c1 v1 m1 d1
      ⟨by show d ≤ f; linarith [hf.1], by show f ≤ d + fullTurn; linarith [hf.2]⟩
      ⟨by show d ≤ f'; linarith [hf'.1], by show f' ≤ d + fullTurn; linarith [hf'.2]⟩ ⟨a1, b1⟩ ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, h⟩ := a2 y hy
      exact ⟨z, hz, tr _ _ h⟩
    · intro y hy
      obtain ⟨z, hz, h⟩ := b2 y hy
      exact ⟨z, hz, tr _ _ h⟩
  subst hff
  rfl

theorem prefix_trace79 {e : PlaneRay} (hg : e.generated) (s : ℝ) : (e.prefixTo s).trace = pt '' e.trace s := by
  rw [N26_1.prefixTo_eq_ofRaw_of_geometricTo (hg s), N15_3G1Cut.trace_ofRaw, N30_1PrefixParts.range_prefixRaw]
  rfl

/-- the driver and the force of the grown cut are measurable functions of the record -/
theorem cutMarksMeas (p : PairParameters) (hp : p.good) (hGA : GrowthAnalytic) : CutMarksMeas p := by
  intro I hI hsep s hs τ hτ
  have ht := tipRead_of_marked hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨S, hS, hSe⟩ := cutStubMeas p hp I hI hsep s hs τ hτ
  obtain ⟨Y, mY, sY, Q, hQm, hQ⟩ := hGA
  obtain ⟨M, hMm, hM⟩ := measurableSet_basicLine
  set B : Set ((AnnularCut × Curve) × Y) :=
    {b | (I, b.1.2) ∈ M ∧ Inner b.1.2 ∧ ((((I, s), b.1.2), b.1.1), b.2) ∈ Q} with hB
  have h2 : Measurable fun b : (AnnularCut × Curve) × Y => b.1.2 := measurable_snd.comp measurable_fst
  have h1 : Measurable fun b : (AnnularCut × Curve) × Y => b.1.1 := measurable_fst.comp measurable_fst
  have hBm : MeasurableSet B :=
    ((measurable_const.prodMk h2) hMm).inter ((h2 measurableSet_inner79).inter
      ((((measurable_const.prodMk h2).prodMk h1).prodMk measurable_snd) hQm))
  have huniq : ∀ b ∈ B, ∀ b' ∈ B, b.1.1.stub = b'.1.1.stub → b.1.1 = b'.1.1 := by
    intro b hb b' hb' e
    have l1 : basicLine I b.1.2 := (hM I _ hm).1 hb.1
    have l1' : basicLine I b'.1.2 := (hM I _ hm).1 hb'.1
    exact same_growth79 I hI hsep s _ _ _ _ l1 l1' hb.2.1 hb'.2.1 ((hQ I _ s _ hI l1).2 ⟨_, hb.2.2⟩)
      ((hQ I _ s _ hI l1').2 ⟨_, hb'.2.2⟩) e
  have hstubm : Measurable fun b : (AnnularCut × Curve) × Y => b.1.1.stub := cut_stub.comp h1
  obtain ⟨D0, hD0, hD⟩ := exists_measurable_of_analytic79 hBm _ hstubm (fun b => b.1.1.driver)
    (cut_driver.comp h1) fun b hb b' hb' e => congrArg (fun J : AnnularCut => J.driver) (huniq b hb b' hb' e)
  obtain ⟨F0, hF0, hF⟩ := exists_measurable_of_analytic79 hBm _ hstubm (fun b => b.1.1.force)
    (cut_force.comp h1) fun b hb b' hb' e => congrArg (fun J : AnnularCut => J.force) (huniq b hb b' hb' e)
  refine ⟨D0 ∘ S, F0 ∘ S, hD0.comp hS, hF0.comp hS, ?_⟩
  set x : ℕ → ℝ := fun n => I.modulus * (1 - 1 / ((n : ℝ) + 2)) with hx
  have hxm : ∀ n, x n ∈ Ioo 0 I.modulus := by
    intro n
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    refine ⟨mul_pos hm (by linarith), ?_⟩
    calc x n < I.modulus * 1 := mul_lt_mul_of_pos_left (by linarith) hm
      _ = I.modulus := mul_one _
  have hruns : ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ n, ∃ G : Curve, basicLine I G ∧
      G.finish ∈ IGBlueprint.QLines.level (x n) ∧ RefRuns I (x n) r G := by
    rw [ae_all_iff]
    intro n
    obtain ⟨G, -, hG⟩ := ref_curve_runs p I hp hI hsep ht (x n) (hxm n)
    filter_upwards [hG] with r hr
    exact ⟨G r, ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩, hr.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxf : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hsep ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  have hgen := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
    (v := refForce I) hp.1.1 hρ hxf
  filter_upwards [hSe, hτ.2, hruns, show ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W from hgen,
    ref_glue p I hp hI hsep ht] with r hSr hτr hr hAll hglue
  obtain ⟨-, J, hJ⟩ := hτr
  refine ⟨J, hJ, ?_⟩
  have hstub := hSr J hJ
  have hW : Continuous r.W := hAll.cont
  have hgW : ∀ t, diskGenerated r.W t := fun t => by
    have h := hAll.gen 0 t
    have e : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := funext fun u => by
      unfold IGBlueprint.Lib.RadSew.shiftW; rw [zero_add]
    rwa [e] at h
  have htip : Continuous (radialTip r.W) := by
    have h := hAll.tip 0
    have e : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := funext fun u => by
      unfold IGBlueprint.Lib.RadSew.shiftW; rw [zero_add]
    rwa [e] at h
  obtain ⟨A, hA, ho, hJm, hmod, htime, hpre, hjoin, hgr⟩ := hJ
  obtain ⟨hτ0, Pt, hPc, -, hPp, hPin, -, hAe⟩ := hA
  obtain ⟨u0, hu0, hu0max⟩ : ∃ u0 ∈ Icc 0 (τ r), ∀ u ∈ Icc 0 (τ r), (Pt u).re ≤ (Pt u0).re := by
    obtain ⟨u0, hu0, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : (0 : ℝ≥0) ≤ τ r))
      (Complex.continuous_re.comp_continuousOn hPc)
    exact ⟨u0, hu0, fun u hu => h hu⟩
  have hu0m : (Pt u0).re < I.modulus := (hPp u0 hu0.2).1.2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Pt u0).re < x n := by
    have hd : 0 < I.modulus - (Pt u0).re := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (I.modulus / (I.modulus - (Pt u0).re))
    refine ⟨n, ?_⟩
    have h1 : I.modulus < n * (I.modulus - (Pt u0).re) := by
      rwa [div_lt_iff₀ hd] at hn
    have h2 : I.modulus * (1 / ((n : ℝ) + 2)) < I.modulus - (Pt u0).re := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have e : x n = I.modulus - I.modulus * (1 / ((n : ℝ) + 2)) := by rw [hx]; ring
    rw [e]; linarith
  obtain ⟨G, hGb, hfin, σ, hσ, Qt, hQc, hQi, hQp, hQin, -, hGe, hjoinQ⟩ := hr n
  have htr1 : ∀ T, T ≤ τ r → Traces I r T Pt := fun T hT =>
    ⟨hPc.mono (Icc_subset_Icc_right hT), fun u hu h0 => (hPp u (hu.trans hT)).2 h0,
      fun u hu => hPin u (hu.trans hT)⟩
  have htr2 : ∀ T, T ≤ σ → Traces I r T Qt := fun T hT =>
    ⟨hQc.mono (Icc_subset_Icc_right hT), fun u hu h0 => (hQp u (hu.trans hT)).2 h0,
      fun u hu => hQin u (hu.trans hT)⟩
  have hlt : τ r < σ := by
    refine lt_of_not_ge fun hle => ?_
    have heq := traces_unique hI hσ hW hgW htip (htr1 σ hle) (htr2 σ le_rfl) ⟨zero_le, le_rfl⟩
    have hQs : (Qt σ).re = x n := by
      have hcont : ContinuousOn (fun v : ℝ => pt (Qt (v.toNNReal * σ))) unitInterval := by
        refine (OnePoint.continuous_coe (X := ℂ)).comp_continuousOn (hQc.comp
          ((continuous_real_toNNReal.mul continuous_const).continuousOn) fun v hv => ?_)
        refine ⟨zero_le, ?_⟩
        have : v.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using hv.2)
        calc v.toNNReal * σ ≤ 1 * σ := mul_le_mul_left this σ
          _ = σ := one_mul _
      have hf : G.finish = pt (Qt σ) := by
        rw [hGe, IGBlueprint.Lib.N27_5.finish_ofFun' hcont]
        simp
      rw [hf] at hfin
      obtain ⟨z, hz, hze⟩ := hfin
      have : z = Qt σ := OnePoint.coe_injective hze
      rw [← this]; exact hz
    have h2 := hu0max σ ⟨zero_le, hle⟩
    rw [heq, hQs] at h2
    linarith
  have heq := traces_unique hI hτ0 hW hgW htip (htr1 (τ r) le_rfl) (htr2 (τ r) hlt.le)
  have hAQ : A = Curve.ofFun fun v => pt (Qt (v.toNNReal * τ r)) := by
    rw [hAe]
    refine ofFun_congrI fun v => ?_
    have h1 : (v : ℝ).toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using v.2.2)
    have h2 : (v : ℝ).toNNReal * τ r ≤ τ r := by
      calc (v : ℝ).toNNReal * τ r ≤ 1 * τ r := mul_le_mul_left h1 _
        _ = τ r := one_mul _
    exact congrArg pt (heq ⟨zero_le, h2⟩)
  -- the reference line `G` and the piece of it that is `A`
  set g : ℝ → Sph := fun v => pt (Qt (v.toNNReal * σ)) with hg
  have hmem : ∀ v ∈ unitInterval, v.toNNReal * σ ∈ Icc 0 σ := by
    intro v hv
    refine ⟨zero_le, ?_⟩
    have : v.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using hv.2)
    calc v.toNNReal * σ ≤ 1 * σ := mul_le_mul_left this σ
      _ = σ := one_mul _
  have hgc : ContinuousOn g unitInterval :=
    (OnePoint.continuous_coe (X := ℂ)).comp_continuousOn
      (hQc.comp ((continuous_real_toNNReal.mul continuous_const).continuousOn) hmem)
  have hgi : InjOn g unitInterval := by
    intro a ha b hb e
    have h1 := hQi (hmem a ha) (hmem b hb) (OnePoint.coe_injective e)
    exact (Real.toNNReal_eq_toNNReal_iff ha.1 hb.1).1 (mul_right_cancel₀ hσ.ne' h1)
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_5.run_param hgc hgi
  have hGrun : ∀ c : unitInterval, G.run c = pt (Qt ((φ c : ℝ).toNNReal * σ)) := fun c => by
    rw [hGe]; exact hφ c
  have hφ0 : φ 0 = 0 := φ.map_bot
  have hσr : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hτr0 : (0 : ℝ) < τ r := by exact_mod_cast hτ0
  have hτσ : (τ r : ℝ) < σ := by exact_mod_cast hlt
  have hρm : (τ r : ℝ) / σ ∈ unitInterval := ⟨by positivity, (div_le_one hσr).2 hτσ.le⟩
  set w0 : unitInterval := ⟨(τ r : ℝ) / σ, hρm⟩ with hw0
  have hw00 : (0 : unitInterval) < w0 := by
    show (0 : ℝ) < (τ r : ℝ) / σ
    positivity
  have hw01 : w0 < 1 := by
    show (τ r : ℝ) / σ < 1
    exact (div_lt_one hσr).2 hτσ
  have hT0 : (0 : unitInterval) < φ.symm w0 := by
    have := φ.symm.strictMono hw00
    rwa [show φ.symm 0 = 0 from φ.symm.map_bot] at this
  have hT1 : φ.symm w0 < 1 := by
    have := φ.symm.strictMono hw01
    rwa [show φ.symm 1 = 1 from φ.symm.map_top] at this
  set T : ℝ := (φ.symm w0 : ℝ) with hTdef
  have hT : T ∈ Ioo (0 : ℝ) 1 := ⟨hT0, hT1⟩
  have hpart : G.part 0 T = A := by
    have h := IGBlueprint.Lib.N27_5.part_ofFun_param hgc hφ (r := 0) (s := φ.symm w0) hT0
    rw [hφ0, φ.apply_symm_apply] at h
    rw [hGe, hAQ]
    refine h.trans (ofFun_congrI fun v => ?_)
    show pt (Qt ((((0 : unitInterval) : ℝ) + ((w0 : ℝ) - ((0 : unitInterval) : ℝ)) * v).toNNReal * σ)) =
      pt (Qt ((v : ℝ).toNNReal * τ r))
    have e : (((0 : unitInterval) : ℝ) + ((w0 : ℝ) - ((0 : unitInterval) : ℝ)) * v).toNNReal * σ =
        (v : ℝ).toNNReal * τ r := by
      have h0 : (((0 : unitInterval) : ℝ)) = 0 := rfl
      rw [h0, zero_add, sub_zero]
      apply NNReal.eq
      have hv : (0 : ℝ) ≤ v := v.2.1
      have hp : (0 : ℝ) ≤ (w0 : ℝ) * v := mul_nonneg w0.2.1 hv
      rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ hp, Real.coe_toNNReal _ hv]
      show (τ r : ℝ) / σ * v * σ = v * τ r
      field_simp
    rw [e]
  have hgrow : I.growthCut G s J :=
    ⟨ho, hJm, hmod, htime, hpre, T, hT, by rw [hpart]; exact hjoin, by rw [hpart]; exact hgr⟩
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have hG0 : Qt 0 = I.driver * Complex.I := by
    have e1 : G.run 0 = pt (Qt 0) := by
      have := hGrun 0
      rw [hφ0] at this
      simpa using this
    have e2 : G.run 0 = pt (I.driver * Complex.I) := hGb.2.1.trans rfl
    exact OnePoint.coe_injective (e1.symm.trans e2)
  have hin : Inner G := by
    intro a b ha hab hb
    by_contra hcon
    set f : unitInterval → ℝ := fun c => (Qt ((φ c : ℝ).toNNReal * σ)).re with hf
    have hGre : ∀ c : unitInterval, (value (G.run c)).re = f c := fun c => by rw [hGrun]; rfl
    have hfc : Continuous f := Complex.continuous_re.comp (hQc.comp_continuous
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp φ.continuous)).mul continuous_const)
      fun c => hmem _ (φ c).2)
    have hnn : ∀ c : unitInterval, 0 ≤ f c := fun c => (hQp _ (hmem _ (φ c).2).2).1.1
    set H : ℝ → ℝ := Set.IccExtend (zero_le_one' ℝ) f with hH
    have hHc : Continuous H := hfc.Icc_extend'
    have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hzero : ∀ c : unitInterval, (a : ℝ) < c → (c : ℝ) < b → f c = 0 := by
      intro c hc1 hc2
      refine le_antisymm (le_of_not_gt fun hpos => ?_) (hnn c)
      have hO : IsOpen (Ioo (a : ℝ) b ∩ H ⁻¹' Ioi 0) := isOpen_Ioo.inter (isOpen_Ioi.preimage hHc)
      have hcO : (c : ℝ) ∈ Ioo (a : ℝ) b ∩ H ⁻¹' Ioi 0 := by
        refine ⟨⟨hc1, hc2⟩, ?_⟩
        rw [mem_preimage, hH, Set.IccExtend_of_mem _ _ c.2]
        exact hpos
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hO ⟨_, hcO⟩
      have hqI : (q : ℝ) ∈ unitInterval := ⟨ha0.trans hq.1.1.le, hq.1.2.le.trans hb1⟩
      refine hcon ⟨q, by exact_mod_cast hq.1.1, by exact_mod_cast hq.1.2, ?_⟩
      rw [hGre ⟨q, hqI⟩]
      have := hq.2
      rwa [mem_preimage, hH, Set.IccExtend_of_mem _ _ hqI] at this
    set m1 : ℝ := a + (b - a) / 3 with hm1
    set m2 : ℝ := a + 2 * (b - a) / 3 with hm2
    have hm1I : m1 ∈ unitInterval := ⟨by rw [hm1]; linarith, by rw [hm1]; linarith⟩
    have hm2I : m2 ∈ unitInterval := ⟨by rw [hm2]; linarith, by rw [hm2]; linarith⟩
    set c1 : unitInterval := ⟨m1, hm1I⟩ with hc1
    set c2 : unitInterval := ⟨m2, hm2I⟩ with hc2
    set u1 : ℝ≥0 := (φ c1 : ℝ).toNNReal * σ with hu1
    set u2 : ℝ≥0 := (φ c2 : ℝ).toNNReal * σ with hu2
    have hu1r : (u1 : ℝ) = (φ c1 : ℝ) * σ := by rw [hu1, NNReal.coe_mul, Real.coe_toNNReal _ (φ c1).2.1]
    have hu2r : (u2 : ℝ) = (φ c2 : ℝ) * σ := by rw [hu2, NNReal.coe_mul, Real.coe_toNNReal _ (φ c2).2.1]
    have h12c : c1 < c2 := by
      show m1 < m2
      rw [hm1, hm2]; linarith
    have h01c : (0 : unitInterval) < c1 := by
      show (0 : ℝ) < m1
      rw [hm1]; linarith
    have h12 : u1 < u2 := by
      rw [← NNReal.coe_lt_coe, hu1r, hu2r]
      exact mul_lt_mul_of_pos_right (φ.strictMono h12c) hσr
    have hu10 : 0 < u1 := by
      rw [← NNReal.coe_lt_coe, hu1r]
      have h : (0 : ℝ) < φ c1 := by
        have := φ.strictMono h01c
        rwa [hφ0] at this
      exact mul_pos h hσr
    have hu2σ : u2 ≤ σ := (hmem _ (φ c2).2).2
    have hz : ∀ v ∈ Icc u1 u2, (Qt v).re = 0 := by
      intro v hv
      have hv1 : (u1 : ℝ) ≤ v := by exact_mod_cast hv.1
      have hv2 : (v : ℝ) ≤ u2 := by exact_mod_cast hv.2
      have hvI : (v : ℝ) / σ ∈ unitInterval :=
        ⟨by positivity, (div_le_one hσr).2 (hv2.trans (by exact_mod_cast hu2σ))⟩
      set w : unitInterval := ⟨(v : ℝ) / σ, hvI⟩ with hw
      have h1 : c1 ≤ φ.symm w := by
        rw [OrderIso.le_symm_apply]
        show (φ c1 : ℝ) ≤ (v : ℝ) / σ
        rw [le_div_iff₀ hσr, ← hu1r]; exact hv1
      have h2 : φ.symm w ≤ c2 := by
        rw [OrderIso.symm_apply_le]
        show (v : ℝ) / σ ≤ (φ c2 : ℝ)
        rw [div_le_iff₀ hσr, ← hu2r]; exact hv2
      have h3 : (a : ℝ) < (φ.symm w : ℝ) := lt_of_lt_of_le (show (a : ℝ) < m1 by rw [hm1]; linarith) h1
      have h4 : (φ.symm w : ℝ) < b := lt_of_le_of_lt h2 (show m2 < (b : ℝ) by rw [hm2]; linarith)
      have h5 := hzero _ h3 h4
      have e : (φ (φ.symm w) : ℝ).toNNReal * σ = v := by
        rw [φ.apply_symm_apply]
        apply NNReal.eq
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hvI.1]
        exact div_mul_cancel₀ _ hσr.ne'
      rw [hf] at h5
      simpa only [e] using h5
    have htrace : ∀ u : ℝ≥0, 0 < u → u ≤ σ →
        (I.stub.join ((Curve.ofFun fun s => pt (Qt (s.toNNReal * u))).map (I.logPoint ∘ value))).trace
          = I.stub.trace ∪ (fun v => I.logPoint (Qt v)) '' Icc 0 u := by
      intro u hu huσ
      set C := Curve.ofFun fun s => pt (Qt (s.toNNReal * u)) with hC
      have hmemu : ∀ v ∈ unitInterval, v.toNNReal * u ∈ Icc 0 u := by
        intro v hv
        refine ⟨zero_le, ?_⟩
        have : v.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by simpa using hv.2)
        calc v.toNNReal * u ≤ 1 * u := mul_le_mul_left this u
          _ = u := one_mul _
      have hCc : ContinuousOn (fun s : ℝ => pt (Qt (s.toNNReal * u))) unitInterval :=
        (OnePoint.continuous_coe (X := ℂ)).comp_continuousOn
          (hQc.comp ((continuous_real_toNNReal.mul continuous_const).continuousOn)
            fun v hv => ⟨zero_le, (hmemu v hv).2.trans huσ⟩)
      have hCt : C.trace = (fun v => pt (Qt v)) '' Icc 0 u := by
        rw [hC, IGBlueprint.Lib.N5_2.trace_ofFun hCc]
        apply Subset.antisymm
        · rintro _ ⟨s, hs, rfl⟩
          exact ⟨_, hmemu s hs, rfl⟩
        · rintro _ ⟨v, hv, rfl⟩
          have hur : (0 : ℝ) < u := by exact_mod_cast hu
          refine ⟨(v : ℝ) / u, ⟨by positivity, (div_le_one hur).2 (by exact_mod_cast hv.2)⟩, ?_⟩
          have e : ((v : ℝ) / u).toNNReal * u = v := by
            apply NNReal.eq
            rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
            exact div_mul_cancel₀ _ hur.ne'
          show pt (Qt (((v : ℝ) / u).toNNReal * u)) = pt (Qt v)
          rw [e]
      have hre : ∀ v ∈ Icc 0 u, (Qt v).re ∈ Icc 0 I.modulus := fun v hv =>
        ⟨(hQp v (hv.2.trans huσ)).1.1, (hQp v (hv.2.trans huσ)).1.2.trans (hxm n).2.le⟩
      have hfc : ContinuousOn (I.logPoint ∘ value) C.trace := by
        rw [hCt]
        refine sI.cont.comp (fun q hq => ?_) (fun q hq => ?_)
        · obtain ⟨v, -, rfl⟩ := hq
          exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
        · obtain ⟨v, hv, rfl⟩ := hq
          exact hre v hv
      have hK : IsCompact C.trace := IGBlueprint.QGrow.isCompact_trace79 C
      have hjs : I.stub.finish = (C.map (I.logPoint ∘ value)).start := by
        have hCs : C.start = pt (Qt 0) := by
          have h := IGBlueprint.Lib.N27_5.run_param hCc ?_
          · obtain ⟨ψ, hψ⟩ := h
            have h0 := hψ 0
            rw [show ψ 0 = 0 from ψ.map_bot] at h0
            have h1 : C.start = C.run ((0 : unitInterval) : ℝ) := rfl
            rw [h1, hC, h0]
            simp
          · intro a ha b hb e
            have h1 := hQi ⟨zero_le, (hmemu a ha).2.trans huσ⟩ ⟨zero_le, (hmemu b hb).2.trans huσ⟩
              (OnePoint.coe_injective e)
            exact (Real.toNNReal_eq_toNNReal_iff ha.1 hb.1).1 (mul_right_cancel₀ hu.ne' h1)
        rw [IGBlueprint.Lib.N27_4.start_map_eq hK subset_rfl hfc, hCs, hG0]
        exact hI.2.2.2.2.2.1.symm
      rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join hjs, IGBlueprint.QGrow.trace_map' C _ hfc, hCt, image_image]
      rfl
    have hpre12 : ((gluedRay I r).prefixTo (I.time + u1)).trace = ((gluedRay I r).prefixTo (I.time + u2)).trace := by
      have hu20 : 0 < u2 := hu10.trans h12
      rw [← hjoinQ u1 ⟨hu10, h12.le.trans hu2σ⟩, ← hjoinQ u2 ⟨hu20, hu2σ⟩, htrace u1 hu10 (h12.le.trans hu2σ),
        htrace u2 hu20 hu2σ]
      refine Subset.antisymm (union_subset_union_right _ (image_mono (Icc_subset_Icc_right h12.le)))
        (union_subset subset_union_left ?_)
      rintro _ ⟨v, hv, rfl⟩
      rcases le_total v u1 with h | h
      · exact Or.inr ⟨v, ⟨hv.1, h⟩, rfl⟩
      · exact Or.inl (sI.edge _ (hz v ⟨h, hv.2⟩))
    rw [prefix_trace79 hglue.1, prefix_trace79 hglue.1] at hpre12
    have h3 := (image_eq_image OnePoint.coe_injective).1 hpre12
    have h4 := N27_1.PrefixPath.time_eq_of_trace_eq hglue.1 hglue.1 h3
    have h5 : (u1 : ℝ) = u2 := by linarith
    exact h12.ne (NNReal.coe_injective h5)
  obtain ⟨y, hy⟩ := (hQ I J s G hI hGb).1 hgrow
  have hbB : ((J, G), y) ∈ B := ⟨(hM I G hm).2 hGb, hin, hy⟩
  have hD' : D0 J.stub = J.driver := hD _ hbB
  have hF' : F0 J.stub = J.force := hF _ hbB
  exact ⟨by rw [Function.comp_apply, ← hstub, hD'], by rw [Function.comp_apply, ← hstub, hF']⟩

end IGBlueprint.Cut79

end
end Part_Final

section Part_P36_cutWordMeas
section File_N79_1CrossSets

/-! Universal measurability of the conditions on a pair of crossing lines (node 79.1), first part: projections, curves,
and the sides of a closed set coded by a parameter. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Cross

open MeasureTheory Set Filter IGBlueprint
open scoped Topology Pointwise

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel

/-- The projection of a Borel set is measurable for every finite measure. -/
theorem nm_exists {Y Z : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] (μ : Measure Y) [IsFiniteMeasure μ] {B : Set (Y × Z)} (hB : MeasurableSet B) :
    NullMeasurableSet {y | ∃ z, (y, z) ∈ B} μ := by
  obtain ⟨t, hb, hp⟩ := StandardBorelSpace.polish (α := Y)
  letI := t
  have e : {y | ∃ z, (y, z) ∈ B} = Prod.fst '' B := by
    ext y; simp
  rw [e]
  exact InteractingSLE.analyticSet_nullMeasurableSet (hB.analyticSet_image measurable_fst) μ

/-- A condition for all `z` whose failure is Borel. -/
theorem nm_forall {Y Z : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] (μ : Measure Y) [IsFiniteMeasure μ] {P : Y → Z → Prop}
    (hP : MeasurableSet {p : Y × Z | ¬ P p.1 p.2}) : NullMeasurableSet {y | ∀ z, P y z} μ := by
  have e : {y | ∀ z, P y z} = {y | ∃ z, (y, z) ∈ {p : Y × Z | ¬ P p.1 p.2}}ᶜ := by
    ext y; simp
  rw [e]
  exact (nm_exists μ hP).compl

/-! ### Curves -/

theorem run_projIcc (c : Curve) (t : ℝ) (ht : t ∈ unitInterval) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  rw [dif_pos ht, projIcc_of_mem zero_le_one ht]

theorem measurable_rep_eval : Measurable fun p : Curve × ℝ => p.1.rep (projIcc 0 1 zero_le_one p.2) := by
  have hp : Continuous fun p : RawCurve × ℝ => projIcc (0:ℝ) 1 zero_le_one p.2 :=
    (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp continuous_snd
  have h : Continuous fun p : RawCurve × ℝ => p.1 (projIcc 0 1 zero_le_one p.2) :=
    continuous_eval.comp (continuous_fst.prodMk hp)
  exact h.measurable.comp ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd)

theorem measurable_run : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have h0 : Measurable fun p : Curve × ℝ => p.1.rep 0 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (0:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
    simpa only [Function.comp_def, e] using this
  have h1 : Measurable fun p : Curve × ℝ => p.1.rep 1 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (1:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (1:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
    simpa only [Function.comp_def, e] using this
  have e : (fun p : Curve × ℝ => p.1.run p.2) = fun p => if p.2 ∈ unitInterval then
      p.1.rep (projIcc 0 1 zero_le_one p.2) else if p.2 < 0 then p.1.rep 0 else p.1.rep 1 := by
    funext p
    by_cases h : p.2 ∈ unitInterval
    · rw [if_pos h, run_projIcc _ _ h]
    · rw [if_neg h]
      unfold Curve.run
      rw [dif_neg h]
  rw [e]
  refine Measurable.ite (measurable_snd measurableSet_Icc) measurable_rep_eval ?_
  exact Measurable.ite (measurable_snd measurableSet_Iio) h0 h1

theorem measurable_value : Measurable value := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have e : value ⁻¹' U = OnePoint.some '' U ∪ ({OnePoint.infty} ∩ {_p | (0:ℂ) ∈ U}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [value]
    | coe z => simp [value]
  rw [e]
  refine ((OnePoint.isOpen_image_coe.2 hU).measurableSet).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact isClosed_singleton.measurableSet

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {w : Sph} (h : w ≠ OnePoint.infty) : pt (value w) = w := by
  induction w using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_ne (z : ℂ) : pt z ≠ OnePoint.infty := OnePoint.coe_ne_infty z

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-! ### Sides of a closed set coded by a parameter -/

/-- The sets `G y` are closed, membership is Borel and so is missing a fixed compact set. -/
structure Code {Y : Type*} [MeasurableSpace Y] (G : Y → Set ℂ) : Prop where
  closed : ∀ y, IsClosed (G y)
  mem : MeasurableSet {p : Y × ℂ | p.2 ∈ G p.1}
  miss : ∀ K : Set ℂ, IsCompact K → MeasurableSet {y | Disjoint K (G y)}

/-- The countably many closed discs. -/
abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

def inner (i : Disc) : Set ℂ := Metric.ball (centre i) (i.2 : ℝ)

/-- A chain of discs from `z` to `w`. -/
def Chain (l : List Disc) (z w : ℂ) : Prop :=
  ∃ h : l ≠ [], l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧ z ∈ inner (l.head h) ∧ w ∈ inner (l.getLast h)

theorem exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : Disc, z ∈ inner i ∧ disc i ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  have hd : dist z (centre ((a, b), r)) < ε/4 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - centre ((a, b), r)).re| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    have h2 : |(z - centre ((a, b), r)).im| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨((a, b), r), ?_, fun w hw => hsub ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr0)
  · have hw' : dist w (centre ((a, b), r)) ≤ r := Metric.mem_closedBall.1 hw
    rw [Metric.mem_ball]
    have := dist_triangle_right w z (centre ((a, b), r))
    linarith

/-- In the complement of a closed set, one component is reached by chains of discs that miss the set. -/
theorem mem_component_iff {F : Set ℂ} (hF : IsClosed F) (z w : ℂ) :
    w ∈ connectedComponentIn Fᶜ z ↔ ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w := by
  constructor
  · intro hw
    have hz : z ∈ Fᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
    set R : Set ℂ := {w | ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w} with hR
    have hRopen : IsOpen R := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨l, hl, h, hc, hzl, hxl⟩
      exact ⟨inner (l.getLast h), fun v hv => ⟨l, hl, h, hc, hzl, hv⟩, Metric.isOpen_ball, hxl⟩
    have hsub : ∀ i : Disc, disc i ⊆ Fᶜ → Disjoint (disc i) F := fun i hi =>
      disjoint_left.2 fun x hx => hi hx
    have hzR : z ∈ R := by
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hz
      refine ⟨[i], by simpa using hsub i hiU, by simp, List.isChain_singleton _, hi, hi⟩
    have hcl : ∀ x ∈ Fᶜ, x ∈ closure R → x ∈ R := by
      intro x hx hxc
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hx
      obtain ⟨v, hvi, l, hl, h, hc, hzl, hvl⟩ := mem_closure_iff.1 hxc (inner i) Metric.isOpen_ball hi
      refine ⟨l ++ [i], ?_, by simp, ?_, ?_, by simpa using hi⟩
      · intro j hj
        rcases List.mem_append.1 hj with h' | h'
        · exact hl j h'
        · rw [List.mem_singleton.1 h']; exact hsub i hiU
      · refine List.isChain_append.2 ⟨hc, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast h, Option.mem_some_iff] at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        exact ⟨v, hvl, hvi⟩
      · rw [List.head_append_of_ne_nil h]; exact hzl
    have hpre : IsPreconnected (connectedComponentIn Fᶜ z) := isPreconnected_connectedComponentIn
    have : connectedComponentIn Fᶜ z ⊆ R := by
      refine hpre.subset_of_closure_inter_subset hRopen ⟨z, mem_connectedComponentIn hz, hzR⟩ ?_
      rintro x ⟨hxc, hx⟩
      exact hcl x (connectedComponentIn_subset _ _ hx) hxc
    exact this hw
  · rintro ⟨l, hl, h, hc, hz, hw⟩
    have hin : ∀ i : Disc, inner i ⊆ disc i := fun i => Metric.ball_subset_closedBall
    have key : ∀ (l : List Disc) (h : l ≠ []), (∀ i ∈ l, Disjoint (disc i) F) →
        l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) →
        IsPreconnected (⋃ i ∈ l, inner i) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _ hl hc
        by_cases ht : t = []
        · subst ht
          simpa [inner] using (convex_ball (centre a) (a.2 : ℝ)).isPreconnected
        have hu : (⋃ i ∈ a :: t, inner i) = inner a ∪ ⋃ i ∈ t, inner i := by simp
        rw [hu]
        obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil ht
        rw [List.isChain_cons_cons] at hc
        obtain ⟨v, hva, hvb⟩ := hc.1
        refine IsPreconnected.union v hva ?_ (convex_ball _ _).isPreconnected
          (ih ht (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hc.2)
        exact mem_biUnion (List.mem_cons_self) hvb
    have hsub : (⋃ i ∈ l, inner i) ⊆ Fᶜ := by
      refine iUnion₂_subset fun i hi x hx => ?_
      exact disjoint_left.1 (hl i hi) (hin i hx)
    exact (key l h hl hc).subset_connectedComponentIn (mem_biUnion (List.head_mem h) hz) hsub
      (mem_biUnion (List.getLast_mem h) hw)

section Sides

variable {Y : Type*} [MeasurableSpace Y] {G : Y → Set ℂ}

theorem measurableSet_component (hG : Code G) (w : ℂ) :
    MeasurableSet {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} := by
  have e : {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} =
      ⋃ l : List Disc, (⋂ i ∈ {i | i ∈ l}, Prod.fst ⁻¹' {y | Disjoint (disc i) (G y)}) ∩
        Prod.snd ⁻¹' {z | Chain l w z} := by
    ext p
    simp only [mem_setOf_eq, mem_component_iff (hG.closed p.1), mem_iUnion, mem_inter_iff, mem_iInter, mem_preimage]
  rw [e]
  refine MeasurableSet.iUnion fun l => MeasurableSet.inter ?_ (measurable_snd ?_)
  · exact MeasurableSet.biInter (List.finite_toSet l).countable fun i _ =>
      measurable_fst (hG.miss _ (isCompact_closedBall _ _))
  · by_cases h : l ≠ [] ∧ l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧
        ∃ h : l ≠ [], w ∈ inner (l.head h)
    · have e : {z | Chain l w z} = inner (l.getLast h.1) := by
        ext z
        exact ⟨fun ⟨_, _, _, hz⟩ => hz, fun hz => ⟨h.1, h.2.1, h.2.2.2, hz⟩⟩
      rw [e]
      exact Metric.isOpen_ball.measurableSet
    · have e : {z | Chain l w z} = ∅ := by
        ext z
        exact ⟨fun ⟨h0, h1, h2, _⟩ => (h ⟨h0, h1, h0, h2⟩).elim, fun hz => hz.elim⟩
      rw [e]
      exact MeasurableSet.empty

/-- The points joined to `y I` in the complement, for all large `σ y`. `σ = -1` is below, `σ = 1` above. -/
def side (σ : ℝ) (F : Set ℂ) : Set ℂ :=
  {z | ∃ N : ℕ, Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici (N : ℝ)) F ∧
    z ∈ connectedComponentIn Fᶜ (((σ * N : ℝ) : ℂ) * Complex.I)}

theorem mem_side_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (F : Set ℂ) (z : ℂ) :
    z ∈ side σ F ↔ ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn Fᶜ (((σ * y : ℝ) : ℂ) * Complex.I) := by
  have hax : ∀ N : ℝ, IsPreconnected ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici N) := fun N =>
    isPreconnected_Ici.image _ (by fun_prop)
  have hsame : ∀ N : ℝ, Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici N) F → ∀ y ≥ N,
      connectedComponentIn Fᶜ (((σ * y : ℝ) : ℂ) * Complex.I) =
        connectedComponentIn Fᶜ (((σ * N : ℝ) : ℂ) * Complex.I) := by
    intro N hN y hy
    refine (connectedComponentIn_eq ?_).symm
    refine (hax N).subset_connectedComponentIn (mem_image_of_mem _ self_mem_Ici) ?_ (mem_image_of_mem _ hy)
    exact fun x hx => disjoint_left.1 hN hx
  constructor
  · rintro ⟨N, hN, hz⟩
    filter_upwards [eventually_ge_atTop (N : ℝ)] with y hy
    rwa [hsame N hN y hy]
  · intro h
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    obtain ⟨N, hN⟩ := exists_nat_ge M
    have hd : Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici (N : ℝ)) F := by
      refine disjoint_left.2 ?_
      rintro x ⟨y, hy, rfl⟩ hx
      have := connectedComponentIn_nonempty_iff.1 ⟨z, hM y (le_trans hN hy)⟩
      exact this hx
    exact ⟨N, hd, hM N hN⟩

theorem isOpen_side (σ : ℝ) {F : Set ℂ} (hF : IsClosed F) : IsOpen (side σ F) := by
  have e : side σ F = ⋃ N ∈ {N : ℕ | Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici (N : ℝ)) F},
      connectedComponentIn Fᶜ (((σ * N : ℝ) : ℂ) * Complex.I) := by
    ext z
    simp only [side, mem_setOf_eq, mem_iUnion, exists_prop]
  rw [e]
  exact isOpen_biUnion fun N _ => hF.isOpen_compl.connectedComponentIn

theorem measurableSet_side (hG : Code G) (σ : ℝ) : MeasurableSet {p : Y × ℂ | p.2 ∈ side σ (G p.1)} := by
  have e : {p : Y × ℂ | p.2 ∈ side σ (G p.1)} = ⋃ N : ℕ,
      (Prod.fst ⁻¹' ⋂ k : ℕ, {y | Disjoint
        ((fun t : ℝ => ((σ * t : ℝ) : ℂ) * Complex.I) '' Icc (N : ℝ) (N + k)) (G y)}) ∩
      {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ (((σ * N : ℝ) : ℂ) * Complex.I)} := by
    ext p
    simp only [side, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_iInter]
    refine exists_congr fun N => and_congr_left fun _ => ?_
    constructor
    · exact fun h k => h.mono_left (image_mono Icc_subset_Ici_self)
    · intro h
      refine disjoint_left.2 ?_
      rintro x ⟨t, ht, rfl⟩ hx
      obtain ⟨k, hk⟩ := exists_nat_ge (t - N)
      exact disjoint_left.1 (h k) (mem_image_of_mem _ ⟨ht, by linarith⟩) hx
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.inter (measurable_fst ?_) (measurableSet_component hG _)
  exact MeasurableSet.iInter fun k => hG.miss _ (isCompact_Icc.image (by fun_prop))

/-- The rational points. -/
def ratPt (q : ℚ × ℚ) : ℂ := (q.1 : ℝ) + (q.2 : ℝ) * Complex.I

theorem measurableSet_closure_side (hG : Code G) (σ : ℝ) :
    MeasurableSet {p : Y × ℂ | p.2 ∈ closure (side σ (G p.1))} := by
  have key : ∀ y z, z ∈ closure (side σ (G y)) ↔
      ∀ k : ℕ, ∃ q : ℚ × ℚ, ratPt q ∈ side σ (G y) ∧ dist z (ratPt q) < 1 / (k + 1) := by
    intro y z
    constructor
    · intro h k
      have hk : (0:ℝ) < 1 / (k + 1) := by positivity
      obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 h (1 / (k + 1)) hk
      have hopen : IsOpen (side σ (G y) ∩ Metric.ball z (1 / (k + 1))) :=
        (isOpen_side σ (hG.closed y)).inter Metric.isOpen_ball
      obtain ⟨i, hi, hiU⟩ := exists_disc hopen ⟨hw, by rwa [Metric.mem_ball, dist_comm]⟩
      have hr : (0:ℝ) < (i.2 : ℝ) := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hi)
      have hc : ratPt i.1 ∈ disc i := Metric.mem_closedBall_self hr.le
      refine ⟨i.1, (hiU hc).1, ?_⟩
      rw [dist_comm]
      exact Metric.mem_ball.1 (hiU hc).2
    · intro h
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, hd⟩ := h k
      exact ⟨_, hq, lt_trans hd hk⟩
  have e : {p : Y × ℂ | p.2 ∈ closure (side σ (G p.1))} = ⋂ k : ℕ, ⋃ q : ℚ × ℚ,
      (Prod.fst ⁻¹' {y | ratPt q ∈ side σ (G y)}) ∩ (Prod.snd ⁻¹' Metric.ball (ratPt q) (1 / (k + 1))) := by
    ext p
    simp only [mem_setOf_eq, key, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage, Metric.mem_ball]
  rw [e]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => MeasurableSet.inter (measurable_fst ?_)
    (measurable_snd Metric.isOpen_ball.measurableSet)
  exact measurable_id.prodMk measurable_const (measurableSet_side hG σ)

/-- Order of two lines, read on their ranges. -/
def LowerSets (F H : Set ℂ) : Prop :=
  side (-1) F ⊆ side (-1) H ∧ side 1 H ⊆ side 1 F ∧ F ⊆ closure (side (-1) H) ∧ H ⊆ closure (side 1 F)

theorem lower_iff (a b : Passage) : a.lower b ↔ LowerSets (range a.pos) (range b.pos) := by
  have hb : ∀ c : Passage, c.below = side (-1) (range c.pos) := by
    intro c
    ext z
    rw [mem_side_iff (Or.inr rfl)]
    show (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range c.pos)ᶜ (y * Complex.I)) ↔ _
    rw [show (atBot : Filter ℝ) = map Neg.neg atTop from map_neg_atTop.symm, eventually_map]
    simp only [neg_one_mul]
  have ha : ∀ c : Passage, c.above = side 1 (range c.pos) := by
    intro c
    ext z
    rw [mem_side_iff (Or.inl rfl)]
    simp only [one_mul]
    rfl
  unfold Passage.lower LowerSets
  rw [hb a, hb b, ha a, ha b]

theorem nm_lower [StandardBorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {H : Y → Set ℂ} (hG : Code G)
    (hH : Code H) : NullMeasurableSet {y | LowerSets (G y) (H y)} μ := by
  have sub : ∀ (A B : Y → Set ℂ), MeasurableSet {p : Y × ℂ | p.2 ∈ A p.1} →
      MeasurableSet {p : Y × ℂ | p.2 ∈ B p.1} → NullMeasurableSet {y | A y ⊆ B y} μ := by
    intro A B hA hB
    exact nm_forall μ (P := fun y z => z ∈ A y → z ∈ B y)
      ((hA.diff hB).congr (by ext p; simp [mem_diff, Classical.not_imp]))
  have e : {y | LowerSets (G y) (H y)} = {y | side (-1) (G y) ⊆ side (-1) (H y)} ∩
      ({y | side 1 (H y) ⊆ side 1 (G y)} ∩ ({y | G y ⊆ closure (side (-1) (H y))} ∩
        {y | H y ⊆ closure (side 1 (G y))})) := rfl
  rw [e]
  refine (sub _ _ (measurableSet_side hG _) (measurableSet_side hH _)).inter
    ((sub _ _ (measurableSet_side hH _) (measurableSet_side hG _)).inter
    ((sub _ _ hG.mem (measurableSet_closure_side hH _)).inter
    (sub _ _ hH.mem (measurableSet_closure_side hG _))))

end Sides

end IGBlueprint.Lib.N79_1Cross

end File_N79_1CrossSets

section File_N79_1CrossMeas

/-! Universal measurability of the conditions on a pair of crossing lines (node 79.1): the lines, the common arcs and
the assembly. The data of the cut enter as Borel functions of a parameter; `I.crossing` is `Cross` with `rfl` lines. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Cross

open MeasureTheory Set Filter IGBlueprint
open scoped Topology Pointwise unitInterval

attribute [local instance] sph_borel

noncomputable section

/-- Equality of points of the sphere is a measurable relation. -/
theorem sph_measurableEq : MeasurableEq Sph := by
  refine ⟨?_⟩
  have e : diagonal Sph = (Prod.fst ⁻¹' {OnePoint.infty} ∩ Prod.snd ⁻¹' {OnePoint.infty}) ∪
      (((Prod.fst ⁻¹' {OnePoint.infty})ᶜ ∩ (Prod.snd ⁻¹' {OnePoint.infty})ᶜ) ∩
        {p : Sph × Sph | value p.1 = value p.2}) := by
    ext ⟨a, b⟩
    simp only [mem_diagonal_iff, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff,
      mem_compl_iff]
    constructor
    · rintro rfl
      by_cases h : a = OnePoint.infty
      · exact Or.inl ⟨h, h⟩
      · exact Or.inr ⟨⟨h, h⟩, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h⟩)
      · rw [h1, h2]
      · rw [← pt_value h1, ← pt_value h2]
        exact congrArg pt h
  rw [e]
  have h1 : MeasurableSet (Prod.fst ⁻¹' {OnePoint.infty} : Set (Sph × Sph)) :=
    measurable_fst (measurableSet_singleton _)
  have h2 : MeasurableSet (Prod.snd ⁻¹' {OnePoint.infty} : Set (Sph × Sph)) :=
    measurable_snd (measurableSet_singleton _)
  exact (h1.inter h2).union ((h1.compl.inter h2.compl).inter
    (measurableSet_eq_fun (measurable_value.comp measurable_fst)
      (measurable_value.comp measurable_snd)))

attribute [local instance] sph_measurableEq

/-! ### The extended line -/

def ext (B : Curve) (t : ℝ) : ℂ :=
  if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + ((t - 1 : ℝ) : ℂ)

def line (m : ℝ) (B : Curve) : Passage := ⟨univ, ext B, 0, m⟩

def lineSet (B : Curve) (c : ℂ) : Set ℂ := range fun t => ext B t + c

/-- The discontinuous pieces all give this curve. -/
noncomputable def junk : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

theorem run_eq (B : Curve) : B.run = fun t => B.rep (projIcc 0 1 zero_le_one t) := by
  funext t
  by_cases h : t ∈ unitInterval
  · exact run_projIcc B t h
  · unfold Curve.run
    rw [dif_neg h]
    by_cases h0 : t < 0
    · rw [if_pos h0, projIcc_of_le_left _ h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [if_neg h0, projIcc_of_right_le _ h1]; rfl

theorem continuous_run (B : Curve) : Continuous B.run := by
  rw [run_eq]
  exact B.rep.continuous.comp continuous_projIcc

theorem trace_eq (B : Curve) : B.trace = B.run '' Icc 0 1 := rfl

theorem isCompact_trace (B : Curve) : IsCompact B.trace := by
  rw [trace_eq]
  exact isCompact_Icc.image (continuous_run B)

theorem range_ext (B : Curve) : range (ext B) =
    (fun t : ℝ => value B.start + (t : ℂ)) '' Iic 0 ∪ (value '' B.trace ∪
      (fun t : ℝ => value B.finish + (t : ℂ)) '' Ici 0) := by
  have h0 : ext B 0 = value B.start := by
    simp [ext, Curve.start]
  have h1 : ext B 1 = value B.finish := by
    simp [ext, Curve.finish]
  have hmid : ∀ t ∈ Icc (0:ℝ) 1, ext B t = value (B.run t) := fun t ht => by
    simp only [ext, if_neg (not_lt.2 ht.1), if_pos ht.2]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    by_cases ht0 : t < 0
    · exact Or.inl ⟨t, ht0.le, by simp [ext, ht0]⟩
    by_cases ht1 : t ≤ 1
    · refine Or.inr (Or.inl ⟨B.run t, ⟨t, ⟨not_lt.1 ht0, ht1⟩, rfl⟩, ?_⟩)
      exact (hmid t ⟨not_lt.1 ht0, ht1⟩).symm
    · refine Or.inr (Or.inr ⟨t - 1, ?_, by simp [ext, ht0, ht1]⟩)
      exact mem_Ici.2 (by linarith [not_le.1 ht1])
  · rintro z (⟨t, ht, rfl⟩ | ⟨w, ⟨t, ht, rfl⟩, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases (mem_Iic.1 ht).lt_or_eq with h | rfl
      · exact ⟨t, by simp [ext, h]⟩
      · exact ⟨0, by simp [h0]⟩
    · exact ⟨t, hmid t ht⟩
    · rcases (mem_Ici.1 ht).lt_or_eq with h | rfl
      · refine ⟨t + 1, ?_⟩
        have a : ¬ t + 1 < 0 := by linarith
        have b : ¬ t + 1 ≤ 1 := by linarith
        simp [ext, a, b]
      · exact ⟨1, by simp [h1]⟩

theorem value_image {K : Set Sph} :
    value '' K = pt ⁻¹' K ∪ ({_z | OnePoint.infty ∈ K} ∩ {0}) := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    induction w using OnePoint.rec with
    | infty => exact Or.inr ⟨hw, rfl⟩
    | coe z => exact Or.inl hw
  · rintro z (h | ⟨h, rfl⟩)
    · exact ⟨pt z, h, rfl⟩
    · exact ⟨OnePoint.infty, h, rfl⟩

theorem isClosed_lineSet (B : Curve) (c : ℂ) : IsClosed (lineSet B c) := by
  have e : lineSet B c = (fun w => w + c) '' range (ext B) := by
    rw [← range_comp]; rfl
  rw [e]
  refine (Homeomorph.addRight c).isClosed_image.2 ?_
  rw [range_ext]
  have hray : ∀ (v : ℂ) (S : Set ℝ), IsClosed S → IsClosed ((fun t : ℝ => v + (t : ℂ)) '' S) := fun v S hS =>
    ((Homeomorph.addLeft v).isClosedEmbedding.comp Complex.isometry_ofReal.isClosedEmbedding).isClosedMap S hS
  refine (hray _ _ isClosed_Iic).union (IsClosed.union ?_ (hray _ _ isClosed_Ici))
  rw [value_image]
  refine ((isCompact_trace B).isClosed.preimage continuous_pt).union ?_
  by_cases h : (OnePoint.infty : Sph) ∈ B.trace
  · simp [h]
  · simp [h]

/-! ### The data of a crossing line -/

structure Good (m : ℝ) (B : Curve) : Prop where
  simple : B.Simple
  start_ne : B.start ≠ OnePoint.infty
  finish_ne : B.finish ≠ OnePoint.infty
  start_re : (value B.start).re = 0
  finish_re : (value B.finish).re = m
  width : 0 ≤ m
  re_mem : ∀ t ∈ Icc (0:ℝ) 1, B.run t ≠ OnePoint.infty → (value (B.run t)).re ∈ Icc 0 m

/-- The line as a path in the sphere: `∞` where the curve passes `∞`. -/
noncomputable def sph (B : Curve) (c : ℂ) (t : ℝ) : Sph :=
  if t ≤ 0 then pt (value B.start + t + c)
  else if t ≤ 1 then Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run t)
  else pt (value B.finish + ((t - 1 : ℝ) : ℂ) + c)

variable {m : ℝ} {B : Curve} {c : ℂ}

theorem congr_pt (c z : ℂ) : Homeomorph.onePointCongr (Homeomorph.addRight c) (pt z) = pt (z + c) := rfl

theorem congr_infty (c : ℂ) :
    Homeomorph.onePointCongr (Homeomorph.addRight c) OnePoint.infty = OnePoint.infty := rfl

theorem sph_infty {t : ℝ} (hB : Good m B) (h : sph B c t = OnePoint.infty) :
    t ∈ Icc (0:ℝ) 1 ∧ B.run t = OnePoint.infty := by
  unfold sph at h
  split_ifs at h with h0 h1
  · exact absurd h (pt_ne _)
  · refine ⟨⟨(not_le.1 h0).le, h1⟩, ?_⟩
    apply (Homeomorph.onePointCongr (Homeomorph.addRight c)).injective
    rw [h, congr_infty]
  · exact absurd h (pt_ne _)

theorem sph_eq_pt {t : ℝ} (hB : Good m B) (h : sph B c t ≠ OnePoint.infty) : sph B c t = pt (ext B t + c) := by
  unfold sph at h ⊢
  split_ifs at h ⊢ with h0 h1
  · rcases h0.lt_or_eq with h' | rfl
    · simp [ext, h']
    · simp [ext, Curve.start]
  · have hr : B.run t ≠ OnePoint.infty := fun e => h (by rw [e, congr_infty])
    have he : ext B t = value (B.run t) := by
      simp only [ext, if_neg (not_lt.2 (not_le.1 h0).le), if_pos h1]
    rw [he]
    conv_lhs => rw [← pt_value hr]
    rfl
  · have a : ¬ t < 0 := by linarith [not_le.1 h0]
    simp only [ext, if_neg a, if_neg h1]

theorem ext_infty {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : B.run t = OnePoint.infty) : ext B t = 0 := by
  simp only [ext, if_neg (not_lt.2 ht.1), if_pos ht.2, h]
  rfl

theorem continuous_sph (hB : Good m B) (c : ℂ) : Continuous (sph B c) := by
  refine continuous_if_le continuous_id continuous_const
    ((continuous_pt.comp (by fun_prop)).continuousOn) ?_ ?_
  · refine ContinuousOn.congr (f := fun t => if t ≤ 1 then
        Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run t)
      else pt (value B.finish + ((t - 1 : ℝ) : ℂ) + c)) ?_ (fun t _ => rfl)
    refine (continuous_if_le continuous_id continuous_const
      (((Homeomorph.onePointCongr (Homeomorph.addRight c)).continuous.comp (continuous_run B)).continuousOn)
      ((continuous_pt.comp (by fun_prop)).continuousOn) ?_).continuousOn
    rintro t (rfl : t = 1)
    have : B.run 1 = pt (value B.finish) := (pt_value hB.finish_ne).symm
    simp only [Function.comp_apply, this, congr_pt]
    simp
  · rintro t (rfl : t = 0)
    have : B.run 0 = pt (value B.start) := (pt_value hB.start_ne).symm
    simp only [zero_le_one, if_true, this, congr_pt]
    simp

theorem injective_sph (hB : Good m B) (hc : c.re = 0) : Function.Injective (sph B c) := by
  have left : ∀ t : ℝ, t ≤ 0 → ∃ z : ℂ, sph B c t = pt z ∧ z.re = t := by
    intro t ht
    refine ⟨value B.start + t + c, by simp only [sph, if_pos ht], ?_⟩
    simp [hB.start_re, hc]
  have right : ∀ t : ℝ, 1 < t → ∃ z : ℂ, sph B c t = pt z ∧ z.re = m + (t - 1) := by
    intro t ht
    have a : ¬ t ≤ 0 := by linarith
    have b : ¬ t ≤ 1 := by linarith
    refine ⟨value B.finish + ((t - 1 : ℝ) : ℂ) + c, by simp only [sph, if_neg a, if_neg b], ?_⟩
    simp [hB.finish_re, hc]
  have mid : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : ℂ, sph B c t = pt z → z.re ∈ Icc 0 m := by
    intro t h0 h1 z hz
    have e : sph B c t = Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run t) := by
      simp only [sph, if_neg (not_le.2 h0), if_pos h1]
    have hr : B.run t ≠ OnePoint.infty := fun h => pt_ne z (by rw [← hz, e, h, congr_infty])
    rw [e, ← pt_value hr, congr_pt] at hz
    rw [← pt_injective hz]
    simpa [hc] using hB.re_mem t ⟨h0.le, h1⟩ hr
  have midinj : ∀ s t : ℝ, 0 < s → s ≤ 1 → 0 < t → t ≤ 1 → sph B c s = sph B c t → s = t := by
    intro s t hs0 hs1 ht0 ht1 h
    simp only [sph, if_neg (not_le.2 hs0), if_pos hs1, if_neg (not_le.2 ht0), if_pos ht1] at h
    exact hB.simple ⟨hs0.le, hs1⟩ ⟨ht0.le, ht1⟩
      ((Homeomorph.onePointCongr (Homeomorph.addRight c)).injective h)
  have zero_mid : ∀ t : ℝ, 0 < t → t ≤ 1 → sph B c t ≠ sph B c 0 := by
    intro t h0 h1 h
    have e0 : sph B c 0 = Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run 0) := by
      have : B.run 0 = pt (value B.start) := (pt_value hB.start_ne).symm
      simp [sph, this]
      rfl
    rw [e0] at h
    simp only [sph, if_neg (not_le.2 h0), if_pos h1] at h
    have := hB.simple ⟨h0.le, h1⟩ ⟨le_rfl, zero_le_one⟩
      ((Homeomorph.onePointCongr (Homeomorph.addRight c)).injective h)
    exact h0.ne' this
  have key : ∀ s t : ℝ, s < t → sph B c s ≠ sph B c t := by
    intro s t hst h
    rcases le_or_gt s 0 with hs | hs
    · obtain ⟨z, hz, hzr⟩ := left s hs
      rcases le_or_gt t 0 with ht | ht
      · obtain ⟨w, hw, hwr⟩ := left t ht
        have : z = w := pt_injective (by rw [← hz, ← hw, h])
        rw [this] at hzr
        linarith
      rcases le_or_gt t 1 with ht1 | ht1
      · have hr := mid t ht ht1 z (by rw [← h, hz])
        rw [hzr] at hr
        have hs0 : s = 0 := le_antisymm hs hr.1
        exact zero_mid t ht ht1 (by rw [← h, hs0])
      · obtain ⟨w, hw, hwr⟩ := right t ht1
        have : z = w := pt_injective (by rw [← hz, ← hw, h])
        rw [this] at hzr
        linarith [hB.width]
    rcases le_or_gt t 1 with ht1 | ht1
    · exact hst.ne (midinj s t hs (hst.le.trans ht1) (hs.trans hst) ht1 h)
    obtain ⟨w, hw, hwr⟩ := right t ht1
    rcases le_or_gt s 1 with hs1 | hs1
    · have hr := mid s hs hs1 w (by rw [h, hw])
      rw [hwr] at hr
      linarith [hr.2]
    · obtain ⟨z, hz, hzr⟩ := right s hs1
      have : z = w := pt_injective (by rw [← hz, ← hw, h])
      rw [this] at hzr
      linarith
  intro s t h
  rcases lt_trichotomy s t with hlt | rfl | hlt
  · exact absurd h (key s t hlt)
  · rfl
  · exact absurd h.symm (key t s hlt)

theorem tendsto_pt_re {l : Filter ℝ} {f : ℝ → ℂ} (h : Tendsto (fun t => ‖(f t).re‖) l atTop) :
    Tendsto (fun t => pt (f t)) l (𝓝 OnePoint.infty) := by
  have h' : Tendsto f l (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun t => ?_) h
    exact Complex.abs_re_le_norm (f t)
  exact OnePoint.tendsto_coe_infty.comp h'

theorem eventually_sph_notMem (hB : Good m B) (hc : c.re = 0) {K : Set Sph} (hK : IsClosed K)
    (hi : (OnePoint.infty : Sph) ∉ K) : (∀ᶠ t in atTop, sph B c t ∉ K) ∧ ∀ᶠ t in atBot, sph B c t ∉ K := by
  have hn : Kᶜ ∈ 𝓝 (OnePoint.infty : Sph) := hK.isOpen_compl.mem_nhds hi
  constructor
  · have : Tendsto (sph B c) atTop (𝓝 OnePoint.infty) := by
      have h : Tendsto (fun t : ℝ => pt (value B.finish + ((t - 1 : ℝ) : ℂ) + c)) atTop (𝓝 OnePoint.infty) := by
        refine tendsto_pt_re (tendsto_norm_atTop_atTop.comp ?_)
        have e : (fun t : ℝ => (value B.finish + ((t - 1 : ℝ) : ℂ) + c).re) = fun t => (m - 1) + t := by
          funext t; simp [hB.finish_re, hc]; ring
        rw [e]
        exact tendsto_atTop_add_const_left _ _ tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
      have a : ¬ t ≤ 0 := by linarith
      have b : ¬ t ≤ 1 := by linarith
      simp only [sph, if_neg a, if_neg b]
    exact this hn
  · have : Tendsto (sph B c) atBot (𝓝 OnePoint.infty) := by
      have h : Tendsto (fun t : ℝ => pt (value B.start + t + c)) atBot (𝓝 OnePoint.infty) := by
        refine tendsto_pt_re (tendsto_abs_atBot_atTop.comp ?_)
        have e : (fun t : ℝ => (value B.start + t + c).re) = fun t => t := by
          funext t; simp [hB.start_re, hc]
        rw [e]
        exact tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
      simp only [sph, if_pos ht]
    exact this hn

/-- An arc of the line that stays in the finite plane is traced over one interval of times. -/
theorem exists_interval (hB : Good m B) (hc : c.re = 0) (γ : C(unitInterval, ℂ)) (hγ : Function.Injective γ)
    (h : ∀ u, pt (γ u) ∈ range (sph B c)) :
    ∃ s u : ℝ, s < u ∧ sph B c '' Icc s u = range fun v => pt (γ v) := by
  set K : Set Sph := range fun v => pt (γ v) with hK
  have hKc : IsCompact K := isCompact_range (continuous_pt.comp γ.continuous)
  have hKi : (OnePoint.infty : Sph) ∉ K := by
    rintro ⟨v, hv⟩; exact pt_ne _ hv
  set S : Set ℝ := sph B c ⁻¹' K with hS
  have hScl : IsClosed S := hKc.isClosed.preimage (continuous_sph hB c)
  have hbd : Bornology.IsBounded S := by
    obtain ⟨h1, h2⟩ := eventually_sph_notMem hB hc hKc.isClosed hKi
    obtain ⟨a, ha⟩ := eventually_atTop.1 h1
    obtain ⟨b, hb⟩ := eventually_atBot.1 h2
    refine (Metric.isBounded_Icc b a).subset fun t ht => ⟨?_, ?_⟩
    · by_contra hc'
      exact hb t (not_le.1 hc').le ht
    · by_contra hc'
      exact ha t (not_le.1 hc').le ht
  have hSc : IsCompact S := Metric.isCompact_of_isClosed_isBounded hScl hbd
  have himg : sph B c '' S = K := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨v, rfl⟩; exact h v
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  let f : S → K := fun t => ⟨sph B c t, t.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (injective_sph hB hc (congrArg Subtype.val hab)), fun k => ?_⟩
    obtain ⟨t, ht, e⟩ : (k : Sph) ∈ sph B c '' S := by rw [himg]; exact k.2
    exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  have hfc : Continuous (Equiv.ofBijective f hf) :=
    ((continuous_sph hB c).comp continuous_subtype_val).subtype_mk _
  let e := hfc.homeoOfEquivCompactToT2
  have : PreconnectedSpace K := Subtype.preconnectedSpace
    (isPreconnected_range (continuous_pt.comp γ.continuous))
  have : PreconnectedSpace S := by
    refine ⟨?_⟩
    have := isPreconnected_range e.symm.continuous
    rwa [e.symm.surjective.range_eq] at this
  have hSpre : IsPreconnected S := isPreconnected_iff_preconnectedSpace.2 this
  have hmem : ∀ v, ∃ t ∈ S, sph B c t = pt (γ v) := by
    intro v
    have : pt (γ v) ∈ sph B c '' S := by rw [himg]; exact ⟨v, rfl⟩
    exact this
  obtain ⟨t0, ht0, e0⟩ := hmem 0
  obtain ⟨t1, ht1, e1⟩ := hmem 1
  have hne : t0 ≠ t1 := by
    intro hh
    rw [hh, e1] at e0
    exact one_ne_zero (hγ (pt_injective e0))
  have hIcc : S = Icc (sInf S) (sSup S) := eq_Icc_of_connected_compact ⟨⟨t0, ht0⟩, hSpre⟩ hSc
  refine ⟨sInf S, sSup S, ?_, by rw [← hIcc, himg]⟩
  have a0 : t0 ∈ Icc (sInf S) (sSup S) := hIcc ▸ ht0
  have a1 : t1 ∈ Icc (sInf S) (sSup S) := hIcc ▸ ht1
  rcases hne.lt_or_gt with hlt | hlt
  · exact lt_of_le_of_lt a0.1 (lt_of_lt_of_le hlt a1.2)
  · exact lt_of_le_of_lt a1.1 (lt_of_lt_of_le hlt a0.2)

/-! ### Pieces -/

def pfun (B : Curve) (c : ℂ) (s u : ℝ) : ℝ → Sph := fun v => pt (ext B (s + (u - s) * v) + c)

theorem mem_uIcc_affine (s u : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : s + (u - s) * v ∈ uIcc s u := by
  rcases le_total s u with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [hv.1, hv.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [hv.1, hv.2]

theorem image_affine (s u : ℝ) : (fun v => s + (u - s) * v) '' Icc (0:ℝ) 1 = uIcc s u := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩; exact mem_uIcc_affine s u hv
  · intro x hx
    rcases eq_or_ne s u with h | h
    · subst h
      rw [uIcc_self, mem_singleton_iff] at hx
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hx]⟩
    have hd : u - s ≠ 0 := sub_ne_zero.2 h.symm
    have e : s + (u - s) * ((x - s) / (u - s)) = x := by field_simp; ring
    refine ⟨(x - s) / (u - s), ?_, e⟩
    rcases h.lt_or_gt with h' | h'
    · rw [uIcc_of_le h'.le] at hx
      have hp : 0 < u - s := sub_pos.2 h'
      exact ⟨div_nonneg (by linarith [hx.1]) hp.le, (div_le_one hp).2 (by linarith [hx.2])⟩
    · rw [uIcc_of_ge h'.le] at hx
      have hn : u - s < 0 := sub_neg.2 h'
      exact ⟨div_nonneg_of_nonpos (by linarith [hx.2]) hn.le, (div_le_one_of_neg hn).2 (by linarith [hx.1])⟩

/-- A piece that avoids `∞` is an injective curve. -/
theorem piece_cont (hB : Good m B) (hc : c.re = 0) {s u : ℝ} (hsu : s ≠ u)
    (h : ∀ τ ∈ uIcc s u, sph B c τ ≠ OnePoint.infty) :
    ∃ p : RawCurve, Function.Injective p ∧ Curve.ofFun (pfun B c s u) = Curve.ofRaw p ∧
      range p = sph B c '' uIcc s u ∧ ∀ v : unitInterval, p v = sph B c (s + (u - s) * v) := by
  let p : RawCurve := ⟨fun v => sph B c (s + (u - s) * v),
    (continuous_sph hB c).comp (by fun_prop)⟩
  have hp : ∀ v : unitInterval, p v = pfun B c s u v := fun v =>
    sph_eq_pt hB (h _ (mem_uIcc_affine s u v.2))
  refine ⟨p, fun a b hab => ?_, IGBlueprint.Lib.N17_2Chart.ofFun_eq hp, ?_, fun v => rfl⟩
  · have := injective_sph hB hc hab
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hsu.symm) (add_left_cancel this))
  · rw [← image_affine, image_image]
    ext w
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v, v.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩

/-- A piece through `∞` is not continuous. -/
theorem piece_jump (hB : Good m B) (hc : c.re = 0) {s u : ℝ} (hsu : s ≠ u) {τ : ℝ} (hτ : τ ∈ uIcc s u)
    (h : sph B c τ = OnePoint.infty) : Curve.ofFun (pfun B c s u) = junk := by
  have hno : ¬ ∃ p : RawCurve, ∀ v : unitInterval, p v = pfun B c s u v := by
    rintro ⟨p, hp⟩
    rw [← image_affine] at hτ
    obtain ⟨v0, hv0, e0⟩ := hτ
    let w : unitInterval := ⟨v0, hv0⟩
    have hG : Continuous fun v : unitInterval => sph B c (s + (u - s) * v) :=
      (continuous_sph hB c).comp (by fun_prop)
    have hd : Dense ({w}ᶜ : Set unitInterval) := dense_compl_singleton w
    have heq : (p : unitInterval → Sph) = fun v : unitInterval => sph B c (s + (u - s) * v) := by
      refine Continuous.ext_on hd p.continuous hG fun v hv => ?_
      have hne : sph B c (s + (u - s) * v) ≠ OnePoint.infty := by
        intro e
        have := injective_sph hB hc (e.trans h.symm)
        rw [← e0] at this
        exact hv (Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hsu.symm) (add_left_cancel this)))
      rw [hp v, sph_eq_pt hB hne]; rfl
    have := congrFun heq w
    rw [hp w, show (s + (u - s) * (w:ℝ)) = τ from e0, h] at this
    exact pt_ne _ this
  unfold Curve.ofFun junk
  congr 2
  funext p
  exact propext ⟨fun hp => hno ⟨p, hp⟩, False.elim⟩

theorem ofRaw_eq_of_reparam {p q : RawCurve} (e : unitInterval ≃o unitInterval) (h : ∀ u, p u = q (e u)) :
    Curve.ofRaw p = Curve.ofRaw q := by
  refine Quot.sound (le_antisymm ?_ (IGBlueprint.Lib.CurveBorel.matchCost_nonneg p q))
  unfold matchCost
  have h0 : sSup (range fun u => sdist (p u) (q (e u))) = 0 := by
    have : (fun u => sdist (p u) (q (e u))) = fun _ => (0:ℝ) := by
      funext u; rw [h u, IGBlueprint.Lib.CurveBorel.sdist_self]
    rw [this, range_const, csSup_singleton]
  by_cases hb : BddBelow {r | ∃ e : unitInterval ≃o unitInterval, r = sSup (range fun u => sdist (p u) (q (e u)))}
  · exact csInf_le hb ⟨e, h0.symm⟩
  · rw [Real.sInf_of_not_bddBelow hb]

/-- Two injective curves with the same range agree, up to the orientation. -/
theorem ofRaw_eq_or {p q : RawCurve} (hp : Function.Injective p) (hq : Function.Injective q)
    (h : range p = range q) : Curve.ofRaw p = Curve.ofRaw q ∨
      Curve.ofRaw p = Curve.ofRaw (q.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) := by
  have hqe : Topology.IsEmbedding q := (q.continuous.isClosedEmbedding hq).isEmbedding
  have hmem : ∀ u, ∃ v, q v = p u := fun u => by
    have : p u ∈ range q := h ▸ mem_range_self u
    exact this
  choose e he using hmem
  have hec : Continuous e := by
    rw [hqe.continuous_iff]
    have : q ∘ e = p := funext he
    rw [this]
    exact p.continuous
  have hei : Function.Injective e := fun a b hab => hp (by rw [← he a, ← he b, hab])
  have hes : Function.Surjective e := fun v => by
    obtain ⟨u, hu⟩ : q v ∈ range p := h.symm ▸ mem_range_self v
    exact ⟨u, hq (by rw [he u, hu])⟩
  rcases Continuous.strictMono_of_inj_boundedOrder' hec hei with hm | ha
  · exact Or.inl (ofRaw_eq_of_reparam (StrictMono.orderIsoOfSurjective e hm hes) fun u => (he u).symm)
  · refine Or.inr ?_
    have hm : StrictMono fun u => unitInterval.symm (e u) := fun a b hab =>
      unitInterval.strictAnti_symm (ha hab)
    refine ofRaw_eq_of_reparam (StrictMono.orderIsoOfSurjective _ hm
      (unitInterval.symm_bijective.surjective.comp hes)) fun u => ?_
    show p u = q (unitInterval.symm (unitInterval.symm (e u)))
    rw [unitInterval.symm_symm, he u]

theorem ofRaw_symm_affine (hB : Good m B) (hc : c.re = 0) {s u : ℝ} (hsu : s ≠ u)
    (h : ∀ τ ∈ uIcc s u, sph B c τ ≠ OnePoint.infty) (q : RawCurve) (hq : Function.Injective q)
    (hr : sph B c '' uIcc s u = range q) :
    Curve.ofFun (pfun B c s u) = Curve.ofRaw q ∨ Curve.ofFun (pfun B c u s) = Curve.ofRaw q := by
  obtain ⟨p, hp, hpf, hpr, hpv⟩ := piece_cont hB hc hsu h
  obtain ⟨p', hp', hpf', hpr', hpv'⟩ := piece_cont hB hc hsu.symm (by rwa [uIcc_comm])
  rcases ofRaw_eq_or hq hp (by rw [hpr, hr]) with e | e
  · exact Or.inl (by rw [hpf, e])
  · refine Or.inr (by
      rw [hpf', e]
      congr 1
      ext v
      show p' v = p (unitInterval.symm v)
      rw [hpv', hpv, unitInterval.coe_symm_eq]
      congr 1
      ring)

theorem start_ofRaw (p : RawCurve) : (Curve.ofRaw p).start = p 0 := IGBlueprint.Lib.N4_3Rep.start_ofRaw p

theorem finish_ofRaw (p : RawCurve) : (Curve.ofRaw p).finish = p 1 := IGBlueprint.Lib.N4_3Rep.finish_ofRaw p

/-! ### Common arcs -/

def Junked (G : Set ℂ) : Prop := junk.Simple ∧ ∀ z ∈ junk.trace, z ∈ pt '' G

/-- The first line also has to trace the junk curve forwards. -/
def Ahead (B : Curve) (c : ℂ) : Prop :=
  Junked (lineSet B c) ∧ ∃ s u : ℝ, s < u ∧ pt (ext B s + c) = junk.start ∧ pt (ext B u + c) = junk.finish

def Arc (F H : Set ℂ) : Prop := ∃ γ : C(unitInterval, ℂ), Function.Injective γ ∧ ∀ u, γ u ∈ F ∧ γ u ∈ H

theorem sharedAny_eq (a b : Curve) (m j1 j2 : ℝ) (i k : ℤ) :
    ((line m a).translate i).sharedAny ((line m b).translate k) ↔
      ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧
        Curve.ofFun (pfun a (fullTurn * i * Complex.I) s u) =
          Curve.ofFun (pfun b (fullTurn * k * Complex.I) t v) := by
  constructor
  · rintro ⟨s, -, u, -, t, -, v, -, h1, h2, h3⟩
    exact ⟨s, u, t, v, h1, h2, h3⟩
  · rintro ⟨s, u, t, v, h1, h2, h3⟩
    exact ⟨s, trivial, u, trivial, t, trivial, v, trivial, h1, h2, h3⟩

theorem shift_re (i : ℤ) : ((fullTurn : ℂ) * i * Complex.I).re = 0 := by
  simp

theorem injective_raw_rep {d : Curve} (h : d.Simple) : Function.Injective d.rep := by
  intro a b hab
  refine Subtype.ext (h a.2 b.2 ?_)
  rw [run_projIcc d a a.2, run_projIcc d b b.2, projIcc_val, projIcc_val]
  exact hab

theorem range_rep (d : Curve) : range d.rep = d.trace := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, v.2, by rw [run_projIcc d v v.2, projIcc_val]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, by rw [run_projIcc d t ht, projIcc_of_mem zero_le_one ht]⟩

theorem arc_of_raw {p : RawCurve} (hp : Function.Injective p) (h : ∀ v, p v ≠ OnePoint.infty) :
    ∃ γ : C(unitInterval, ℂ), Function.Injective γ ∧ ∀ v, pt (γ v) = p v := by
  have hc : Continuous fun v => value (p v) := by
    have : Topology.IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [this.continuous_iff]
    have e : pt ∘ (fun v => value (p v)) = p := funext fun v => pt_value (h v)
    rw [e]; exact p.continuous
  refine ⟨⟨_, hc⟩, fun a b hab => hp ?_, fun v => pt_value (h v)⟩
  rw [← pt_value (h a), ← pt_value (h b)]
  exact congrArg pt hab

/-- Two short arcs disjoint from two given points. -/
theorem exists_avoid (γ : C(unitInterval, ℂ)) (hγ : Function.Injective γ) (x y : ℂ) :
    ∃ δ : C(unitInterval, ℂ), Function.Injective δ ∧ (∀ v, ∃ w, δ v = γ w) ∧ ∀ v, δ v ≠ x ∧ δ v ≠ y := by
  have hsub : ∀ a : ℝ, 0 ≤ a → a + 1/10 ≤ 1 →
      ∃ δ : C(unitInterval, ℂ), Function.Injective δ ∧
        (∀ v, ∃ w : unitInterval, (w:ℝ) ∈ Icc a (a + 1/10) ∧ δ v = γ w) := by
    intro a ha ha1
    have hm : ∀ v : unitInterval, a + (v:ℝ)/10 ∈ unitInterval := fun v =>
      ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
    let g : C(unitInterval, unitInterval) := ⟨fun v => ⟨a + (v:ℝ)/10, hm v⟩, by fun_prop⟩
    refine ⟨γ.comp g, hγ.comp ?_, fun v => ⟨g v, ⟨?_, ?_⟩, rfl⟩⟩
    · intro v w h
      have := congrArg (fun z : unitInterval => (z:ℝ)) h
      exact Subtype.ext (by simp [g] at this; linarith)
    · show a ≤ a + (v:ℝ)/10
      linarith [v.2.1]
    · show a + (v:ℝ)/10 ≤ a + 1/10
      linarith [v.2.2]
  have pick : ∃ a : ℝ, 0 ≤ a ∧ a + 1/10 ≤ 1 ∧
      ∀ w : unitInterval, (w:ℝ) ∈ Icc a (a + 1/10) → γ w ≠ x ∧ γ w ≠ y := by
    by_contra hc
    push Not at hc
    have bad : ∀ a : ℝ, 0 ≤ a → a + 1/10 ≤ 1 →
        ∃ w : unitInterval, (w:ℝ) ∈ Icc a (a + 1/10) ∧ (γ w = x ∨ γ w = y) := by
      intro a ha ha1
      obtain ⟨w, hw, h⟩ := hc a ha ha1
      refine ⟨w, hw, ?_⟩
      by_cases hx : γ w = x
      · exact Or.inl hx
      · exact Or.inr (h hx)
    obtain ⟨w1, h1, e1⟩ := bad 0 le_rfl (by norm_num)
    obtain ⟨w2, h2, e2⟩ := bad (2/5) (by norm_num) (by norm_num)
    obtain ⟨w3, h3, e3⟩ := bad (4/5) (by norm_num) (by norm_num)
    have n12 : γ w1 ≠ γ w2 := fun h => by
      have := hγ h; rw [this] at h1; linarith [h1.2, h2.1]
    have n13 : γ w1 ≠ γ w3 := fun h => by
      have := hγ h; rw [this] at h1; linarith [h1.2, h3.1]
    have n23 : γ w2 ≠ γ w3 := fun h => by
      have := hγ h; rw [this] at h2; linarith [h2.2, h3.1]
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
    all_goals first
      | exact n12 (e1.trans e2.symm)
      | exact n13 (e1.trans e3.symm)
      | exact n23 (e2.trans e3.symm)
  obtain ⟨a, ha, ha1, hav⟩ := pick
  obtain ⟨δ, hδ, hw⟩ := hsub a ha ha1
  refine ⟨δ, hδ, fun v => ?_, fun v => ?_⟩
  · obtain ⟨w, _, e⟩ := hw v; exact ⟨w, e⟩
  · obtain ⟨w, h, e⟩ := hw v
    rw [e]; exact hav w h

theorem mem_sph_of_lineSet (hB : Good m B) {z : ℂ} (hz : z ∈ lineSet B c) (hne : z ≠ c) : pt z ∈ range (sph B c) := by
  obtain ⟨t, rfl⟩ := hz
  refine ⟨t, sph_eq_pt hB fun h => hne ?_⟩
  obtain ⟨ht, hr⟩ := sph_infty hB h
  simp [ext_infty ht hr]

theorem mem_lineSet_of_sph (hB : Good m B) {t : ℝ} {z : ℂ} (h : sph B c t = pt z) : z ∈ lineSet B c := by
  have hne : sph B c t ≠ OnePoint.infty := h ▸ pt_ne z
  exact ⟨t, pt_injective ((sph_eq_pt hB hne).symm.trans h)⟩

theorem infty_mem_trace (hB : Good m B) {t : ℝ} (h : sph B c t = OnePoint.infty) :
    (OnePoint.infty : Sph) ∈ B.trace := by
  obtain ⟨ht, hr⟩ := sph_infty hB h
  exact ⟨t, ht, hr⟩

theorem jump_of_mem (hB : Good m B) (c : ℂ) (h : (OnePoint.infty : Sph) ∈ B.trace) :
    ∃ τ ∈ uIcc (0:ℝ) 1, sph B c τ = OnePoint.infty := by
  obtain ⟨t, ht, e⟩ := h
  have h0 : t ≠ 0 := by
    rintro rfl; exact hB.start_ne e
  refine ⟨t, by rwa [uIcc_of_le zero_le_one], ?_⟩
  simp only [sph, if_neg (not_le.2 (lt_of_le_of_ne ht.1 h0.symm)), if_pos ht.2, e, congr_infty]

theorem sharedAny_iff {a b : Curve} (ha : Good m a) (hb : Good m b) (i k : ℤ) :
    ((line m a).translate i).sharedAny ((line m b).translate k) ↔
      ((OnePoint.infty : Sph) ∈ a.trace ∧ (OnePoint.infty : Sph) ∈ b.trace) ∨
      ((OnePoint.infty : Sph) ∈ a.trace ∧ Junked (lineSet b (fullTurn * k * Complex.I))) ∨
      ((OnePoint.infty : Sph) ∈ b.trace ∧ Ahead a (fullTurn * i * Complex.I)) ∨
      Arc (lineSet a (fullTurn * i * Complex.I)) (lineSet b (fullTurn * k * Complex.I)) := by
  rw [sharedAny_eq a b m 0 0 i k]
  set c : ℂ := fullTurn * i * Complex.I with hcdef
  set d : ℂ := fullTurn * k * Complex.I with hddef
  have hc : c.re = 0 := shift_re i
  have hd : d.re = 0 := shift_re k
  have junked : ∀ (B : Curve) (e : ℂ), Good m B → e.re = 0 → ∀ s u : ℝ, s ≠ u →
      (∀ τ ∈ uIcc s u, sph B e τ ≠ OnePoint.infty) → Curve.ofFun (pfun B e s u) = junk →
      Junked (lineSet B e) := by
    intro B e hB he s u hsu h hj
    obtain ⟨p, hp, hpf, hpr, -⟩ := piece_cont hB he hsu h
    rw [hpf] at hj
    unfold Junked
    rw [← hj]
    refine ⟨IGBlueprint.Lib.N4_5B.simple_ofRaw hp, fun z hz => ?_⟩
    rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw, hpr] at hz
    obtain ⟨τ, hτ, rfl⟩ := hz
    exact ⟨_, mem_range_self τ, (sph_eq_pt hB (h τ hτ)).symm⟩
  have unjunk : ∀ (B : Curve) (e : ℂ), Good m B → e.re = 0 → (OnePoint.infty : Sph) ∉ B.trace →
      Junked (lineSet B e) → ∃ s u : ℝ, s ≠ u ∧ Curve.ofFun (pfun B e s u) = junk := by
    intro B e hB he hi ⟨hs, ht⟩
    have hfin : ∀ τ, sph B e τ ≠ OnePoint.infty := fun τ h => hi (infty_mem_trace hB h)
    have hrep := injective_raw_rep hs
    have hne : ∀ v, junk.rep v ≠ OnePoint.infty := by
      intro v h
      obtain ⟨z, _, hz⟩ := ht (junk.rep v) (range_rep junk ▸ mem_range_self v)
      exact pt_ne z (hz.trans h)
    obtain ⟨γ, hγ, hγv⟩ := arc_of_raw hrep hne
    have hmem : ∀ v, pt (γ v) ∈ range (sph B e) := by
      intro v
      obtain ⟨z, ⟨τ, hτ⟩, hz⟩ := ht (junk.rep v) (range_rep junk ▸ mem_range_self v)
      refine ⟨τ, ?_⟩
      exact (sph_eq_pt hB (hfin τ)).trans ((congrArg pt hτ).trans (hz.trans (hγv v).symm))
    obtain ⟨s, u, hsu, himg⟩ := exists_interval hB he γ hγ hmem
    have hr : sph B e '' uIcc s u = range junk.rep := by
      rw [uIcc_of_le hsu.le, himg]
      exact congrArg range (funext hγv)
    have hjr : Curve.ofRaw junk.rep = junk := IGBlueprint.Lib.N17_2Chart.ofRaw_rep junk
    rcases ofRaw_symm_affine hB he hsu.ne (fun τ _ => hfin τ) junk.rep hrep hr with h | h
    · exact ⟨s, u, hsu.ne, h.trans hjr⟩
    · exact ⟨u, s, hsu.ne', h.trans hjr⟩
  constructor
  · rintro ⟨s, u, t, v, hsu, htv, he⟩
    by_cases h1 : ∃ τ ∈ uIcc s u, sph a c τ = OnePoint.infty
    · obtain ⟨τ, hτ, e1⟩ := h1
      rw [piece_jump ha hc hsu.ne hτ e1] at he
      by_cases h2 : ∃ τ' ∈ uIcc t v, sph b d τ' = OnePoint.infty
      · obtain ⟨τ', _, e2⟩ := h2
        exact Or.inl ⟨infty_mem_trace ha e1, infty_mem_trace hb e2⟩
      · push Not at h2
        exact Or.inr (Or.inl ⟨infty_mem_trace ha e1, junked b d hb hd t v htv h2 he.symm⟩)
    push Not at h1
    by_cases h2 : ∃ τ' ∈ uIcc t v, sph b d τ' = OnePoint.infty
    · obtain ⟨τ', hτ, e2⟩ := h2
      rw [piece_jump hb hd htv hτ e2] at he
      refine Or.inr (Or.inr (Or.inl ⟨infty_mem_trace hb e2, junked a c ha hc s u hsu.ne h1 he, s, u, hsu, ?_⟩))
      obtain ⟨p, hp, hpf, -, hpv⟩ := piece_cont ha hc hsu.ne h1
      rw [hpf] at he
      rw [← he, start_ofRaw, finish_ofRaw, hpv, hpv]
      have e0 : s + (u - s) * ((0 : unitInterval) : ℝ) = s := by simp
      have e1 : s + (u - s) * ((1 : unitInterval) : ℝ) = u := by simp
      rw [e0, e1]
      exact ⟨(sph_eq_pt ha (h1 s left_mem_uIcc)).symm, (sph_eq_pt ha (h1 u right_mem_uIcc)).symm⟩
    push Not at h2
    refine Or.inr (Or.inr (Or.inr ?_))
    obtain ⟨p, hp, hpf, hpr, -⟩ := piece_cont ha hc hsu.ne h1
    obtain ⟨q, hq, hqf, hqr, -⟩ := piece_cont hb hd htv h2
    have hrange : range p = range q := by
      rw [← IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw, ← IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
        ← hpf, ← hqf, he]
    have hfin : ∀ w, p w ≠ OnePoint.infty := by
      intro w
      obtain ⟨τ, hτ, e⟩ : p w ∈ sph a c '' uIcc s u := hpr ▸ mem_range_self w
      exact e ▸ h1 τ hτ
    obtain ⟨γ, hγ, hγv⟩ := arc_of_raw hp hfin
    refine ⟨γ, hγ, fun w => ?_⟩
    obtain ⟨τ, hτ, e⟩ : p w ∈ sph a c '' uIcc s u := hpr ▸ mem_range_self w
    obtain ⟨τ', hτ', e'⟩ : p w ∈ sph b d '' uIcc t v := by
      rw [← hqr, ← hrange]; exact mem_range_self w
    exact ⟨mem_lineSet_of_sph ha (e.trans (hγv w).symm), mem_lineSet_of_sph hb (e'.trans (hγv w).symm)⟩
  · have both : (OnePoint.infty : Sph) ∈ a.trace → (OnePoint.infty : Sph) ∈ b.trace →
        ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ Curve.ofFun (pfun a c s u) = Curve.ofFun (pfun b d t v) := by
      intro h1 h2
      obtain ⟨τ, hτ, e1⟩ := jump_of_mem ha c h1
      obtain ⟨τ', hτ', e2⟩ := jump_of_mem hb d h2
      exact ⟨0, 1, 0, 1, zero_lt_one, zero_ne_one, by
        rw [piece_jump ha hc zero_ne_one hτ e1, piece_jump hb hd zero_ne_one hτ' e2]⟩
    rintro (⟨h1, h2⟩ | ⟨h1, hj⟩ | ⟨h2, hj⟩ | ⟨γ, hγ, hmem⟩)
    · exact both h1 h2
    · by_cases h2 : (OnePoint.infty : Sph) ∈ b.trace
      · exact both h1 h2
      obtain ⟨t, v, htv, e⟩ := unjunk b d hb hd h2 hj
      obtain ⟨τ, hτ, e1⟩ := jump_of_mem ha c h1
      exact ⟨0, 1, t, v, zero_lt_one, htv, by rw [piece_jump ha hc zero_ne_one hτ e1, e]⟩
    · by_cases h1 : (OnePoint.infty : Sph) ∈ a.trace
      · exact both h1 h2
      obtain ⟨hj, s, u, hsu, hs0, hu1⟩ := hj
      obtain ⟨τ, hτ, e2⟩ := jump_of_mem hb d h2
      obtain ⟨s', u', hsu', e⟩ := unjunk a c ha hc h1 hj
      have hfin : ∀ τ, sph a c τ ≠ OnePoint.infty := fun τ h => h1 (infty_mem_trace ha h)
      obtain ⟨p, hp, hpf, -, hpv⟩ := piece_cont ha hc hsu' (fun τ _ => hfin τ)
      have hjp : junk = Curve.ofRaw p := e.symm.trans hpf
      have a0 : sph a c s = sph a c s' := by
        rw [sph_eq_pt ha (hfin s), hs0, hjp, start_ofRaw, hpv]; simp
      have a1 : sph a c u = sph a c u' := by
        rw [sph_eq_pt ha (hfin u), hu1, hjp, finish_ofRaw, hpv]; simp
      have es := injective_sph ha hc a0
      have eu := injective_sph ha hc a1
      subst es eu
      exact ⟨s, u, 0, 1, hsu, zero_ne_one, by rw [piece_jump hb hd zero_ne_one hτ e2, e]⟩
    · obtain ⟨δ, hδ, hsub, hav⟩ := exists_avoid γ hγ c d
      have h1 : ∀ w, pt (δ w) ∈ range (sph a c) := fun w => by
        obtain ⟨x, hx⟩ := hsub w
        exact mem_sph_of_lineSet ha (hx ▸ (hmem x).1) (hav w).1
      have h2 : ∀ w, pt (δ w) ∈ range (sph b d) := fun w => by
        obtain ⟨x, hx⟩ := hsub w
        exact mem_sph_of_lineSet hb (hx ▸ (hmem x).2) (hav w).2
      obtain ⟨s, u, hsu, himg⟩ := exists_interval ha hc δ hδ h1
      obtain ⟨t, v, htv, himg'⟩ := exists_interval hb hd δ hδ h2
      have fin : ∀ (B : Curve) (e : ℂ), Good m B → e.re = 0 → ∀ s u : ℝ, s < u →
          sph B e '' Icc s u = (range fun v => pt (δ v)) →
          ∀ τ ∈ uIcc s u, sph B e τ ≠ OnePoint.infty := by
        intro B e _ _ s u hsu h τ hτ hinf
        rw [uIcc_of_le hsu.le] at hτ
        obtain ⟨w, hw⟩ : sph B e τ ∈ range fun v => pt (δ v) := h ▸ mem_image_of_mem _ hτ
        exact pt_ne _ (hw.trans hinf)
      have f1 := fin a c ha hc s u hsu himg
      have f2 := fin b d hb hd t v htv himg'
      obtain ⟨p, hp, hpf, hpr, -⟩ := piece_cont ha hc hsu.ne f1
      have hr : sph b d '' uIcc t v = range p := by
        rw [hpr, uIcc_of_le hsu.le, uIcc_of_le htv.le, himg, himg']
      rcases ofRaw_symm_affine hb hd htv.ne f2 p hp hr with h | h
      · exact ⟨s, u, t, v, hsu, htv.ne, by rw [hpf, h]⟩
      · exact ⟨s, u, v, t, hsu, htv.ne', by rw [hpf, h]⟩

/-! ### Measurability -/

section Meas

variable {Y : Type*} [MeasurableSpace Y]

theorem code_line {B : Y → Curve} (hB : Measurable B) (c : ℂ) : Code fun y => lineSet (B y) c := by
  have hs : Measurable fun y => value (B y).start :=
    measurable_value.comp (measurable_run.comp (hB.prodMk (measurable_const (a := (0:ℝ)))))
  have hf : Measurable fun y => value (B y).finish :=
    measurable_value.comp (measurable_run.comp (hB.prodMk (measurable_const (a := (1:ℝ)))))
  have hinf : MeasurableSet {y | (OnePoint.infty : Sph) ∈ (B y).trace} :=
    (hB.prodMk (measurable_const (a := (OnePoint.infty : Sph)))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have mem : ∀ y z, z ∈ lineSet (B y) c ↔
      (z - c - value (B y).start ∈ Complex.ofReal '' Iic 0) ∨
      (pt (z - c) ∈ (B y).trace ∨ ((OnePoint.infty : Sph) ∈ (B y).trace ∧ z - c = 0)) ∨
      (z - c - value (B y).finish ∈ Complex.ofReal '' Ici 0) := by
    intro y z
    have e : z ∈ lineSet (B y) c ↔ z - c ∈ range (ext (B y)) := by
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨t, by ring⟩
      · rintro ⟨t, ht⟩; exact ⟨t, by show ext (B y) t + c = z; rw [ht]; ring⟩
    rw [e, range_ext, value_image]
    have ray : ∀ (v w : ℂ) (S : Set ℝ), w ∈ (fun t : ℝ => v + (t:ℂ)) '' S ↔ w - v ∈ Complex.ofReal '' S := by
      intro v w S
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by ring⟩
      · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by show v + Complex.ofReal t = w; rw [h]; ring⟩
    simp only [mem_union, ray, mem_preimage, mem_inter_iff, mem_setOf_eq, mem_singleton_iff]
  have real : ∀ S : Set ℝ, IsClosed S → MeasurableSet (Complex.ofReal '' S) := fun S hS =>
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap S hS).measurableSet
  refine ⟨fun y => isClosed_lineSet _ _, ?_, fun K hK => ?_⟩
  · have e : {p : Y × ℂ | p.2 ∈ lineSet (B p.1) c} =
        (fun p : Y × ℂ => p.2 - c - value (B p.1).start) ⁻¹' (Complex.ofReal '' Iic 0) ∪
        (((fun p : Y × ℂ => (B p.1, pt (p.2 - c))) ⁻¹' {z : Curve × Sph | z.2 ∈ z.1.trace} ∪
          (Prod.fst ⁻¹' {y | (OnePoint.infty : Sph) ∈ (B y).trace} ∩ (fun p : Y × ℂ => p.2 - c) ⁻¹' {0})) ∪
        (fun p : Y × ℂ => p.2 - c - value (B p.1).finish) ⁻¹' (Complex.ofReal '' Ici 0)) := by
      ext p
      exact mem p.1 p.2
    rw [e]
    have h2 : Measurable fun p : Y × ℂ => p.2 - c := measurable_snd.sub_const c
    refine MeasurableSet.union ?_ (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_)
    · exact (h2.sub (hs.comp measurable_fst)) (real _ isClosed_Iic)
    · exact ((hB.comp measurable_fst).prodMk (continuous_pt.measurable.comp h2))
        IGBlueprint.Lib.N5_3.measurable_tracePoint
    · exact (measurable_fst hinf).inter (h2 (measurableSet_singleton 0))
    · exact (h2.sub (hf.comp measurable_fst)) (real _ isClosed_Ici)
  · set K' : Set ℂ := (fun z => z - c) '' K with hK'
    have hK'c : IsCompact K' := hK.image (by fun_prop)
    have ray : ∀ (v : ℂ) (S : Set ℝ), Disjoint K' ((fun t : ℝ => v + (t:ℂ)) '' S) ↔
        v ∉ K' - Complex.ofReal '' S := by
      intro v S
      rw [disjoint_left]
      constructor
      · rintro h ⟨k, hk, _, ⟨t, ht, rfl⟩, e⟩
        exact h hk ⟨t, ht, by
          have e' : k - (t:ℂ) = v := e
          rw [← e']; ring⟩
      · rintro h k hk ⟨t, ht, rfl⟩
        exact h ⟨_, hk, _, mem_image_of_mem _ ht, show v + (t:ℂ) - (t:ℂ) = v by ring⟩
    have hsub : ∀ S : Set ℝ, IsClosed S → IsClosed (K' - Complex.ofReal '' S) := by
      intro S hS
      have h1 : IsClosed (Complex.ofReal '' S) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap S hS
      rw [sub_eq_add_neg, add_comm]
      exact h1.neg.add_right_of_isCompact hK'c
    have e : {y | Disjoint K (lineSet (B y) c)} =
        {y | (value (B y).start) ∈ (K' - Complex.ofReal '' Iic 0)}ᶜ ∩
        (({y | Disjoint (B y).trace (pt '' K')} ∩ ({_y : Y | (0:ℂ) ∈ K'} ∩
          {y | (OnePoint.infty : Sph) ∈ (B y).trace})ᶜ) ∩
        {y | (value (B y).finish) ∈ (K' - Complex.ofReal '' Ici 0)}ᶜ) := by
      ext y
      have d1 : Disjoint K (lineSet (B y) c) ↔ Disjoint K' (range (ext (B y))) := by
        rw [disjoint_left, disjoint_left]
        constructor
        · rintro h _ ⟨k, hk, rfl⟩ ⟨t, ht⟩
          exact h hk ⟨t, by show ext (B y) t + c = k; rw [ht]; ring⟩
        · rintro h k hk ⟨t, rfl⟩
          exact h ⟨_, hk, rfl⟩ ⟨t, by ring⟩
      have d2 : Disjoint K' (value '' (B y).trace) ↔ Disjoint (B y).trace (pt '' K') ∧
          ¬ ((0:ℂ) ∈ K' ∧ (OnePoint.infty : Sph) ∈ (B y).trace) := by
        rw [disjoint_left, disjoint_left]
        constructor
        · intro h
          refine ⟨?_, fun ⟨h0, hi⟩ => h h0 ⟨_, hi, rfl⟩⟩
          rintro _ hw ⟨k, hk, rfl⟩
          exact h hk ⟨_, hw, rfl⟩
        · rintro ⟨h1, h2⟩ k hk ⟨w, hw, rfl⟩
          induction w using OnePoint.rec with
          | infty => exact h2 ⟨hk, hw⟩
          | coe z => exact h1 hw ⟨z, hk, rfl⟩
      show Disjoint K (lineSet (B y) c) ↔ _
      rw [d1, range_ext, disjoint_union_right, disjoint_union_right, ray, ray, d2]
      rfl
    rw [e]
    refine (hs (hsub _ isClosed_Iic).measurableSet).compl.inter
      ((MeasurableSet.inter ?_ ((MeasurableSet.const _).inter hinf).compl).inter
        (hf (hsub _ isClosed_Ici).measurableSet).compl)
    exact hB (IGBlueprint.Lib.N4_1.measurableSet_disjoint_trace (hK'c.image continuous_pt))

variable [StandardBorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

theorem nm_junked {G : Y → Set ℂ} (hG : Code G) : NullMeasurableSet {y | Junked (G y)} μ := by
  refine NullMeasurableSet.inter (MeasurableSet.const _).nullMeasurableSet ?_
  have e : {y | ∀ z ∈ junk.trace, z ∈ pt '' G y} = {y | ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 →
      junk.run t ≠ OnePoint.infty ∧ value (junk.run t) ∈ G y} := by
    ext y
    constructor
    · intro h t ht
      obtain ⟨z, hz, e⟩ := h _ ⟨t, ht, rfl⟩
      rw [← e]
      exact ⟨pt_ne z, hz⟩
    · rintro h _ ⟨t, ht, rfl⟩
      exact ⟨_, (h t ht).2, pt_value (h t ht).1⟩
  show NullMeasurableSet {y | ∀ z ∈ junk.trace, z ∈ pt '' G y} μ
  rw [e]
  refine nm_forall μ ?_
  have hr : Measurable fun p : Y × ℝ => junk.run p.2 :=
    measurable_run.comp ((measurable_const (a := junk)).prodMk measurable_snd)
  have hm : MeasurableSet {p : Y × ℝ | p.2 ∈ Icc (0:ℝ) 1 →
      junk.run p.2 ≠ OnePoint.infty ∧ value (junk.run p.2) ∈ G p.1} := by
    have a : MeasurableSet {p : Y × ℝ | p.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {p : Y × ℝ | junk.run p.2 ≠ OnePoint.infty} :=
      (hr (measurableSet_singleton _)).compl
    have c : MeasurableSet {p : Y × ℝ | value (junk.run p.2) ∈ G p.1} :=
      (measurable_fst.prodMk (measurable_value.comp hr)) hG.mem
    exact (a.compl.union (b.inter c)).congr (by
      ext p; simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_setOf_eq]; tauto)
  exact hm.compl

theorem nm_ahead {B : Y → Curve} (hB : Measurable B) (c : ℂ) : NullMeasurableSet {y | Ahead (B y) c} μ := by
  refine (nm_junked μ (code_line hB c)).inter ?_
  have hs : Measurable fun p : Y × ℝ => value (B p.1).start := measurable_value.comp
    (measurable_run.comp ((hB.comp measurable_fst).prodMk (measurable_const (a := (0:ℝ)))))
  have hf : Measurable fun p : Y × ℝ => value (B p.1).finish := measurable_value.comp
    (measurable_run.comp ((hB.comp measurable_fst).prodMk (measurable_const (a := (1:ℝ)))))
  have hr : Measurable fun p : Y × ℝ => value ((B p.1).run p.2) := measurable_value.comp
    (measurable_run.comp ((hB.comp measurable_fst).prodMk measurable_snd))
  have he : Measurable fun p : Y × ℝ => ext (B p.1) p.2 := by
    refine Measurable.ite (measurable_snd measurableSet_Iio)
      (hs.add (Complex.measurable_ofReal.comp measurable_snd)) (Measurable.ite (measurable_snd measurableSet_Iic) hr
        (hf.add (Complex.measurable_ofReal.comp (measurable_snd.sub_const 1))))
  have h : MeasurableSet {p : Y × (ℝ × ℝ) | p.2.1 < p.2.2 ∧ pt (ext (B p.1) p.2.1 + c) = junk.start ∧
      pt (ext (B p.1) p.2.2 + c) = junk.finish} := by
    have m1 : Measurable fun p : Y × (ℝ × ℝ) => pt (ext (B p.1) p.2.1 + c) := continuous_pt.measurable.comp
      ((he.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add_const c)
    have m2 : Measurable fun p : Y × (ℝ × ℝ) => pt (ext (B p.1) p.2.2 + c) := continuous_pt.measurable.comp
      ((he.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).add_const c)
    exact (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).inter
      ((measurableSet_eq_fun m1 measurable_const).inter (measurableSet_eq_fun m2 measurable_const))
  have e : {y | ∃ s u : ℝ, s < u ∧ pt (ext (B y) s + c) = junk.start ∧ pt (ext (B y) u + c) = junk.finish} =
      {y | ∃ z : ℝ × ℝ, (y, z) ∈ {p : Y × (ℝ × ℝ) | p.2.1 < p.2.2 ∧ pt (ext (B p.1) p.2.1 + c) = junk.start ∧
        pt (ext (B p.1) p.2.2 + c) = junk.finish}} := by
    ext y; simp
  show NullMeasurableSet {y | ∃ s u : ℝ, s < u ∧ _} μ
  rw [e]
  exact nm_exists μ h

theorem nm_arc {F H : Y → Set ℂ} (hF : Code F) (hH : Code H) : NullMeasurableSet {y | Arc (F y) (H y)} μ := by
  letI : MeasurableSpace C(unitInterval, ℂ) := borel _
  have : BorelSpace C(unitInterval, ℂ) := ⟨rfl⟩
  have hinj : MeasurableSet {γ : C(unitInterval, ℂ) | Function.Injective γ} := by
    have e : {γ : C(unitInterval, ℂ) | Function.Injective γ} = (⋃ n : ℕ,
        {γ : C(unitInterval, ℂ) | ∃ p : {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2},
          γ p.1.1 = γ p.1.2})ᶜ := by
      ext γ
      simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · rintro h n ⟨p, hp⟩ e
        rw [h e, dist_self] at hp
        have : (0:ℝ) < 1 / (n + 1) := by positivity
        linarith
      · intro h a b hab
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
        exact h n ⟨(a, b), hn.le⟩ hab
    rw [e]
    refine (MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_).compl
    have : CompactSpace {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2} :=
      isCompact_iff_compactSpace.1 (isClosed_le continuous_const continuous_dist).isCompact
    have hc : IsClosed {q : C(unitInterval, ℂ) ×
        {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2} | q.1 q.2.1.1 = q.1 q.2.1.2} :=
      isClosed_eq (continuous_eval.comp (continuous_fst.prodMk (by fun_prop)))
        (continuous_eval.comp (continuous_fst.prodMk (by fun_prop)))
    have e2 : {γ : C(unitInterval, ℂ) | ∃ p : {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2},
        γ p.1.1 = γ p.1.2} = Prod.fst '' {q : C(unitInterval, ℂ) ×
        {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2} | q.1 q.2.1.1 = q.1 q.2.1.2} := by
      ext γ; simp
    rw [e2]
    exact isClosedMap_fst_of_compactSpace _ hc
  have hin : ∀ G : Y → Set ℂ, Code G →
      MeasurableSet {p : Y × C(unitInterval, ℂ) | ∀ u, p.2 u ∈ G p.1} := by
    intro G hG
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense unitInterval
    have e : {p : Y × C(unitInterval, ℂ) | ∀ u, p.2 u ∈ G p.1} =
        ⋂ u ∈ D, (fun p : Y × C(unitInterval, ℂ) => (p.1, p.2 u)) ⁻¹' {q | q.2 ∈ G q.1} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter, mem_preimage]
      refine ⟨fun h u _ => h u, fun h u => ?_⟩
      have hcl : IsClosed (p.2 ⁻¹' G p.1) := (hG.closed p.1).preimage p.2.continuous
      exact hcl.closure_subset_iff.2 (fun v hv => h v hv) (hDd u)
    rw [e]
    refine MeasurableSet.biInter hDc fun u _ => ?_
    exact (measurable_fst.prodMk ((continuous_eval_const u).measurable.comp measurable_snd)) hG.mem
  have e : {y | Arc (F y) (H y)} = {y | ∃ γ, (y, γ) ∈
      (Prod.snd ⁻¹' {γ : C(unitInterval, ℂ) | Function.Injective γ} ∩
        ({p : Y × C(unitInterval, ℂ) | ∀ u, p.2 u ∈ F p.1} ∩ {p | ∀ u, p.2 u ∈ H p.1}))} := by
    ext y
    exact exists_congr fun γ => and_congr_right fun _ => forall_and
  rw [e]
  exact nm_exists μ ((measurable_snd hinj).inter ((hin F hF).inter (hin H hH)))

end Meas

/-! ### The crossing pairs -/

/-- The conditions of `AnnularCut.crossing`: width `m`, start points `q`, lower force point `f`, receiver angle `θ`,
turns `off` and receivers `(lo, hi)`. -/
def Cross (m : ℝ) (q : Bool → ℂ) (f : ℝ) (θ : ℝ → ℝ) (off lo hi : Bool → ℝ) (A : DirectedPair) : Prop :=
  ((∀ s : Bool, let B := if s then A.2 else A.1
      B.Simple ∧ B.start = pt (q s) ∧ B.finish ∈ pt '' {z : ℂ | z.re = m} ∧
        B.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) ∧ B.firstTime (pt '' {z : ℂ | z.re = m}) = 1 ∧
        ∀ j : ℤ, ∀ e : Bool, pt (deck j (q e)) ∉ B.openTrace) ∧
    Disjoint (A.1.trace \ {A.1.start}) (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f - fullTurn) f) ∧
    (∀ j : ℤ, let C := (line m A.1).translate j
      let D := (line m A.2).translate j
      C.lower D ∧ D.lower ((line m A.1).translate (j + 1)) ∧
        ¬ C.sharedAny D ∧ ¬ D.sharedAny ((line m A.1).translate (j + 1)))) ∧
  A.1.finish ∈ {z ∈ pt '' {z : ℂ | z.re = m} | θ (value z).im - off false ∈ Ioo (lo false) (hi false)} ∧
  A.2.finish ∈ {z ∈ pt '' {z : ℂ | z.re = m} | θ (value z).im - off true ∈ Ioo (lo true) (hi true)}

theorem mem_edge (m : ℝ) (w : Sph) : w ∈ pt '' {z : ℂ | z.re = m} ↔ w ≠ OnePoint.infty ∧ (value w).re = m := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨pt_ne z, hz⟩
  · rintro ⟨h, hr⟩; exact ⟨value w, hr, pt_value h⟩

theorem mem_closure_strip (m : ℝ) (w : Sph) : w ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) ↔
    0 < m ∧ (w = OnePoint.infty ∨ (value w).re ∈ Icc 0 m) := by
  have hstrip : {z : ℂ | z.re ∈ Ioo 0 m} = Complex.re ⁻¹' Ioo 0 m := rfl
  rcases le_or_gt m 0 with hm | hm
  · have : {z : ℂ | z.re ∈ Ioo 0 m} = ∅ := by
      ext z
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2]
    rw [this, image_empty, closure_empty]
    simp [hm.not_gt]
  rw [and_iff_right hm]
  have hcl : closure {z : ℂ | z.re ∈ Ioo 0 m} = Complex.re ⁻¹' Icc 0 m := by
    rw [hstrip, Complex.closure_preimage_re, closure_Ioo hm.ne]
  constructor
  · intro h
    have hsub : IsClosed ({OnePoint.infty} ∪ pt '' (Complex.re ⁻¹' Icc 0 m)) := by
      have e : ({OnePoint.infty} ∪ pt '' (Complex.re ⁻¹' Icc 0 m) : Set Sph)ᶜ =
          pt '' (Complex.re ⁻¹' Icc 0 m)ᶜ := by
        ext v
        induction v using OnePoint.rec with
        | infty =>
          simp only [mem_compl_iff, mem_union, mem_singleton_iff, true_or, not_true, false_iff]
          rintro ⟨z, _, hz⟩; exact pt_ne z hz
        | coe z =>
          have h1 : (z : Sph) ≠ OnePoint.infty := OnePoint.coe_ne_infty z
          have h2 : ∀ S : Set ℂ, (z : Sph) ∈ pt '' S ↔ z ∈ S := fun S => pt_injective.mem_set_image
          simp only [mem_compl_iff, mem_union, mem_singleton_iff, h1, false_or, h2]
      refine isOpen_compl_iff.1 ?_
      rw [e]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isClosed_Icc.preimage Complex.continuous_re).isOpen_compl
    have : w ∈ {OnePoint.infty} ∪ pt '' (Complex.re ⁻¹' Icc 0 m) := by
      refine closure_minimal ?_ hsub h
      rintro _ ⟨z, hz, rfl⟩
      exact Or.inr ⟨z, Ioo_subset_Icc_self hz, rfl⟩
    rcases this with h | ⟨z, hz, rfl⟩
    · exact Or.inl h
    · exact Or.inr hz
  · have hinf : (OnePoint.infty : Sph) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) := by
      have ht : Tendsto (fun n : ℕ => pt (((m/2 : ℝ) : ℂ) + (n:ℝ) * Complex.I)) atTop (𝓝 OnePoint.infty) := by
        have h' : Tendsto (fun n : ℕ => ((m/2 : ℝ) : ℂ) + (n:ℝ) * Complex.I) atTop (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
          refine le_trans ?_ (Complex.abs_im_le_norm _)
          simp
        exact OnePoint.tendsto_coe_infty.comp h'
      refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
      show (((m/2 : ℝ) : ℂ) + (n:ℝ) * Complex.I).re ∈ Ioo 0 m
      simp [hm]
    rintro (rfl | h)
    · exact hinf
    by_cases hw : w = OnePoint.infty
    · exact hw ▸ hinf
    rw [← pt_value hw]
    refine image_closure_subset_closure_image continuous_pt ⟨_, ?_, rfl⟩
    rw [hcl]; exact h

theorem firstTime_eq_one (B : Curve) (E : Set Sph) :
    B.firstTime E = 1 ↔ ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → B.run t ∈ E → t = 1 := by
  have hbd : BddBelow (insert 1 {t ∈ unitInterval | B.run t ∈ E}) := by
    refine ⟨0, fun t ht => ?_⟩
    rcases ht with rfl | ht
    · exact zero_le_one
    · exact ht.1.1
  unfold Curve.firstTime
  constructor
  · intro h t ht hE
    have := csInf_le hbd (mem_insert_of_mem _ ⟨ht, hE⟩)
    rw [h] at this
    exact le_antisymm ht.2 this
  · intro h
    refine le_antisymm (csInf_le hbd (mem_insert _ _)) (le_csInf (insert_nonempty _ _) fun t ht => ?_)
    rcases ht with rfl | ⟨ht, hE⟩
    · exact le_rfl
    · exact (h t ht hE).ge

/-- **The crossing pairs are universally measurable**, jointly in Borel data. -/
theorem nm_cross {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m f : X → ℝ} {q : X → Bool → ℂ}
    {θ : X → ℝ → ℝ} {off lo hi : X → Bool → ℝ} (hm : Measurable m) (hf : Measurable f)
    (hq : ∀ s, Measurable fun x => q x s) (hq0 : ∀ x s, (q x s).re = 0)
    (hθ : Measurable fun p : X × ℝ => θ p.1 p.2) (hoff : ∀ s, Measurable fun x => off x s)
    (hlo : ∀ s, Measurable fun x => lo x s) (hhi : ∀ s, Measurable fun x => hi x s)
    (μ : Measure (X × DirectedPair)) [IsFiniteMeasure μ] :
    NullMeasurableSet {p | Cross (m p.1) (q p.1) (f p.1) (θ p.1) (off p.1) (lo p.1) (hi p.1) p.2} μ := by
  set Y := X × DirectedPair with hY
  set B : Bool → Y → Curve := fun s p => if s then p.2.2 else p.2.1 with hBdef
  have hB : ∀ s, Measurable (B s) := by
    intro s
    cases s
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have hm' : Measurable fun p : Y => m p.1 := hm.comp measurable_fst
  have hrun : ∀ s, Measurable fun z : Y × ℝ => (B s z.1).run z.2 := fun s =>
    measurable_run.comp (((hB s).comp measurable_fst).prodMk measurable_snd)
  have hend : ∀ s (t : ℝ), Measurable fun p : Y => (B s p).run t := fun s t =>
    measurable_run.comp ((hB s).prodMk (measurable_const (a := t)))
  have hsimple : ∀ s, NullMeasurableSet {p : Y | (B s p).Simple} μ := by
    intro s
    have e : {p : Y | (B s p).Simple} = {p | ∀ z : ℝ × ℝ, z.1 ∈ Icc (0:ℝ) 1 → z.2 ∈ Icc (0:ℝ) 1 →
        (B s p).run z.1 = (B s p).run z.2 → z.1 = z.2} := by
      ext p
      exact ⟨fun h z h1 h2 he => h h1 h2 he, fun h a ha b hb he => h (a, b) ha hb he⟩
    rw [e]
    refine nm_forall μ ?_
    have r1 : Measurable fun z : Y × (ℝ × ℝ) => (B s z.1).run z.2.1 :=
      (hrun s).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have r2 : Measurable fun z : Y × (ℝ × ℝ) => (B s z.1).run z.2.2 :=
      (hrun s).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have a : MeasurableSet {z : Y × (ℝ × ℝ) | z.2.1 ∈ Icc (0:ℝ) 1} :=
      (measurable_fst.comp measurable_snd) measurableSet_Icc
    have b : MeasurableSet {z : Y × (ℝ × ℝ) | z.2.2 ∈ Icc (0:ℝ) 1} :=
      (measurable_snd.comp measurable_snd) measurableSet_Icc
    have c : MeasurableSet {z : Y × (ℝ × ℝ) | (B s z.1).run z.2.1 = (B s z.1).run z.2.2} :=
      measurableSet_eq_fun r1 r2
    have d : MeasurableSet {z : Y × (ℝ × ℝ) | z.2.1 = z.2.2} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    exact ((a.inter (b.inter c)).diff d).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_setOf_eq, Classical.not_imp, and_assoc] <;> exact Iff.rfl)
  have hstart : ∀ s, MeasurableSet {p : Y | (B s p).start = pt (q p.1 s)} := fun s =>
    measurableSet_eq_fun (hend s 0) (continuous_pt.measurable.comp ((hq s).comp measurable_fst))
  have hfin : ∀ s, MeasurableSet {p : Y | (B s p).finish ∈ pt '' {z : ℂ | z.re = m p.1}} := by
    intro s
    simp only [mem_edge]
    exact ((hend s 1) (measurableSet_singleton _)).compl.inter
      (measurableSet_eq_fun (Complex.measurable_re.comp (measurable_value.comp (hend s 1))) hm')
  have htr : ∀ s, NullMeasurableSet
      {p : Y | (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)})} μ := by
    intro s
    have e : {p : Y | (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)})} =
        {p | ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → 0 < m p.1 ∧
          ((B s p).run t = OnePoint.infty ∨ (value ((B s p).run t)).re ∈ Icc 0 (m p.1))} := by
      ext p
      simp only [← mem_closure_strip]
      exact ⟨fun h t ht => h ⟨t, ht, rfl⟩, fun h _ ⟨t, ht, e⟩ => e ▸ h t ht⟩
    rw [e]
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {z : Y × ℝ | 0 < m z.1.1} :=
      measurableSet_lt measurable_const (hm'.comp measurable_fst)
    have c : MeasurableSet {z : Y × ℝ | (B s z.1).run z.2 = OnePoint.infty} :=
      (hrun s) (measurableSet_singleton _)
    have r : Measurable fun z : Y × ℝ => (value ((B s z.1).run z.2)).re :=
      Complex.measurable_re.comp (measurable_value.comp (hrun s))
    have d : MeasurableSet {z : Y × ℝ | (value ((B s z.1).run z.2)).re ∈ Icc 0 (m z.1.1)} :=
      (measurableSet_le measurable_const r).inter (measurableSet_le r (hm'.comp measurable_fst))
    exact (a.diff (b.inter (c.union d))).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_union, mem_setOf_eq, Classical.not_imp] <;> exact Iff.rfl)
  have hfirst : ∀ s, NullMeasurableSet
      {p : Y | (B s p).firstTime (pt '' {z : ℂ | z.re = m p.1}) = 1} μ := by
    intro s
    simp only [firstTime_eq_one, mem_edge]
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {z : Y × ℝ | (B s z.1).run z.2 ≠ OnePoint.infty} :=
      ((hrun s) (measurableSet_singleton _)).compl
    have c : MeasurableSet {z : Y × ℝ | (value ((B s z.1).run z.2)).re = m z.1.1} :=
      measurableSet_eq_fun (Complex.measurable_re.comp (measurable_value.comp (hrun s)))
        (hm'.comp measurable_fst)
    have d : MeasurableSet {z : Y × ℝ | z.2 = 1} := measurable_snd (measurableSet_singleton 1)
    exact ((a.inter (b.inter c)).diff d).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_setOf_eq, Classical.not_imp, and_assoc] <;> exact Iff.rfl)
  have hopen : ∀ s (j : ℤ) (e : Bool), NullMeasurableSet {p : Y | pt (deck j (q p.1 e)) ∉ (B s p).openTrace} μ := by
    intro s j e
    have e' : {p : Y | pt (deck j (q p.1 e)) ∉ (B s p).openTrace} =
        {p | ∀ t : ℝ, t ∈ Ioo (0:ℝ) 1 → (B s p).run t ≠ pt (deck j (q p.1 e))} := by
      ext p
      exact ⟨fun h t ht he => h ⟨t, ht, he⟩, fun h ⟨t, ht, he⟩ => h t ht he⟩
    rw [e']
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Ioo (0:ℝ) 1} := measurable_snd measurableSet_Ioo
    have hd : Measurable fun z : ℂ => deck j z := by unfold deck; fun_prop
    have c : MeasurableSet {z : Y × ℝ | (B s z.1).run z.2 = pt (deck j (q z.1.1 e))} :=
      measurableSet_eq_fun (hrun s) (continuous_pt.measurable.comp (hd.comp
        ((hq e).comp (measurable_fst.comp measurable_fst))))
    exact (a.inter c).congr (by
      ext z; simp only [mem_inter_iff, mem_setOf_eq, Classical.not_imp, not_not] <;> exact Iff.rfl)
  have hdisj : NullMeasurableSet {p : Y | Disjoint (p.2.1.trace \ {p.2.1.start})
      (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f p.1 - fullTurn) (f p.1))} μ := by
    have seg : ∀ (w : Sph) (a b : ℝ), w ∈ pt '' (fun y : ℝ => y * Complex.I) '' Icc a b ↔
        w ≠ OnePoint.infty ∧ (value w).re = 0 ∧ (value w).im ∈ Icc a b := by
      intro w a b
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨pt_ne _, by simp [value_pt], by simpa [value_pt] using hy⟩
      · rintro ⟨h, hr, hi⟩
        refine ⟨value w, ⟨(value w).im, hi, ?_⟩, pt_value h⟩
        apply Complex.ext <;> simp [hr]
    have e : {p : Y | Disjoint (p.2.1.trace \ {p.2.1.start})
        (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f p.1 - fullTurn) (f p.1))} =
        {p | ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → (B false p).run t ≠ (B false p).run 0 →
          ¬ ((B false p).run t ≠ OnePoint.infty ∧ (value ((B false p).run t)).re = 0 ∧
            (value ((B false p).run t)).im ∈ Icc (f p.1 - fullTurn) (f p.1))} := by
      ext p
      simp only [← seg]
      show Disjoint _ _ ↔ ∀ t : ℝ, _
      rw [disjoint_left]
      exact ⟨fun h t ht hne => h ⟨⟨t, ht, rfl⟩, hne⟩,
        fun h w ⟨⟨t, ht, e⟩, hne⟩ => e ▸ h t ht (e.symm ▸ hne)⟩
    rw [e]
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {z : Y × ℝ | (B false z.1).run z.2 = (B false z.1).run 0} :=
      measurableSet_eq_fun (hrun false) ((hend false 0).comp measurable_fst)
    have c : MeasurableSet {z : Y × ℝ | (B false z.1).run z.2 = OnePoint.infty} :=
      (hrun false) (measurableSet_singleton _)
    have hv : Measurable fun z : Y × ℝ => value ((B false z.1).run z.2) := measurable_value.comp (hrun false)
    have d : MeasurableSet {z : Y × ℝ | (value ((B false z.1).run z.2)).re = 0} :=
      measurableSet_eq_fun (Complex.measurable_re.comp hv) measurable_const
    have hf' : Measurable fun z : Y × ℝ => f z.1.1 := hf.comp (measurable_fst.comp measurable_fst)
    have g : MeasurableSet {z : Y × ℝ | (value ((B false z.1).run z.2)).im ∈
        Icc (f z.1.1 - fullTurn) (f z.1.1)} :=
      (measurableSet_le (hf'.sub_const _) (Complex.measurable_im.comp hv)).inter
        (measurableSet_le (Complex.measurable_im.comp hv) hf')
    exact ((a.diff b).inter (c.compl.inter (d.inter g))).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_compl_iff, mem_setOf_eq, Classical.not_imp, not_not,
        and_assoc] <;> exact Iff.rfl)
  have hcode : ∀ s (j : ℤ), Code fun p : Y => lineSet (B s p) (fullTurn * j * Complex.I) := fun s j =>
    code_line (hB s) _
  have hrange : ∀ (a : ℝ) (C : Curve) (j : ℤ),
      range ((line a C).translate j).pos = lineSet C (fullTurn * j * Complex.I) := fun _ _ _ => rfl
  have hinf : ∀ s, MeasurableSet {p : Y | (OnePoint.infty : Sph) ∈ (B s p).trace} := fun s =>
    ((hB s).prodMk (measurable_const (a := (OnePoint.infty : Sph)))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have hshare : ∀ (s t : Bool) (i k : ℤ), NullMeasurableSet {p : Y |
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ (OnePoint.infty : Sph) ∈ (B t p).trace) ∨
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ Junked (lineSet (B t p) (fullTurn * k * Complex.I))) ∨
      ((OnePoint.infty : Sph) ∈ (B t p).trace ∧ Ahead (B s p) (fullTurn * i * Complex.I)) ∨
      Arc (lineSet (B s p) (fullTurn * i * Complex.I)) (lineSet (B t p) (fullTurn * k * Complex.I))} μ := by
    intro s t i k
    exact ((hinf s).inter (hinf t)).nullMeasurableSet.union
      (((hinf s).nullMeasurableSet.inter (nm_junked μ (hcode t k))).union
      (((hinf t).nullMeasurableSet.inter (nm_ahead μ (hB s) _)).union
      (nm_arc μ (hcode s i) (hcode t k))))
  have hrec : ∀ s, MeasurableSet {p : Y | (B s p).finish ∈
      {z ∈ pt '' {z : ℂ | z.re = m p.1} | θ p.1 (value z).im - off p.1 s ∈ Ioo (lo p.1 s) (hi p.1 s)}} := by
    intro s
    have hv : Measurable fun p : Y => θ p.1 (value (B s p).finish).im - off p.1 s :=
      (hθ.comp (measurable_fst.prodMk (Complex.measurable_im.comp (measurable_value.comp (hend s 1))))).sub
        ((hoff s).comp measurable_fst)
    exact (hfin s).inter ((measurableSet_lt ((hlo s).comp measurable_fst) hv).inter
      (measurableSet_lt hv ((hhi s).comp measurable_fst)))
  have hbasic : ∀ s, NullMeasurableSet {p : Y | (B s p).Simple ∧ (B s p).start = pt (q p.1 s) ∧
      (B s p).finish ∈ pt '' {z : ℂ | z.re = m p.1} ∧
      (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)}) ∧
      (B s p).firstTime (pt '' {z : ℂ | z.re = m p.1}) = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (q p.1 e)) ∉ (B s p).openTrace} μ := by
    intro s
    refine (hsimple s).inter ((hstart s).nullMeasurableSet.inter ((hfin s).nullMeasurableSet.inter
      ((htr s).inter ((hfirst s).inter ?_))))
    exact (NullMeasurableSet.iInter fun j : ℤ => NullMeasurableSet.iInter fun e : Bool => hopen s j e).congr
      (Filter.Eventually.of_forall fun p => propext
        ⟨fun h j e => mem_iInter.1 (mem_iInter.1 h j) e,
          fun h => mem_iInter.2 fun j => mem_iInter.2 fun e => h j e⟩)
  set L : ℤ → Set Y := fun j => {p | LowerSets (lineSet (B false p) (fullTurn * j * Complex.I))
      (lineSet (B true p) (fullTurn * j * Complex.I)) ∧
    LowerSets (lineSet (B true p) (fullTurn * j * Complex.I))
      (lineSet (B false p) (fullTurn * (j + 1 : ℤ) * Complex.I))} with hL
  set S : Bool → Bool → ℤ → ℤ → Set Y := fun s t i k => {p |
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ (OnePoint.infty : Sph) ∈ (B t p).trace) ∨
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ Junked (lineSet (B t p) (fullTurn * k * Complex.I))) ∨
      ((OnePoint.infty : Sph) ∈ (B t p).trace ∧ Ahead (B s p) (fullTurn * i * Complex.I)) ∨
      Arc (lineSet (B s p) (fullTurn * i * Complex.I)) (lineSet (B t p) (fullTurn * k * Complex.I))} with hS
  set Basic : Set Y := {p | ∀ s : Bool, (B s p).Simple ∧ (B s p).start = pt (q p.1 s) ∧
      (B s p).finish ∈ pt '' {z : ℂ | z.re = m p.1} ∧
      (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)}) ∧
      (B s p).firstTime (pt '' {z : ℂ | z.re = m p.1}) = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (q p.1 e)) ∉ (B s p).openTrace} with hBasic
  set R : Bool → Set Y := fun s => {p | (B s p).finish ∈
      {z ∈ pt '' {z : ℂ | z.re = m p.1} | θ p.1 (value z).im - off p.1 s ∈ Ioo (lo p.1 s) (hi p.1 s)}} with hR
  have good : ∀ p ∈ Basic, ∀ s, Good (m p.1) (B s p) := by
    intro p hp s
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hp s
    rw [mem_edge] at h3
    have h2' : value (B s p).start = q p.1 s := by rw [h2]; rfl
    have hcl : ∀ t ∈ Icc (0:ℝ) 1, 0 < m p.1 ∧ ((B s p).run t = OnePoint.infty ∨
        (value ((B s p).run t)).re ∈ Icc 0 (m p.1)) := fun t ht =>
      (mem_closure_strip _ _).1 (h4 ⟨t, ht, rfl⟩)
    exact ⟨h1, h2 ▸ pt_ne _, h3.1, h2' ▸ hq0 p.1 s, h3.2, (hcl 0 ⟨le_rfl, zero_le_one⟩).1.le,
      fun t ht hne => (hcl t ht).2.resolve_left hne⟩
  have main : {p : Y | Cross (m p.1) (q p.1) (f p.1) (θ p.1) (off p.1) (lo p.1) (hi p.1) p.2} =
      (Basic ∩ ({p | Disjoint (p.2.1.trace \ {p.2.1.start})
          (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f p.1 - fullTurn) (f p.1))} ∩
        ⋂ j : ℤ, L j ∩ ((S false true j j)ᶜ ∩ (S true false j (j + 1))ᶜ))) ∩ (R false ∩ R true) := by
    ext p
    have step : p ∈ Basic → ∀ j : ℤ,
        (((line (m p.1) p.2.1).translate j).lower ((line (m p.1) p.2.2).translate j) ∧
          ((line (m p.1) p.2.2).translate j).lower ((line (m p.1) p.2.1).translate (j + 1)) ∧
          ¬ ((line (m p.1) p.2.1).translate j).sharedAny ((line (m p.1) p.2.2).translate j) ∧
          ¬ ((line (m p.1) p.2.2).translate j).sharedAny ((line (m p.1) p.2.1).translate (j + 1)) ↔
        p ∈ L j ∩ ((S false true j j)ᶜ ∩ (S true false j (j + 1))ᶜ)) := by
      intro hp j
      have g0 : Good (m p.1) p.2.1 := good p hp false
      have g1 : Good (m p.1) p.2.2 := good p hp true
      rw [lower_iff, lower_iff, sharedAny_iff g0 g1, sharedAny_iff g1 g0]
      simp only [hrange]
      exact (and_assoc).symm
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      have hb : p ∈ Basic := h1
      exact ⟨⟨hb, h2, mem_iInter.2 fun j => (step hb j).1 (h3 j)⟩, h4, h5⟩
    · rintro ⟨⟨hb, h2, h3⟩, h4, h5⟩
      exact ⟨⟨hb, h2, fun j => (step hb j).2 (mem_iInter.1 h3 j)⟩, h4, h5⟩
  rw [main]
  refine (NullMeasurableSet.inter ?_ (hdisj.inter (NullMeasurableSet.iInter fun j => ?_))).inter
    ((hrec false).nullMeasurableSet.inter (hrec true).nullMeasurableSet)
  · rw [hBasic, setOf_forall]
    exact NullMeasurableSet.iInter hbasic
  · exact ((nm_lower μ (hcode false j) (hcode true j)).inter
      (nm_lower μ (hcode true j) (hcode false (j + 1)))).inter
      ((hshare false true j j).compl.inter (hshare true false j (j + 1)).compl)

end

end IGBlueprint.Lib.N79_1Cross

end File_N79_1CrossMeas

section File_N79_1DiskMap

/-!
The normalized disc chart of the complement of two curves is an analytic condition on the curves.

For curves `a x`, `b x` depending measurably on `x`, let `region x` be the component of `0` in the
complement of their traces.  When the traces reach infinity, the existence of a uniformization of the
disc onto `region x` with `0 ↦ 0` and positive derivative is the projection of a Borel set of pairs
`(x, f)` with `f` a continuous map of the closed disc into the sphere.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Disk

open MeasureTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
open scoped Topology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- A nonnegative function, continuous on a compact space and measurable in the parameter, vanishes
somewhere for a measurable set of parameters. -/
theorem measurableSet_exists_zero {X K : Type*} [MeasurableSpace X] [PseudoMetricSpace K]
    [CompactSpace K] {g : X → K → ℝ} (hc : ∀ x, Continuous (g x)) (hm : ∀ k, Measurable fun x => g x k)
    (h0 : ∀ x k, 0 ≤ g x k) : MeasurableSet {x | ∃ k, g x k = 0} := by
  cases isEmpty_or_nonempty K
  · have : {x : X | ∃ k : K, g x k = 0} = ∅ := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.empty
  have e : {x | ∃ k, g x k = 0} = ⋂ n : ℕ, ⋃ i : ℕ, {x | g x (denseSeq K i) < 1 / (n + 1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩ n
      have ho : IsOpen {k | g x k < 1 / (n + 1)} := isOpen_lt (hc x) continuous_const
      obtain ⟨i, hi⟩ := (denseRange_denseSeq K).exists_mem_open ho
        ⟨k, by show g x k < 1 / (n + 1); rw [hk]; positivity⟩
      exact ⟨i, hi⟩
    · intro h
      choose i hi using h
      obtain ⟨k, -, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq (x := fun n => denseSeq K (i n))
        fun _ => mem_univ _
      refine ⟨k, ?_⟩
      have h1 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 (g x k)) :=
        ((hc x).tendsto k).comp ht
      have h2 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => h0 _ _) (fun n => (hi (φ n)).le) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt (hm _) measurable_const

/-! ### The maps -/

abbrev Ball := Metric.closedBall (0 : ℂ) 1
abbrev Maps := C(Ball, Sph)

instance : MeasurableSpace Maps := borel Maps
instance : BorelSpace Maps := ⟨rfl⟩

theorem maps_standard : StandardBorelSpace Maps := by
  have : CompleteSpace Sph := complete_of_compact
  infer_instance

theorem measurable_eval (z : Ball) : Measurable fun f : Maps => f z :=
  (ContinuousEvalConst.continuous_eval_const z).measurable

/-- The point of the closed disc nearest in the radial direction. -/
def clamp (z : ℂ) : Ball :=
  open Classical in
  if h : z ∈ Metric.closedBall (0 : ℂ) 1 then ⟨z, h⟩ else ⟨0, Metric.mem_closedBall_self zero_le_one⟩

theorem clamp_of_mem {z : ℂ} (h : z ∈ Metric.closedBall (0 : ℂ) 1) : (clamp z : ℂ) = z := by
  unfold clamp
  rw [dif_pos h]

/-- The finite value of `f` at `z`. -/
def fval (f : Maps) (z : ℂ) : ℂ := value (f (clamp z))

theorem measurable_fval (z : ℂ) : Measurable fun f : Maps => fval f z :=
  measurable_value.comp (measurable_eval _)

/-- The polynomial with the listed rational coefficients. -/
def poly : List (ℚ × ℚ) → ℂ → ℂ
  | [], _ => 0
  | q :: l, z => ((q.1 : ℝ) + (q.2 : ℝ) * Complex.I) + z * poly l z

theorem continuous_poly : ∀ l, Continuous (poly l)
  | [] => continuous_const
  | q :: l => continuous_const.add (continuous_id.mul (continuous_poly l))

/-! ### The conditions -/

variable {X : Type*} [MeasurableSpace X] (a b : X → Curve)

/-- The traces of the two curves. -/
def cut (x : X) : Set Sph := (a x).trace ∪ (b x).trace

/-- The component of `0` in the complement. -/
def region (x : X) : Set Sph := connectedComponentIn (cut a b x)ᶜ (pt 0)

/-- The finite part of the cut. -/
def flat (x : X) : Set ℂ := pt ⁻¹' cut a b x

/-- A countable dense set of points of a closed disc. -/
def pts (i : Disc) : Set (N79_1Cross.disc i) := Classical.choose (exists_countable_dense (N79_1Cross.disc i))

theorem pts_countable (i : Disc) : (pts i).Countable :=
  (Classical.choose_spec (exists_countable_dense (N79_1Cross.disc i))).1

theorem pts_dense (i : Disc) : Dense (pts i) :=
  (Classical.choose_spec (exists_countable_dense (N79_1Cross.disc i))).2

structure DiskGood (x : X) (f : Maps) : Prop where
  zero : f (clamp 0) = pt 0
  miss : ∀ z : Ball, ‖(z : ℂ)‖ < 1 → f z ∉ cut a b x
  edge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x
  inj : ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → f z = f w → z = w
  holo : ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ, ∃ l : List (ℚ × ℚ),
    ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)
  deriv : ∃ d : ℂ, Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
    0 < d.re ∧ d.im = 0

/-! ### Measurability -/

variable {a b}

theorem isClosed_cut (x : X) : IsClosed (cut a b x) :=
  (isCompact_trace _).isClosed.union (isCompact_trace _).isClosed

theorem code_flat (ha : Measurable a) (hb : Measurable b) : Code (flat a b) where
  closed x := (isClosed_cut x).preimage continuous_pt
  mem := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {p : X × ℂ | pt p.2 ∈ (c p.1).trace} :=
      fun c hc => ((hc.comp measurable_fst).prodMk (continuous_pt.measurable.comp measurable_snd))
        IGBlueprint.Lib.N5_3.measurable_tracePoint
    exact (h a ha).union (h b hb)
  miss K hK := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {x | ∃ z ∈ K, pt z ∈ (c x).trace} := by
      intro c hc
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      have key := measurableSet_exists_zero (X := X) (K := K × Icc (0:ℝ) 1)
        (g := fun x k => dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)))
        (fun x => (continuous_pt.comp (continuous_subtype_val.comp continuous_fst)).dist
          ((continuous_run (c x)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (measurable_const.dist (measurable_run.comp (hc.prodMk (measurable_const
          (a := (k.2 : ℝ))))))) (fun _ _ => dist_nonneg)
      have e : {x | ∃ z ∈ K, pt z ∈ (c x).trace} =
          {x | ∃ k : K × Icc (0:ℝ) 1, dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)) = 0} := by
        ext x
        constructor
        · rintro ⟨z, hz, t, ht, e⟩
          exact ⟨(⟨z, hz⟩, ⟨t, ht⟩), dist_eq_zero.2 e.symm⟩
        · rintro ⟨⟨z, t⟩, h⟩
          exact ⟨z, z.2, t, t.2, (dist_eq_zero.1 h).symm⟩
      rw [e]
      exact key
    have e : {x | Disjoint K (flat a b x)} =
        ({x | ∃ z ∈ K, pt z ∈ (a x).trace} ∪ {x | ∃ z ∈ K, pt z ∈ (b x).trace})ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union, not_or]
      constructor
      · intro hd
        exact ⟨fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inl h),
          fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine disjoint_left.2 fun z hz h => ?_
        rcases h with h | h
        exacts [h1 ⟨z, hz, h⟩, h2 ⟨z, hz, h⟩]
    rw [e]
    exact ((h a ha).union (h b hb)).compl

/-- When the cut reaches infinity, the region lies in the plane. -/
theorem region_eq {x : X} (hp : pole ∈ cut a b x) :
    region a b x = pt '' connectedComponentIn (flat a b x)ᶜ 0 := by
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  have hsub : (cut a b x)ᶜ ⊆ range pt := by
    intro w hw
    rcases eq_or_ne w OnePoint.infty with h | h
    · exact absurd (h ▸ hp) hw
    · exact ⟨value w, pt_value h⟩
  by_cases h0 : pt 0 ∈ cut a b x
  · rw [region, connectedComponentIn_eq_empty (not_not_intro h0),
      connectedComponentIn_eq_empty (F := (flat a b x)ᶜ) (not_not_intro h0), image_empty]
  apply Subset.antisymm
  · have hC : region a b x ⊆ (cut a b x)ᶜ := connectedComponentIn_subset _ _
    have himg : pt '' (pt ⁻¹' region a b x) = region a b x :=
      image_preimage_eq_of_subset (hC.trans hsub)
    have hpre : IsPreconnected (pt ⁻¹' region a b x) := by
      rw [← hind.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    rw [← himg]
    exact image_mono (hpre.subset_connectedComponentIn (mem_connectedComponentIn h0)
      fun z hz => hC hz)
  · refine (isPreconnected_connectedComponentIn.image pt continuous_pt.continuousOn
      ).subset_connectedComponentIn ⟨0, mem_connectedComponentIn h0, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact connectedComponentIn_subset (flat a b x)ᶜ 0 hz

theorem isOpen_region {x : X} (hp : pole ∈ cut a b x) : IsOpen (region a b x) := by
  rw [region_eq hp]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (((isClosed_cut x).preimage continuous_pt).isOpen_compl.connectedComponentIn)

theorem measurableSet_good (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} := by
  have hev : ∀ z : Ball, Measurable fun p : X × Maps => p.2 z := fun z =>
    (measurable_eval z).comp measurable_snd
  have htrace : ∀ c : X → Curve, Measurable c → MeasurableSet {x | pole ∈ (c x).trace} := fun c hc =>
    (hc.prodMk (measurable_const (a := pole))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have hpole : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1} :=
    measurable_fst ((htrace a ha).union (htrace b hb))
  have h0 : MeasurableSet {p : X × Maps | p.2 (clamp 0) = pt 0} :=
    hev _ (measurableSet_singleton _)
  have hmiss : MeasurableSet {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} := by
    have h : ∀ c : X → Curve, Measurable c → ∀ n : ℕ, MeasurableSet {p : X × Maps |
        ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)) = 0} := by
      intro c hc n
      have hsub : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.closedBall_subset_closedBall
          (sub_le_self _ (by positivity)) z.2
      have hcl : Continuous fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z := by
        have : (fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z) =
            fun z => ⟨z, hsub z⟩ := funext fun z => Subtype.ext (clamp_of_mem (hsub z))
        rw [this]
        exact continuous_subtype_val.subtype_mk _
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1) =>
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)))
        (fun p => (p.2.continuous.comp (hcl.comp continuous_fst)).dist
          ((continuous_run (c p.1)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (hev _).dist (measurable_run.comp ((hc.comp measurable_fst).prodMk
          (measurable_const (a := (k.2 : ℝ)))))) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} =
        ⋂ n : ℕ, ({p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((a p.1).run (k.2 : ℝ)) = 0}ᶜ ∩
          {p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((b p.1).run (k.2 : ℝ)) = 0}ᶜ) := by
      ext p
      simp only [mem_iInter, mem_inter_iff, mem_compl_iff]
      constructor
      · intro h n
        have key : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), p.2 (clamp z) ∉ cut a b p.1 := by
          intro z
          have hz : ‖(z : ℂ)‖ ≤ 1 - 1 / (n + 1) := mem_closedBall_zero_iff.1 z.2
          have hn : (0:ℝ) < 1 / (n + 1) := by positivity
          have hm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
          exact h _ (by rw [clamp_of_mem hm]; linarith)
        exact ⟨fun ⟨⟨z, t⟩, he⟩ => key z (Or.inl ⟨t, t.2, (dist_eq_zero.1 he).symm⟩),
          fun ⟨⟨z, t⟩, he⟩ => key z (Or.inr ⟨t, t.2, (dist_eq_zero.1 he).symm⟩)⟩
      · intro h z hz hmem
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
        have hzm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) :=
          mem_closedBall_zero_iff.2 (by linarith)
        have hcz : clamp (z : ℂ) = z := Subtype.ext (clamp_of_mem z.2)
        rcases hmem with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
        · exact (h n).1 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
        · exact (h n).2 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h a ha n).compl.inter (h b hb n).compl
  have hreg : MeasurableSet {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} := by
    have e : {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} =
        Prod.fst ⁻¹' {x | pole ∈ cut a b x} ∩ ((Prod.snd ⁻¹' {OnePoint.infty})ᶜ ∩
          {q : X × Sph | value q.2 ∈ connectedComponentIn (flat a b q.1)ᶜ 0}) := by
      ext ⟨x, w⟩
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
      refine and_congr_right fun hp => ?_
      show w ∈ region a b x ↔ _
      rw [region_eq hp]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨pt_ne z, hz⟩
      · rintro ⟨hw, h⟩
        exact ⟨value w, h, pt_value hw⟩
    rw [e]
    refine (measurable_fst ((htrace a ha).union (htrace b hb))).inter
      ((measurable_snd (measurableSet_singleton _)).compl.inter ?_)
    exact (measurable_fst.prodMk (measurable_value.comp measurable_snd))
      (measurableSet_component (code_flat ha hb) 0)
  have hedge : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} := by
    have : Nonempty (Metric.sphere (0:ℂ) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    set d := denseSeq (Metric.sphere (0:ℂ) 1) with hd
    have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1}
        = {p : X × Maps | pole ∈ cut a b p.1} ∩ ⋂ i : ℕ,
          ((fun p : X × Maps => (p.1, p.2 (clamp (d i)))) ⁻¹'
            {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1})ᶜ := by
      ext p
      simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage]
      refine and_congr_right fun hp => ?_
      have hm : ∀ z : Metric.sphere (0:ℂ) 1, (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.sphere_subset_closedBall z.2
      constructor
      · intro h i hc
        refine h (clamp (d i)) ?_ hc.2
        rw [clamp_of_mem (hm _)]
        exact mem_sphere_zero_iff_norm.1 (d i).2
      · intro h z hz hc
        have hcl : Continuous fun z : Metric.sphere (0:ℂ) 1 => clamp z := by
          have : (fun z : Metric.sphere (0:ℂ) 1 => clamp z) = fun z => ⟨z, hm z⟩ :=
            funext fun z => Subtype.ext (clamp_of_mem (hm z))
          rw [this]
          exact continuous_subtype_val.subtype_mk _
        have ho : IsOpen {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} :=
          (isOpen_region hp).preimage (p.2.continuous.comp hcl)
        have hz' : (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Metric.sphere (0:ℂ) 1) ∈
            {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} := by
          show p.2 (clamp (z : ℂ)) ∈ region a b p.1
          rwa [show clamp (z : ℂ) = z from Subtype.ext (clamp_of_mem z.2)]
        obtain ⟨i, hi⟩ := (denseRange_denseSeq (Metric.sphere (0:ℂ) 1)).exists_mem_open ho ⟨_, hz'⟩
        exact h i ⟨hp, hi⟩
    rw [e]
    exact hpole.inter (MeasurableSet.iInter fun i =>
      ((measurable_fst.prodMk (hev _)) hreg).compl)
  have hinj : MeasurableSet {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 →
      p.2 z = p.2 w → z = w} := by
    let K : ℕ → Set (Ball × Ball) := fun n => {q | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧
      ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧ 1 / (n + 1) ≤ dist q.1 q.2}
    have hK : ∀ n, CompactSpace (K n) := fun n => by
      refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
      show IsClosed ({q : Ball × Ball | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩
        ({q : Ball × Ball | ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩ {q : Ball × Ball | 1 / (n + 1) ≤ dist q.1 q.2}))
      refine (isClosed_le ?_ continuous_const).inter ((isClosed_le ?_ continuous_const).inter
        (isClosed_le continuous_const continuous_dist))
      · exact (continuous_subtype_val.comp continuous_fst).norm
      · exact (continuous_subtype_val.comp continuous_snd).norm
    have h : ∀ n, MeasurableSet {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0} := fun n => by
      have := hK n
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (q : K n) => dist (p.2 q.1.1) (p.2 q.1.2))
        (fun p => (p.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (p.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun q => (hev _).dist (hev _)) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} =
        ⋂ n : ℕ, {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0}ᶜ := by
      ext p
      simp only [mem_iInter, mem_compl_iff]
      constructor
      · rintro h n ⟨⟨⟨z, w⟩, hz, hw, hd⟩, he⟩
        have hn : (0:ℝ) < 1 / (n + 1) := by positivity
        have := h z w (by dsimp only at hz; linarith) (by dsimp only at hw; linarith) (dist_eq_zero.1 he)
        subst this
        dsimp only at hd
        rw [dist_self] at hd
        linarith
      · intro h z w hz hw he
        by_contra hne
        have hpos : 0 < min (min (1 - ‖(z : ℂ)‖) (1 - ‖(w : ℂ)‖)) (dist z w) :=
          lt_min (lt_min (sub_pos.2 hz) (sub_pos.2 hw)) (dist_pos.2 hne)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        have h1 := hn.le.trans ((min_le_left _ _).trans (min_le_left _ _))
        have h2 := hn.le.trans ((min_le_left _ _).trans (min_le_right _ _))
        have h3 := hn.le.trans (min_le_right _ _)
        exact h n ⟨⟨(z, w), show _ ∧ _ ∧ _ from ⟨by linarith, by linarith, h3⟩⟩, dist_eq_zero.2 he⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h n).compl
  have hholo : MeasurableSet {p : X × Maps | ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
      ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} := by
    have h : ∀ (i : Disc) (m : ℕ) (l : List (ℚ × ℚ)),
        MeasurableSet {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      intro i m l
      have e : {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} =
          ⋂ z ∈ pts i, {f : Maps | ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
        ext f
        simp only [mem_iInter]
        exact Iff.rfl
      rw [e]
      exact MeasurableSet.biInter (pts_countable i) fun z _ =>
        measurableSet_le ((measurable_fval _).sub_const _).norm measurable_const
    have e : {p : X × Maps | ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} =
        ⋂ i : Disc, ⋂ _ : N79_1Cross.disc i ⊆ Metric.ball 0 1, ⋂ m : ℕ, ⋃ l : List (ℚ × ℚ),
          Prod.snd ⁻¹' {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      ext p
      simp only [mem_iInter, mem_iUnion, mem_preimage]
      exact Iff.rfl
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun m =>
      MeasurableSet.iUnion fun l => measurable_snd (h i m l)
  have hderiv : MeasurableSet {p : X × Maps | ∃ d : ℂ,
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
    set h : ℕ → Maps → ℂ := fun n f => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2)) with hh
    have hm : ∀ n, Measurable (h n) := fun n => (measurable_fval _).const_mul _
    have hex : MeasurableSet {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} :=
      measurableSet_exists_tendsto hm
    have hlim : Measurable fun f : Maps => limUnder atTop fun n => h n f :=
      (MeasureTheory.StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable
    have e : {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧ 0 < d.re ∧ d.im = 0} =
        {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} ∩
          {f | 0 < (limUnder atTop fun n => h n f).re ∧ (limUnder atTop fun n => h n f).im = 0} := by
      ext f
      constructor
      · rintro ⟨d, hd, h1, h2⟩
        refine ⟨⟨d, hd⟩, ?_⟩
        show 0 < (limUnder atTop fun n => h n f).re ∧ _
        rw [hd.limUnder_eq]
        exact ⟨h1, h2⟩
      · rintro ⟨⟨c, hc⟩, h1⟩
        have h1' : 0 < c.re ∧ c.im = 0 := by
          have := h1
          rw [mem_setOf_eq, hc.limUnder_eq] at this
          exact this
        exact ⟨c, hc, h1'⟩
    have key : MeasurableSet {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
      rw [e]
      exact hex.inter ((measurableSet_lt measurable_const (Complex.measurable_re.comp hlim)).inter
        (measurableSet_eq_fun (Complex.measurable_im.comp hlim) measurable_const))
    exact measurable_snd key
  have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} =
      {p : X × Maps | p.2 (clamp 0) = pt 0} ∩
      {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} ∩
      {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} ∩
      {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} ∩
      {p : X × Maps | ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} ∩
      {p : X × Maps | ∃ d : ℂ,
        Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
          0 < d.re ∧ d.im = 0} := by
    ext p
    exact ⟨fun ⟨hp, g⟩ => ⟨⟨⟨⟨⟨g.zero, g.miss⟩, hp, g.edge⟩, g.inj⟩, g.holo⟩, g.deriv⟩,
      fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨h3.1, ⟨h1, h2, h3.2, h4, h5, h6⟩⟩⟩
  rw [e]
  exact ((((h0.inter hmiss).inter hedge).inter hinj).inter hholo).inter hderiv

end

end IGBlueprint.Lib.N79_1Disk

end File_N79_1DiskMap

section File_N79_1RingCode

/-! The normalized disc chart of two curves and the normalized map of the ring onto the disc without a third curve
are unique, their graph is Borel, and so the values of the ring map on the right edge of the strip depend measurably
on the three curves and the modulus. -/

namespace IGBlueprint.Lib.N79_1RingCode

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

variable {X : Type*} [MeasurableSpace X] {a b c : X → Curve} {s : X → ℝ}

/-! ### The disc chart -/

theorem continuousOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    ContinuousOn (fval f) (ball 0 1) := by
  intro z hz
  have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem hzc]
    exact mem_ball_zero_iff.1 hz
  have hcl : ContinuousOn clamp (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_id.congr fun w => (Subtype.ext (clamp_of_mem w.2)).symm
  have hc : ContinuousAt clamp z :=
    hcl.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hv : ContinuousAt value (f (clamp z)) := by
    revert hfin
    induction f (clamp z) using OnePoint.rec with
    | infty => exact fun h => (h rfl).elim
    | coe w =>
      intro _
      rw [OnePoint.continuousAt_coe]
      exact continuous_id.continuousAt
  have h2 : ContinuousAt (fun w => f (clamp w)) z :=
    ContinuousAt.comp (x := z) (g := fun w => f w) (f := clamp) f.continuous.continuousAt hc
  exact (ContinuousAt.comp (x := z) (g := value) (f := fun w => f (clamp w)) hv h2).continuousWithinAt

theorem differentiableOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    DifferentiableOn ℂ (fval f) (ball 0 1) := by
  intro z0 hz0
  rw [mem_ball_zero_iff] at hz0
  -- a rational disc around `z0` inside the unit disc
  set e := (1 - ‖z0‖) / 4 with he
  have he0 : 0 < e := by
    have := sub_pos.2 hz0
    positivity
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show z0.re - e / 2 < z0.re + e / 2 by linarith)
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show z0.im - e / 2 < z0.im + e / 2 by linarith)
  obtain ⟨ρ, hρa, hρb⟩ := exists_rat_btwn (show e < 2 * e by linarith)
  set i : Disc := ((q1, q2), ρ) with hi
  have hd : dist z0 (centre i) < e := by
    have h1 : |(z0 - centre i).re| < e / 2 := by
      have : (z0 - centre i).re = z0.re - q1 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    have h2 : |(z0 - centre i).im| < e / 2 := by
      have : (z0 - centre i).im = z0.im - q2 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    rw [dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  have hsub : N79_1Cross.disc i ⊆ ball 0 1 := by
    intro w hw
    rw [N79_1Cross.disc, mem_closedBall] at hw
    rw [mem_ball_zero_iff]
    have h1 := dist_triangle w (centre i) z0
    rw [dist_comm (centre i)] at h1
    have h2 := norm_le_norm_add_norm_sub' w z0
    rw [← dist_eq_norm] at h2
    have h3 : (i.2 : ℝ) < 2 * e := hρb
    have h4 : 4 * e = 1 - ‖z0‖ := by rw [he]; ring
    linarith
  have hin : inner i ∈ 𝓝 z0 := isOpen_ball.mem_nhds (mem_ball.2 (hd.trans hρa))
  have hid : inner i ⊆ N79_1Cross.disc i := ball_subset_closedBall
  choose l hl using fun m : ℕ => hf.holo i hsub m
  have hbound : ∀ m, ∀ w ∈ N79_1Cross.disc i, ‖fval f w - poly (l m) w‖ ≤ 1 / (m + 1) := by
    intro m w hw
    have hcont : Continuous fun v : N79_1Cross.disc i => ‖fval f v - poly (l m) v‖ :=
      ((((continuousOn_fval hp hf).mono hsub).comp_continuous continuous_subtype_val fun v => v.2).sub
        ((continuous_poly _).comp continuous_subtype_val)).norm
    have hcl : IsClosed {v : N79_1Cross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} :=
      isClosed_le hcont continuous_const
    have : (⟨w, hw⟩ : N79_1Cross.disc i) ∈ closure (pts i) := pts_dense i _
    have hsubp : pts i ⊆ {v : N79_1Cross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} := fun v hv =>
      hl m v hv
    have h2 := closure_minimal hsubp hcl this
    exact h2
  have hu : TendstoUniformlyOn (fun m => poly (l m)) (fval f) atTop (inner i) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with m hm w hw
    rw [dist_eq_norm]
    refine (hbound m w (hid hw)).trans_lt (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hpoly : ∀ l, Differentiable ℂ (poly l) := by
    intro l
    induction l with
    | nil => exact differentiable_const 0
    | cons q l ih => exact (differentiable_const _).add (differentiable_id.mul ih)
  have := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun m => (hpoly (l m)).differentiableOn) isOpen_ball
  exact (this.differentiableAt hin).differentiableWithinAt

theorem injOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    InjOn (fval f) (ball 0 1) := by
  intro z hz w hw h
  have hcz : (clamp z : ℂ) = z := clamp_of_mem (ball_subset_closedBall hz)
  have hcw : (clamp w : ℂ) = w := clamp_of_mem (ball_subset_closedBall hw)
  have hfin : ∀ v : Ball, ‖(v : ℂ)‖ < 1 → f v ≠ pole := fun v hv h => hf.miss v hv (h ▸ hp)
  have h1 : ‖(clamp z : ℂ)‖ < 1 := by rw [hcz]; exact mem_ball_zero_iff.1 hz
  have h2 : ‖(clamp w : ℂ)‖ < 1 := by rw [hcw]; exact mem_ball_zero_iff.1 hw
  have hv : ∀ p q : Sph, p ≠ pole → q ≠ pole → value p = value q → p = q := by
    intro p q hp hq h
    induction p using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe p =>
      induction q using OnePoint.rec with
      | infty => exact (hq rfl).elim
      | coe q => exact congrArg _ h
  have := hf.inj _ _ h1 h2 (hv _ _ (hfin _ h1) (hfin _ h2) h)
  rw [← hcz, ← hcw, this]

theorem pt_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : pt (fval f z) = f (clamp z) := by
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  unfold fval
  revert hfin
  induction f (clamp z) using OnePoint.rec with
  | infty => exact fun h => (h rfl).elim
  | coe w => exact fun _ => rfl

/-- The chart maps the open disc onto the component of `0`. -/
theorem image_disc {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    pt '' (fval f '' ball 0 1) = region a b x := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hopen : IsOpen (pt '' (fval f '' ball 0 1)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_image_of_injOn isOpen_ball (differentiableOn_fval hp hf) (injOn_fval hp hf) isOpen_ball
        Subset.rfl)
  have himg : pt '' (fval f '' ball 0 1) = (fun z => f (clamp z)) '' ball 0 1 := by
    rw [image_image]
    exact image_congr fun z hz => pt_fval hp hf hz
  have hconn : IsPreconnected (pt '' (fval f '' ball 0 1)) :=
    (((convex_ball (0 : ℂ) 1).isPreconnected.image _ (continuousOn_fval hp hf)).image _
      continuous_pt.continuousOn)
  have hcut : pt '' (fval f '' ball 0 1) ⊆ (cut a b x)ᶜ := by
    rw [himg]
    rintro _ ⟨z, hz, rfl⟩
    refine hf.miss _ ?_
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  have h00 : pt 0 ∈ pt '' (fval f '' ball 0 1) := by
    rw [himg]
    exact ⟨0, h0, hf.zero⟩
  have hsub : pt '' (fval f '' ball 0 1) ⊆ region a b x := hconn.subset_connectedComponentIn h00 hcut
  refine Subset.antisymm hsub ?_
  have hreg : IsPreconnected (region a b x) := isPreconnected_connectedComponentIn
  refine hreg.subset_of_closure_inter_subset hopen ⟨pt 0, hsub h00, h00⟩ ?_
  rintro y ⟨hy, hyr⟩
  have hK : IsCompact (range fun w : Ball => f w) := isCompact_range f.continuous
  have hcl : closure (pt '' (fval f '' ball 0 1)) ⊆ range fun w : Ball => f w := by
    refine closure_minimal ?_ hK.isClosed
    rw [himg]
    rintro _ ⟨z, -, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ := hcl hy
  have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  rcases hw1.lt_or_eq with h | h
  · rw [himg]
    refine ⟨w, mem_ball_zero_iff.2 h, ?_⟩
    exact congrArg f (Subtype.ext (clamp_of_mem w.2))
  · exact absurd hyr (hf.edge w h)

/-- The normalized chart is unique. -/
theorem diskGood_unique {x : X} {f g : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f)
    (hg : DiskGood a b x g) : f = g := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz : ∀ h : Maps, DiskGood a b x h → fval h 0 = 0 := by
    intro h hh
    unfold fval
    rw [hh.zero]
    rfl
  have himg : fval f '' ball 0 1 = fval g '' ball 0 1 :=
    (image_injective.2 OnePoint.coe_injective) ((image_disc hp hf).trans (image_disc hp hg).symm)
  have key : ∀ f g : Maps, DiskGood a b x f → DiskGood a b x g → fval f '' ball 0 1 = fval g '' ball 0 1 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, fval g (h z) = fval f z := by
    intro f g hf hg himg
    refine ⟨fun z => Function.invFunOn (fval g) (ball 0 1) (fval f z), ?_, ?_, ?_, ?_⟩
    · exact (differentiableOn_invFunOn isOpen_ball (differentiableOn_fval hp hg) (injOn_fval hp hg)).comp
        (differentiableOn_fval hp hf) fun z hz => by
          have := mem_image_of_mem (fval f) hz
          rwa [himg] at this
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_mem h1
    · show Function.invFunOn (fval g) (ball 0 1) (fval f 0) = 0
      have h1 := (injOn_fval hp hg).leftInvOn_invFunOn h0
      rw [hz g hg] at h1
      rwa [hz f hf]
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_eq h1
  obtain ⟨h, hhd, hhm, hh0, hhe⟩ := key f g hf hg himg
  obtain ⟨k, hkd, hkm, hk0, hke⟩ := key g f hg hf himg.symm
  have hkh : ∀ z ∈ ball (0 : ℂ) 1, k (h z) = z := fun z hz =>
    injOn_fval hp hf (hkm (hhm hz)) hz (by rw [hke _ (hhm hz), hhe z hz])
  have hle : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h (ball 0 1) → MapsTo h (ball 0 1) (ball 0 1) → h 0 = 0 →
      ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ := fun h hd hm h0 z hz =>
    Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) h0 (mem_ball_zero_iff.1 hz)
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hle h hhd hhm hh0 z hz) (by simpa [hkh z hz] using hle k hkd hkm hk0 _ (hhm hz))
  have hq : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hhd
  have hslope : ∀ z : ℂ, z ≠ 0 → dslope h 0 z = h z / z := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, hh0, sub_zero, sub_zero]
  have hq1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖dslope h 0 z‖ = 1 := fun z hz hz0 => by
    rw [hslope z hz0, norm_div, heq z hz, div_self (norm_ne_zero_iff.2 hz0)]
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hhalf0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, ‖dslope h 0 z‖ ≤ 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same]
      have := Complex.norm_deriv_le_div_of_mapsTo_ball hhd
        (by rw [hh0]; exact hhm.mono_right ball_subset_closedBall) one_pos
      simpa using this
    · exact (hq1 z hz hz0).le
  have hconst : EqOn (dslope h 0) (Function.const ℂ (dslope h 0 (1 / 2))) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hq hhalf
      (fun z hz => by
        simp only [Function.comp, mem_setOf_eq, hq1 _ hhalf hhalf0]
        exact hmax z hz)
  set u := dslope h 0 (1 / 2) with hu
  have hu1 : ‖u‖ = 1 := hq1 _ hhalf hhalf0
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hhu : ∀ z ∈ ball (0 : ℂ) 1, h z = u * z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hh0, mul_zero]
    have := hconst hz
    rw [hslope z hz0, Function.const_apply] at this
    rwa [div_eq_iff hz0] at this
  -- the derivatives at 0 are positive
  obtain ⟨d, hd, hdre, hdim⟩ := hf.deriv
  obtain ⟨d', hd', hdre', hdim'⟩ := hg.deriv
  have hdq : ∀ (f : Maps), DiskGood a b x f → ∀ v : ℂ, v ≠ 0 →
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (v * (1 / ((n : ℂ) + 2)))) atTop
        (𝓝 (v * deriv (fval f) 0)) := by
    intro f hf v hv
    have hD : HasDerivAt (fval f) (deriv (fval f) 0) 0 :=
      ((differentiableOn_fval hp hf).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have ht : Tendsto (fun n : ℕ => v * (1 / ((n : ℂ) + 2))) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝 0) := by
          refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
          push_cast
          ring_nf
        simpa using h1.const_mul v
      · have : ((n : ℂ) + 2) ≠ 0 := by
          have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          exact_mod_cast this
        exact mul_ne_zero hv (one_div_ne_zero this)
    have := (hD.tendsto_slope.comp ht).const_mul v
    refine this.congr fun n => ?_
    have h2 : ((n : ℂ) + 2) ≠ 0 := by
      have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact_mod_cast this
    simp only [Function.comp, slope_def_field, hz f hf, sub_zero]
    field_simp
  have hdD : d = deriv (fval f) 0 := by
    have := hdq f hf 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd this
  have hdD' : d' = deriv (fval g) 0 := by
    have := hdq g hg 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd' this
  have hdd : d = u * d' := by
    rw [hdD']
    refine tendsto_nhds_unique hd ((hdq g hg u hu0).congr fun n => ?_)
    have hm : (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one]
      have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
        have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [h, Complex.norm_natCast]
        push_cast
        ring
      rw [this, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [← hhu _ hm, hhe _ hm]
  have hu_eq : u = 1 := by
    have hdr : d = (d.re : ℂ) := Complex.ext (by simp) (by simp [hdim])
    have hdr' : d' = (d'.re : ℂ) := Complex.ext (by simp) (by simp [hdim'])
    have hnorm : d.re = d'.re := by
      have := congrArg norm hdd
      rw [norm_mul, hu1, one_mul, hdr, hdr', Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hdre.le, Real.norm_of_nonneg hdre'.le] at this
      exact this
    have hd0 : d' ≠ 0 := fun h => by rw [h] at hdre'; simp at hdre'
    have : d = d' := by rw [hdr, hdr', hnorm]
    rw [this] at hdd
    exact mul_right_cancel₀ hd0 (by rw [one_mul]; exact hdd.symm)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, f (clamp z) = g (clamp z) := by
    intro z hz
    have : fval f z = fval g z := by rw [← hhe z hz, hhu z hz, hu_eq, one_mul]
    rw [← pt_fval hp hf hz, ← pt_fval hp hg hz, this]
  have hdense : Dense {w : Ball | ‖(w : ℂ)‖ < 1} := by
    rw [Metric.dense_iff]
    intro w r hr
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    set t := min (r / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
    have ht1 : t ≤ r / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    have hn : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ = (1 - t) * ‖(w : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hlt : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ < 1 := by
      rw [hn]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) hw) (by linarith)
    refine ⟨⟨((1 - t : ℝ) : ℂ) * (w : ℂ), mem_closedBall_zero_iff.2 hlt.le⟩, ?_, hlt⟩
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    have : ((1 - t : ℝ) : ℂ) * (w : ℂ) - w = -((t : ℂ) * w) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht0.le hw) (by linarith)
  refine ContinuousMap.ext fun w => ?_
  have := Continuous.ext_on hdense f.continuous g.continuous (fun w hw => by
    have h := hball w (mem_ball_zero_iff.2 hw)
    have e : clamp (w : ℂ) = w := Subtype.ext (clamp_of_mem w.2)
    rwa [e] at h)
  exact congrFun this w

/-! ### The code of the ring map -/

/-- The ring of modulus `s` in the coordinates `(−log|z| / s, z / |z|)`. -/
abbrev Dom := Ioo (0 : ℝ) 1 × Circle
abbrev Code := C(Dom, ℂ)

instance : MeasurableSpace Code := borel Code
instance : BorelSpace Code := ⟨rfl⟩

instance : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace

theorem code_standard : StandardBorelSpace Code := by
  infer_instance

def proj (u : ℝ) : Ioo (0 : ℝ) 1 :=
  open Classical in
  if h : u ∈ Ioo (0 : ℝ) 1 then ⟨u, h⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

theorem proj_of_mem {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) : (proj u : ℝ) = u := by
  unfold proj
  rw [dif_pos h]

/-- The point of the code domain of a point of the ring of modulus `s`. -/
def place (s : ℝ) (z : ℂ) : Dom := (proj (-Real.log ‖z‖ / s), Circle.exp z.arg)

def kfun (κ : Code) (s : ℝ) (z : ℂ) : ℂ := κ (place s z)

/-- The function on the strip. -/
def sfun (κ : Code) (s : ℝ) (w : ℂ) : ℂ := κ (proj (1 - w.re / s), Circle.exp w.im)

theorem circle_arg {z : ℂ} (hz : z ≠ 0) : ((Circle.exp z.arg : Circle) : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem mem_ann_iff {s : ℝ} (hs : 0 < s) {z : ℂ} :
    z ∈ ann (Real.exp (-s)) ↔ z ≠ 0 ∧ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1 := by
  have key : z ≠ 0 → (z ∈ ann (Real.exp (-s)) ↔ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1) := by
    intro hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : Real.exp (-s) < ‖z‖ ↔ -s < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hn).symm
    have h2 : ‖z‖ < 1 ↔ Real.log ‖z‖ < 0 := (Real.log_neg_iff hn).symm
    show _ ∧ _ ↔ _ ∧ _
    rw [h1, h2, lt_div_iff₀ hs, zero_mul, div_lt_one hs]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  constructor
  · intro h
    have hz : z ≠ 0 := fun h0 => by
      have := h.1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 (Real.exp_pos _).le)
    exact ⟨hz, (key hz).1 h⟩
  · rintro ⟨hz, h⟩
    exact (key hz).2 h

theorem ne_zero_of_mem_ann {s : ℝ} (hs : 0 < s) {z : ℂ} (h : z ∈ ann (Real.exp (-s))) : z ≠ 0 :=
  ((mem_ann_iff hs).1 h).1

/-- The point of the ring with a given code point. -/
def unplace (s : ℝ) (p : Dom) : ℂ := (Real.exp (-s * p.1) : ℂ) * (p.2 : ℂ)

theorem norm_unplace (s : ℝ) (p : Dom) : ‖unplace s p‖ = Real.exp (-s * p.1) := by
  rw [unplace, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem unplace_spec {s : ℝ} (hs : 0 < s) (p : Dom) :
    unplace s p ∈ ann (Real.exp (-s)) ∧ place s (unplace s p) = p := by
  have h1 := p.1.2.1
  have h2 := p.1.2.2
  have hlog : -Real.log ‖unplace s p‖ / s = p.1 := by
    rw [norm_unplace, Real.log_exp]
    field_simp
  have hne : unplace s p ≠ 0 := norm_pos_iff.1 (by rw [norm_unplace]; exact Real.exp_pos _)
  refine ⟨(mem_ann_iff hs).2 ⟨hne, by rw [hlog]; exact p.1.2⟩, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    show (proj (-Real.log ‖unplace s p‖ / s) : ℝ) = p.1
    rw [hlog, proj_of_mem p.1.2]
  · apply Subtype.ext
    show ((Circle.exp (unplace s p).arg : Circle) : ℂ) = p.2
    rw [circle_arg hne, norm_unplace]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

theorem unplace_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    unplace s (place s z) = z := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : (place s z).1.1 = -Real.log ‖z‖ / s := proj_of_mem h
  have h2 : ((place s z).2 : ℂ) = z / ‖z‖ := circle_arg h0
  unfold unplace
  rw [h1, h2]
  have : -s * (-Real.log ‖z‖ / s) = Real.log ‖z‖ := by field_simp
  rw [this, Real.exp_log hn]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')

theorem sfun_eq {κ : Code} {s : ℝ} (hs : 0 < s) (w : ℂ) : sfun κ s w = kfun κ s (Complex.exp (w - s)) := by
  have h1 : -Real.log ‖Complex.exp (w - s)‖ / s = 1 - w.re / s := by
    rw [Complex.norm_exp, Real.log_exp, Complex.sub_re, Complex.ofReal_re]
    field_simp
    ring
  have h2 : Circle.exp (Complex.exp (w - s)).arg = Circle.exp w.im := by
    apply Subtype.ext
    rw [circle_arg (Complex.exp_ne_zero _), Circle.coe_exp, eq_comm, eq_div_iff
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))), Complex.norm_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp
  unfold sfun kfun place
  rw [h1, h2]

/-- The place of a point of the ring is continuous in the modulus and the point. -/
theorem continuousAt_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    ContinuousAt (fun q : ℝ × ℂ => place q.1 q.2) (s, z) := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hu : ContinuousAt (fun q : ℝ × ℂ => -Real.log ‖q.2‖ / q.1) (s, z) :=
    ((continuousAt_snd.norm.log hn).neg).div continuousAt_fst hs.ne'
  have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, z), -Real.log ‖q.2‖ / q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ≠ 0 :=
    (hu.eventually (isOpen_Ioo.mem_nhds h)).and (continuousAt_snd.eventually_ne h0)
  refine ContinuousAt.prodMk ?_ ?_
  · rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine hu.congr (hev.mono fun q hq => ?_)
    exact (proj_of_mem hq.1).symm
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have : ContinuousAt (fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ)) (s, z) :=
      continuousAt_snd.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd.norm)
        (Complex.ofReal_ne_zero.2 hn)
    refine this.congr (hev.mono fun q hq => ?_)
    exact (circle_arg hq.2).symm

/-- The codes of holomorphic functions form a closed set. -/
theorem measurableSet_holo :
    MeasurableSet {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))} := by
  set T : Set (Ioi (0 : ℝ) × Code) := {q | DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-(q.1 : ℝ))))}
    with hT
  have hclosed : IsClosed T := by
    refine IsSeqClosed.isClosed fun q q0 hq hlim => ?_
    have hs0 : (0 : ℝ) < q0.1 := q0.1.2
    have hs : Tendsto (fun n => ((q n).1 : ℝ)) atTop (𝓝 q0.1) :=
      (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp hlim)
    have hκ : Tendsto (fun n => (q n).2) atTop (𝓝 q0.2) := (continuous_snd.tendsto _).comp hlim
    intro z0 hz0
    -- a closed disc around `z0` in all the rings
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_ann (Real.exp (-(q0.1 : ℝ)))) z0 hz0
    set W := ball z0 (r / 2) with hW
    have hWsub : W ⊆ ann (Real.exp (-(q0.1 : ℝ))) := (ball_subset_ball (by linarith)).trans hrb
    have hev : ∀ᶠ n in atTop, W ⊆ ann (Real.exp (-((q n).1 : ℝ))) := by
      have hC : closedBall z0 (r / 2) ⊆ ann (Real.exp (-(q0.1 : ℝ))) :=
        (closedBall_subset_ball (by linarith)).trans hrb
      have hne : (closedBall z0 (r / 2)).Nonempty := ⟨z0, mem_closedBall_self (by linarith)⟩
      obtain ⟨m, hm, hmin⟩ := (isCompact_closedBall z0 (r / 2)).exists_isMinOn hne continuous_norm.continuousOn
      have h1 : ∀ᶠ n in atTop, Real.exp (-((q n).1 : ℝ)) < ‖m‖ :=
        ((Real.continuous_exp.tendsto _).comp hs.neg).eventually (gt_mem_nhds (hC hm).1)
      refine h1.mono fun n hn w hw => ?_
      have hw' := ball_subset_closedBall hw
      exact ⟨hn.trans_le (hmin hw'), (hC hw').2⟩
    have hunif : TendstoLocallyUniformlyOn (fun n => kfun (q n).2 (q n).1) (kfun q0.2 q0.1) atTop W := by
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro x hx
      have hxA := hWsub hx
      have hev2 : Continuous fun p : Code × Dom => p.1 p.2 := continuous_eval
      have hG : ContinuousAt (fun p : (ℝ × Code) × ℂ => p.1.2 (place p.1.1 p.2)) (((q0.1 : ℝ), q0.2), x) := by
        have h1 : ContinuousAt (fun p : (ℝ × Code) × ℂ => place p.1.1 p.2) (((q0.1 : ℝ), q0.2), x) :=
          ContinuousAt.comp (x := (((q0.1 : ℝ), q0.2), x)) (g := fun q : ℝ × ℂ => place q.1 q.2)
            (f := fun p : (ℝ × Code) × ℂ => (p.1.1, p.2)) (continuousAt_place hs0 hxA)
            ((continuousAt_fst.fst).prodMk continuousAt_snd)
        exact hev2.continuousAt.comp ((continuousAt_fst.snd).prodMk h1)
      have hA : Tendsto (fun p : ℕ × ℂ => ((((q p.1).1 : ℝ), (q p.1).2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        ((hs.prodMk_nhds hκ).comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have hB : Tendsto (fun p : ℕ × ℂ => (((q0.1 : ℝ), q0.2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      exact ((hG.tendsto.comp hB).prodMk_nhds (hG.tendsto.comp hA)).mono_right (nhds_le_uniformity _)
    have hd : DifferentiableOn ℂ (kfun q0.2 q0.1) W :=
      hunif.differentiableOn (hev.mono fun n hn => (hq n).mono hn) isOpen_ball
    exact (hd.differentiableAt (ball_mem_nhds _ (half_pos hr))).differentiableWithinAt
  have himg : {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))}
      = (fun q : Ioi (0 : ℝ) × Code => ((q.1 : ℝ), q.2)) '' T := by
    ext q
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨(⟨q.1, h0⟩, q.2), h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, hp⟩
  rw [himg]
  exact (((MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id).measurableSet_image).2
    hclosed.measurableSet

/-! ### The conditions on the ring map -/

/-- The closest point of the closed disc. -/
def ret (z : ℂ) : Ball :=
  ⟨z / (max 1 ‖z‖ : ℝ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _⟩

theorem continuous_ret : Continuous ret := by
  refine Continuous.subtype_mk (continuous_id.div ?_ fun z => ?_) _
  · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  · exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem ret_of_mem {z : ℂ} (h : ‖z‖ ≤ 1) : (ret z : ℂ) = z := by
  show z / (max 1 ‖z‖ : ℝ) = z
  rw [max_eq_left h]
  simp

def dense : Set Dom := Classical.choose (exists_countable_dense Dom)

theorem dense_countable : dense.Countable := (Classical.choose_spec (exists_countable_dense Dom)).1

theorem dense_dense : Dense dense := (Classical.choose_spec (exists_countable_dense Dom)).2

/-- The code of a normalized map of the ring of modulus `s x` onto the region of the chart `f` without the curve
`c x`. -/
structure AnnGood (c : X → Curve) (s : X → ℝ) (x : X) (f : Maps) (κ : Code) : Prop where
  pos : 0 < s x
  apart : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ (c x).trace
  holo : DifferentiableOn ℂ (kfun κ (s x)) (ann (Real.exp (-s x)))
  inj : Function.Injective κ
  maps : ∀ p, ‖κ p‖ < 1 ∧ f (ret (κ p)) ∉ (c x).trace
  outer : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖κ p‖
  inner : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
    infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)
  base : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
    ‖κ p - 1‖ ≤ 1 / (m + 1)
  arc : ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
    1 / (m + 1) ≤ ‖κ p - 1‖

theorem of_dense {U : Set Dom} (hU : IsOpen U) {T : Set Dom} (hT : IsClosed T) (h : ∀ p ∈ dense, p ∈ U → p ∈ T)
    {p : Dom} (hp : p ∈ U) : p ∈ T :=
  closure_minimal (fun q hq => h q hq.2 hq.1) hT (dense_dense.open_subset_closure_inter hU hp)

theorem trace_compact (d : Curve) : IsCompact d.trace ∧ d.trace.Nonempty := by
  constructor
  · have : d.trace = range d.rep := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [this]
    exact isCompact_range d.rep.continuous
  · exact ⟨d.run 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The set of disc points which the chart sends to the third curve. -/
def K (c : X → Curve) (x : X) (f : Maps) : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 1 ∧ f (clamp z) ∈ (c x).trace}

theorem K_eq (c : X → Curve) (x : X) (f : Maps) :
    K c x f = Subtype.val '' ((fun w : Ball => f w) ⁻¹' (c x).trace) := by
  have e : ∀ w : Ball, clamp (w : ℂ) = w := fun w => Subtype.ext (clamp_of_mem w.2)
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    have := e ⟨z, hz⟩
    simp only at this
    rwa [this] at h
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, by rw [e]; exact hw⟩

theorem isCompact_K (c : X → Curve) (x : X) (f : Maps) : IsCompact (K c x f) := by
  rw [K_eq]
  exact (((trace_compact (c x)).1.isClosed.preimage f.continuous).isCompact).image continuous_subtype_val

theorem ringGood {x : X} {f : Maps} {κ : Code} (h : AnnGood c s x f κ) :
    ∃ ρ < 1, (∀ p ∈ K c x f, ‖p‖ ≤ ρ) ∧ RingGood (K c x f) (Real.exp (-s x)) (kfun κ (s x)) := by
  have hs := h.pos
  set r := Real.exp (-s x) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hKb : ∃ ρ < 1, ∀ p ∈ K c x f, ‖p‖ ≤ ρ := by
    rcases (K c x f).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    obtain ⟨m, hm, hmax⟩ := (isCompact_K c x f).exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖m‖, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm.1) fun h1 => ?_, fun p hp => hmax hp⟩
    refine h.apart (clamp m) ?_ hm.2
    rw [clamp_of_mem hm.1]
    exact h1
  obtain ⟨ρ, hρ, hKρ⟩ := hKb
  refine ⟨ρ, hρ, hKρ, ?_⟩
  have hplace : ∀ z ∈ ann r, place (s x) z = (proj (-Real.log ‖z‖ / s x), Circle.exp z.arg) := fun _ _ => rfl
  have hu : ∀ z ∈ ann r, ((place (s x) z).1 : ℝ) = -Real.log ‖z‖ / s x := fun z hz =>
    proj_of_mem ((mem_ann_iff hs).1 hz).2
  -- near the outer edge the first coordinate is small
  have hsmall : ∀ t : ℝ, 0 < t → ∀ z ∈ ann r, Real.exp (-(s x * t)) < ‖z‖ → ((place (s x) z).1 : ℝ) < t := by
    intro t ht z hz h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have := (Real.lt_log_iff_exp_lt hz0).2 h1
    rw [hu z hz, div_lt_iff₀ hs, mul_comm t]
    linarith
  have hδ : ∀ t : ℝ, 0 < t → 0 < 1 - Real.exp (-(s x * t)) := fun t ht =>
    sub_pos.2 (Real.exp_lt_one_iff.2 (by have := mul_pos hs ht; linarith))
  have hcirc : ∀ z0 : ℂ, z0 ≠ 0 → ‖z0‖ = 1 →
      Tendsto (fun z => ((Circle.exp z.arg : Circle) : ℂ)) (𝓝 z0) (𝓝 z0) := by
    intro z0 h0 h1
    have hc : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) z0 :=
      continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm)
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
    have hv : z0 / (‖z0‖ : ℂ) = z0 := by rw [h1]; simp
    have ht : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝 z0) (𝓝 z0) := by
      have := hc.tendsto
      rwa [hv] at this
    exact ht.congr' ((eventually_ne_nhds h0).mono fun z hz => (circle_arg hz).symm)
  refine ⟨h.holo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw he
    have := h.inj he
    rw [← unplace_place hs hz, ← unplace_place hs hw, this]
  · intro z hz
    obtain ⟨h1, h2⟩ := h.maps (place (s x) z)
    refine ⟨mem_ball_zero_iff.2 h1, fun hK => h2 ?_⟩
    have e : ret (κ (place (s x) z)) = clamp (κ (place (s x) z)) := by
      apply Subtype.ext
      rw [ret_of_mem h1.le, clamp_of_mem (mem_closedBall_zero_iff.2 h1.le)]
    rw [e]
    exact hK.2
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.outer m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    refine ⟨_, hδ _ hn0, fun z hz h1 => ?_⟩
    rw [sub_sub_cancel] at h1
    have h2 := hsmall _ hn0 z hz h1
    have := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2)}) (T := {p | 1 - 1 / (m + 1) ≤ ‖κ p‖})
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const κ.continuous.norm) hn h2
    exact lt_of_lt_of_le (by linarith) this
  · intro ε hε
    have hKc : ∃ η > 0, ∀ w : Ball, infDist (f w) (c x).trace < η → ∃ p ∈ K c x f, ‖(w : ℂ) - p‖ < ε := by
      set C : Set Ball := {w | ∀ p ∈ K c x f, ε ≤ ‖(w : ℂ) - p‖} with hC
      have hCc : IsClosed C := by
        have : C = ⋂ p ∈ K c x f, {w : Ball | ε ≤ ‖(w : ℂ) - p‖} := by
          ext w
          simp [hC]
        rw [this]
        exact isClosed_biInter fun p _ =>
          isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hg : Continuous fun w : Ball => infDist (f w) (c x).trace := (continuous_infDist_pt _).comp f.continuous
      rcases C.eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun w _ => ?_⟩
        have : w ∉ C := by rw [he]; exact notMem_empty _
        simpa [hC] using this
      obtain ⟨m, hm, hmin⟩ := hCc.isCompact.exists_isMinOn hne hg.continuousOn
      have hpos : 0 < infDist (f m) (c x).trace := by
        refine ((trace_compact (c x)).1.isClosed.notMem_iff_infDist_pos (trace_compact (c x)).2).1 fun hmt => ?_
        have hmK : (m : ℂ) ∈ K c x f := by
          refine ⟨m.2, ?_⟩
          have e : clamp (m : ℂ) = m := Subtype.ext (clamp_of_mem m.2)
          rwa [e]
        have := hm _ hmK
        simp at this
        linarith
      refine ⟨_, hpos, fun w hw => ?_⟩
      have : w ∉ C := fun hwC => absurd hw (not_lt.2 (hmin hwC))
      simpa [hC] using this
    obtain ⟨η, hη, hKη⟩ := hKc
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    obtain ⟨n, hn⟩ := h.inner m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hn1 : (1 : ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hd : 0 < Real.exp (-(s x * (1 - 1 / (n + 2)))) - r := by
      refine sub_pos.2 (Real.exp_lt_exp.2 ?_)
      have : s x * (1 - 1 / (n + 2)) < s x * 1 := mul_lt_mul_of_pos_left (by linarith) hs
      linarith
    refine ⟨_, hd, fun z hz h1 => ?_⟩
    rw [add_sub_cancel] at h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have h2 : 1 - 1 / (n + 2) < ((place (s x) z).1 : ℝ) := by
      have := (Real.log_lt_iff_lt_exp hz0).2 h1
      rw [hu z hz, lt_div_iff₀ hs, mul_comm]
      linarith
    have h3 := of_dense (U := {p : Dom | 1 - 1 / (n + 2) < (p.1 : ℝ)})
      (T := {p | infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)})
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
      (isClosed_le ((continuous_infDist_pt _).comp (f.continuous.comp (continuous_ret.comp κ.continuous)))
        continuous_const) hn h2
    have h4 := (h.maps (place (s x) z)).1
    obtain ⟨p, hp, hpd⟩ := hKη (ret (κ (place (s x) z))) (lt_of_le_of_lt h3 hm)
    rw [ret_of_mem h4.le] at hpd
    exact ⟨p, hp, hpd⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.base m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖(1 : ℂ)‖
      rw [norm_one]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ < 1 / (n + 2) := by
      have := Metric.tendsto_nhds.1 (hcirc 1 one_ne_zero norm_one) _ hn0
      simpa only [dist_eq_norm] using this
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h1.and h2), self_mem_nhdsWithin] with z hz hzA
    have h3 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2)})
      (T := {p | ‖κ p - 1‖ ≤ 1 / (m + 1)})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm continuous_const))
      (isClosed_le (κ.continuous.sub continuous_const).norm continuous_const)
      (fun p hp h => hn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt h3 hm
  · intro c0 hc0 hne ht
    have hc00 : c0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hc0]; exact one_ne_zero)
    have hd : 0 < ‖c0 - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
    have hj2 : (1 : ℝ) / (j + 2) < ‖c0 - 1‖ :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj
    obtain ⟨m, n, hmn⟩ := h.arc j
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hne' : (𝓝[{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}] c0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      set t := min (ε / 2) ((1 - r) / 2) with htt
      have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
      have ht1 : t ≤ ε / 2 := min_le_left _ _
      have ht2 : t ≤ (1 - r) / 2 := min_le_right _ _
      have hr0 : 0 < r := Real.exp_pos _
      have hn1 : ‖((1 - t : ℝ) : ℂ) * c0‖ = 1 - t := by
        rw [norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine ⟨((1 - t : ℝ) : ℂ) * c0, ⟨by rw [hn1]; linarith, by rw [hn1]; linarith⟩, ?_⟩
      have : c0 - ((1 - t : ℝ) : ℂ) * c0 = (t : ℂ) * c0 := by push_cast; ring
      rw [dist_eq_norm, this, norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      linarith
    have h1 : ∀ᶠ z in 𝓝 c0, Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖c0‖
      rw [hc0]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 c0, 1 / (j + 2) < ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ :=
      ((hcirc c0 hc00 hc0).sub_const 1).norm.eventually (lt_mem_nhds hj2)
    have h3 : ∀ᶠ z in 𝓝[ann r] c0, ‖kfun κ (s x) z - 1‖ < 1 / (m + 1) := by
      have := Metric.tendsto_nhds.1 ht _ hm0
      simpa only [dist_eq_norm] using this
    obtain ⟨z, ⟨hz, hzA⟩, hz3⟩ :=
      (((eventually_nhdsWithin_of_eventually_nhds (h1.and h2)).and self_mem_nhdsWithin).and h3).exists
    have h4 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖})
      (T := {p | 1 / (m + 1) ≤ ‖κ p - 1‖})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm))
      (isClosed_le continuous_const (κ.continuous.sub continuous_const).norm)
      (fun p hp h => hmn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    exact absurd hz3 (not_lt.2 h4)

theorem annGood_unique {x : X} {f : Maps} {κ κ' : Code} (h : AnnGood c s x f κ) (h' : AnnGood c s x f κ') :
    κ = κ' := by
  obtain ⟨ρ, hρ, hKρ, hr⟩ := ringGood h
  obtain ⟨-, -, -, hr'⟩ := ringGood h'
  have hs := h.pos
  have he := hr.unique (isCompact_K c x f).isClosed hρ hKρ (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by linarith)) hr'
  refine ContinuousMap.ext fun p => ?_
  obtain ⟨hm, hp⟩ := unplace_spec hs p
  have := he hm
  simpa only [kfun, hp] using this

/-! ### Measurability -/

theorem measurable_dist_trace {Y : Type*} [MeasurableSpace Y] {d : Y → Curve} (hd : Measurable d) {g : Y → Sph}
    (hg : Measurable g) : Measurable fun y => infDist (g y) (d y).trace := by
  set t : ℕ → unitInterval := denseSeq unitInterval with ht
  have he : ∀ y, infDist (g y) (d y).trace = ⨅ n, dist (g y) ((d y).run (t n)) := by
    intro y
    have hcont : Continuous fun u : unitInterval => (d y).run u := by
      have : (fun u : unitInterval => (d y).run u) = (d y).rep := funext fun u => by simp [Curve.run, u.2]
      rw [this]
      exact (d y).rep.continuous
    have hbdd : BddBelow (range fun n => dist (g y) ((d y).run (t n))) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem ⟨_, (t n).2, rfl⟩) ?_
    refine (le_infDist (trace_compact (d y)).2).2 fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hw
    have hcl : IsClosed {u : unitInterval | (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run u)} :=
      isClosed_le continuous_const (continuous_const.dist hcont)
    have key : ∀ v : unitInterval, (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run v) := by
      intro v
      exact (denseRange_denseSeq unitInterval).induction_on v hcl fun n => ciInf_le hbdd n
    exact key ⟨u, hu⟩
  simp only [he]
  exact Measurable.iInf fun n => hg.dist
    (measurable_run.comp (hd.prodMk (measurable_const (a := (t n : ℝ)))))

variable (a b c s) in
/-- The graph of the two maps. -/
def Graph : Set (X × Maps × Code) :=
  {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1 ∧ AnnGood c s q.1 q.2.1 q.2.2}

theorem measurableSet_graph (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    MeasurableSet (Graph a b c s) := by
  have : CompleteSpace Sph := complete_of_compact
  have := maps_standard
  have hf : Measurable fun q : X × Maps × Code => q.2.1 := measurable_snd.fst
  have hκ : Measurable fun q : X × Maps × Code => q.2.2 := measurable_snd.snd
  have hdisk : MeasurableSet {q : X × Maps × Code | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} :=
    (measurable_fst.prodMk hf) (measurableSet_good ha hb)
  have hκp : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.2 p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hκ
  have hfw : Measurable fun q : Maps × Ball => q.1 q.2 := continuous_eval.measurable
  have hfr : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.1 (ret (q.2.2 p)) := fun p =>
    hfw.comp (hf.prodMk (continuous_ret.measurable.comp (hκp p)))
  have hcx : Measurable fun q : X × Maps × Code => c q.1 := hc.comp measurable_fst
  have hdist : ∀ p : Dom, Measurable fun q : X × Maps × Code =>
      infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace := fun p => measurable_dist_trace hcx (hfr p)
  have hsx : Measurable fun q : X × Maps × Code => s q.1 := hs.comp measurable_fst
  have hapart : MeasurableSet {q : X × Maps × Code |
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} := by
    set S : Set Ball := {z | ‖(z : ℂ)‖ = 1} with hS
    have : CompactSpace S := isCompact_iff_compactSpace.1
      (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact
    have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := S)
      (g := fun q z => infDist (q.2.1 (z : Ball)) (c q.1).trace)
      (fun q => (continuous_infDist_pt _).comp (q.2.1.continuous.comp continuous_subtype_val))
      (fun z => measurable_dist_trace hcx
        ((ContinuousEvalConst.continuous_eval_const (z : Ball)).measurable.comp hf))
      (fun _ _ => infDist_nonneg)
    refine (congrArg MeasurableSet ?_).mp hz.compl
    ext q
    have hm : ∀ z : Ball, infDist (q.2.1 z) (c q.1).trace = 0 ↔ q.2.1 z ∈ (c q.1).trace := fun z =>
      ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
    simp only [mem_compl_iff, mem_setOf_eq, not_exists, hm]
    exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z z.2⟩
  have hholo : MeasurableSet {q : X × Maps × Code |
      0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} :=
    (hsx.prodMk hκ) measurableSet_holo
  have hcompact : ∀ n : ℕ, IsCompact {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} := by
    intro n
    have h1 : IsCompact (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3)) : Set (Ioo (0 : ℝ) 1)) := by
      refine Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun u hu => ?_
      have h0 : (0 : ℝ) < 1 / (n + 3) := by positivity
      rw [Subtype.range_coe]
      exact ⟨h0.trans_le hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩
    have : {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}
        = (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3))) ×ˢ univ := by
      ext p
      simp
    rw [this]
    exact h1.prod isCompact_univ
  have hcover : ∀ p : Dom, ∀ᶠ n : ℕ in atTop, (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
    intro p
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      refine ((tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
      push_cast
      ring_nf
    filter_upwards [h.eventually (gt_mem_nhds p.1.2.1),
      h.eventually (gt_mem_nhds (sub_pos.2 p.1.2.2))] with n h1 h2
    exact ⟨h1.le, by linarith⟩
  have hinj : MeasurableSet {q : X × Maps × Code | Function.Injective q.2.2} := by
    have hpair : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ pp : Dom × Dom,
        ((pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2) ∧
        q.2.2 pp.1 = q.2.2 pp.2} := by
      intro n
      set P : Set (Dom × Dom) := {pp | (pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2} with hP
      have : CompactSpace P := by
        refine isCompact_iff_compactSpace.1 ?_
        have : P = ({p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} ×ˢ
            {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}) ∩ {pp | 1 / (n + 1) ≤ dist pp.1 pp.2} := by
          ext pp
          simp [hP, and_assoc]
        rw [this]
        exact ((hcompact n).prod (hcompact n)).inter_right (isClosed_le continuous_const continuous_dist)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q pp => dist (q.2.2 (pp : Dom × Dom).1) (q.2.2 (pp : Dom × Dom).2))
        (fun q => (q.2.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (q.2.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun pp => (hκp _).dist (hκp _)) (fun _ _ => dist_nonneg)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      simp only [mem_setOf_eq, dist_eq_zero]
      exact ⟨fun ⟨pp, h⟩ => ⟨pp.1, pp.2, h⟩, fun ⟨pp, h1, h2⟩ => ⟨⟨pp, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hpair).compl
    ext q
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists, not_and]
    constructor
    · intro h p p' he
      by_contra hne
      have hd : 0 < dist p p' := dist_pos.2 hne
      have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ dist p p' :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)).mono fun _ h => h.le
      obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and ((hcover p).and (hcover p'))).exists
      exact h n (p, p') ⟨hn2, hn3, hn1⟩ he
    · intro h n pp hpp he
      have := h he
      rw [this, dist_self] at hpp
      exact absurd hpp.2.2 (not_le.2 (by positivity))
  have hmaps : MeasurableSet {q : X × Maps × Code |
      ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} := by
    have hbad : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ p : Dom,
        (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
        max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0} := by
      intro n
      set P : Set Dom := {p | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} with hP
      have : CompactSpace P := isCompact_iff_compactSpace.1 (hcompact n)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q p => max 0 (min (1 - ‖q.2.2 (p : Dom)‖)
          (infDist (q.2.1 (ret (q.2.2 (p : Dom)))) (c q.1).trace)))
        (fun q => continuous_const.max ((continuous_const.sub
          (q.2.2.continuous.comp continuous_subtype_val).norm).min ((continuous_infDist_pt _).comp
          (q.2.1.continuous.comp (continuous_ret.comp (q.2.2.continuous.comp continuous_subtype_val))))))
        (fun p => measurable_const.max ((measurable_const.sub (hκp _).norm).min (hdist _)))
        (fun _ _ => le_max_left _ _)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      exact ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, h1, h2⟩ => ⟨⟨p, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hbad).compl
    ext q
    have key : ∀ p : Dom, max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0 ↔
        ¬(‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace) := by
      intro p
      have hm : infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace = 0 ↔ q.2.1 (ret (q.2.2 p)) ∈ (c q.1).trace :=
        ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
      rw [max_eq_left_iff, min_le_iff, sub_nonpos, not_and_or, not_lt, not_not, ← hm]
      exact or_congr Iff.rfl ⟨fun h => le_antisymm h infDist_nonneg, fun h => h.le⟩
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists]
    constructor
    · intro h p
      obtain ⟨n, hn⟩ := (hcover p).exists
      by_contra hb
      exact h n p ⟨hn, (key p).2 hb⟩
    · intro h n p hm
      exact (key p).1 hm.2 (h p)
  have hD : ∀ {P : Dom → Set (X × Maps × Code)}, (∀ p, MeasurableSet (P p)) →
      MeasurableSet {q | ∀ p ∈ dense, q ∈ P p} := by
    intro P hP
    have : {q | ∀ p ∈ dense, q ∈ P p} = ⋂ p ∈ dense, P p := by
      ext q
      simp
    rw [this]
    exact MeasurableSet.biInter dense_countable fun p _ => hP p
  have himp : ∀ (A : Prop) (P : X × Maps × Code → Prop), MeasurableSet {q | P q} →
      MeasurableSet {q | A → P q} := by
    intro A P hP
    by_cases h : A
    · simpa [h] using hP
    · simp [h]
  have houter : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖})
        (fun p => himp _ _ (measurableSet_le measurable_const (hκp p).norm)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hinner : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)})
        (fun p => himp _ _ (measurableSet_le (hdist p) measurable_const)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hbase : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)})
        (fun p => himp _ _ (himp _ _ (measurableSet_le ((hκp p).sub measurable_const).norm measurable_const))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have harc : MeasurableSet {q : X × Maps × Code |
      ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun j : ℕ => MeasurableSet.iUnion fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖})
        (fun p => himp _ _ (himp _ _ (measurableSet_le measurable_const ((hκp p).sub measurable_const).norm))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have e : Graph a b c s =
      {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} ∩
      {q | ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} ∩
      {q | 0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} ∩
      {q | Function.Injective q.2.2} ∩
      {q | ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
        infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
        ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} ∩
      {q | ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
        1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    ext q
    simp only [Graph, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3.apart⟩, ⟨h3.pos, h3.holo⟩⟩, h3.inj⟩, h3.maps⟩, h3.outer⟩, h3.inner⟩, h3.base⟩,
        h3.arc⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
      exact ⟨h1, h2, ⟨h4, h3, h5, h6, h7, h8, h9, h10, h11⟩⟩
  rw [e]
  exact ((((((((hdisk.inter hapart).inter hholo).inter hinj).inter hmaps).inter houter).inter hinner).inter
    hbase).inter harc)

/-- The right edge of the ring map depends measurably on the curves and the modulus. -/
theorem exists_edge_code [StandardBorelSpace X] (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hs : Measurable s) : ∃ θ : X × ℝ → ℝ, Measurable θ ∧ ∀ x (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s →
      ∀ y, θ (x, y) = N79_1Edge.edgeApprox (sfun κ (s x)) (s x) y := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have hprod := hemb.prodMap (MeasurableEmbedding.id : MeasurableEmbedding (id : ℝ → ℝ))
  have hE : Measurable fun q : Graph a b c s × ℝ =>
      N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2 := by
    have hsx : Measurable fun q : Graph a b c s × ℝ => s q.1.1.1 :=
      hs.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
    have hκ : Measurable fun q : Graph a b c s × ℝ => q.1.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hF : ∀ w : Graph a b c s × ℝ → ℂ, Measurable w →
        Measurable fun q => sfun q.1.1.2.2 (s q.1.1.1) (w q) := by
      intro w hw
      have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
      have hproj : Measurable proj := by
        classical
        have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
          (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
          measurable_id measurable_const measurableSet_Ioo
        unfold proj
        convert h
      exact hev.comp (hκ.prodMk ((hproj.comp (measurable_const.sub ((Complex.measurable_re.comp hw).div hsx))).prodMk
        (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp hw))))
    have hbase : ∀ m : ℕ, Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) m : ℂ) := fun m =>
      Complex.measurable_ofReal.comp (hsx.mul_const _)
    have hL : ∀ (m : ℕ) (w : Graph a b c s × ℝ → ℂ), Measurable w →
        Measurable fun q => N79_1Edge.Lsum (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) (w q) m := by
      intro m w hw
      unfold N79_1Edge.Lsum
      refine (Complex.measurable_log.comp (hF _ (hbase m))).add (Finset.measurable_sum _ fun j _ => ?_)
      exact Complex.measurable_log.comp
        ((hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))).div
          (hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))))
    unfold N79_1Edge.edgeApprox
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    have hw : Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) n : ℂ) + q.2 * Complex.I :=
      (hbase n).add ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
    exact (Complex.measurable_im.comp
      (StronglyMeasurable.limUnder fun m => (hL m _ hw).stronglyMeasurable).measurable).stronglyMeasurable
  refine ⟨Function.extend (Prod.map (fun q : Graph a b c s => q.1.1) id)
    (fun q => N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2) (fun _ => 0),
    hprod.measurable_extend hE measurable_const, fun x f κ h y => ?_⟩
  exact hprod.injective.extend_apply _ _ (⟨(x, f, κ), h⟩, y)

end

end IGBlueprint.Lib.N79_1RingCode

end File_N79_1RingCode

section File_N79_1RingMarked

/-! A disc chart of the region cut off by two curves, together with a normalized map of the ring onto the region
left by a third curve, gives a point of the Borel graph of the codes, and its right edge is read from that code. -/

namespace IGBlueprint.Lib.N79_1RingMarked

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Edge
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- Rational polynomials approximate any polynomial on the closed unit disc. -/
theorem exists_poly_sum (n : ℕ) : ∀ (u : ℕ → ℂ) (ε : ℝ), 0 < ε → ∃ l : List (ℚ × ℚ),
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ Finset.range n, z ^ k * u k - poly l z‖ ≤ ε := by
  induction n with
  | zero => exact fun u ε hε => ⟨[], fun z _ => by simpa [poly] using hε.le⟩
  | succ n ih =>
    intro u ε hε
    obtain ⟨l, hl⟩ := ih (fun k => u (k + 1)) (ε / 2) (half_pos hε)
    obtain ⟨q1, h1a, h1b⟩ := exists_rat_btwn (show (u 0).re - ε / 4 < (u 0).re + ε / 4 by linarith)
    obtain ⟨q2, h2a, h2b⟩ := exists_rat_btwn (show (u 0).im - ε / 4 < (u 0).im + ε / 4 by linarith)
    refine ⟨(q1, q2) :: l, fun z hz => ?_⟩
    set c : ℂ := ((q1 : ℝ) : ℂ) + ((q2 : ℝ) : ℂ) * Complex.I with hc
    have h0 : ‖u 0 - c‖ ≤ ε / 2 := by
      have h1 : |(u 0 - c).re| ≤ ε / 4 := by
        have : (u 0 - c).re = (u 0).re - q1 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      have h2 : |(u 0 - c).im| ≤ ε / 4 := by
        have : (u 0 - c).im = (u 0).im - q2 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hs : ∑ k ∈ Finset.range (n + 1), z ^ k * u k - poly ((q1, q2) :: l) z
        = (u 0 - c) + z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z) := by
      rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
      have : ∑ k ∈ Finset.range n, z ^ (k + 1) * u (k + 1)
          = ∑ k ∈ Finset.range n, z * (z ^ k * u (k + 1)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [this, poly, pow_zero, one_mul, hc]
      ring
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    have : ‖z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z)‖ ≤ ε / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hl z hz)
    linarith

/-- A function holomorphic in the unit disc is a limit of rational polynomials on each smaller closed disc. -/
theorem exists_poly_approx {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {C : Set ℂ} (hC : IsCompact C)
    (hCb : C ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) : ∃ l : List (ℚ × ℚ), ∀ z ∈ C, ‖g z - poly l z‖ ≤ ε := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], by simp⟩
  obtain ⟨z1, hz1, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : ‖z1‖ < 1 := mem_ball_zero_iff.1 (hCb hz1)
  set ρ : NNReal := ⟨(‖z1‖ + 1) / 2, by positivity⟩ with hρ
  set ρ' : NNReal := ⟨(‖z1‖ + 3) / 4, by positivity⟩ with hρ'
  have hρv : (ρ : ℝ) = (‖z1‖ + 1) / 2 := rfl
  have hρv' : (ρ' : ℝ) = (‖z1‖ + 3) / 4 := rfl
  have hlt : ρ < ρ' := by
    rw [← NNReal.coe_lt_coe, hρv, hρv']
    linarith
  have hρ0 : 0 < ρ' := by
    rw [← NNReal.coe_pos, hρv']
    positivity
  have hd : DifferentiableOn ℂ g (closedBall 0 ρ') :=
    hg.mono fun z hz => by
      rw [mem_closedBall_zero_iff, hρv'] at hz
      rw [mem_ball_zero_iff]
      linarith
  have hp := hd.hasFPowerSeriesOnBall hρ0
  set p := cauchyPowerSeries g 0 ρ' with hpd
  have hu := hp.tendstoUniformlyOn (r' := ρ) (ENNReal.coe_lt_coe.2 hlt)
  have hev := Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨l, hl⟩ := exists_poly_sum n p.coeff (ε / 2) (half_pos hε)
  refine ⟨l, fun z hz => ?_⟩
  have hzn : ‖z‖ ≤ ‖z1‖ := hmax hz
  have hzb : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hρv]
    linarith
  have h2 := hn z hzb
  rw [zero_add, dist_eq_norm] at h2
  have h3 : p.partialSum n z = ∑ k ∈ Finset.range n, z ^ k * p.coeff k := by
    unfold FormalMultilinearSeries.partialSum
    exact Finset.sum_congr rfl fun k _ => by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  rw [h3] at h2
  have h4 := hl z (hzn.trans h1.le)
  have := norm_sub_le_norm_sub_add_norm_sub (g z) (∑ k ∈ Finset.range n, z ^ k * p.coeff k) (poly l z)
  linarith

/-- A continuous bijection of the ring onto the disc without a compact set, holomorphic and tending to 1 at 1,
sends the outer edge to the circle and the inner edge to the compact set. -/
theorem edges {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKb : K ⊆ ball 0 1) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ann r)) (hi : InjOn k (ann r))
    (him : k '' ann r = ball 0 1 \ K) (hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε := by
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hm1 : ‖m‖ < 1 := mem_ball_zero_iff.1 (hKb hm)
  set g := Function.invFunOn k (ann r) with hg
  have hgc : ContinuousOn g (ball 0 1 \ K) :=
    him ▸ (differentiableOn_invFunOn (isOpen_ann r) hk hi).continuousOn
  have hgk : ∀ z ∈ ann r, g (k z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hcomp : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball 0 1 \ K → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ z ∈ ann r, k z ∈ Q → z ∈ mid r δ := by
    intro Q hQ hQs δ₀ hδ₀
    have hc : IsCompact (g '' Q) := hQ.image_of_continuousOn (hgc.mono hQs)
    have hsub : g '' Q ⊆ ann r := by
      rintro _ ⟨w, hw, rfl⟩
      have : w ∈ k '' ann r := him ▸ hQs hw
      exact Function.invFunOn_mem this
    obtain ⟨δ, hδ, hle, h⟩ := subset_mid hr hc hsub hδ₀
    exact ⟨δ, hδ, hle, fun z hz hzQ => h ⟨k z, hzQ, hgk z hz⟩⟩
  have hsplit : ∀ η : ℝ, ‖m‖ < η → η < 1 → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ z ∈ ann r, 1 - δ < ‖z‖ → η < ‖k z‖) ∧ ∀ z ∈ ann r, ‖z‖ < r + δ → ‖k z‖ < η := by
    intro η hmη hη δ₀ hδ₀
    have hη0 : 0 < η := lt_of_le_of_lt (norm_nonneg _) hmη
    have hS : IsCompact (sphere (0 : ℂ) η) := isCompact_sphere _ _
    have hSs : sphere (0 : ℂ) η ⊆ ball 0 1 \ K := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨mem_ball_zero_iff.2 (hw ▸ hη), fun hwK => ?_⟩
      have h1 : ‖w‖ ≤ ‖m‖ := hmax hwK
      linarith
    obtain ⟨δ, hδ, hle, hmid⟩ := hcomp _ hS hSs (min δ₀ ((1 - r) / 3))
      (lt_min hδ₀ (by linarith))
    have hδr : δ ≤ (1 - r) / 3 := hle.trans (min_le_right _ _)
    refine ⟨δ, hδ, hle.trans (min_le_left _ _), ?_⟩
    set Co : Set ℂ := {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1} with hCo
    set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + δ} with hCi
    have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have hsplit' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ ann r → (∀ z ∈ S, z ∉ mid r δ) →
        (∀ z ∈ S, ‖k z‖ < η) ∨ ∀ z ∈ S, η < ‖k z‖ := by
      intro S hS hSA hSm
      have hc : IsPreconnected (k '' S) := hS.image k (hk.continuousOn.mono hSA)
      have hd : Disjoint {w : ℂ | ‖w‖ < η} {w : ℂ | η < ‖w‖} :=
        disjoint_left.2 fun w (h1 : ‖w‖ < η) (h2 : η < ‖w‖) => lt_irrefl _ (h1.trans h2)
      have hcov : k '' S ⊆ {w : ℂ | ‖w‖ < η} ∪ {w : ℂ | η < ‖w‖} := by
        rintro _ ⟨z, hz, rfl⟩
        rcases lt_trichotomy ‖k z‖ η with h | h | h
        · exact Or.inl h
        · exact absurd (hmid z (hSA hz) (mem_sphere_zero_iff_norm.2 h)) (hSm z hz)
        · exact Or.inr h
      rcases hc.subset_or_subset (isOpen_lt continuous_norm continuous_const)
        (isOpen_lt continuous_const continuous_norm) hd hcov with h | h
      · exact Or.inl fun z hz => h ⟨z, hz, rfl⟩
      · exact Or.inr fun z hz => h ⟨z, hz, rfl⟩
    have hout : ∀ z ∈ Co, η < ‖k z‖ := by
      rcases hsplit' Co (isPreconnected_ring (by linarith)) hCoA
        (fun z hz hzm => absurd hz.1 (not_lt.2 hzm.2)) with h | h
      · exfalso
        have := neBot_one hr
        have h1 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
          hbase.norm.eventually (lt_mem_nhds (by rw [norm_one]; exact hη))
        have h2 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - δ < ‖z‖ :=
          eventually_nhdsWithin_of_eventually_nhds
            (continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1 : ℂ)‖ by rw [norm_one]; linarith)))
        obtain ⟨z, ⟨hz1, hz2⟩, hzA⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact absurd hz1 (not_lt.2 (h z ⟨hz2, hzA.2⟩).le)
      · exact h
    have hin : ∀ z ∈ Ci, ‖k z‖ < η := by
      rcases hsplit' Ci (isPreconnected_ring hr0.le) hCiA
        (fun z hz hzm => absurd hz.2 (not_lt.2 hzm.1)) with h | h
      · exact h
      exfalso
      have hc : IsCompact (k '' mid r δ) :=
        (isCompact_mid r δ hδ).image_of_continuousOn (hk.continuousOn.mono (mid_subset hδ))
      have hsub : ball (0 : ℂ) η \ K ⊆ k '' mid r δ := by
        rintro w ⟨hw, hwK⟩
        rw [mem_ball_zero_iff] at hw
        have : w ∈ k '' ann r := him ▸ ⟨mem_ball_zero_iff.2 (hw.trans hη), hwK⟩
        obtain ⟨z, hz, rfl⟩ := this
        refine ⟨z, ?_, rfl⟩
        by_contra hzm
        have h1 : ¬1 - δ < ‖z‖ := fun h1 => absurd (hout z ⟨h1, hz.2⟩) (not_lt.2 hw.le)
        have h2 : ¬‖z‖ < r + δ := fun h2 => absurd (h z ⟨hz.1, h2⟩) (not_lt.2 hw.le)
        exact hzm ⟨not_lt.1 h2, not_lt.1 h1⟩
      obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hpη : ‖p‖ < η := lt_of_le_of_lt (hmax hp) hmη
      have hcl : p ∈ closure (ball (0 : ℂ) η \ K) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set t := min (ε / 2) ((η - ‖p‖) / 2) with ht
        have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
        have ht1 : t ≤ ε / 2 := min_le_left _ _
        have ht2 : t ≤ (η - ‖p‖) / 2 := min_le_right _ _
        have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        refine ⟨p + t, ⟨?_, fun hpK => ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have := norm_add_le p (t : ℂ)
          rw [htn] at this
          linarith
        · have : (p + (t : ℂ)).re ≤ p.re := hpmax hpK
          rw [Complex.add_re, Complex.ofReal_re] at this
          linarith
        · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, htn]
          linarith
      have := closure_minimal hsub hc.isClosed hcl
      obtain ⟨z, hz, rfl⟩ := this
      have : k z ∈ ball 0 1 \ K := him ▸ mem_image_of_mem k (mid_subset hδ hz)
      exact this.2 hp
    exact ⟨fun z hz h => hout z ⟨h, hz.2⟩, fun z hz h => hin z ⟨hz.1, h⟩⟩
  constructor
  · intro ε hε
    set η := max (1 - ε) ((‖m‖ + 1) / 2) with hη
    have h1 : ‖m‖ < η := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : η < 1 := max_lt (by linarith) (by linarith)
    obtain ⟨δ, hδ, -, ho, -⟩ := hsplit η h1 h2 1 one_pos
    exact ⟨δ, hδ, fun z hz h => lt_of_le_of_lt (le_max_left _ _) (ho z hz h)⟩
  · intro ε hε
    set η := (‖m‖ + 1) / 2 with hη
    have h1 : ‖m‖ < η := by rw [hη]; linarith
    have h2 : η < 1 := by rw [hη]; linarith
    set Q : Set ℂ := closedBall 0 η ∩ {w | ∀ p ∈ K, ε ≤ ‖w - p‖} with hQ
    have hQc : IsCompact Q := by
      refine (isCompact_closedBall _ _).inter_right ?_
      have : {w : ℂ | ∀ p ∈ K, ε ≤ ‖w - p‖} = ⋂ p ∈ K, {w : ℂ | ε ≤ ‖w - p‖} := by
        ext w
        simp
      rw [this]
      exact isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hQs : Q ⊆ ball 0 1 \ K := by
      rintro w ⟨hw, hwf⟩
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hw h2), fun hwK => ?_⟩
      have := hwf w hwK
      rw [sub_self, norm_zero] at this
      linarith
    obtain ⟨d, hd, -, hmid⟩ := hcomp Q hQc hQs 1 one_pos
    obtain ⟨δ, hδ, hle, -, hin⟩ := hsplit η h1 h2 d hd
    refine ⟨δ, hδ, fun z hz h => ?_⟩
    by_contra hcon
    have hQz : k z ∈ Q := by
      refine ⟨mem_closedBall_zero_iff.2 (hin z hz h).le, fun p hp => ?_⟩
      exact not_lt.1 fun h' => hcon ⟨p, hp, h'⟩
    exact absurd h (not_lt.2 ((add_le_add_right hle r).trans (hmid z hz hQz).1))

theorem edge_congr {F G : ℂ → ℂ} {s : ℝ} (h : EqOn F G (strip s)) (y : ℝ) : edge F s y = edge G s y := by
  have : lift F s = lift G s := by
    unfold lift
    congr 1
    funext ζ
    have : (∀ w ∈ strip s, Complex.exp (ζ w) = F w) = ∀ w ∈ strip s, Complex.exp (ζ w) = G w :=
      propext (forall₂_congr fun w hw => by rw [h hw])
    rw [this]
  unfold edge
  rw [this]

/-- The data of a marked cut give a point of the graph, and the right edge is read from its code. -/
theorem exists_code {X : Type*} (a b c : X → Curve) (s : X → ℝ) (x : X) (D m : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) (hs : 0 < s x)
    (h0 : pt 0 ∈ (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hfill : (connectedComponentIn (c x).traceᶜ pole)ᶜ ⊆ region a b x)
    (hfc : IsCompact (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hm : Extended m (pt '' ann (Real.exp (-s x))) (region a b x \ (connectedComponentIn (c x).traceᶜ pole)ᶜ))
    (hbase : Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
      (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1))
    (hfits : ∀ y ∈ Ioo 0 (2 * π), ∃ a' ∈ Ioo 0 (2 * π),
      Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
        (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 (cis a'))) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s ∧ (∀ y, edgeApprox (sfun κ (s x)) (s x) y =
      edge (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x)))))) (s x) y) ∧
      ∀ w ∈ strip (s x), value (m (pt (Complex.exp (w - s x)))) = value (f (ret (sfun κ (s x) w))) := by
  set r := Real.exp (-s x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set U := connectedComponentIn (c x).traceᶜ pole with hU
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  have hstub : (c x).trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  obtain ⟨⟨-, -, hmbij, -, hmd⟩, -⟩ := hm
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  -- the ring map in disc coordinates
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgid
  have hgid' : DifferentiableOn ℂ gi R := hgim ▸ differentiableOn_invFunOn isOpen_ball hgd hgi
  have hgi1 : ∀ w ∈ R, gi w ∈ ball (0 : ℂ) 1 ∧ g (gi w) = w := fun w hw => by
    rw [← hgim] at hw
    exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  set mm : ℂ → ℂ := fun z => value (m (pt z)) with hmm
  set k : ℂ → ℂ := fun z => localCoord (InverseOn D disc) (value (m (pt z))) with hk
  have hmemA : ∀ z ∈ ann r, pt z ∈ pt '' ann r := fun z hz => mem_image_of_mem pt hz
  have hmR : ∀ z ∈ ann r, m (pt z) ∈ region a b x \ Uᶜ := fun z hz => hmbij.mapsTo (hmemA z hz)
  have hptm : ∀ z ∈ ann r, pt (mm z) = m (pt z) := fun z hz => hfinite _ (hmR z hz).1
  have hmmR : ∀ z ∈ ann r, mm z ∈ R := fun z hz => by
    show pt (mm z) ∈ region a b x
    rw [hptm z hz]
    exact (hmR z hz).1
  have hkg : ∀ z ∈ ann r, k z = gi (mm z) := by
    intro z hz
    obtain ⟨hw1, hw2⟩ := hgi1 _ (hmmR z hz)
    have hex : ∃ q, q ∈ disc ∧ D q = m (pt z) :=
      ⟨pt (gi (mm z)), hmemD _ hw1, by rw [← hptg _ hw1, hw2, hptm z hz]⟩
    have hsp : InverseOn D disc (m (pt z)) ∈ disc ∧ D (InverseOn D disc (m (pt z))) = m (pt z) :=
      Classical.epsilon_spec hex
    have he : InverseOn D disc (m (pt z)) = pt (gi (mm z)) :=
      hbij.injOn hsp.1 (hmemD _ hw1) (by rw [hsp.2, ← hptg _ hw1, hw2, hptm z hz])
    show value (InverseOn D disc (pt (mm z))) = gi (mm z)
    rw [hptm z hz, he]
    rfl
  have hkb : ∀ z ∈ ann r, k z ∈ ball (0 : ℂ) 1 := fun z hz => hkg z hz ▸ (hgi1 _ (hmmR z hz)).1
  have hDk : ∀ z ∈ ann r, D (pt (k z)) = m (pt z) := fun z hz => by
    rw [← hptg _ (hkb z hz), hkg z hz, (hgi1 _ (hmmR z hz)).2, hptm z hz]
  have hmmd : DifferentiableOn ℂ mm (ann r) := fun z hz =>
    (hmd z (hmemA z hz) fun h => hpr (h ▸ (hmR z hz).1)).differentiableWithinAt
  have hkd : DifferentiableOn ℂ k (ann r) := (hgid'.comp hmmd hmmR).congr hkg
  have hki : InjOn k (ann r) := by
    intro z hz w hw h
    have : m (pt z) = m (pt w) := by rw [← hDk z hz, ← hDk w hw, h]
    exact OnePoint.coe_injective (hmbij.injOn (hmemA z hz) (hmemA w hw) this)
  set K : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ D (pt z) ∈ Uᶜ} with hKd
  have hKc : IsCompact K := by
    have h1 : IsCompact (pt ⁻¹' Uᶜ) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun q hq => ?_
      exact ⟨value q, hfinite _ (hfill hq)⟩
    have h2 : K = gi '' (pt ⁻¹' Uᶜ) := by
      ext z
      constructor
      · rintro ⟨hz, hzU⟩
        refine ⟨g z, ?_, hgi.leftInvOn_invFunOn hz⟩
        show pt (g z) ∈ Uᶜ
        rwa [hptg z hz]
      · rintro ⟨w, hw, rfl⟩
        have hwR : w ∈ R := hfill hw
        obtain ⟨h3, h4⟩ := hgi1 w hwR
        refine ⟨h3, ?_⟩
        rw [← hptg _ h3, h4]
        exact hw
    rw [h2]
    exact h1.image_of_continuousOn (hgid'.continuousOn.mono fun w hw => hfill hw)
  have hKne : K.Nonempty := ⟨0, mem_ball_self one_pos, by rw [hD0]; exact h0⟩
  have hKb : K ⊆ ball 0 1 := fun z hz => hz.1
  have hkim : k '' ann r = ball 0 1 \ K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hkb z hz, fun h => (hmR z hz).2 ?_⟩
      rw [← hDk z hz]
      exact h.2
    · rintro ⟨hw, hwK⟩
      have : D (pt w) ∈ region a b x \ Uᶜ := ⟨hDR w hw, fun h => hwK ⟨hw, h⟩⟩
      obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hmbij.surjOn this
      refine ⟨z, hz, ?_⟩
      have h1 : D (pt (k z)) = D (pt w) := by rw [hDk z hz, hq]
      exact OnePoint.coe_injective (hbij.injOn (hmemD _ (hkb z hz)) (hmemD w hw) h1)
  -- approach to a point of the outer circle
  have hlim : ∀ (y : ℝ) (v : ℂ),
      Tendsto (fun w : ℂ => k (Complex.exp (w - s x))) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) →
      Tendsto k (𝓝[ann r] (Complex.exp (y * Complex.I))) (𝓝 v) := by
    intro y v h
    set e := Complex.exp (y * Complex.I) with he
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
    set φ : ℂ → ℂ := fun z => (s x : ℂ) + y * Complex.I + Complex.log (z / e) with hφ
    have hφc : Tendsto φ (𝓝 e) (𝓝 ((s x : ℂ) + y * Complex.I)) := by
      have h1 : ContinuousAt (fun z : ℂ => Complex.log (z / e)) e :=
        (continuousAt_id.div_const e).clog (by rw [id, div_self he0]; exact Complex.one_mem_slitPlane)
      have := (h1.tendsto).const_add ((s x : ℂ) + y * Complex.I)
      rwa [div_self he0, Complex.log_one, add_zero] at this
    have hexp : ∀ z : ℂ, z ≠ 0 → Complex.exp (φ z - s x) = z := by
      intro z hz
      have : φ z - s x = y * Complex.I + Complex.log (z / e) := by rw [hφ]; ring
      rw [this, Complex.exp_add, Complex.exp_log (div_ne_zero hz he0), ← he, mul_div_cancel₀ _ he0]
    have hz0 : ∀ z ∈ ann r, z ≠ 0 := fun z hz => ne_zero_of_mem_ann hs hz
    have hφm : ∀ z ∈ ann r, φ z ∈ strip (s x) := by
      intro z hz
      have h1 : (φ z).re = s x + Real.log ‖z‖ := by
        have : ‖z / e‖ = ‖z‖ := by rw [norm_div, hen, div_one]
        simp [hφ, Complex.log_re, hen]
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z hz)
      have h2 : -s x < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzn).2 hz.1
      have h3 : Real.log ‖z‖ < 0 := (Real.log_neg_iff hzn).2 hz.2
      show _ ∈ Ioo 0 (s x)
      rw [h1]
      exact ⟨by linarith, by linarith⟩
    have ht : Tendsto φ (𝓝[ann r] e) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) :=
      tendsto_nhdsWithin_iff.2 ⟨hφc.mono_left nhdsWithin_le_nhds, mem_of_superset self_mem_nhdsWithin hφm⟩
    refine (h.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
    show k (Complex.exp (φ z - s x)) = k z
    rw [hexp z (hz0 z hz)]
  have hk1 : Tendsto k (𝓝[ann r] 1) (𝓝 1) := by
    have h := hlim 0 1 (by simpa using hbase)
    simpa using h
  obtain ⟨hout, hin⟩ := edges hr0 hr1 hKc hKne hKb hkd hki hkim hk1
  -- the code
  have hun : Continuous (unplace (s x)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd)
  have hunA : ∀ p, unplace (s x) p ∈ ann r := fun p => (unplace_spec hs p).1
  set κ : Code := ⟨fun p => k (unplace (s x) p), hkd.continuousOn.comp_continuous hun hunA⟩ with hκ
  have hκv : ∀ p, κ p = k (unplace (s x) p) := fun _ => rfl
  have hkf : EqOn (kfun κ (s x)) k (ann r) := fun z hz => by
    show k (unplace (s x) (place (s x) z)) = k z
    rw [unplace_place hs hz]
  have hsmall : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, (p.1 : ℝ) < 1 / (n + 2) → 1 - δ < ‖unplace (s x) p‖ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / s x from div_pos hδ hs)
    refine ⟨n, fun p hp => ?_⟩
    rw [norm_unplace]
    have h1 : (p.1 : ℝ) < δ / s x :=
      hp.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn)
    rw [lt_div_iff₀ hs] at h1
    have := Real.add_one_le_exp (-s x * p.1)
    linarith
  have hsmall' : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, 1 - 1 / (n + 2) < (p.1 : ℝ) → ‖unplace (s x) p‖ < r + δ := by
    intro δ hδ
    have hc : Tendsto (fun t : ℝ => Real.exp (-s x * (1 - t))) (𝓝 0) (𝓝 r) := by
      have : Continuous fun t : ℝ => Real.exp (-s x * (1 - t)) := by fun_prop
      have h := this.tendsto 0
      rwa [sub_zero, mul_one] at h
    obtain ⟨d, hd, hdb⟩ := Metric.tendsto_nhds_nhds.1 hc δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    refine ⟨n, fun p hp => ?_⟩
    have h2 : (1 : ℝ) / (n + 2) < d :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
    have h3 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have := hdb (x := 1 / (n + 2)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos h3])
    rw [Real.dist_eq] at this
    have h4 := (abs_lt.1 this).2
    rw [norm_unplace]
    have : Real.exp (-s x * p.1) ≤ Real.exp (-s x * (1 - 1 / (n + 2))) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hp.le hs.le
      linarith
    linarith
  have hnear : ∀ p : Dom, ∀ e : ℂ, ‖unplace (s x) p - e‖ ≤ 1 - ‖unplace (s x) p‖ + ‖(p.2 : ℂ) - e‖ := by
    intro p e
    have h1 : ‖unplace (s x) p - (p.2 : ℂ)‖ = 1 - ‖unplace (s x) p‖ := by
      have h2 : ‖unplace (s x) p‖ < 1 := (hunA p).2
      have : unplace (s x) p - (p.2 : ℂ) = ((‖unplace (s x) p‖ - 1 : ℝ) : ℂ) * (p.2 : ℂ) := by
        rw [norm_unplace, unplace]
        push_cast
        ring
      rw [this, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      ring
    have := norm_sub_le_norm_sub_add_norm_sub (unplace (s x) p) (p.2 : ℂ) e
    linarith
  have hfk : ∀ p, f (ret (κ p)) = m (pt (unplace (s x) p)) := by
    intro p
    have h1 : ‖κ p‖ < 1 := by
      rw [hκv]
      exact mem_ball_zero_iff.1 (hkb _ (hunA p))
    rw [hfv, ret_of_mem h1.le, hκv, hDk _ (hunA p)]
  have hann : AnnGood c s x f κ := by
    refine ⟨hs, fun z hz h => hedge z hz (hfill (hstub h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkd.congr hkf
    · intro p q h
      have := hki (hunA p) (hunA q) h
      rw [← (unplace_spec hs p).2, ← (unplace_spec hs q).2, this]
    · intro p
      refine ⟨?_, fun h => ?_⟩
      · rw [hκv]
        exact mem_ball_zero_iff.1 (hkb _ (hunA p))
      · rw [hfk] at h
        exact (hmR _ (hunA p)).2 (hstub h)
    · intro n
      obtain ⟨δ, hδ, h⟩ := hout (1 / (n + 1)) (by positivity)
      obtain ⟨j, hj⟩ := hsmall δ hδ
      exact ⟨j, fun p _ hp => (h _ (hunA p) (hj p hp)).le⟩
    · intro n
      -- near `K` the chart is near the third curve
      have hT : ∃ η > 0, ∀ z ∈ ball (0 : ℂ) 1 \ K, ∀ q ∈ K, ‖z - q‖ < η →
          infDist (D (pt z)) (c x).trace ≤ 1 / (n + 1) := by
        set T : Set Ball := {w | (w : ℂ) ∈ closure (ball (0 : ℂ) 1 \ K) ∧ 1 / (n + 1) ≤ infDist (f w) (c x).trace}
          with hTd
        have hTc : IsCompact T := by
          refine IsClosed.isCompact (IsClosed.inter (isClosed_closure.preimage continuous_subtype_val) ?_)
          exact isClosed_le continuous_const ((continuous_infDist_pt _).comp f.continuous)
        have hTK : ∀ w ∈ T, (w : ℂ) ∉ K := by
          rintro w ⟨hwcl, hwd⟩ hwK
          have hwb : (w : ℂ) ∈ ball (0 : ℂ) 1 := hwK.1
          have hfw : f w = pt (g w) := by rw [hfv, hptg _ hwb]
          have hns : f w ∉ (c x).trace := fun h => by
            rw [infDist_zero_of_mem h] at hwd
            exact absurd hwd (not_le.2 (by positivity))
          have h1 : (pt ⁻¹' (c x).traceᶜ) ∈ 𝓝 (g w) := by
            refine continuous_pt.continuousAt.preimage_mem_nhds ?_
            exact (trace_compact (c x)).1.isClosed.isOpen_compl.mem_nhds (hfw ▸ hns)
          obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.1 h1
          have h2 : ∀ᶠ z in 𝓝 (w : ℂ), g z ∈ ball (g w) d ∧ z ∈ ball (0 : ℂ) 1 := by
            refine Eventually.and ?_ (isOpen_ball.mem_nhds hwb)
            exact (hgd.differentiableAt (isOpen_ball.mem_nhds hwb)).continuousAt.eventually (ball_mem_nhds _ hd)
          obtain ⟨z, hzA, hz2, hz3⟩ := ((mem_closure_iff_frequently.1 hwcl).and_eventually h2).exists
          have hzU : D (pt z) ∈ U := by
            by_contra h
            exact hzA.2 ⟨hz3, h⟩
          have hball : IsPreconnected (pt '' ball (g w) d) :=
            (convex_ball (g w) d).isPreconnected.image _ continuous_pt.continuousOn
          have hsub : pt '' ball (g w) d ⊆ (c x).traceᶜ := by
            rintro _ ⟨v, hv, rfl⟩
            exact hdb hv
          have hzm : D (pt z) ∈ pt '' ball (g w) d := ⟨g z, hz2, hptg z hz3⟩
          have h3 := hball.subset_connectedComponentIn hzm hsub
          rw [← connectedComponentIn_eq hzU] at h3
          have : f w ∈ U := h3 ⟨g w, mem_ball_self hd, hfw.symm⟩
          rw [hfv] at this
          exact hwK.2 this
        rcases T.eq_empty_or_nonempty with he | hne
        · refine ⟨1, one_pos, fun z hz q _ _ => ?_⟩
          have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
          have : (⟨z, hzc⟩ : Ball) ∉ T := by rw [he]; exact notMem_empty _
          exact le_of_lt (not_le.1 fun h => this ⟨subset_closure hz, h⟩)
        have hTv : IsCompact (Subtype.val '' T) := hTc.image continuous_subtype_val
        obtain ⟨η, hη, hηd⟩ : ∃ η > 0, ∀ v ∈ Subtype.val '' T, ∀ q ∈ K, η ≤ ‖v - q‖ := by
          have hpos : ∀ v ∈ Subtype.val '' T, 0 < infDist v K := by
            rintro _ ⟨w, hw, rfl⟩
            exact (hKc.isClosed.notMem_iff_infDist_pos hKne).1 (hTK w hw)
          obtain ⟨v0, hv0, hmin⟩ := hTv.exists_isMinOn (hne.image _) (continuous_infDist_pt K).continuousOn
          refine ⟨_, hpos v0 hv0, fun v hv q hq => ?_⟩
          rw [← dist_eq_norm]
          exact (show infDist v0 K ≤ infDist v K from hmin hv).trans (infDist_le_dist_of_mem hq)
        refine ⟨η, hη, fun z hz q hq hzq => ?_⟩
        have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
        refine le_of_lt (not_le.1 fun h => ?_)
        have hzT : (⟨z, hzc⟩ : Ball) ∈ T := ⟨subset_closure hz, h⟩
        exact absurd hzq (not_lt.2 (hηd z ⟨_, hzT, rfl⟩ q hq))
      obtain ⟨η, hη, hηd⟩ := hT
      obtain ⟨δ, hδ, h⟩ := hin η hη
      obtain ⟨j, hj⟩ := hsmall' δ hδ
      refine ⟨j, fun p _ hp => ?_⟩
      obtain ⟨q, hq, hqd⟩ := h _ (hunA p) (hj p hp)
      have h1 := hηd (k (unplace (s x) p)) (hkim ▸ mem_image_of_mem k (hunA p)) q hq hqd
      rw [hDk _ (hunA p)] at h1
      rwa [hfk]
    · intro n
      have h1 := Metric.tendsto_nhdsWithin_nhds.1 hk1 (1 / (n + 1)) (by positivity)
      obtain ⟨δ, hδ, h⟩ := h1
      obtain ⟨j1, hj1⟩ := hsmall (δ / 2) (half_pos hδ)
      obtain ⟨j2, hj2⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine ⟨max j1 j2, fun p _ hp1 hp2 => ?_⟩
      have hle : ∀ j ≤ max j1 j2, (1 : ℝ) / ((max j1 j2 : ℕ) + 2) ≤ 1 / (j + 2) := fun j hj =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 2)
      have h2 := hj1 p (hp1.trans_le (hle _ (le_max_left _ _)))
      have h3 : ‖(p.2 : ℂ) - 1‖ < δ / 2 :=
        (hp2.trans_le (hle _ (le_max_right _ _))).trans
          (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj2)
      have h4 := hnear p 1
      have h5 : dist (unplace (s x) p) 1 < δ := by
        rw [dist_eq_norm]
        linarith
      have := h (hunA p) h5
      rw [dist_eq_norm] at this
      exact this.le
    · intro j
      by_contra hcon
      push Not at hcon
      choose p _ hp1 hp2 hp3 using fun n : ℕ => hcon n n
      obtain ⟨e, -, φ, hφ, he⟩ := isCompact_univ.tendsto_subseq (x := fun n => ((p n).2 : Circle))
        fun _ => mem_univ _
      have hec : Tendsto (fun n => (((p (φ n)).2 : Circle) : ℂ)) atTop (𝓝 (e : ℂ)) :=
        (continuous_subtype_val.tendsto e).comp he
      have hen : ‖(e : ℂ)‖ = 1 := Circle.norm_coe e
      have he1 : 1 / ((j : ℝ) + 2) ≤ ‖(e : ℂ) - 1‖ :=
        ge_of_tendsto' (hec.sub_const 1).norm fun n => (hp2 (φ n)).le
      have hne1 : (e : ℂ) ≠ 1 := fun h => by
        rw [h, sub_self, norm_zero] at he1
        exact absurd he1 (not_le.2 (by positivity))
      -- the height of `e` on the right edge
      set y := toIocMod Real.two_pi_pos 0 (e : ℂ).arg with hy
      have hye : Complex.exp (y * Complex.I) = e := by
        have h1 : Circle.exp y = e := by
          have : Circle.exp y = Circle.exp (e : ℂ).arg := by
            rw [Circle.exp_eq_exp]
            refine ⟨-toIocDiv Real.two_pi_pos 0 (e : ℂ).arg, ?_⟩
            rw [hy, toIocMod, zsmul_eq_mul]
            push_cast
            ring
          rw [this, Circle.exp_arg]
        rw [← Circle.coe_exp, h1]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h1 := toIocMod_mem_Ioc Real.two_pi_pos 0 (e : ℂ).arg
        rw [zero_add, ← hy] at h1
        refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h => hne1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', ha', hta⟩ := hfits y hyI
      have h1 := hlim y (cis a') hta
      rw [hye] at h1
      have hsn : Tendsto (fun n : ℕ => unplace (s x) (p (φ n))) atTop (𝓝[ann r] (e : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hunA _⟩
        have hu0 : Tendsto (fun n : ℕ => ((p (φ n)).1 : ℝ)) atTop (𝓝 0) :=
          squeeze_zero (fun n => (p (φ n)).1.2.1.le) (fun n => (hp1 (φ n)).le)
            (((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).comp
              hφ.tendsto_atTop |>.congr fun n => by simp only [Function.comp]; push_cast; ring_nf)
        have hr' : Tendsto (fun n : ℕ => ((Real.exp (-s x * (p (φ n)).1) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto (-s x * 0)).comp
            (hu0.const_mul (-s x))
          rw [mul_zero, Function.comp_apply, Real.exp_zero, Complex.ofReal_one] at this
          exact this
        have := hr'.mul hec
        rwa [one_mul] at this
      have h2 : Tendsto (fun n => κ (p (φ n))) atTop (𝓝 1) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => (hp3 (φ n)).le) ?_)
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).congr fun n => rfl
      have h3 : cis a' = 1 := tendsto_nhds_unique (h1.comp hsn) h2
      have h4 : Circle.exp a' = 1 := Circle.ext (by rw [Circle.coe_exp]; exact h3)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h4
      have h5 : (0 : ℝ) < n := by
        have := ha'.1
        rw [hn] at this
        exact pos_of_mul_pos_left this Real.two_pi_pos.le
      have h6 : (n : ℝ) < 1 := by
        have := ha'.2
        rw [hn] at this
        exact lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
      have h7 : (0 : ℤ) < n := by exact_mod_cast h5
      have h8 : n < (1 : ℤ) := by exact_mod_cast h6
      omega
  refine ⟨f, κ, ⟨hp, hdisk, hann⟩, ?_⟩
  set F : ℂ → ℂ := fun w => k (Complex.exp (w - s x)) with hF
  have hmemF : ∀ w ∈ strip (s x), Complex.exp (w - s x) ∈ ann r := by
    intro w hw
    have h1 : ‖Complex.exp (w - s x)‖ = Real.exp (w.re - s x) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h1]
      exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
  have heq : EqOn (sfun κ (s x)) F (strip (s x)) := fun w hw => by
    rw [sfun_eq hs]
    exact hkf (hmemF w hw)
  have hval : ∀ w ∈ strip (s x), value (m (pt (Complex.exp (w - s x)))) =
      value (f (ret (sfun κ (s x) w))) := by
    intro w hw
    have h1 : ‖k (Complex.exp (w - s x))‖ ≤ 1 := (mem_ball_zero_iff.1 (hkb _ (hmemF w hw))).le
    rw [show sfun κ (s x) w = k (Complex.exp (w - s x)) from heq hw, hfv, ret_of_mem h1, hDk _ (hmemF w hw)]
  refine ⟨fun y => ?_, hval⟩
  have hFd : DifferentiableOn ℂ F (strip (s x)) :=
    hkd.comp ((differentiableOn_id.sub_const _).cexp) hmemF
  have hF0 : ∀ w ∈ strip (s x), F w ≠ 0 := by
    intro w hw h
    have h1 : k (Complex.exp (w - s x)) ∈ ball (0 : ℂ) 1 \ K := hkim ▸ mem_image_of_mem k (hmemF w hw)
    have h2 : (0 : ℂ) ∈ K := ⟨mem_ball_self one_pos, by rw [hD0]; exact h0⟩
    exact h1.2 (by rw [show k (Complex.exp (w - s x)) = 0 from h]; exact h2)
  have hF1 : Tendsto F (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1) := hbase
  have hFl : ∀ y : ℝ, ∃ v : ℂ, v ≠ 0 ∧
      Tendsto F (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) := by
    intro y
    set y0 := toIcoMod Real.two_pi_pos 0 y with hy0
    set n := toIcoDiv Real.two_pi_pos 0 y with hn
    have hy : y = y0 + n * (2 * π) := by
      rw [hy0, hn, toIcoMod, zsmul_eq_mul]
      ring
    have hper : ∀ v : ℂ, Tendsto F (𝓝[strip (s x)] ((s x : ℂ) + y0 * Complex.I)) (𝓝 v) →
        Tendsto F (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) := by
      intro v h
      set T : ℂ := (n : ℂ) * (2 * π * Complex.I) with hT
      have hTre : T.re = 0 := by simp [hT]
      have ht : Tendsto (fun w => w - T) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I))
          (𝓝[strip (s x)] ((s x : ℂ) + y0 * Complex.I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin fun w hw => ?_⟩
        · have e : (s x : ℂ) + y0 * Complex.I = ((s x : ℂ) + y * Complex.I) - T := by
            rw [hy, hT]
            push_cast
            ring
          rw [e]
          exact ((continuous_sub_right T).tendsto _).mono_left nhdsWithin_le_nhds
        · show (w - T).re ∈ Ioo 0 (s x)
          rw [Complex.sub_re, hTre, sub_zero]
          exact hw
      refine (h.comp ht).congr fun w => ?_
      show k (Complex.exp (w - T - s x)) = k (Complex.exp (w - s x))
      rw [show w - T - (s x : ℂ) = (w - s x) - T by ring, Complex.exp_sub, hT,
        Complex.exp_int_mul_two_pi_mul_I, div_one]
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 y
    rw [zero_add, ← hy0] at h1
    rcases h1.1.eq_or_lt with h | h
    · refine ⟨1, one_ne_zero, hper 1 ?_⟩
      rw [← h]
      simpa using hF1
    · obtain ⟨a', -, hta⟩ := hfits y0 ⟨h, h1.2⟩
      exact ⟨cis a', Complex.exp_ne_zero _, hper _ hta⟩
  have hsd : DifferentiableOn ℂ (sfun κ (s x)) (strip (s x)) := hFd.congr heq
  have hcongr : ∀ (v q : ℂ), Tendsto F (𝓝[strip (s x)] q) (𝓝 v) →
      Tendsto (sfun κ (s x)) (𝓝[strip (s x)] q) (𝓝 v) := fun v q h =>
    h.congr' (mem_of_superset self_mem_nhdsWithin fun w hw => (heq hw).symm)
  rw [← edge_eq_approx hs hsd (fun w hw => heq hw ▸ hF0 w hw) (hcongr _ _ hF1)
    (fun y => by
      obtain ⟨v, hv, h⟩ := hFl y
      exact ⟨v, hv, hcongr _ _ h⟩) y]
  exact edge_congr heq y

end

/-- A normalized disk chart of the region left by two curves is a point of the good codes. -/
theorem exists_disk_code {X : Type*} [MeasurableSpace X] (a b : X → Curve) (x : X) (D : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) :
    ∃ f : Maps, DiskGood a b x f ∧ ∀ w : N79_1Disk.Ball, f w = D (pt (w : ℂ)) := by
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  exact ⟨f, hdisk, hfv⟩

end IGBlueprint.Lib.N79_1RingMarked

end File_N79_1RingMarked

/-! ## The logarithm of a marked cut is measurable in the pair (cut, point) -/

section File_LogPointMeas

namespace IGBlueprint.CutPoint

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib
  IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingCode
open scoped NNReal ENNReal Real Classical Topology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ## The records are standard Borel (copy of `neon4/lean/IGBlueprint/Lib/N79_1Standard.lean`) -/

theorem standard_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
  letI t : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have h : α ≃ₜ β :=
    { e.toEquiv with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have : (e ∘ e.toEquiv.invFun) = id := funext e.toEquiv.right_inv
        rw [this]
        exact continuous_id }
  have : PolishSpace α := h.isClosedEmbedding.polishSpace
  have : BorelSpace α := by
    refine ⟨?_⟩
    exact e.measurableEmbedding.comap_eq.symm.trans
      ((congrArg (MeasurableSpace.comap e) hbβ.measurable_eq).trans borel_comap.symm)
  infer_instance

theorem standard_of_observed {Ω X : Type} [MeasurableSpace X] [StandardBorelSpace X] (F : Ω → X) (G : X → Ω)
    (hG : ∀ ω, G (F ω) = ω) (hF : ∀ x, F (G x) = x) : @StandardBorelSpace Ω (observed F) := by
  letI : MeasurableSpace Ω := observed F
  refine standard_of_equiv
    { toFun := F, invFun := G, left_inv := hG, right_inv := hF,
      measurable_toFun := comap_measurable F, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : F ∘ G = id := funext hF
  show Measurable (F ∘ G)
  rw [this]
  exact measurable_id

theorem option_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (Option α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let s : Set (Bool × α) := {x | x.1 = true ∨ x.2 = a₀}
  have hs : MeasurableSet s :=
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd (measurableSet_singleton a₀))
  have := hs.standardBorel
  let f : Option α → s := fun o => o.elim ⟨(false, a₀), Or.inr rfl⟩ fun a => ⟨(true, a), Or.inl rfl⟩
  let g : s → Option α := fun x => if x.1.1 then some x.1.2 else none
  have hsome : Measurable (some : α → Option α) := by
    refine measurable_generateFrom fun B hB => ?_
    rcases hB with rfl | ⟨A, hA, rfl⟩
    · have : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [(Option.some_injective α).preimage_image]
  have hk : Measurable (fun o : Option α => (f o).1) := by
    intro B hB
    have e : (fun o => (f o).1) ⁻¹' B =
        some '' ((fun a => ((true, a) : Bool × α)) ⁻¹' B) ∪ ({none} ∩ {_o | (false, a₀) ∈ B}) := by
      ext (_ | a) <;> simp [f]
    rw [e]
    refine (MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, measurable_prodMk_left hB, rfl⟩)).union ?_
    by_cases h : (false, a₀) ∈ B
    · simp only [h, setOf_true, inter_univ]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · simp only [h, setOf_false, inter_empty]; exact MeasurableSet.empty
  have hf : Measurable f := hk.subtype_mk
  refine standard_of_equiv
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, measurable_toFun := hf, measurable_invFun := ?_ }
  · rintro (_ | a) <;> simp [f, g]
  · rintro ⟨⟨b, a⟩, h⟩
    cases b
    · have : a = a₀ := h.resolve_left (by simp)
      subst this
      simp [f, g]
    · simp [f, g]
  · exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton true))
      (hsome.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const

theorem list_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (List α) := by
  classical
  have : StandardBorelSpace (Option α) := option_standard
  let E : List α → (ℕ → Option α) := fun l i => l[i]?
  let s : Set (ℕ → Option α) := {f | ∃ n, ∀ i, f i = none ↔ n ≤ i}
  have hs : MeasurableSet s := by
    have : s = ⋃ n, ⋂ i, {f : ℕ → Option α | f i = none ↔ n ≤ i} := by
      ext f; simp [s]
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
    have hnone : MeasurableSet ({none} : Set (Option α)) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h0 : MeasurableSet {f : ℕ → Option α | f i = none} := by
      show MeasurableSet ((fun f : ℕ → Option α => f i) ⁻¹' {none})
      exact measurable_pi_apply i hnone
    by_cases h : n ≤ i
    · simpa only [h, iff_true] using h0
    · simp only [h, iff_false]; exact h0.compl
  have := hs.standardBorel
  have hmem : ∀ l, E l ∈ s := fun l => ⟨l.length, fun i => List.getElem?_eq_none_iff⟩
  choose len hlen using fun f : s => f.2
  have hsome : ∀ (f : s) (i : Fin (len f)), (f.1 i).isSome := fun f i => by
    rw [Option.isSome_iff_ne_none, Ne, hlen f]
    exact not_le.2 i.2
  let D : s → List α := fun f => List.ofFn fun i : Fin (len f) => (f.1 i).get (hsome f i)
  have hED : ∀ f : s, E (D f) = f.1 := by
    intro f
    funext i
    simp only [E, D, List.getElem?_ofFn]
    split_ifs with h
    · simp
    · exact ((hlen f i).2 (not_lt.1 h)).symm
  have hinj : Function.Injective E := fun a b h => List.ext_getElem? fun i => congrFun h i
  refine standard_of_equiv
    { toFun := fun l => ⟨E l, hmem l⟩, invFun := D, left_inv := fun l => hinj (hED _),
      right_inv := fun f => Subtype.ext (hED f),
      measurable_toFun := (comap_measurable E).subtype_mk, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : E ∘ D = Subtype.val := funext hED
  show Measurable (E ∘ D)
  rw [this]
  exact measurable_subtype_coe

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := list_standard (α := ℝ × ℝ)
  exact standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem measurable_value : Measurable (value : Sph → ℂ) := by
  refine measurable_of_continuousOn_compl_singleton (OnePoint.infty : Sph) ?_
  intro p hp
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => exact (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) z from
      continuousAt_id)).continuousWithinAt

/-- The value of the disk map at the coded point depends measurably on the parameter and the point. -/
theorem exists_point_code {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {a b c : X → Curve} {s : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    ∃ θ : X × ℂ → ℂ, Measurable θ ∧ ∀ x (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s →
      ∀ w, θ (x, w) = value (f (ret (sfun κ (s x) w))) := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have hprod := hemb.prodMap (MeasurableEmbedding.id : MeasurableEmbedding (id : ℂ → ℂ))
  have hE : Measurable fun q : Graph a b c s × ℂ =>
      value (q.1.1.2.1 (ret (sfun q.1.1.2.2 (s q.1.1.1) q.2))) := by
    have hsx : Measurable fun q : Graph a b c s × ℂ => s q.1.1.1 :=
      hs.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
    have hκ : Measurable fun q : Graph a b c s × ℂ => q.1.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hf : Measurable fun q : Graph a b c s × ℂ => q.1.1.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hsfun : Measurable fun q : Graph a b c s × ℂ => sfun q.1.1.2.2 (s q.1.1.1) q.2 := by
      have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
      have hproj : Measurable proj := by
        classical
        have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
          (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
          measurable_id measurable_const measurableSet_Ioo
        unfold proj
        convert h
      exact hev.comp (hκ.prodMk ((hproj.comp (measurable_const.sub
        ((Complex.measurable_re.comp measurable_snd).div hsx))).prodMk
        (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp measurable_snd))))
    have hev : Measurable fun p : Maps × N79_1Disk.Ball => p.1 p.2 := continuous_eval.measurable
    exact measurable_value.comp (hev.comp (hf.prodMk (continuous_ret.measurable.comp hsfun)))
  refine ⟨Function.extend (Prod.map (fun q : Graph a b c s => q.1.1) id)
    (fun q => value (q.1.1.2.1 (ret (sfun q.1.1.2.2 (s q.1.1.1) q.2)))) (fun _ => 0),
    hprod.measurable_extend hE measurable_const, fun x f κ h w => ?_⟩
  exact hprod.injective.extend_apply _ _ (⟨(x, f, κ), h⟩, w)

/-- The tip line starts at the seed, so the seed is in the hull of the stub. -/
theorem zero_mem_fill (I : AnnularCut) (hI : I.marked) : pt 0 ∈ I.fill := by
  obtain ⟨e, hgen, hstub, -⟩ := hI.2.2.2.2.2.2.2.1
  have hg := hgen I.time
  set f : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (I.time + Real.log t)) with hf
  have hcont : ContinuousOn f unitInterval := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have hf0 : f 0 = pt 0 := by simp [hf]
      rw [ContinuousWithinAt, hf0]
      have h1 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) := by
        have h2 : Tendsto (fun t : ℝ => I.time + Real.log t) (𝓝[>] (0 : ℝ)) atBot :=
          tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
        have h3 : Tendsto (fun t : ℝ => pt (e.η (I.time + Real.log t))) (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) :=
          (OnePoint.continuous_coe.tendsto 0).comp (hg.1.comp h2)
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hf, not_le.2 (show (0 : ℝ) < s from hs)]
      have h4 : unitInterval ⊆ insert (0 : ℝ) (Ioi 0) := fun s hs => by
        rcases eq_or_lt_of_le hs.1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h4)
      rw [nhdsWithin_insert]
      refine Tendsto.sup ?_ h1
      rw [← hf0]
      exact tendsto_pure_nhds f 0
    · have hlog : ContinuousWithinAt (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) t :=
        (continuousAt_const.add (Real.continuousAt_log h0.ne')).continuousWithinAt
      have hmaps : MapsTo (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) (Iic I.time) :=
        fun s hs => by
          have := Real.log_nonpos hs.1.le hs.2
          show I.time + Real.log s ≤ I.time
          linarith
      have h1 : ContinuousWithinAt (fun s : ℝ => pt (e.η (I.time + Real.log s))) (Ioc 0 1) t :=
        OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (hg.2.2.1 _ (hmaps ⟨h0, ht.2⟩)) hlog hmaps)
      have h2 : ContinuousWithinAt f (Ioc 0 1) t :=
        h1.congr (fun s hs => by simp [hf, not_le.2 hs.1]) (by simp [hf, not_le.2 h0])
      refine h2.mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
  have h0 : pt 0 ∈ I.stub.trace := by
    have h : I.stub = Curve.ofFun f := hstub
    rw [h, IGBlueprint.Lib.N30_2Trace.trace_ofFun hcont]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hf]⟩
  intro hc
  exact (connectedComponentIn_subset _ _ hc) h0

/-- The logarithm of a marked cut is read from a measurable function of the pair (cut, point). -/
theorem logPoint_measurable : ∃ Λ : AnnularCut × ℂ → ℂ, Measurable Λ ∧
    ∀ J : AnnularCut, J.marked → ∀ w ∈ J.openStrip, value (J.logPoint w) = Λ (J, w) := by
  have := cut_standard
  have h1 : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  have h2 : Measurable (fun M : OuterObservation =>
      (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) := comap_measurable _
  have hp : Measurable (fun I : AnnularCut => I.outer.paths) := h2.fst.comp h1.fst
  obtain ⟨θ, hθ, h⟩ := exists_point_code (X := AnnularCut) (a := fun I => I.outer.paths.1)
    (b := fun I => I.outer.paths.2) (c := fun I => I.stub) (s := fun I => I.modulus) hp.fst hp.snd h1.snd.fst
    h1.snd.snd.snd.fst
  refine ⟨θ, hθ, fun J hJ w hw => ?_⟩
  obtain ⟨hgood, hfill, hfc, hs, hm, -, -, -, hfits⟩ := id hJ
  obtain ⟨hg1, -, h0, hD, hre, him, -⟩ := hgood
  have hpole : pole ∈ N79_1Disk.cut (fun I : AnnularCut => I.outer.paths.1) (fun I => I.outer.paths.2) J :=
    Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hg1⟩
  obtain ⟨f, κ, hG, -, hval⟩ := IGBlueprint.Lib.N79_1RingMarked.exists_code (fun I : AnnularCut => I.outer.paths.1)
    (fun I => I.outer.paths.2) (fun I => I.stub) (fun I => I.modulus) J J.outer.diskChart J.map hpole h0 hD
    hre him hs (zero_mem_fill J hJ) hfill hfc hm hfits.1 hfits.2.2
  rw [h J f κ hG w]
  exact hval w hw

end IGBlueprint.CutPoint

end File_LogPointMeas

/-! ## The exterior map of the stub, read measurably -/

section File_CutExterior

namespace IGBlueprint.CutPoint

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib
  IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingCode
open scoped NNReal ENNReal Real Classical Topology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- The inverted stub: it cuts off the image of the exterior domain. -/
def flipStub (J : AnnularCut) : Curve := J.stub.map invert

theorem measurable_flipStub : Measurable flipStub := by
  have h1 : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  exact (IGBlueprint.Lib.N61_1.measurable_cmap IGBlueprint.Lib.SphereTopology.continuous_invert).comp h1.snd.fst

/-- The disk coordinate of a point of the exterior of the stub is a measurable function of the cut and the point. -/
theorem exists_exterior_code : ∃ Θ : AnnularCut × ℂ → ℂ, Measurable Θ ∧
    ∀ (J : AnnularCut) (f : Maps) (u z : ℂ), pole ∈ cut flipStub flipStub J → DiskGood flipStub flipStub J f →
      ‖u‖ < 1 → f (ret u) = invert (pt z) → Θ (J, z) = u := by
  have := cut_standard
  have := maps_standard
  set G : Set (AnnularCut × Maps × ℂ × ℂ) := {q | (pole ∈ cut flipStub flipStub q.1 ∧
    DiskGood flipStub flipStub q.1 q.2.1) ∧ ‖q.2.2.2‖ < 1 ∧ q.2.1 (ret q.2.2.2) = invert (pt q.2.2.1)} with hGdef
  have hG : MeasurableSet G := by
    have h1 : MeasurableSet {q : AnnularCut × Maps × ℂ × ℂ | pole ∈ cut flipStub flipStub q.1 ∧
        DiskGood flipStub flipStub q.1 q.2.1} :=
      (show Measurable fun q : AnnularCut × Maps × ℂ × ℂ => (q.1, q.2.1) from
        measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        (measurableSet_good measurable_flipStub measurable_flipStub)
    have h2 : MeasurableSet {q : AnnularCut × Maps × ℂ × ℂ | ‖q.2.2.2‖ < 1} :=
      measurableSet_lt (measurable_snd.comp (measurable_snd.comp measurable_snd)).norm measurable_const
    have hf : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => q.2.1 := measurable_fst.comp measurable_snd
    have hu : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => ret q.2.2.2 :=
      continuous_ret.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hev : Measurable fun p : Maps × N79_1Disk.Ball => p.1 p.2 := continuous_eval.measurable
    have h3 : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => q.2.1 (ret q.2.2.2) := hev.comp (hf.prodMk hu)
    have h4 : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => invert (pt q.2.2.1) :=
      (IGBlueprint.Lib.SphereTopology.continuous_invert.comp continuous_pt).measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have h5 : MeasurableSet {q : AnnularCut × Maps × ℂ × ℂ | q.2.1 (ret q.2.2.2) = invert (pt q.2.2.1)} :=
      (h3.prodMk h4) isClosed_diagonal.measurableSet
    exact h1.inter (h2.inter h5)
  have : StandardBorelSpace G := hG.standardBorel
  have hinj : Function.Injective fun q : G => (q.1.1, q.1.2.2.1) := by
    rintro ⟨⟨J, f, z, u⟩, h⟩ ⟨⟨J', f', z', u'⟩, h'⟩ he
    obtain ⟨hJ, hz⟩ := Prod.mk.inj he
    dsimp only at hJ hz
    subst hJ
    subst hz
    have hf : f = f' := diskGood_unique h.1.1 h.1.2 h'.1.2
    subst hf
    have hu : ‖u‖ < 1 := h.2.1
    have hu' : ‖u'‖ < 1 := h'.2.1
    have h1 : f (ret u) = f (ret u') := h.2.2.trans h'.2.2.symm
    have h2 := h.1.2.inj (ret u) (ret u') (by rw [ret_of_mem hu.le]; exact hu)
      (by rw [ret_of_mem hu'.le]; exact hu') h1
    have h3 : u = u' := by
      have := congrArg (fun v : N79_1Disk.Ball => (v : ℂ)) h2
      simpa only [ret_of_mem hu.le, ret_of_mem hu'.le] using this
    subst h3
    rfl
  have hemb : MeasurableEmbedding fun q : G => (q.1.1, q.1.2.2.1) :=
    ((measurable_fst.comp measurable_subtype_coe).prodMk (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_subtype_coe)))).measurableEmbedding hinj
  have hE : Measurable fun q : G => q.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
  refine ⟨Function.extend (fun q : G => (q.1.1, q.1.2.2.1)) (fun q => q.1.2.2.2) (fun _ => 0),
    hemb.measurable_extend hE measurable_const, fun J f u z hp hf hu he => ?_⟩
  exact hemb.injective.extend_apply _ _ ⟨(J, f, z, u), ⟨hp, hf⟩, hu, he⟩

theorem value_invert (p : Sph) : value (invert p) = (value p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty =>
    show value (pt 0) = (0 : ℂ)⁻¹
    rw [inv_zero]
    rfl
  | coe w =>
    show value (invert (pt w)) = w⁻¹
    by_cases hw : w = 0
    · rw [hw, IGBlueprint.Lib.SphereTopology.invert_pt_zero, inv_zero]
      rfl
    · rw [IGBlueprint.Lib.SphereTopology.invert_pt_of_ne hw]
      rfl

theorem disc_eq_ball : disc = pt '' ball (0 : ℂ) 1 := by
  unfold disc
  congr 1

/-- A generated ray, seen from the cut whose stub is its prefix: the inverted exterior map is a normalized disk chart
of the region cut off by the inverted stub. -/
theorem exterior_disk (J : AnnularCut) (e : PlaneRay) (he : e.generated) (hs : J.stub = e.prefixTo J.time) :
    pole ∈ cut flipStub flipStub J ∧ J.stub.trace = pt '' e.trace J.time ∧
    BijOn (e.inv J.time) disc (unboundedComp (e.trace J.time)) ∧
    DifferentiableOn ℂ (localCoord (invert ∘ e.inv J.time)) (ball (0 : ℂ) 1) ∧
    ∃ f : Maps, DiskGood flipStub flipStub J f ∧
      ∀ u : ℂ, ‖u‖ < 1 → f (ret u) = invert (e.inv J.time (pt u)) := by
  set K := e.trace J.time with hK
  set F := e.inv J.time with hF
  have hrec : reciprocalDisk K J.time F := ((he J.time).2.2.2 J.time le_rfl).2.1.1
  obtain ⟨⟨⟨hU, hV, hbij, hFc, hFd⟩, hFcl⟩, hF0, hFder⟩ := hrec
  have htr : J.stub.trace = pt '' K := by
    rw [hs]
    exact IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo he _
  have h0K : (0 : ℂ) ∈ K := mem_insert _ _
  have hflip : (flipStub J).trace = invert '' (pt '' K) := by
    rw [flipStub, IGBlueprint.Lib.N7_1C.trace_map _ IGBlueprint.Lib.SphereTopology.continuous_invert, htr]
  have hcut : cut flipStub flipStub J = invert '' (pt '' K) := by
    show (flipStub J).trace ∪ (flipStub J).trace = _
    rw [union_self, hflip]
  have hpole : pole ∈ cut flipStub flipStub J := by
    rw [hcut]
    exact ⟨pt 0, mem_image_of_mem pt h0K, IGBlueprint.Lib.SphereTopology.invert_pt_zero⟩
  have hreg : region flipStub flipStub J = invert '' unboundedComp K := by
    have hx : pole ∈ (pt '' K)ᶜ := by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    have hc : (invert '' (pt '' K))ᶜ = IGBlueprint.Lib.SphereTopology.invertHomeo '' (pt '' K)ᶜ :=
      (IGBlueprint.Lib.SphereTopology.invertHomeo.image_compl _).symm
    show connectedComponentIn (cut flipStub flipStub J)ᶜ (pt 0) = invert '' connectedComponentIn (pt '' K)ᶜ pole
    rw [hcut, hc]
    exact (IGBlueprint.Lib.SphereTopology.invertHomeo.image_connectedComponentIn hx).symm
  have hne : ∀ w ∈ ball (0 : ℂ) 1, F (pt w) ≠ pt 0 := by
    intro w hw h
    have hm : F (pt w) ∈ unboundedComp K := hbij.mapsTo (disc_eq_ball ▸ mem_image_of_mem pt hw)
    exact (connectedComponentIn_subset _ _ hm) (h ▸ mem_image_of_mem pt h0K)
  have hlc : localCoord (invert ∘ F) = fun w => (localCoord F w)⁻¹ := funext fun w => value_invert _
  have hmemD : ∀ w ∈ ball (0 : ℂ) 1, pt w ∈ disc := fun w hw => disc_eq_ball ▸ mem_image_of_mem pt hw
  have hDc : ContinuousOn (invert ∘ F) disc :=
    IGBlueprint.Lib.SphereTopology.continuous_invert.comp_continuousOn hFc
  have hoff : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → DifferentiableAt ℂ (localCoord (invert ∘ F)) w := by
    intro w hw hw0
    have hp : F (pt w) ≠ pole := by
      intro h
      have h0 : pt w = pt 0 := hbij.injOn (hmemD w hw) (hmemD 0 (mem_ball_self one_pos)) (h.trans hF0.symm)
      exact hw0 (OnePoint.coe_injective h0)
    have hv : localCoord F w ≠ 0 := by
      intro h
      apply hne w hw
      have h' : value (F (pt w)) = 0 := h
      have : ∀ q : Sph, q ≠ pole → value q = 0 → q = pt 0 := by
        intro q hq hq0
        induction q using OnePoint.rec with
        | infty => exact (hq rfl).elim
        | coe z =>
          have hz : z = 0 := hq0
          rw [hz]
          rfl
      exact this _ hp h'
    rw [hlc]
    exact (hFd w (hmemD w hw) hp).inv hv
  have hdiff : DifferentiableOn ℂ (localCoord (invert ∘ F)) (ball (0 : ℂ) 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).1 ⟨fun w hw => ?_, ?_⟩
    · exact (hoff w hw.1 hw.2).differentiableWithinAt
    · have hopen : IsOpen disc := hU.1
      have h1 : ContinuousAt (invert ∘ F) (pt 0) :=
        hDc.continuousAt (hopen.mem_nhds (hmemD 0 (mem_ball_self one_pos)))
      have h2 : ContinuousAt (fun w : ℂ => (invert ∘ F) (pt w)) 0 :=
        ContinuousAt.comp (g := invert ∘ F) (f := pt) h1 continuous_pt.continuousAt
      have h3 : (invert ∘ F) (pt 0) = pt 0 := by
        show invert (F (pt 0)) = pt 0
        rw [hF0]
        rfl
      have h4 : ContinuousAt value (pt 0) :=
        (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) 0 from continuousAt_id))
      exact ContinuousAt.comp (g := value) (f := fun w : ℂ => (invert ∘ F) (pt w)) (by rw [h3]; exact h4) h2
  have hD : Extended (invert ∘ F) disc (region flipStub flipStub J) := by
    rw [hreg]
    refine ⟨⟨hU, ⟨IGBlueprint.Lib.SphereTopology.invertHomeo.isOpenMap _ hV.1,
      hV.2.image _ IGBlueprint.Lib.SphereTopology.continuous_invert.continuousOn⟩, ?_, hDc, ?_⟩,
      IGBlueprint.Lib.SphereTopology.continuous_invert.comp_continuousOn hFcl⟩
    · exact (IGBlueprint.Lib.SphereTopology.invertHomeo.injective.injOn.bijOn_image).comp hbij
    · intro z hz _
      rw [disc_eq_ball] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      have hwz' : w = z := OnePoint.coe_injective hwz
      exact hdiff.differentiableAt (isOpen_ball.mem_nhds (hwz' ▸ hw))
  have hD0 : (invert ∘ F) (pt 0) = pt 0 := by
    show invert (F (pt 0)) = pt 0
    rw [hF0]
    rfl
  have hre : 0 < (deriv (localCoord (invert ∘ F)) 0).re := by
    rw [hFder, Complex.ofReal_re]
    exact Real.exp_pos _
  have him : (deriv (localCoord (invert ∘ F)) 0).im = 0 := by
    rw [hFder, Complex.ofReal_im]
  obtain ⟨f, hf, hfv⟩ := IGBlueprint.Lib.N79_1RingMarked.exists_disk_code flipStub flipStub J (invert ∘ F) hpole
    hD0 hD hre him
  refine ⟨hpole, htr, hbij, hdiff, f, hf, fun u hu => ?_⟩
  rw [hfv, ret_of_mem hu.le]
  rfl

end

end IGBlueprint.CutPoint

end File_CutExterior

/-! ## The reference word of a cut -/

section File_CutWord

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric IGBlueprint.Lib.CurveBorel
open scoped NNReal ENNReal Real Classical

attribute [local instance] IGBlueprint.Lib.N79_1Cross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### copied word for word from s4, `QLinesRoot.lean` (cef98db4dcf6; unchanged in d02d1c0fe705) -/

namespace IGBlueprint.QLines

end IGBlueprint.QLines

/-! ### new words -/

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines

/-- `A` is the tip of the radial path `r` up to the time `t`, read back in the strip of `I` (s4's `RefPath` up to a
time instead of up to a level) -/
theorem exists_argument {m : ℝ} {g : ℂ → ℂ} (hg : ContinuousOn g {w : ℂ | w.re ∈ Ioo 0 m}) (hm : 0 < m)
    (h0 : ∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 m}, g w ≠ 0) (y x : ℝ)
    (ht : Tendsto g (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((y : ℂ) * Complex.I)) (𝓝 (cis x))) :
    ∃ a : ℂ → ℝ, ContinuousOn a {w : ℂ | w.re ∈ Ioo 0 m} ∧ (∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 m}, ArgOf (a w) (g w)) ∧
      Tendsto a (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((y : ℂ) * Complex.I)) (𝓝 x) := by
  set S : Set ℂ := {w : ℂ | w.re ∈ Ioo 0 m} with hS
  have hSc : Convex ℝ S := (convex_Ioo 0 m).linear_preimage Complex.reLm
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hSne : S.Nonempty := ⟨((m / 2 : ℝ) : ℂ), by
    show ((m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m
    rw [Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩⟩
  have : ContractibleSpace S := hSc.contractibleSpace hSne
  have : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  -- the point of the circle
  have hn : ∀ w : S, ‖g w‖ ≠ 0 := fun w => norm_ne_zero_iff.2 (h0 w w.2)
  have hunit : ∀ w : S, g w / (‖g w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro w
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (hn w)]
  have hgS : Continuous fun w : S => g w := continuousOn_iff_continuous_restrict.1 hg
  let h : C(S, Circle) := ⟨fun w => ⟨g w / (‖g w‖ : ℂ), hunit w⟩, by
    refine Continuous.subtype_mk (hgS.div (Complex.continuous_ofReal.comp hgS.norm) fun w => ?_) _
    exact Complex.ofReal_ne_zero.2 (hn w)⟩
  obtain ⟨w0, hw0⟩ := hSne
  obtain ⟨t0, ht0⟩ := Circle.exp_surjective (h ⟨w0, hw0⟩)
  obtain ⟨A, ⟨-, hA⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts h ⟨w0, hw0⟩ t0 ht0
  have hAexp : ∀ w : S, cis (A w) = g w / (‖g w‖ : ℂ) := by
    intro w
    have := congrArg (fun z : Circle => (z : ℂ)) (congrFun hA w)
    exact this
  -- near the boundary point
  set p : ℂ := (y : ℂ) * Complex.I with hp
  have hx1 : cis x ≠ 0 := Complex.exp_ne_zero _
  set θ : ℂ → ℝ := fun w => Complex.arg (g w * cis (-x)) with hθ
  have hunit' : cis x * cis (-x) = 1 := by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    rw [show (x : ℂ) * Complex.I + -(x : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  have hmul : Tendsto (fun w => g w * cis (-x)) (𝓝[S] p) (𝓝 1) := by
    have := ht.mul_const (cis (-x))
    rwa [hunit'] at this
  have hθt : Tendsto θ (𝓝[S] p) (𝓝 0) := by
    have h1 : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
    have := h1.tendsto.comp hmul
    rwa [Complex.arg_one] at this
  have hnear : ∀ᶠ w in 𝓝[S] p, 0 < (g w * cis (-x)).re := by
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact hmul.eventually h1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set T : Set ℂ := ball p δ ∩ S with hT
  have hTc : Convex ℝ T := (convex_ball p δ).inter hSc
  have hTne : T.Nonempty := by
    have hpc : p ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set t : ℝ := min (ε / 2) (m / 2) with htd
      have ht0' : 0 < t := lt_min (half_pos hε) (half_pos hm)
      have htm : t < m := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hm)
      have hre : (p + (t : ℂ)).re = t := by simp [hp]
      refine ⟨p + (t : ℂ), ?_, ?_⟩
      · show (p + (t : ℂ)).re ∈ Ioo 0 m
        rw [hre]
        exact ⟨ht0', htm⟩
      · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht0'.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    obtain ⟨w, hwS, hwd⟩ := Metric.mem_closure_iff.1 hpc δ hδ
    exact ⟨w, by rwa [mem_ball, dist_comm], hwS⟩
  have hθc : ContinuousOn θ T := by
    intro w hw
    have hs : g w * cis (-x) ∈ Complex.slitPlane := Or.inl (hball hw)
    have h1 : ContinuousWithinAt (fun z => g z * cis (-x)) T w :=
      ((hg w hw.2).mono inter_subset_right).mul continuousWithinAt_const
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun z => g z * cis (-x))
      (Complex.continuousAt_arg hs) h1
  have hθcis : ∀ w ∈ S, cis (x + θ w) = g w / (‖g w‖ : ℂ) := by
    intro w hw
    have hnw : (‖g w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hn ⟨w, hw⟩)
    have h1 := Complex.norm_mul_exp_arg_mul_I (g w * cis (-x))
    have h2 : ‖cis (-x)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, h2, mul_one] at h1
    have h3 : cis (x + θ w) = cis x * cis (θ w) := by
      unfold cis
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    have h4 : (‖g w‖ : ℂ) * cis (θ w) = g w * cis (-x) := h1
    rw [h3, eq_div_iff hnw]
    linear_combination cis x * h4 + g w * hunit'
  -- the difference of the two arguments is a whole number of turns, and the same everywhere
  set A' : ℂ → ℝ := fun w => if hw : w ∈ S then A ⟨w, hw⟩ else 0 with hA'
  have hA'S : ∀ w (hw : w ∈ S), A' w = A ⟨w, hw⟩ := fun w hw => dif_pos hw
  have hA'c : ContinuousOn A' S := by
    refine continuousOn_iff_continuous_restrict.2 (A.continuous.congr fun w => ?_)
    exact (hA'S w.1 w.2).symm
  set d : ℂ → ℝ := fun w => A' w - (x + θ w) with hd
  have hdc : ContinuousOn d T := (hA'c.mono inter_subset_right).sub (continuousOn_const.add hθc)
  have hdk : ∀ w ∈ T, ∃ k : ℤ, d w = k * (2 * π) := by
    intro w hw
    have h1 : cis (A' w) = cis (x + θ w) := by
      rw [hA'S w hw.2, hAexp ⟨w, hw.2⟩, hθcis w hw.2]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨k, ?_⟩
    have h2 := congrArg Complex.im hk
    have h3 : A' w = x + θ w + k * (2 * π) := by simpa using h2
    show A' w - (x + θ w) = k * (2 * π)
    linarith
  obtain ⟨w1, hw1⟩ := hTne
  obtain ⟨k, hk⟩ := hdk w1 hw1
  have hconst : ∀ w ∈ T, d w = k * (2 * π) := by
    intro w hw
    obtain ⟨l, hl⟩ := hdk w hw
    by_contra hne
    have hkl : l ≠ k := fun h => hne (by rw [hl, h])
    -- an intermediate value which is not a whole number of turns
    set c : ℝ := (min k l : ℤ) * (2 * π) + π with hc
    have hmin : (d w1 ≤ c ∧ c ≤ d w) ∨ (d w ≤ c ∧ c ≤ d w1) := by
      have hπ := Real.pi_pos
      rcases lt_or_gt_of_ne hkl with h | h
      · right
        have h1 : ((l : ℝ) + 1) ≤ k := by exact_mod_cast h
        rw [hc, min_eq_right h.le, hl, hk]
        constructor <;> nlinarith
      · left
        have h1 : ((k : ℝ) + 1) ≤ l := by exact_mod_cast h
        rw [hc, min_eq_left h.le, hl, hk]
        constructor <;> nlinarith
    have hex : c ∈ d '' T := by
      rcases hmin with h | h
      · exact hTc.isPreconnected.intermediate_value hw1 hw hdc ⟨h.1, h.2⟩
      · exact hTc.isPreconnected.intermediate_value hw hw1 hdc ⟨h.1, h.2⟩
    obtain ⟨v, hv, hvc⟩ := hex
    obtain ⟨j, hj⟩ := hdk v hv
    have h1 : (2 * (j : ℝ)) * π = (2 * ((min k l : ℤ) : ℝ) + 1) * π := by
      have := hj.symm.trans hvc
      rw [hc] at this
      linear_combination this
    have h2 := mul_right_cancel₀ Real.pi_ne_zero h1
    have h3 : 2 * j = 2 * min k l + 1 := by exact_mod_cast h2
    omega
  refine ⟨fun w => A' w - k * (2 * π), hA'c.sub continuousOn_const, fun w hw => ?_, ?_⟩
  · refine ⟨h0 w hw, ?_⟩
    have h1 : cis (A' w - k * (2 * π)) = cis (A' w) := by
      unfold cis
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-k, by push_cast; ring⟩
    show g w = (‖g w‖ : ℂ) * cis (A' w - k * (2 * π))
    rw [h1, hA'S w hw, hAexp ⟨w, hw⟩]
    have hnw : (‖g w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hn ⟨w, hw⟩)
    field_simp
  · have h1 : Tendsto (fun w => x + θ w) (𝓝[S] p) (𝓝 x) := by
      have := (tendsto_const_nhds (x := x)).add hθt
      rwa [add_zero] at this
    refine h1.congr' ?_
    have hmem : T ∈ 𝓝[S] p := by
      rw [hT]
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ)) self_mem_nhdsWithin
    filter_upwards [hmem] with w hw
    have := hconst w hw
    simp only [hd] at this
    linarith

/-- The increment of a continuous argument along a segment, read from the values of the function only. -/
def turnAlong (g : ℂ → ℂ) (p q : ℂ) : ℝ :=
  limUnder atTop fun N : ℕ => ∑ k ∈ Finset.range N,
    Complex.arg (g (p + ((((k + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) * (q - p)) / g (p + (((k : ℝ) / N : ℝ) : ℂ) * (q - p)))

theorem turnAlong_eq {S : Set ℂ} (hS : Convex ℝ S) {g : ℂ → ℂ} {a : ℂ → ℝ} (ha : ContinuousOn a S)
    (hg : ∀ w ∈ S, ArgOf (a w) (g w)) {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) : turnAlong g p q = a q - a p := by
  set γ : ℝ → ℂ := fun t => p + (t : ℂ) * (q - p) with hγ
  have hγS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    have := hS.add_smul_sub_mem hp hq ht
    simpa [hγ, Complex.real_smul] using this
  have hγc : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have huc : UniformContinuousOn (fun t => a (γ t)) (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (ha.comp hγc.continuousOn hγS)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc π Real.pi_pos
  have hev : ∀ᶠ N : ℕ in atTop, (∑ k ∈ Finset.range N,
      Complex.arg (g (γ (((k + 1 : ℕ) : ℝ) / N)) / g (γ ((k : ℝ) / N)))) = a q - a p := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1N : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      have h1 : 1 / δ < (N : ℝ) := hN0.trans_le (by exact_mod_cast (show N0 ≤ N by omega))
      rw [div_lt_iff₀ hδ] at h1
      linarith
    have hterm : ∀ k ∈ Finset.range N, Complex.arg (g (γ (((k + 1 : ℕ) : ℝ) / N)) / g (γ ((k : ℝ) / N)))
        = a (γ (((k + 1 : ℕ) : ℝ) / N)) - a (γ ((k : ℝ) / N)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk1 : (((k + 1 : ℕ) : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast (show k + 1 ≤ N by omega))⟩
      have hk0 : ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast hk.le)⟩
      set u := γ (((k + 1 : ℕ) : ℝ) / N) with hu
      set v := γ ((k : ℝ) / N) with hv
      have huS : u ∈ S := hγS _ hk1
      have hvS : v ∈ S := hγS _ hk0
      have hsmall : |a u - a v| < π := by
        have := h _ hk1 _ hk0 (by
          rw [Real.dist_eq, show (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N = 1 / N by push_cast; ring,
            abs_of_pos (by positivity)]
          exact h1N)
        rwa [Real.dist_eq] at this
      obtain ⟨hu0, hue⟩ := hg u huS
      obtain ⟨hv0, hve⟩ := hg v hvS
      have hun : (0 : ℝ) < ‖g u‖ := norm_pos_iff.2 hu0
      have hvn : (0 : ℝ) < ‖g v‖ := norm_pos_iff.2 hv0
      have hquot : g u / g v = ((‖g u‖ / ‖g v‖ : ℝ) : ℂ) * cis (a u - a v) := by
        have h1 : cis (a u - a v) = cis (a u) / cis (a v) := by
          unfold cis
          rw [← Complex.exp_sub]
          push_cast
          ring_nf
        conv_lhs => rw [hue, hve]
        rw [h1, Complex.ofReal_div]
        exact mul_div_mul_comm _ _ _ _
      rw [hquot, Complex.arg_real_mul _ (div_pos hun hvn)]
      have hIoc : a u - a v ∈ Ioc (-π) π := ⟨(abs_lt.1 hsmall).1, (abs_lt.1 hsmall).2.le⟩
      unfold cis
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨hIoc.1, by linarith [hIoc.2]⟩
    rw [Finset.sum_congr rfl hterm]
    have htel := Finset.sum_range_sub (fun k : ℕ => a (γ ((k : ℝ) / N))) N
    rw [htel]
    have h1 : ((N : ℝ) / N) = 1 := div_self hNpos.ne'
    have h2 : γ 1 = q := by simp [hγ]
    have h3 : γ 0 = p := by simp [hγ]
    rw [h1, Nat.cast_zero, zero_div, h2, h3]
  exact (tendsto_const_nhds.congr' (hev.mono fun N hN => hN.symm)).limUnder_eq

theorem measurable_turnAlong {α : Type*} [MeasurableSpace α] {G : α × ℂ → ℂ} (hG : Measurable G) {P Q : α → ℂ}
    (hP : Measurable P) (hQ : Measurable Q) : Measurable fun x => turnAlong (fun w => G (x, w)) (P x) (Q x) := by
  refine StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun N => ?_)
  refine Measurable.stronglyMeasurable (Finset.measurable_sum _ fun k _ => ?_)
  refine Complex.measurable_arg.comp (Measurable.div ?_ ?_)
  · exact hG.comp (measurable_id.prodMk (hP.add (measurable_const.mul (hQ.sub hP))))
  · exact hG.comp (measurable_id.prodMk (hP.add (measurable_const.mul (hQ.sub hP))))

/-- The limit of a function at a boundary point, when there is one, is detected on a dense sequence. -/
theorem exists_limit_iff {S : Set ℂ} (hS : IsOpen S) {a : ℂ → ℝ} (ha : ContinuousOn a S) {p : ℂ}
    (hp : p ∈ closure S) :
    (∃ L, Tendsto a (𝓝[S] p) (𝓝 L)) ↔
      ∀ k : ℕ, ∃ m : ℕ, ∀ i j : ℕ, denseSeq ℂ i ∈ S → denseSeq ℂ j ∈ S → ‖denseSeq ℂ i - p‖ < 1 / (m + 1) →
        ‖denseSeq ℂ j - p‖ < 1 / (m + 1) → |a (denseSeq ℂ j) - a (denseSeq ℂ i)| ≤ 1 / (k + 1) := by
  have hne : (𝓝[S] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  constructor
  · rintro ⟨L, hL⟩ k
    have hk : (0 : ℝ) < 1 / (k + 1) / 2 := by positivity
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hL _ hk
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun i j hi hj hip hjp => ?_⟩
    have h1 := h hi (by rw [dist_eq_norm]; exact hip.trans hm)
    have h2 := h hj (by rw [dist_eq_norm]; exact hjp.trans hm)
    rw [Real.dist_eq] at h1 h2
    have h3 := abs_sub_le (a (denseSeq ℂ j)) L (a (denseSeq ℂ i))
    rw [abs_sub_comm L] at h3
    linarith
  · intro h
    have hc : Cauchy (map a (𝓝[S] p)) := by
      refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h k
      set U : Set ℂ := S ∩ ball p (1 / (m + 1)) with hU
      have hUo : IsOpen U := hS.inter isOpen_ball
      refine ⟨a '' U, ?_, ?_⟩
      · refine image_mem_map ?_
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (by positivity)))
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have happ : ∀ z ∈ U, ∀ η > 0, ∃ i, denseSeq ℂ i ∈ U ∧ |a (denseSeq ℂ i) - a z| < η := by
        intro z hz η hη
        have hcz : ContinuousAt a z := ha.continuousAt (hS.mem_nhds hz.1)
        have h1 : U ∩ a ⁻¹' ball (a z) η ∈ 𝓝 z :=
          inter_mem (hUo.mem_nhds hz) (hcz.preimage_mem_nhds (ball_mem_nhds _ hη))
        obtain ⟨V, hVs, hVo, hzV⟩ := _root_.mem_nhds_iff.1 h1
        obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_mem_open hVo ⟨z, hzV⟩
        refine ⟨i, (hVs hi).1, ?_⟩
        have := (hVs hi).2
        rwa [mem_preimage, mem_ball, Real.dist_eq] at this
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (le_of_forall_pos_le_add fun η hη => ?_) hk
      obtain ⟨i, hiU, hi⟩ := happ x hx (η / 2) (half_pos hη)
      obtain ⟨j, hjU, hj⟩ := happ y hy (η / 2) (half_pos hη)
      have hd : ∀ z ∈ U, ‖z - p‖ < 1 / (m + 1) := fun z hz => by
        rw [← dist_eq_norm]
        exact hz.2
      have h1 := hm j i hjU.1 hiU.1 (hd _ hjU) (hd _ hiU)
      have h2 := abs_sub_le (a x) (a (denseSeq ℂ i)) (a y)
      have h3 := abs_sub_le (a (denseSeq ℂ i)) (a (denseSeq ℂ j)) (a y)
      rw [abs_sub_comm (a x) (a (denseSeq ℂ i))] at h2
      linarith
    obtain ⟨L, hL⟩ := CompleteSpace.complete hc
    exact ⟨L, hL⟩

/-- The stub map of a marked cut: a measurable function of the pair (cut, point), continuous and without zeros on the
strip. -/
theorem stubMap_read : ∃ G : AnnularCut × ℂ → ℂ, Measurable G ∧ ∀ J : AnnularCut, J.marked →
    (∀ w ∈ J.openStrip, stubMap J w = G (J, w)) ∧ ContinuousOn (stubMap J) J.openStrip ∧
      (∀ w ∈ J.openStrip, stubMap J w ≠ 0) ∧
      Tendsto (stubMap J) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 (cis ((refRay J).w J.time))) := by
  obtain ⟨Λ, hΛ, hΛe⟩ := IGBlueprint.CutPoint.logPoint_measurable
  obtain ⟨Θ, hΘ, hΘe⟩ := IGBlueprint.CutPoint.exists_exterior_code
  refine ⟨fun x => Θ (x.1, Λ x), hΘ.comp (measurable_fst.prodMk hΛ), fun J hJ => ?_⟩
  have hex : ∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time ∧ ReadsTip J e := by
    obtain ⟨e, h1, h2, h3⟩ := hJ.2.2.2.2.2.2.2.1
    exact ⟨e, h1, h2, h3⟩
  have href : (refRay J).generated ∧ J.stub = (refRay J).prefixTo J.time ∧ ReadsTip J (refRay J) :=
    Classical.epsilon_spec hex
  obtain ⟨hgen, hstub, htip⟩ := href
  set e := refRay J with he
  obtain ⟨hpole, htr, hbij, hdiff, f, hf, hfu⟩ := IGBlueprint.CutPoint.exterior_disk J e hgen hstub
  set F := e.inv J.time with hF
  set g : ℂ → ℂ := localCoord (invert ∘ F) with hg
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgi
  have hmemD : ∀ u ∈ ball (0 : ℂ) 1, pt u ∈ disc := fun u hu =>
    IGBlueprint.CutPoint.disc_eq_ball ▸ mem_image_of_mem pt hu
  have h0K : (0 : ℂ) ∈ e.trace J.time := mem_insert _ _
  have hfin : ∀ q ∈ unboundedComp (e.trace J.time), q ≠ pt 0 := by
    intro q hq h
    exact (connectedComponentIn_subset _ _ hq) (h ▸ mem_image_of_mem pt h0K)
  have hgv : ∀ u : ℂ, g u = (value (F (pt u)))⁻¹ := fun u => IGBlueprint.CutPoint.value_invert _
  have hinj : InjOn g (ball (0 : ℂ) 1) := by
    intro u hu v hv h
    rw [hgv, hgv, inv_inj] at h
    have hq : ∀ q r : Sph, q ≠ pt 0 → r ≠ pt 0 → value q = value r → q = r := by
      intro q r hq hr hqr
      induction q using OnePoint.rec with
      | infty =>
        induction r using OnePoint.rec with
        | infty => rfl
        | coe z =>
          have hz : z = 0 := hqr.symm
          exact (hr (by rw [hz]; rfl)).elim
      | coe z =>
        induction r using OnePoint.rec with
        | infty =>
          have hz : z = 0 := hqr
          exact (hq (by rw [hz]; rfl)).elim
        | coe z' =>
          have hz : z = z' := hqr
          rw [hz]
    have h1 := hq _ _ (hfin _ (hbij.mapsTo (hmemD u hu))) (hfin _ (hbij.mapsTo (hmemD v hv))) h
    exact OnePoint.coe_injective (hbij.injOn (hmemD u hu) (hmemD v hv) h1)
  have hgic : ContinuousOn gi (g '' ball 0 1) :=
    (IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn isOpen_ball hdiff hinj).continuousOn
  -- a point of the strip
  have key : ∀ w ∈ J.openStrip, ∃ u ∈ ball (0 : ℂ) 1, J.logPoint w = pt (value (J.logPoint w)) ∧
      F (pt u) = J.logPoint w ∧ stubMap J w = u ∧ g u = (value (J.logPoint w))⁻¹ := by
    intro w hw
    have hring : Complex.exp (w - (J.modulus : ℂ)) ∈ AnnularCut.ring J.modulus := by
      have hn : ‖Complex.exp (w - (J.modulus : ℂ))‖ = Real.exp (w.re - J.modulus) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      refine ⟨?_, ?_⟩
      · rw [hn]
        exact Real.exp_lt_exp.2 (by linarith [hw.1])
      · rw [hn]
        exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
    have hreg : J.logPoint w ∈ J.region := by
      have hm := hJ.2.2.2.2.1
      exact hm.1.2.2.1.mapsTo (mem_image_of_mem pt hring)
    have hy : J.logPoint w ∈ unboundedComp (e.trace J.time) := by
      have h1 : J.logPoint w ∈ connectedComponentIn J.stub.traceᶜ pole := by
        have h2 := hreg.2
        unfold AnnularCut.fill at h2
        rwa [mem_compl_iff, not_not] at h2
      rwa [htr] at h1
    have hypole : J.logPoint w ≠ pole := by
      intro h
      have h1 : J.logPoint w ∈ J.outer.region := hreg.1
      have hg1 := hJ.1.1
      exact (connectedComponentIn_subset _ _ h1) (h ▸ Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hg1⟩)
    have hyv : J.logPoint w = pt (value (J.logPoint w)) := by
      have : ∀ q : Sph, q ≠ pole → q = pt (value q) := by
        intro q hq
        induction q using OnePoint.rec with
        | infty => exact (hq rfl).elim
        | coe z => rfl
      exact this _ hypole
    have hj : (e.j J.time (J.logPoint w)) ∈ disc ∧ F (e.j J.time (J.logPoint w)) = J.logPoint w :=
      Classical.epsilon_spec (p := fun x => x ∈ disc ∧ F x = J.logPoint w) (hbij.surjOn hy)
    obtain ⟨hj1, hj2⟩ := hj
    have hj3 := hj1
    rw [IGBlueprint.CutPoint.disc_eq_ball] at hj3
    obtain ⟨u, hu, hue⟩ := hj3
    have hFu : F (pt u) = J.logPoint w := by rw [hue]; exact hj2
    have hsm : stubMap J w = u := by
      show value (e.j J.time (J.logPoint w)) = u
      rw [← hue]
      rfl
    refine ⟨u, hu, hyv, hFu, hsm, ?_⟩
    rw [hgv, hFu]
  have hval : ∀ w ∈ J.openStrip, stubMap J w = Θ (J, Λ (J, w)) := by
    intro w hw
    obtain ⟨u, hu, hyv, hFu, hsm, -⟩ := key w hw
    rw [hsm, ← hΛe J hJ w hw]
    symm
    refine hΘe J f u _ hpole hf (mem_ball_zero_iff.1 hu) ?_
    rw [hfu u (mem_ball_zero_iff.1 hu), hFu, ← hyv]
  refine ⟨hval, ?_, ?_, htip⟩
  · have hlogc : ContinuousOn J.logPoint J.openStrip := by
      have hm : ContinuousOn J.map (pt '' AnnularCut.ring J.modulus) := hJ.2.2.2.2.1.1.2.2.2.1
      have h1 : Continuous fun w : ℂ => pt (Complex.exp (w - (J.modulus : ℂ))) :=
        IGBlueprint.Lib.N79_1Cross.continuous_pt.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
      refine hm.comp h1.continuousOn fun w hw => mem_image_of_mem pt ?_
      have hn : ‖Complex.exp (w - (J.modulus : ℂ))‖ = Real.exp (w.re - J.modulus) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      refine ⟨?_, ?_⟩
      · rw [hn]
        exact Real.exp_lt_exp.2 (by linarith [hw.1])
      · rw [hn]
        exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
    have hvc : ContinuousOn (fun w => value (J.logPoint w)) J.openStrip := by
      intro w hw
      obtain ⟨u, -, hyv, -⟩ := key w hw
      have h1 : ContinuousAt value (J.logPoint w) := by
        rw [hyv]
        exact (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) _ from continuousAt_id))
      exact h1.comp_continuousWithinAt (hlogc w hw)
    have hne : ∀ w ∈ J.openStrip, value (J.logPoint w) ≠ 0 := by
      intro w hw h
      obtain ⟨u, hu, hyv, hFu, -, -⟩ := key w hw
      have h1 : J.logPoint w ≠ pt 0 := hfin _ (hFu ▸ hbij.mapsTo (hmemD u hu))
      exact h1 (hyv.trans (by rw [h]))
    have hcomp : ContinuousOn (fun w => gi (value (J.logPoint w))⁻¹) J.openStrip := by
      refine hgic.comp (hvc.inv₀ hne) fun w hw => ?_
      obtain ⟨u, hu, -, -, -, hgu⟩ := key w hw
      exact ⟨u, hu, hgu⟩
    refine hcomp.congr fun w hw => ?_
    obtain ⟨u, hu, -, -, hsm, hgu⟩ := key w hw
    show stubMap J w = gi (value (J.logPoint w))⁻¹
    rw [hsm, ← hgu]
    exact (hinj.leftInvOn_invFunOn hu).symm
  · intro w hw h
    obtain ⟨u, hu, hyv, hFu, hsm, hgu⟩ := key w hw
    have hu0 : u = 0 := hsm.symm.trans h
    have h1 : F (pt u) = pole := by
      rw [hu0]
      have hrec : reciprocalDisk (e.trace J.time) J.time F := ((hgen J.time).2.2.2 J.time le_rfl).2.1.1
      exact hrec.2.1
    have h2 : J.logPoint w = pole := hFu.symm.trans h1
    rw [h2] at hyv
    exact OnePoint.infty_ne_coe _ hyv

/-- The reference word of a marked cut is a measurable function of the cut. -/
theorem word_measurable (p : PairParameters) : ∃ W : AnnularCut → CircleWord, Measurable W ∧
    ∀ J : AnnularCut, J.marked → refWord p J = W J := by
  obtain ⟨G, hG, hGe⟩ := stubMap_read
  have h1 : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  have hmod : Measurable fun J : AnnularCut => J.modulus := h1.snd.snd.snd.fst
  have hdrv : Measurable fun J : AnnularCut => J.driver := h1.snd.snd.snd.snd.fst
  have hfrc : Measurable fun J : AnnularCut => J.force := h1.snd.snd.snd.snd.snd
  set c : AnnularCut → ℝ := fun J => min J.modulus 1 with hc
  have hcm : Measurable c := hmod.min measurable_const
  set tipSeq : ℕ → AnnularCut → ℂ := fun n J => ((c J / (n + 2) : ℝ) : ℂ) + (J.driver : ℂ) * Complex.I with htip
  set frcSeq : ℕ → AnnularCut → ℂ := fun n J => ((c J / (n + 2) : ℝ) : ℂ) + (J.force : ℂ) * Complex.I with hfrcq
  have hseq : ∀ (n : ℕ) (y : AnnularCut → ℝ), Measurable y →
      Measurable fun J : AnnularCut => ((c J / (n + 2) : ℝ) : ℂ) + (y J : ℂ) * Complex.I := fun n y hy =>
    (Complex.measurable_ofReal.comp (hcm.div_const _)).add ((Complex.measurable_ofReal.comp hy).mul_const _)
  have htm : ∀ n, Measurable (tipSeq n) := fun n => hseq n _ hdrv
  have hfm : ∀ n, Measurable (frcSeq n) := fun n => hseq n _ hfrc
  -- the tip
  set T : AnnularCut → ℂ := fun J => limUnder atTop fun n => G (J, tipSeq n J) with hT
  have hTm : Measurable T := StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun n =>
    (hG.comp (measurable_id.prodMk (htm n))).stronglyMeasurable)
  set W1 : AnnularCut → ℝ := fun J => if Complex.arg (T J) < π then Complex.arg (T J) else -π with hW1
  have hargT : Measurable fun J => Complex.arg (T J) := Complex.measurable_arg.comp hTm
  have hW1m : Measurable W1 := Measurable.ite (measurableSet_lt hargT measurable_const) hargT measurable_const
  -- the force point
  set D : AnnularCut → ℂ → ℂ → ℝ := fun J a b => turnAlong (fun w => G (J, w)) a b with hDdef
  set C : AnnularCut → Prop := fun J => ∀ k : ℕ, ∃ m : ℕ, ∀ i j : ℕ, denseSeq ℂ i ∈ J.openStrip →
    denseSeq ℂ j ∈ J.openStrip → ‖denseSeq ℂ i - (J.force : ℂ) * Complex.I‖ < 1 / (m + 1) →
    ‖denseSeq ℂ j - (J.force : ℂ) * Complex.I‖ < 1 / (m + 1) →
    |D J (denseSeq ℂ i) (denseSeq ℂ j)| ≤ 1 / (k + 1) with hC
  have hCm : MeasurableSet {J | C J} := by
    have hmem : ∀ i : ℕ, MeasurableSet {J : AnnularCut | denseSeq ℂ i ∈ J.openStrip} := by
      intro i
      show MeasurableSet {J : AnnularCut | (denseSeq ℂ i).re ∈ Ioo 0 J.modulus}
      by_cases h : 0 < (denseSeq ℂ i).re
      · have : {J : AnnularCut | (denseSeq ℂ i).re ∈ Ioo 0 J.modulus} = {J | (denseSeq ℂ i).re < J.modulus} := by
          ext J
          exact ⟨fun hJ => hJ.2, fun hJ => ⟨h, hJ⟩⟩
        rw [this]
        exact measurableSet_lt measurable_const hmod
      · have : {J : AnnularCut | (denseSeq ℂ i).re ∈ Ioo 0 J.modulus} = ∅ := by
          ext J
          exact ⟨fun hJ => (h hJ.1).elim, fun hJ => hJ.elim⟩
        rw [this]
        exact MeasurableSet.empty
    have hnear : ∀ i m : ℕ, MeasurableSet {J : AnnularCut | ‖denseSeq ℂ i - (J.force : ℂ) * Complex.I‖ <
        1 / ((m : ℝ) + 1)} := fun i m => measurableSet_lt
      ((measurable_const.sub ((Complex.measurable_ofReal.comp hfrc).mul_const _)).norm) measurable_const
    have hsmall : ∀ i j k : ℕ, MeasurableSet {J : AnnularCut | |D J (denseSeq ℂ i) (denseSeq ℂ j)| ≤
        1 / ((k : ℝ) + 1)} := by
      intro i j k
      have hDm : Measurable fun J => D J (denseSeq ℂ i) (denseSeq ℂ j) :=
        measurable_turnAlong hG measurable_const measurable_const
      exact measurableSet_le (continuous_abs.measurable.comp hDm) measurable_const
    have : {J | C J} = ⋂ k : ℕ, ⋃ m : ℕ, ⋂ i : ℕ, ⋂ j : ℕ,
        ({J : AnnularCut | denseSeq ℂ i ∈ J.openStrip}ᶜ ∪ {J : AnnularCut | denseSeq ℂ j ∈ J.openStrip}ᶜ ∪
          {J : AnnularCut | ‖denseSeq ℂ i - (J.force : ℂ) * Complex.I‖ < 1 / ((m : ℝ) + 1)}ᶜ ∪
          {J : AnnularCut | ‖denseSeq ℂ j - (J.force : ℂ) * Complex.I‖ < 1 / ((m : ℝ) + 1)}ᶜ ∪
          {J : AnnularCut | |D J (denseSeq ℂ i) (denseSeq ℂ j)| ≤ 1 / ((k : ℝ) + 1)}) := by
      ext J
      simp only [hC, mem_setOf_eq, mem_iInter, mem_iUnion, mem_union, mem_compl_iff]
      refine forall_congr' fun k => exists_congr fun m => forall_congr' fun i => forall_congr' fun j => ?_
      tauto
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => ((((hmem i).compl.union (hmem j).compl).union (hnear i m).compl).union
        (hnear j m).compl).union (hsmall i j k)
  set c₀ : ℝ := Classical.epsilon (fun _ : ℝ => False) with hc₀
  set b : AnnularCut → ℝ := fun J => if C J then
    W1 J + limUnder atTop (fun n => D J (tipSeq n J) (tipSeq 0 J)) +
      limUnder atTop (fun n => D J (tipSeq 0 J) (frcSeq n J)) else c₀ with hb
  have hbm : Measurable b := by
    refine Measurable.ite hCm ((hW1m.add ?_).add ?_) measurable_const
    · exact StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun n =>
        (measurable_turnAlong hG (htm n) (htm 0)).stronglyMeasurable)
    · exact StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun n =>
        (measurable_turnAlong hG (htm 0) (hfm n)).stronglyMeasurable)
  refine ⟨fun J => CircleWord.reciprocal (W1 J) (b J) p.ρ,
    (IGBlueprint.Lib.N21_3.measurable_reciprocal p.ρ).comp (hW1m.prodMk hbm), fun J hJ => ?_⟩
  obtain ⟨hval, hcont, hne, htl⟩ := hGe J hJ
  have hs : 0 < J.modulus := hJ.2.2.2.1
  have hcpos : 0 < c J := lt_min hs one_pos
  have hSo : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  have hSc : Convex ℝ J.openStrip := (convex_Ioo 0 J.modulus).linear_preimage Complex.reLm
  have hmemseq : ∀ (n : ℕ) (y : ℝ), ((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ J.openStrip := by
    intro n y
    show (((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re ∈ Ioo 0 J.modulus
    have hre : (((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = c J / (n + 2) := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    rw [hre]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    have h2 : c J / (n + 2) < c J := div_lt_self hcpos (by linarith)
    exact h2.trans_le (min_le_left _ _)
  have hlim : ∀ y : ℝ, Tendsto (fun n : ℕ => ((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) atTop
      (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) := by
    intro y
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hmemseq n y⟩
    have h2 : Tendsto (fun n : ℕ => c J / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := c J)).div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h2).add_const ((y : ℂ) * Complex.I)
    rwa [Complex.ofReal_zero, zero_add] at h3
  have hTJ : T J = cis ((refRay J).w J.time) := by
    have h2 : Tendsto (fun n => G (J, tipSeq n J)) atTop (𝓝 (cis ((refRay J).w J.time))) :=
      (htl.comp (hlim J.driver)).congr fun n => hval _ (hmemseq n J.driver)
    exact h2.limUnder_eq
  have hW1J : W1 J = (refRay J).w J.time := by
    set θ : ℝ := Complex.arg (cis ((refRay J).U J.time)) with hθ
    have hθm : θ ∈ Ioc (-π) π := Complex.arg_mem_Ioc _
    have hw : (refRay J).w J.time = -θ := rfl
    have hTθ : T J = cis (-θ) := by rw [hTJ, hw]
    show (if Complex.arg (T J) < π then Complex.arg (T J) else -π) = (refRay J).w J.time
    rw [hw, hTθ]
    by_cases h : θ = π
    · have h2 : cis (-θ) = -1 := by
        rw [h]
        unfold cis
        rw [show (((-π : ℝ)) : ℂ) * Complex.I = -((π : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg,
          Complex.exp_pi_mul_I]
        norm_num
      rw [h2, Complex.arg_neg_one, if_neg (lt_irrefl π), h]
    · have h2 : Complex.arg (cis (-θ)) = -θ := by
        unfold cis
        rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
        refine ⟨?_, ?_⟩
        · have := lt_of_le_of_ne hθm.2 h
          linarith
        · have := hθm.1
          linarith [Real.pi_pos]
      rw [h2, if_pos]
      have := hθm.1
      linarith
  -- the continuous argument
  have hex : ∃ a : ℂ → ℝ, ContinuousOn a J.openStrip ∧ (∀ w ∈ J.openStrip, ArgOf (a w) (stubMap J w)) ∧
      Tendsto a (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 ((refRay J).w J.time)) :=
    exists_argument hcont hs hne _ _ htl
  have href : ContinuousOn (refArg J) J.openStrip ∧ (∀ w ∈ J.openStrip, ArgOf (refArg J w) (stubMap J w)) ∧
      Tendsto (refArg J) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 ((refRay J).w J.time)) :=
    Classical.epsilon_spec hex
  obtain ⟨hac, haa, hat⟩ := href
  set a := refArg J with ha
  have hturn : ∀ x ∈ J.openStrip, ∀ y ∈ J.openStrip, D J x y = a y - a x := by
    intro x hx y hy
    refine turnAlong_eq hSc hac (fun w hw => ?_) hx hy
    rw [← hval w hw]
    exact haa w hw
  have hpcl : (J.force : ℂ) * Complex.I ∈ closure J.openStrip :=
    mem_closure_of_tendsto ((hlim J.force).mono_right nhdsWithin_le_nhds) (Eventually.of_forall fun n => hmemseq n J.force)
  have hCiff : C J ↔ ∃ L, Tendsto a (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) (𝓝 L) := by
    rw [exists_limit_iff hSo hac hpcl]
    refine forall_congr' fun k => exists_congr fun m => forall_congr' fun i => forall_congr' fun j => ?_
    refine forall_congr' fun hi => forall_congr' fun hj => ?_
    rw [hturn _ hi _ hj]
  have hbJ : b J = refForce J := by
    by_cases hCJ : C J
    · obtain ⟨L, hL⟩ := hCiff.1 hCJ
      have hne' : (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpcl
      have hF : refForce J = L := hL.limUnder_eq
      have h0 : tipSeq 0 J ∈ J.openStrip := hmemseq 0 J.driver
      have h2 : Tendsto (fun n => D J (tipSeq n J) (tipSeq 0 J)) atTop
          (𝓝 (a (tipSeq 0 J) - (refRay J).w J.time)) :=
        (tendsto_const_nhds.sub (hat.comp (hlim J.driver))).congr fun n =>
          (hturn _ (hmemseq n J.driver) _ h0).symm
      have h3 : Tendsto (fun n => D J (tipSeq 0 J) (frcSeq n J)) atTop (𝓝 (L - a (tipSeq 0 J))) :=
        ((hL.comp (hlim J.force)).sub tendsto_const_nhds).congr fun n =>
          (hturn _ h0 _ (hmemseq n J.force)).symm
      show (if C J then _ else c₀) = refForce J
      rw [if_pos hCJ, h2.limUnder_eq, h3.limUnder_eq, hW1J, hF]
      ring
    · show (if C J then _ else c₀) = refForce J
      rw [if_neg hCJ]
      have hfalse : (fun x : ℝ => map a (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) ≤ 𝓝 x) = fun _ => False := by
        funext x
        exact propext ⟨fun h => hCJ (hCiff.2 ⟨x, h⟩), False.elim⟩
      show Classical.epsilon (fun _ : ℝ => False) =
        Classical.epsilon (fun x : ℝ => map a (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) ≤ 𝓝 x)
      rw [hfalse]
  show CircleWord.reciprocal ((refRay J).w J.time) (refForce J) p.ρ = CircleWord.reciprocal (W1 J) (b J) p.ρ
  rw [hW1J, hbJ]

theorem cutWordMeas (p : PairParameters) (hp : p.good) : CutWordMeas p := by
  intro I _ _ s _ τ _
  obtain ⟨W, hW, h⟩ := word_measurable p
  refine ⟨W, hW, Eventually.of_forall fun r J hJ _ => ⟨0, ?_⟩⟩
  obtain ⟨A, -, -, hm, -⟩ := hJ
  rw [h J hm]
  simp [shiftWord]

end IGBlueprint.CutRoute

end

end File_CutWord

end Part_P36_cutWordMeas

theorem IGBlueprint.Cut79.cutJ (p : PairParameters) (hp : p.good) : IGBlueprint.CutRoute.CutJ p := by
  have hGA : IGBlueprint.QMeas.GrowthAnalytic := IGBlueprint.Piece.growthAnalytic IGBlueprint.PieceRay.rayAnalytic
  exact IGBlueprint.CutRoute.cutJ_of_parts p (IGBlueprint.Cut79.cutStubMeas p hp) IGBlueprint.Cut79.capTimeMeas
    (IGBlueprint.Cut79.cutMarksMeas p hp hGA) (IGBlueprint.CutRoute.cutWordMeas p hp)

#print axioms IGBlueprint.Cut79.cutJ
