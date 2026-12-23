import IGBlueprint.Lib.N79_1PosFrmRead
import IGBlueprint.Lib.N79_1PosFrmCst
import IGBlueprint.Lib.N79_1PosFrmPair

/-!
# `RemainderStep` of 79.1

`remainderStep`: the field of the strip in the two bands is a pair of independent zero boundary fields plus an independent harmonic remainder of
bounded cost plus the mean. The only input is `DecayStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Pos IGBlueprint.Lib.N79_1Pos.Fld LQGMetric InteractingSLE.GFF
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N25_2 (fld_ext measurable_restrictField isZeroBoundaryGFF_gffLaw isProbabilityMeasure_gffLaw)
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

theorem remainderStep : DecayStep → RemainderStep := by
  intro hdec m η hη
  choose D hD0 hD using fun j => decay hdec (m j) (w := 7 / 4 * η) (w' := 15 / 8 * η) (w'' := 2 * η) (by positivity) (by linarith) (by linarith)
  set Q : Bool → ℝ := fun j => 2 * D j * (|m j| + 7 / 4 * η) with hQ
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => by have := hD0 j; positivity
  refine ⟨4 * (Q false + Q true) + 1, by linarith [hQ0 false, hQ0 true], fun p I _ hI _ hR => ?_⟩
  have hs : 0 < I.modulus := hI.2.2.2.1
  have H := rd hI hη hR
  set M := I.physicalMean p with hM
  have hMl : LocallyIntegrableOn M (points I.window) := loc_mean hI
  have hP : IsProbabilityMeasure (I.gaussian p) := isProbabilityMeasure_gffLaw H.adm hMl
  set μ := I.gaussian p with hμ
  set A : Fld I.window → Fld I.window := fun T => T - regular I.window M with hA
  have hAg : IsZeroBoundaryGFF I.window A μ := isZeroBoundaryGFF_gffLaw H.adm hMl
  obtain ⟨G₀, hG₀, hG₀'⟩ := exists_markovMap H.le H.adm
  have d := hG₀' hAg
  set v : Fld I.window → Fld I.window := fun T => G₀ (A T) with hv
  have hvm : Measurable v := hG₀.comp hAg.measurable
  have hsub : Measurable fun T => A T - v T := measurable_distOn_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp hAg.measurable).sub ((measurable_distOn_apply φ).comp hvm)
  have hVO : ∀ j, bandWin I m η j ≤ bands I m η := fun j => (win_wide hη hs j).trans (wide_le j)
  have hpull : Measurable fun T : Fld I.window => distPullback H.bij (restrictDist H.W T) :=
    (measurable_distPullback H.bij).comp (measurable_restrictDist H.W)
  have hrem : Measurable (rem H A v) := hpull.comp hsub
  have hself : ∀ T : Fld (bands I m η), restrictDist (bands I m η) T = T := fun T => ContinuousLinearMap.ext fun φ =>
    congrArg T (DFunLike.coe_injective (coe_testIncl le_rfl φ))
  -- the harmonic version
  obtain ⟨S, G, -, hS, hGm, hrep, hGv⟩ := exists_measurable_harmonic_version (le_refl (bands I m η)) hrem (rep_rem H d)
  have hver : Version H A v μ G := by
    refine ⟨hGm, ?_⟩
    filter_upwards [mem_ae_iff.2 hS] with ω hω
    obtain ⟨g, hg⟩ := hrep ω hω
    refine ⟨g, hg.1, fun φ => ?_, hGv ω hω g hg⟩
    rw [← hg.2 φ, hself]
  have hband : ∀ j, band I m j (2 * η) ⊆ points (bands I m η) := fun j => by
    rw [← wide_coe]; exact wide_bands j
  have h78 : ∀ j, band I m j (7 / 4 * η) ⊆ points (bands I m η) := fun j => (band_mono hs (by linarith)).trans (hband j)
  have hcost : ∀ j, ∫⁻ ω, cost I m η j (fun z => G (ω, z)) ∂μ ≤ ENNReal.ofReal (Q j) := fun j =>
    cost_mean hs hη hGm (hD0 j) fun z hz => hD j H hs (by nlinarith [width hR, Real.pi_lt_four]) (hband j) hAg d hver z hz
  have hcm : ∀ j, Measurable fun ω => cost I m η j fun z => G (ω, z) := fun j => cost_meas hGm
  have hsmall : ∀ᵐ ω ∂μ, ∀ j, ∀ q : ℝ, cost I m η j (fun z => G (ω, z)) ≤ ENNReal.ofReal q →
      Small I m η j q (restrictField (bandWin I m η j) (rem H A v ω)) := by
    filter_upwards [hver.2] with ω ⟨g, hg, hp, hgG⟩ j q hq
    refine ⟨g, hg.mono (h78 j), ?_, ?_⟩
    · rwa [cost_congr fun z hz => (hgG z (h78 j hz)).symm]
    · exact N4_1.restrictField_of_rep (hVO j) (((harm_cont hg).mono (hVO j)).locallyIntegrableOn (bandWin I m η j).isOpen.measurableSet) hp
  have hread : ∀ T j, stripRead p I j (bandWin I m η j) T = restrictField (bandWin I m η j) (restrictField (wide I m η j) (zer H (v T))) +
      restrictField (bandWin I m η j) (rem H A v T) + regular (bandWin I m η j) (stripMean p I j) := fun T j => read_eq hI hη H j T (v T)
  have mW : ∀ j, Measurable (restrictField (U := bands I m η) (wide I m η j)) := fun j => measurable_restrictField (wide_le j)
  have mV : ∀ j, Measurable (restrictField (U := bands I m η) (bandWin I m η j)) := fun j => measurable_restrictField (hVO j)
  have mZ : ∀ j, Measurable fun T => restrictField (wide I m η j) (zer H (v T)) := fun j => (mW j).comp (hpull.comp hvm)
  have mR : ∀ j, Measurable fun T => restrictField (bandWin I m η j) (rem H A v T) := fun j => (mV j).comp hrem
  refine ⟨fun j => ?_, hP, fun j T => restrictField (wide I m η j) (zer H (v T)), fun j T => restrictField (bandWin I m η j) (rem H A v T),
    mZ, mR, ?_, ?_, ?_, ?_, Eventually.of_forall hread⟩
  · -- the reading is measurable
    have e : stripRead p I j (bandWin I m η j) = fun T => restrictField (bandWin I m η j) (restrictField (wide I m η j) (zer H (v T))) +
      restrictField (bandWin I m η j) (rem H A v T) + regular (bandWin I m η j) (stripMean p I j) := funext fun T => hread T j
    rw [e]
    have h1 := (measurable_restrictField (win_wide (m := m) hη hs j)).comp (mZ j)
    exact measurable_distOn_iff.2 fun φ =>
      (((measurable_distOn_apply φ).comp h1).add ((measurable_distOn_apply φ).comp (mR j))).add_const _
  · -- the law of the two fields
    have hadm : ZBAdmissible (bands I m η) := zbAdmissible_of_isBounded (by
      rw [bands_coe, wide_coe, wide_coe]; exact band_bounded.union band_bounded)
    exact pair_law hadm (bands_coe I m η) (bands_disj hs hη hR) (isZeroBoundaryGFF_distPullback H.bij d.isZeroBoundaryGFF)
  · -- independence
    exact d.indepFun.comp (((mW false).comp hpull).prodMk ((mW true).comp hpull)) (((mV false).comp hpull).prodMk ((mV true).comp hpull))
  · -- the cost is bounded with probability 1/2
    refine (measure_mono_ae ?_).trans (large_le hcm hQ0 hcost)
    filter_upwards [hsmall] with ω hω hbad
    by_contra hno
    exact hbad fun j => hω j _ (le_of_lt (not_le.1 fun hle => hno ⟨j, hle⟩))
  · -- the cost is finite
    have hfin : ∀ j, ∀ᵐ ω ∂μ, cost I m η j (fun z => G (ω, z)) < ⊤ := fun j =>
      ae_lt_top (hcm j) ((hcost j).trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [hsmall, ae_all_iff.2 hfin] with ω hω hf j
    exact ⟨_, hω j _ (ENNReal.ofReal_toReal (hf j).ne).ge⟩

end IGBlueprint.Lib.N79_1Pos.Frm
