import IGBlueprint.Lib.N24_1SurvivorCond
import IGBlueprint.S24WindowData
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N22_1FiberUniqueRead
import Mathlib.Analysis.Complex.Schwarz
import IGBlueprint.Lib.N21_1PairCodeAtom
import Mathlib.Probability.Kernel.CompProdEqIff

/-! # 24.2: the standard run space and the restart interface -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

abbrev Run := RadialCode × DiskField

def pack (x : DiskPair) : Run := (encodeRadial x.1, x.2)
def unpack (x : Run) : DiskPair := (decodeRadial x.1, x.2)

def hist (s : ℝ≥0) (x : Run) : RadialCode := stopRadialCode s x.1

def fresh (a : CircleWord) (q b : ℝ) (s : ℝ≥0) (c : RadialCode) (x : Run) : DiskPair :=
  ((decodeRadial x.1).rest s, (decodeRadial c).rechart (a.strength q) (chi q) b s x.2)

def restartOK (a : CircleWord) (q b C : ℝ) (s : ℝ≥0) (P : Measure Run)
    [IsProbabilityMeasure P] : Prop :=
  ∀ᵐ c ∂P.map (hist s), ((decodeRadial c).atCut a s).legal ∧
    Measurable (fresh a q b s c) ∧
    DiskSurvival q b C ((decodeRadial c).atCut a s)
      ((condDistrib id (hist s) P c).map (fresh a q b s c))

def clean (q μ : ℝ) (a : CircleWord) (r : Radial) :=
  r.valid ∧ r.life = ⊤ ∧ r.W 0 = a.w ∧ ∃ B, r.solves q μ a B

def slow (W : Angle) (s t : ℝ≥0) :=
  (t : ℝ) < (1/128 : ℝ)^2/64 ∧
    ∀ u ≤ t, dist (cis (W (s+u))) (cis (W s)) ≤ (1/128 : ℝ)/4

theorem run_data {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) :
    Measurable pack ∧ Measurable unpack ∧ (∀ s, Measurable (hist s)) ∧
    (J.map pack).map unpack = J ∧
    ∀ᵐ x ∂J.map pack, clean q (b/Real.sqrt q) a (decodeRadial x.1) ∧
      encodeRadial (decodeRadial x.1) = x.1 := by
  have hpack : Measurable pack :=
    (measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd
  have hunpack : Measurable unpack :=
    (measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd
  have hhist : ∀ s, Measurable (hist s) := fun s =>
    (measurable_stopRadialCode s).comp measurable_fst
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
    exists_radialCode_experiment (μ := b / Real.sqrt q) hq ha.1 (N24_1.not_killed_of_legal ha)
  letI : IsProbabilityMeasure P := hP
  have hfst : J.map Prod.fst = P.map X := hJ.2.1.1.trans hL.symm
  have hXm : Measurable X := hX.2.1
  have hcont : ∀ᵐ x ∂J, Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := by
    have h1 : ∀ᵐ r ∂P.map X, r ∈ RadTransfer.Cont :=
      (ae_map_iff hXm.aemeasurable RadTransfer.measurableSet_cont).2 (ae_of_all _ hXc)
    rw [← hfst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hunp : (J.map pack).map unpack = J := by
    rw [Measure.map_map hunpack hpack]
    have h : unpack ∘ pack =ᵐ[J] id := by
      filter_upwards [hcont] with x hx
      exact Prod.ext (decodeRadial_encode hx) rfl
    rw [Measure.map_congr h, Measure.map_id]
  have hsolv : ∀ᵐ ω ∂P, (X ω).valid ∧ (X ω).W 0 = a.w := by
    have h := N24_1.ae_radial_solves_all (μ := b / Real.sqrt q) hq ha
    rw [← hL] at h
    filter_upwards [ae_of_ae_map hXm.aemeasurable h] with ω hω
    exact ⟨hω.1, hω.2.2.2.1⟩
  have hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by
    have h := N24_1.ae_life_eq_top_of_legal (μ := b / Real.sqrt q) hq ha
    rw [← hL] at h
    exact ae_of_ae_map hXm.aemeasurable h
  have hcode : ∀ᵐ c ∂P.map (encodeRadial ∘ X),
      clean q (b / Real.sqrt q) a (decodeRadial c) ∧
        encodeRadial (decodeRadial c) = c := by
    refine AeFactor.ae_map_of_ae (measurable_encodeRadial.comp hXm) ?_
    filter_upwards [hsolv, hlife, hX.2.2.2.2] with ω h1 h2 h3
    have he : decodeRadial (encodeRadial (X ω)) = X ω := decodeRadial_encode (hXc ω)
    refine ⟨?_, ?_⟩
    · show clean q (b / Real.sqrt q) a (decodeRadial (encodeRadial (X ω)))
      rw [he]
      exact ⟨h1.1, h2, h1.2, _, h3⟩
    · show encodeRadial (decodeRadial (encodeRadial (X ω))) = encodeRadial (X ω)
      rw [he]
  have hmarg : (J.map pack).map Prod.fst = P.map (encodeRadial ∘ X) := by
    rw [Measure.map_map measurable_fst hpack, ← Measure.map_map measurable_encodeRadial hXm,
      ← hfst, Measure.map_map measurable_encodeRadial measurable_fst]
    rfl
  rw [← hmarg] at hcode
  exact ⟨hpack, hunpack, hhist, hunp, ae_of_ae_map measurable_fst.aemeasurable hcode⟩

end IGBlueprint.Lib.N24_2
