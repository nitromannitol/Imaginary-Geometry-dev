import IGBlueprint.Lib.N78_TrlFinAxt
import IGBlueprint.Lib.N78_TrlFinChe
import IGBlueprint.Lib.N78_TrlFinKer
import IGBlueprint.Lib.N78_TrlFinPrf
import IGBlueprint.Lib.N78_TrlFinRot
import IGBlueprint.Lib.N78_TrlFinCut
import IGBlueprint.Lib.N77_5RlvStb
import IGBlueprint.S43Landing
import IGBlueprint.Lib.N78_BgzMea

/-!
# Node 78.1: `base_measurable`, `trial_measurable`, `trial_factor`

In the words of the other group (`BaseMeasurable.lean`, `MovingLaw.lean`), without further hypotheses. The two facts of other nodes are
`halfRayConv` (node 43.2) and `geometryAe` (node 77.2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_TrlFin
open IGBlueprint.E3

theorem halfRayConv : HalfRayConv := fun k b z hk hb hz => by
  obtain ⟨h1, h2, -⟩ := n43_2 k 0 b z hk hb hz
  exact ⟨h1, h2.mono fun h hh => hh.1⟩

theorem geometryAe : GeometryAe := fun p P hp hP =>
  (IGBlueprint.Lib.N77_5Rlv.geometry_ae p hp P hP).mono fun _ h => ⟨h.1, h.2.1⟩

theorem rayGood : RayGood := RayW.rayGood_of lensMeas halfRayConv

theorem rayLands : RayLands := RayW.rayLands_of lensMeas halfRayConv

theorem auxMeas : AuxMeas := auxMeas_of lensMeas seedMeas chartEvalMeas rayGood

theorem baseMeas : BaseMeas := fun p P e κ s => by
  have := s.markov
  exact base_measurable_of_four (orderedMeas_of orderedAe) (chartsMeas_of lensMeas) auxMeas
    (landingMeas_of lensMeas seedMeas chartEvalMeas rayGood rayLands) N78_Gpz.gapMeas p P s.good s.resampling e κ s.law

theorem prefixMeas : PrefixMeas := prefixMeas_of geometryAe

theorem cutGoodMeas : CutGoodMeas := cutGoodMeas_of auxMeas prefixMeas (cutExistsMeas_of cutCoding auxMeas prefixMeas)

theorem cutMeas : CutMeas := cutMeas_of cutUnique cutCoding auxMeas prefixMeas baseMeas

theorem crossingMeas : CrossingMeas := crossingMeas_of cutUnique cutCoding auxMeas prefixMeas baseMeas

theorem auxTrialMeas : AuxTrialMeas := auxTrialMeas_of auxMeas baseMeas

end IGBlueprint.Lib.N78_TrlFin

namespace IGBlueprint.E3
open IGBlueprint.Lib.N78_TrlFin

/-- The trial is measurable. -/
theorem trial_measurable (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ) :
    AEMeasurable (S.trial δ u D) S.μ := by
  subst J
  have : IsProbabilityMeasure P := hP.1
  exact trial_measurable_of_kernel baseMeas auxMeas cutGoodMeas cutMeas crossingMeas auxTrialMeas p P P hp hP u hu rfl e S δ hδ hf D
    (kernel_of_source halfRayConv hp S)

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The event `Base` is measurable up to null sets. -/
theorem base_measurable (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (e : Exp) (κ : Kernel DirectedPair (Ray × Ray))
    [IsMarkovKernel κ] (hκ : ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (P ⊗ₘ κ) :=
  baseMeas p P e κ ⟨hp, hP, inferInstance, hκ⟩

/-- The trial without its field is a Borel function of the paths and the rays, up to a null set. -/
theorem trial_factor (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (hf : Measurable δ.field) (D : ℝ) :
    ∃ d : DirectedPair × (Ray × Ray) → OuterTrial, Measurable d ∧
      ∀ᵐ ω ∂ S.μ, withField 0 (S.trial δ u D ω) = d (S.X ω, S.Γ ω) := by
  subst J
  have : IsProbabilityMeasure P := hP.1
  exact trial_factor_of_kernel baseMeas auxMeas cutGoodMeas cutMeas crossingMeas auxTrialMeas p P hp hP u hu e S δ hm hf D
    (kernel_of_source halfRayConv hp S)

end IGBlueprint.E3
