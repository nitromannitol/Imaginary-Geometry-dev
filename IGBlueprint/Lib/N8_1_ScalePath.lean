import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_ScaleAll

/-! A scaled stage has the dilated path and zipping charts. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont


theorem ScalePath {w v : Word} {a b : Stage} {d : ℝ≥0} (h : ScaledHit w v a b d) (hg : a.generated) :
    (b.life = ⊤ ↔ a.life = ⊤) ∧ b.life.toNNReal = d^2*a.life.toNNReal ∧
    b.path = a.path.map (dilation d) ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → Continuous a.W → a.W 0 = 0 →
      EqOn (b.zipChart (d^2*t) ∘ dilation d) (dilation d ∘ a.zipChart t) (closure half) := by
  have hd := h.pos.ne'
  have hc : ((d⁻¹)^2 : ℝ≥0) ≠ 0 := pow_ne_zero _ (inv_ne_zero hd)
  have hk : (√(((d⁻¹)^2 : ℝ≥0) : ℝ))⁻¹ = (d : ℝ) := by
    rw [NNReal.coe_pow, NNReal.coe_inv, Real.sqrt_sq (by positivity), inv_inv]
  have htc : ∀ t : ℝ≥0, t / (d⁻¹)^2 = d^2*t := by
    intro t; rw [div_eq_mul_inv, inv_pow, inv_inv, mul_comm]
  have hct : ∀ u : ℝ≥0, d^2 * ((d⁻¹)^2 * u) = u := by
    intro u; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd, one_pow, one_mul]
  have hlife : b.life = (N61_1.sdil ((d⁻¹)^2) a).life := by
    show b.life = a.life / (((d⁻¹)^2 : ℝ≥0) : ℝ≥0∞)
    rw [h.life, div_eq_mul_inv, ENNReal.coe_pow, ENNReal.coe_inv hd, ← ENNReal.inv_pow,
      inv_inv, mul_comm]
  have hη : b.η = (N61_1.sdil ((d⁻¹)^2) a).η := by
    funext u
    show b.η u = (((√(((d⁻¹)^2 : ℝ≥0) : ℝ))⁻¹ : ℝ) : ℂ) * a.η ((d⁻¹)^2 * u)
    rw [hk]
    have := h.eta ((d⁻¹)^2 * u)
    rwa [hct] at this
  have hW : b.W = (N61_1.sdil ((d⁻¹)^2) a).W := by
    funext u
    show b.W u = (√(((d⁻¹)^2 : ℝ≥0) : ℝ))⁻¹ * a.W ((d⁻¹)^2 * u)
    rw [hk]
    have := h.driver ((d⁻¹)^2 * u)
    rwa [hct] at this
  have hd2 : (d : ℝ≥0∞)^2 ≠ 0 := pow_ne_zero _ (by simpa using hd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.life]
    constructor
    · intro ht
      by_contra hn
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hn ht
    · intro ht
      rw [ht, ENNReal.mul_top hd2]
  · rw [h.life, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
  · have e : b.fromTime = (N61_1.sdil ((d⁻¹)^2) a).fromTime := by
      funext u
      unfold Stage.fromTime Stage.endPoint
      rw [hη, hlife]
    have e2 : b.path = (N61_1.sdil ((d⁻¹)^2) a).path := by
      unfold Stage.path
      rw [e]
    rw [e2, N61_1.path_sdil hc hg, hk]
  · intro t ht hWc hW0
    have e : b.toDrive.realDriver = (N61_1.sdil ((d⁻¹)^2) a).toDrive.realDriver := by
      funext u
      show b.W u.toNNReal = (N61_1.sdil ((d⁻¹)^2) a).W u.toNNReal
      rw [hW]
    have ez : ∀ u, b.zipChart u = (N61_1.sdil ((d⁻¹)^2) a).zipChart u := by
      intro u
      unfold Stage.zipChart Stage.unzip
      rw [e]
    have key := N7_4.sdil_zipChart_comm hc hg hWc hW0 ht
    dsimp only at key
    rw [htc, hk, ← ez] at key
    exact key

end IGBlueprint.Lib.N8_1StageAlign
