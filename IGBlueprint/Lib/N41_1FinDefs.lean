import IGBlueprint.S41CollisionData
import IGBlueprint.S21Entrance

/-!
# Node 41.1: the steps

`Frozen` is the frozen statement. The five steps are statements about the whole-plane ray `p.rayLaw` alone (`StopStep`,
`HitStep`, `ShrinkStep`), about one generated ray (`WordStep`), and the restart clause of the entrance (`RestartStep`).
`frozen_of` assembles them; the range of `ρ` and the jump `r` of the logarithmic field are proved here. No open input of the
blueprint is used: node 34.2 only identifies the inward chain, which the frozen statement does not mention.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N41_1Fin
open IGBlueprint

/-- The frozen statement of node 41.1. -/
def Frozen : Prop := ∀ p : Seed, p.colliding →
    p.ρ ∈ Ico (crit p.q) (avoid p.q) ∧
    (∀ s n, RecordStop p.rayLaw PlaneRay.past (fun e => e.firstCollision s n)) ∧
    ExteriorRestart p (entrance p) ∧
    (∀ᵐ x ∂entrance p, ∀ s, x.1.lateCollisions p s) ∧
    ∀ z, p.logOffset (deck 1 z) = p.logOffset z - p.r

/-- Below the collision threshold both ends are hit after every integer. -/
def HitStep : Prop := ∀ p : Seed, p.good → p.ρ < avoid p.q →
  ∀ᵐ e ∂p.rayLaw, ∀ (s : Side) (n : ℕ), (e.collisionTimes s n).Nonempty

/-- The first collisions on one side after an integer are record stops. -/
def StopStep : Prop := ∀ p : Seed, p.good → p.ρ < avoid p.q →
  ∀ s n, RecordStop p.rayLaw PlaneRay.past (fun e => e.firstCollision s n)

/-- The closed target domains shrink to zero. -/
def ShrinkStep : Prop := ∀ p : Seed, p.good → p.ρ < avoid p.q →
  ∀ᵐ e ∂p.rayLaw, ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t ≥ T, closure (e.targetDomain t) ⊆ pt '' Metric.ball 0 ε

/-- One generated ray at one collision, when the closed target domain is a bounded set. -/
def WordStep : Prop := ∀ (e : PlaneRay) (p : Seed) (s : Side) (t : ℝ), p.good → e.generated →
  e.X t = s.select fullTurn 0 → pole ∉ closure (e.targetDomain t) → e.oneInterval p s t

/-- The entrance is an entrance: its ray has the ray law, and it restarts at every record stop (node 21.2). -/
def RestartStep : Prop := ∀ p : Seed, p.good →
  (entrance p).map Prod.fst = p.rayLaw ∧ ExteriorRestart p (entrance p)

theorem period_dual {q : ℝ} (hq : 0 < q) : period (dual q) = 2 * π * (Real.sqrt q / 2 - 2 / Real.sqrt q) := by
  have h : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h4 : Real.sqrt (16 / q) = 4 / Real.sqrt q := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold period dual chi QuantumZipper.chiC
  rw [h4]
  field_simp
  ring

theorem chi_dual {q : ℝ} (hq : 0 < q) : chi (dual q) = -chi q := by
  have h : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h4 : Real.sqrt (16 / q) = 4 / Real.sqrt q := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold dual chi QuantumZipper.chiC
  rw [h4]
  field_simp
  ring

theorem lam_dual {q : ℝ} (hq : 0 < q) : lam (dual q) = π * Real.sqrt q / 4 := by
  have h : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h4 : Real.sqrt (16 / q) = 4 / Real.sqrt q := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold dual lam InteractingSLE.sleLambda
  rw [h4]
  field_simp

theorem range_of {p : Seed} (h : p.colliding) : p.ρ ∈ Ico (crit p.q) (avoid p.q) := by
  obtain ⟨-, ⟨hq, -⟩, h1, h2⟩ := h
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  have hss : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.le
  have hpi := Real.pi_pos
  unfold Seed.P at h1
  rw [period_dual hq] at h1
  rw [lam_dual hq] at h2
  unfold Seed.r lam InteractingSLE.sleLambda at h1 h2
  have e1 : (p.ρ + 2) * (π / Real.sqrt p.q) = π * ((p.ρ + 2) / Real.sqrt p.q) := by ring
  rw [e1] at h1 h2
  have h1' : Real.sqrt p.q / 2 - 2 / Real.sqrt p.q ≤ (p.ρ + 2) / Real.sqrt p.q :=
    le_of_mul_le_mul_left (by linarith) hpi
  have h2' : (p.ρ + 2) / Real.sqrt p.q < Real.sqrt p.q / 2 := lt_of_mul_lt_mul_left (by linarith) hpi.le
  rw [div_lt_iff₀ hs] at h2'
  rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne'] at h1'
  constructor
  · unfold crit; linarith
  · unfold avoid; linarith

theorem logOffset_deck {p : Seed} (hq : 0 < p.q) (z : ℂ) : p.logOffset (deck 1 z) = p.logOffset z - p.r := by
  have h1 : (deck 1 z).im = z.im + fullTurn := by simp [deck]
  have h2 : (deck 1 z).re = z.re := by simp [deck]
  have h3 : p.a + chi (dual p.q) = p.r / fullTurn := by
    rw [chi_dual hq]; unfold Seed.a Seed.A Seed.σ; ring
  have h4 : p.r / fullTurn * fullTurn = p.r := div_mul_cancel₀ _ (by unfold fullTurn; positivity)
  unfold Seed.logOffset
  rw [h1, h2, h3]
  linear_combination -h4

/-- **The assembly.** -/
theorem frozen_of (hH : HitStep) (hS : StopStep) (hK : ShrinkStep) (hW : WordStep) (hR : RestartStep)
    (hc : ∀ p : Seed, p.good → ∀ᵐ e ∂p.rayLaw, e.generated ∧ Continuous e.X) : Frozen := by
  intro p hp
  have hg : p.good := hp.2.1
  have hr := range_of hp
  obtain ⟨hfst, hres⟩ := hR p hg
  refine ⟨hr, hS p hg hr.2, hres, ?_, logOffset_deck hg.1⟩
  have key : ∀ᵐ e ∂p.rayLaw, ∀ s, e.lateCollisions p s := by
    filter_upwards [hH p hg hr.2, hK p hg hr.2, hc p hg] with e h1 h2 h3 s
    have hleast : ∀ n, IsLeast (e.collisionTimes s n) (e.firstCollision s n) := fun n => by
      have hcl : IsClosed (e.collisionTimes s n) :=
        (isClosed_le continuous_const continuous_id).inter (isClosed_eq h3.2 continuous_const)
      have hbd : BddBelow (e.collisionTimes s n) := ⟨n, fun _ h => h.1⟩
      exact ⟨hcl.csInf_mem (h1 s n) hbd, fun t ht => csInf_le hbd ht⟩
    refine ⟨hleast, fun ε hε => ?_⟩
    obtain ⟨T, hT⟩ := h2 ε hε
    filter_upwards [eventually_ge_atTop ⌈T⌉₊] with n hn
    have hm := (hleast n).1
    have hTn : T ≤ e.firstCollision s n := (Nat.ceil_le.1 hn).trans hm.1
    refine ⟨hT _ hTn, hW e p s _ hg h3.1 hm.2 fun h => ?_⟩
    obtain ⟨z, -, hz⟩ := hT _ hTn h
    exact OnePoint.coe_ne_infty z hz
  rw [← hfst] at key
  exact ae_of_ae_map measurable_fst.aemeasurable key

end IGBlueprint.Lib.N41_1Fin
