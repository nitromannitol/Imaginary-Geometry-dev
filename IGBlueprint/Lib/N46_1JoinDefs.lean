import IGBlueprint.Lib.N46_1RunsOn
import IGBlueprint.Lib.N46_1Ground
import IGBlueprint.Lib.N29_1

/-! Words for the joining of the arms of node 46.1 with the rays from `0`. The ray `rho_k` is the
ray from `0` of angle `π/2 + kπ`; the walls of the field turned by `k` half turns are `rho_k` and
`rho_{k+1}`. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N46_1

open IGBlueprint MeasureTheory Set Filter Topology
open scoped Real Classical

/-- Sheet `n` of the ray from `0` of angle `φ`. -/
def rayLine (p : Seed) (h : PlaneField) (φ : ℝ) (n : ℤ) : Passage :=
  sheets p (π / 2) (originRay p φ h).sequence n

/-- The arm `a` runs forward along `S` from some time on. -/
def Runs (a : OffRay) (S : Passage) : Prop :=
  ∃ T : ℝ, ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧
    ∀ t ≥ T, σ t ∈ S.I ∧ a.u t = S.pos (σ t)

/-- The field rotated by `k` half turns. -/
def turned (p : Seed) (h : PlaneField) (k : ℤ) : PlaneField := shift h ((k : ℝ) * (π * p.σ))

/-- Adding `i` to the lift of a ray moves its sheets by `i`. -/
theorem sheets_addIndex (p : Seed) (θ : ℝ) (e : PlaneRay) (i n : ℤ) :
    (sheets p θ (e.addIndex i).sequence n).pos = (sheets p θ e.sequence (n + i)).pos ∧
      (sheets p θ (e.addIndex i).sequence n).I = (sheets p θ e.sequence (n + i)).I := by
  refine ⟨funext fun t => ?_, rfl⟩
  have h : Ray.logPath ⊤ (e.addIndex i).sequence t = deck i (Ray.logPath ⊤ e.sequence t) :=
    N29_1.tipLog_addIndex (e := Ray.atClock ⊤ e.sequence t) i t
  show deck n (Ray.logPath ⊤ (e.addIndex i).sequence t) = deck (n + i) (Ray.logPath ⊤ e.sequence t)
  rw [h, N29_1.deck_deck, add_comm]

/-- In the sector the weight avoids the boundary. -/
theorem sector_avoid_join {K : ℝ} {p : Seed} (hK : 8 ≤ K) (hp : p.sector K) :
    avoid p.q ≤ p.ρ := by
  have hK0 : 0 < K := by linarith
  have hq : p.q = 16 / K := by rw [hp.2.1]; rfl
  have hq0 : 0 < p.q := hp.2.2.1.1
  have hq2 : p.q ≤ 2 := by rw [hq, div_le_iff₀ hK0]; linarith
  obtain ⟨s, hs0, hps⟩ : ∃ s : ℝ, 0 < s ∧ p.q = s^2 :=
    ⟨Real.sqrt p.q, Real.sqrt_pos.2 hq0, (Real.sq_sqrt hq0.le).symm⟩
  have hlam : lam p.q = π / s := by
    unfold lam InteractingSLE.sleLambda
    rw [hps, Real.sqrt_sq hs0.le]
  have hper : period p.q = (4 - p.q) * lam p.q := by
    rw [hlam]
    unfold period chi QuantumZipper.chiC
    rw [hps, Real.sqrt_sq hs0.le]
    field_simp
    ring
  have hlam0 : 0 < lam p.q := by rw [hlam]; exact div_pos Real.pi_pos hs0
  have h := hp.2.2.2
  rw [hper] at h
  unfold Seed.r at h
  have h' : (4 - p.q) / 2 ≤ p.ρ + 2 := by
    refine le_of_mul_le_mul_right ?_ hlam0
    linarith
  unfold avoid
  linarith

end IGBlueprint.Lib.N46_1
