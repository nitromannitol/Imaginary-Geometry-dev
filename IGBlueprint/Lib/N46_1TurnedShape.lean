import IGBlueprint.Lib.N46_1Cover
import IGBlueprint.Lib.N46_1Ground

/-! 46.1, the second step of the joining: the walls of every turned field are a sector. The representative of the
turned class differs from the turned field by a multiple of `r`, which moves both walls by one deck index, and the
shape of a sector does not change under such a move. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib

/-- **J2.** The walls of every field turned by a number of half turns are a sector. -/
theorem ae_turned_shape (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h40 : type_of% @IGBlueprint.n40_4) :
    ∀ᵐ x ∂wpField p.r, ∀ k : ℤ,
      sectorShape K p (sectorWalls p (shift x.rep ((k : ℝ) * (π * p.σ)))) := by
  have hg : p.good := hp.2.2.1
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  -- an origin ray depends only on the shifted field
  have horg : ∀ (θ θ' : ℝ) (h h' : PlaneField), shift h (θ * p.σ) = shift h' (θ' * p.σ) →
      originRay p θ h = originRay p θ' h' := fun θ θ' h h' e => by
    unfold originRay
    rw [e]
  have hrepShape : ∀ᵐ x ∂wpField p.r, ∀ k : ℤ,
      sectorShape K p (sectorWalls p (x.raise ((k : ℝ) * (π * p.σ))).rep) := by
    rw [ae_all_iff]
    exact fun k => (measurePreserving_raise hg _).quasiMeasurePreserving.ae (ae_sectorShape_rep K p hK hp h40)
  have hshift : ∀ (θ : ℝ), ∀ᵐ x ∂wpField p.r, ∀ k m : ℤ,
      originRay p (θ + k * π) (shift x.rep ((m : ℝ) * p.r)) = (originRay p (θ + k * π) x.rep).addIndex m := by
    intro θ
    rw [ae_all_iff]
    exact fun k => originRay_shift hg hq (θ + k * π)
  filter_upwards [hrepShape, hshift (π / 2), hshift (3 * π / 2)] with x hs hl hu k
  obtain ⟨j, hrep, -, -⟩ := raise_rep hg ((k : ℝ) * (π * p.σ)) x
  have key : ∀ θ : ℝ,
      (∀ m : ℤ, originRay p (θ + k * π) (shift x.rep ((m : ℝ) * p.r))
        = (originRay p (θ + k * π) x.rep).addIndex m) →
      originRay p θ (x.raise ((k : ℝ) * (π * p.σ))).rep
        = (originRay p θ (shift x.rep ((k : ℝ) * (π * p.σ)))).addIndex j := by
    intro θ hθ
    have e1 : originRay p θ (shift x.rep ((k : ℝ) * (π * p.σ))) = originRay p (θ + k * π) x.rep := by
      refine horg _ _ _ _ ?_
      rw [N25_2Pin.shift_shift]
      congr 1
      ring
    have e2 : originRay p θ (x.raise ((k : ℝ) * (π * p.σ))).rep
        = originRay p (θ + k * π) (shift x.rep ((j : ℝ) * p.r)) := by
      refine horg _ _ _ _ ?_
      rw [hrep, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
      congr 1
      ring
    rw [e1, e2]
    exact hθ j
  set D := sectorWalls p (shift x.rep ((k : ℝ) * (π * p.σ))) with hD
  have e : sectorWalls p (x.raise ((k : ℝ) * (π * p.σ))).rep = (Ray.addIndex D.1 j, Ray.addIndex D.2 j) := by
    rw [hD]
    unfold sectorWalls lowerWall upperWall
    rw [key _ (hl k), key _ (hu k), PlaneTurn.sequence_addIndex, PlaneTurn.sequence_addIndex]
  have h2 := sectorShape_addIndex hK (-j) (e ▸ hs k)
  have h0 : ∀ γ : Ray, Ray.addIndex (Ray.addIndex γ j) (-j) = γ := fun γ => by
    rw [N34_3.ray_addIndex_addIndex, add_neg_cancel]
    funext n
    simp [Ray.addIndex, PlaneRay.addIndex]
  dsimp only at h2
  rwa [h0, h0] at h2

end IGBlueprint.Lib.N46_1
