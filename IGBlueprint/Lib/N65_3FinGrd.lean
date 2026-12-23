import IGBlueprint.Lib.N65_3FinArr
import IGBlueprint.Lib.N65_3FinJoi
import IGBlueprint.Lib.N63_2FinGap

/-!
# Node 65.3: the arrival at the joint, from the boundary reading

The cell of the fusion lies on the side `e = (col d .right).opp` of the ray along the old bank. `Grounded d`: in one chart `f` of a half-plane the ray
along the old bank is the wall near the real point `y`, with the native turn, and the listed ray which follows the new part is the image of a path
`b` which makes a grounded record at `y`. Then the height gap is the native gap of two equal colours, which is zero (`recordGap_self`), by `SideStep`
of 63.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N63_2Fin (Shore wallTurn recordGap)

/-- **The native gap of a ray and a wall of its own colour is zero.** -/
theorem recordGap_self (k : ℝ) (e : Side) : recordGap k e e = 0 := by
  cases e <;> simp only [recordGap, Side.select, Side.θ, Side.sign, period] <;> simp <;> ring_nf <;> simp

/-- **The arrival at the joint, read in a chart of the cell.** -/
def Grounded (d : Fusion) : Prop := ∀ i, planeList i ∈ H → ∀ x ∈ Ioo (0 : ℝ) 1, (oldBanks d (col d .right)).run x = joint d →
  ∀ τ, (lray d (col d .right) i).localArc τ → Runs (lray d (col d .right) i) (coverOut d.u ∘ (oldBanks d (col d .right)).run) x τ →
    ∃ j, planeList j ∈ H ∧ ∃ β : ℝ, let C := lray d (col d .right) j; let e := (col d .right).opp; let k := dual d.K
      Comes C (coverOut d.u ∘ (newPart d .right).run) β ∧ C.localArc β ∧
      ∃ (f : SphereMap) (L : ℂ → ℂ → ℝ) (y r : ℝ) (ω : ℝ → ℝ) (b : Passage) (r₀ t : ℝ), PairLift (closure H) (localCoord f) L ∧
        Shore (lray d (col d .right) i) e f L y (wallTurn e e) r ω ∧ ω 0 = τ ∧
        b.directedRecord r₀ t y e ∧ b.groundedAt k r₀ t e 0 ∧ pt (C.pos β) = f (pt (b.pos t)) ∧
        ∀ᶠ v in 𝓝[<] t, ∃ p ∈ C.I, p < β ∧ (b.piece v t).map f = C.piece p β ∧
          b.offset + chi k * (b.arg v t + L (b.pos v) (b.pos t)) = C.offset + (col d .right).θ * chi k + chi k * C.arg p β

/-- **The arrival, read in a chart**, almost surely. -/
def GroundStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
  glue d → (∀ e, Fits d e) → (∀ e, coverOut u (spotOf d e) ∈ half) → Grounded d

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- **The arrival at the joint, from the reading.** -/
theorem arriveStep_of (hG : GroundStep) : ArriveStep := by
  intro K w u hK hw hu
  have hk := N47_2Fin.dual_flowing hK.1
  have hP : ∀ᵐ g ∂w.field K, ∀ j, ∀ s : Side, planeList j ∈ H → IsPath (lray (fusedAt K w g u) s j) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun s => ?_
    by_cases hj : planeList j ∈ H
    · have h1 := N43_2Fin.ae_fine_half (θ := s.θ) hk (N47_2Fin.outerSteps_valid K w) hj
      rw [← N56_9Fin.out_law] at h1
      exact (ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h1).mono fun g hg _ => N28_2Fin.Fine.isPath (p := .flow (dual K) 0 0) (θ := s.θ) (j := 0) hg
    · exact ae_of_all _ fun g h => absurd h hj
  filter_upwards [hG K w u hK hw hu, hP] with g h1 h2
  intro d h hF hin i hi x hx e1 τ hτ hR
  obtain ⟨j, hj, β, hC, hl, f, L, y, r, ω, b, r₀, t, a1, a2, a3, a4, a5, a6, a7⟩ := h1 h hF hin i hi x hx e1 τ hτ hR
  refine ⟨j, hj, β, (col d .right).opp, hC, ?_⟩
  have h3 := N63_2Fin.sideStep (dual d.K) hk (lray d (col d .right) i) (lray d (col d .right) j) b (col d .right).opp (col d .right).opp f L y r₀ t β r ω
    a1 a2 (h2 j _ hj) (by rw [opp_opp]; exact lray_offset d _ i) (by rw [opp_opp]; exact lray_offset d _ j) a4 a5 hl a6
    (by rw [opp_opp]; exact a7)
  rwa [recordGap_self, mul_zero, a3] at h3

end IGBlueprint.Lib.N65_3Fin
