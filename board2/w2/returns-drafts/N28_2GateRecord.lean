import IGBlueprint.S27Order
import IGBlueprint.Lib.N4_3

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A record window comparison of 27.4 uses one measurable reference
graph of the stopped curve on the exact two-cap, so every absolutely
continuous marked record experiment has that same graph. -/
theorem localReference_graph_common {Ω : Type*} [MeasurableSpace Ω]
    {k : ℝ} {w : Word} {P : Measure Ω}
    (hR : Recovers (localReference k w) Prod.snd Prod.fst)
    {A B : Ω → Curve × Fld (hCap 2)}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hLA : P.map A ≪ localReference k w) (hLB : P.map B ≪ localReference k w) :
    ∀ᵐ x ∂P, (A x).2 = (B x).2 → (A x).1 = (B x).1 := by
  obtain ⟨_,G,hG,hGraph⟩ := hR
  filter_upwards [ae_of_ae_map hA (hLA.ae_le hGraph),ae_of_ae_map hB (hLB.ae_le hGraph)] with x hx hy he
  calc (A x).1 = G (A x).2 := hx.symm
    _ = G (B x).2 := congrArg G he
    _ = (B x).1 := hy

/-- The positive conic return jump is in the ordered comparison range
and the outgoing one-force weight is exactly the original ρ. -/
theorem return_jump_calibration {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hc : p.ρ < avoid p.q) :
    0 < p.r ∧ p.r < p.q*lam p.q/2 ∧ p.r/lam p.q - 2 = p.ρ := by
  have hλ : 0 < lam p.q := N4_3.lam_pos hp.1
  have hr : p.r = (p.ρ+2)*lam p.q := rfl
  refine ⟨mul_pos (by linarith [hp.2]) hλ,?_,?_⟩
  · unfold avoid at hc
    rw [hr]
    have hh : p.ρ+2 < p.q/2 := by linarith
    have hp := mul_lt_mul_of_pos_right hh hλ
    nlinarith only [hp]
  · rw [hr,mul_div_cancel_right₀ _ hλ.ne']
    ring

/-- On an ordered gate carrying the actual return height, the side
record reference is precisely the one-force law at the conic weight. -/
theorem return_gate_sideGraph {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hc : p.ρ < avoid p.q) {g : GatePair} {e : Side}
    (hg : g.ordered p.q e) (hheight : e.sign*g.height p.q = p.r) :
    Recovers (localReference p.q (Word.one e.opp 0 p.ρ)) Prod.snd Prod.fst ∧
    ∃ (B : ℕ → Set HField) (R : ℕ → HField → RecordCap),
      (∀ i, MeasurableSet (B i) ∧
        let μ := g.steps.law.restrict (B i)
        let obs := fun h => ((R i h).segment (g.second p.q h),(R i h).field p.q g.β h)
        AEMeasurable obs μ ∧ μ.map obs ≪ localReference p.q (Word.one e.opp 0 p.ρ) ∧
        ∀ᵐ h ∂μ, (R i h).valid e (g.first p.q h) (g.second p.q h)) ∧
      ∀ᵐ h ∂g.steps.law, ∀ q ∈ (g.first p.q h).gateContacts (g.second p.q h),
        ∃ i, h ∈ B i ∧ (R i h).covers (g.first p.q h) (g.second p.q h) q.1 q.2 := by
  have hG := (n27_4 p.q e g ⟨hp.1,hk⟩ hg).1
  unfold GatePair.sideGraph at hG
  simpa only [hheight,(return_jump_calibration hp hk hc).2.2] using hG

end IGBlueprint.Lib.N28_2
