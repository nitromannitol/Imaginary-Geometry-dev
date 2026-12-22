import IGBlueprint.Lib.N30_4FinOwPb
import IGBlueprint.Lib.N30_4FinOwR
import IGBlueprint.Lib.N30_4FinCutRep

/-!
# Node 30.4: `OwnGraph` from the plane law statement

`ownGraph_of`: the continuation at the record stops of the plane ray (`PlaneCont`) gives the step `OwnGraph` for every survey.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (Rg bg_cases around_top)

/-- **Step `OwnGraph` of 30.4 from the plane law statement.** -/
theorem ownGraph_of {n : ℕ} {d : Survey n} (hG : N30_4FinOwG.PlaneCont d.p) : OwnGraph d := by
  intro hC _ Ω _ P h γ hs i T hT
  have : NeZero n := ⟨i.pos.ne'⟩
  have hr : ∀ᵐ x ∂P, Rg d.p (around d.b.U (d.z i)) (γ x i) := (N30_4FinCur.ae_rays' hs).mono fun x hx => hx i
  have hK : ∀ t, Known P (observed fun x => Ray.history (around d.b.U (d.z i)) (γ x i) t) {x | T x ≤ t} :=
    fun t => N30_4FinOwR.own_iff.1 (hT.2 t)
  have hp : d.p.good := hs.1
  have hq : d.p.q < 4 := hs.2.1
  have key : ∀ k : ℕ, ∀ᵐ x ∂P, T x < Ray.endTime (around d.b.U (d.z i)) (γ x i) k →
      N30_4FinOwG.Cont d.p (γ x i k) (moveField (around d.b.U (d.z i)) (d.z i) (d.θ i * d.p.σ) (h x)) (T x) := by
    intro k
    obtain ⟨b, p, z, th⟩ := d
    obtain ⟨-, -, -, hf⟩ := hs
    change RayFamily b p P z th h γ at hf
    have := hf.2.1
    rcases bg_cases hf.1 with ⟨hU, U, m, hb, h1, h2, h3⟩ | ⟨-, rfl⟩
    · change b = .proper U m at hb
      subst hb
      exact N30_4FinOwP.proper_cont hp hq hC hG ⟨h1, h3, hU, h2⟩ (hf.2.2.2.1 i) hr hK k
    · obtain ⟨e, I, S⟩ := N30_2FinB2.exists_smp hp hf.2.2.1.1 (hf.2.2.2.1 i)
      have h0 : around ⊤ (z i) = ⊤ := around_top rfl _
      change ∀ t, Known P (observed fun x => Ray.history (around ⊤ (z i)) (γ x i) t) _ at hK
      show ∀ᵐ x ∂P, T x < Ray.endTime (around ⊤ (z i)) (γ x i) k →
        N30_4FinOwG.Cont p (γ x i k) (moveField (around ⊤ (z i)) (z i) (th i * p.σ) (h x)) (T x)
      rw [h0] at hK ⊢
      exact N30_4FinOwP.plane_cont hq hC hG S hK k
  filter_upwards [ae_all_iff.2 key, hr] with x h1 h2 hl
  obtain ⟨k, hk⟩ := hl
  have hlt := hk.trans_lt (N30_4FinCut.endTime_lt h2 k)
  exact N30_4FinOwP.mod_of hp (d.θ i) h2 (h x) hlt (h1 (k + 1) hlt)

end IGBlueprint.Lib.N30_4Fin
