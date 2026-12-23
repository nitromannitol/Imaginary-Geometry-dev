import IGBlueprint.Lib.N30_4FinOwMc
import IGBlueprint.Lib.N30_4FinOwH

/-!
# Node 30.4: `OwnMean` and `OwnReads`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (Rg bg_cases around_top)

/-- **Step `OwnMean` of 30.4.** -/
theorem ownMean {n : ℕ} (d : Survey n) : OwnMean d := by
  intro Ω _ P h γ hs i T hT k
  have : NeZero n := ⟨i.pos.ne'⟩
  have hr : ∀ᵐ x ∂P, Rg d.p (around d.b.U (d.z i)) (γ x i) := (N30_4FinCur.ae_rays' hs).mono fun x hx => hx i
  have hK : ∀ t, Known P (observed fun x => Ray.history (around d.b.U (d.z i)) (γ x i) t) {x | T x ≤ t} :=
    fun t => N30_4FinOwR.own_iff.1 (hT.2 t)
  show N30_4FinOwM.MeanAt P d.p d.b.U (d.z i) (d.θ i * d.p.σ) h (fun x => γ x i k)
    fun x => min (T x) (Ray.endTime (around d.b.U (d.z i)) (γ x i) k)
  obtain ⟨b, p, z, th⟩ := d
  obtain ⟨hp, -, -, hf⟩ := hs
  change p.good at hp
  change RayFamily b p P z th h γ at hf
  have := hf.2.1
  rcases bg_cases hf.1 with ⟨hU, U, m, hb, h1, h2, h3⟩ | ⟨-, rfl⟩
  · change b = .proper U m at hb
    subst hb
    exact N30_4FinOwM.proper_mean hp ⟨h1, h3, hU, h2⟩ hf.2.2.1.1 (hf.2.2.2.1 i) hr hK k
  · obtain ⟨e, I, S⟩ := N30_2FinB2.exists_smp hp hf.2.2.1.1 (hf.2.2.2.1 i)
    have h0 : around ⊤ (z i) = ⊤ := around_top rfl _
    change ∀ t, Known P (observed fun x => Ray.history (around ⊤ (z i)) (γ x i) t) _ at hK
    show N30_4FinOwM.MeanAt P p ⊤ (z i) (th i * p.σ) h (fun x => γ x i k) fun x => min (T x) (Ray.endTime (around ⊤ (z i)) (γ x i) k)
    rw [h0] at hK ⊢
    exact N30_4FinOwM.plane_mean S hK k

/-- **Step `OwnReads` of 30.4.** -/
theorem ownReads {n : ℕ} (d : Survey n) : OwnReads d := ownReads_of_mean (ownMean d)

end IGBlueprint.Lib.N30_4Fin
