import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4PosCutActual

/-!
# Node 27.4: the contacts of the visible segments come in the same order

Almost surely the two reference chords meet in the same order on both. Increasing clocks carry this
order to the contacts of the visible segments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE


theorem full_order {k : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hd : 0 < e.sign * g.height k) (E : Set HField) :
    ∀ᵐ h ∂refLaw k e g E,
      ¬ OrderBreak (refReceiver k e g h).path (refIncoming k e g h).path := by
  obtain ⟨h2, h3, -⟩ := refPair_ae_facts hk hd
  have h1 := Filter.Eventually.mono (refPair_ae_excursion hk hd e.opp) fun _ hx => hx.2
  unfold refLaw
  refine ae_restrict_of_ae ?_
  filter_upwards [h1, h2, h3] with h hx hL hR
  cases e with
  | left =>
    have hL' : (refIncoming k .left g h).path =
        graphPath k (refWordL k (Side.left.sign * g.height k)) h := hL
    have hR' : (refReceiver k .left g h).path =
        graphPath k (refWordR k (Side.left.sign * g.height k))
          (shift h (-(Side.left.sign * g.height k))) := hR
    rw [hL', hR']
    exact hx
  | right =>
    have hL' : (refReceiver k .right g h).path =
        graphPath k (refWordL k (Side.right.sign * g.height k)) h := hL
    have hR' : (refIncoming k .right g h).path =
        graphPath k (refWordR k (Side.right.sign * g.height k))
          (shift h (-(Side.right.sign * g.height k))) := hR
    rw [hL', hR']
    exact hx

theorem visible_order {a b : Passage} {A B : Curve} {σ τ : ℝ → ℝ} {f : ℂ → ℂ}
    (hA : A.Simple) (hB : B.Simple) (ho : ¬ OrderBreak A B)
    (hAi : MapsTo A.run (Ioo 0 1) half) (hBi : MapsTo B.run (Ioo 0 1) half)
    (hma : StrictMonoOn σ (Ico 0 1)) (hsa : MapsTo σ (Ico 0 1) (Ioo 0 1))
    (hmb : StrictMonoOn τ (Ico 0 1)) (hsb : MapsTo τ (Ico 0 1) (Ioo 0 1))
    (hfa : ∀ u ∈ Ioo (0 : ℝ) 1, f (a.pos u) = value (A.run (σ u)))
    (hfb : ∀ v ∈ Ioo (0 : ℝ) 1, f (b.pos v) = value (B.run (τ v)))
    {q r : ℝ × ℝ} (hq : q ∈ a.gateContacts b) (hr : r ∈ a.gateContacts b) :
    q.1 ≤ r.1 ↔ q.2 ≤ r.2 := by
  have key : ∀ p ∈ a.gateContacts b, p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧
      A.run (σ p.1) = B.run (τ p.2) := by
    rintro p ⟨⟨h1, h2, -, -⟩, ⟨h3, h4, -, -⟩, h5⟩
    have h6 : value (A.run (σ p.1)) = value (B.run (τ p.2)) :=
      (hfa p.1 ⟨h1, h2⟩).symm.trans ((congrArg f h5).trans (hfb p.2 ⟨h3, h4⟩))
    obtain ⟨z, -, hze⟩ := hAi (hsa ⟨h1.le, h2⟩)
    obtain ⟨w, -, hwe⟩ := hBi (hsb ⟨h3.le, h4⟩)
    rw [← hze, ← hwe] at h6
    have h7 : z = w := h6
    exact ⟨⟨h1.le, h2⟩, ⟨h3.le, h4⟩, hze.symm.trans ((congrArg pt h7).trans hwe)⟩
  obtain ⟨hq1, hq2, hqe⟩ := key q hq
  obtain ⟨hr1, hr2, hre⟩ := key r hr
  have h := order_of_not_orderBreak hA hB ho (σ q.1) (hsa hq1) (σ r.1) (hsa hr1)
    (τ q.2) (hsb hq2) (τ r.2) (hsb hr2) hqe hre
  exact ((hma.le_iff_le hq1 hr1).symm.trans h).trans (hmb.le_iff_le hq2 hr2)

end IGBlueprint.Lib.N27_4
