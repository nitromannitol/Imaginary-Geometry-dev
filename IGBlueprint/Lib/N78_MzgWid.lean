import IGBlueprint.Lib.N78_MvpFin
import IGBlueprint.Lib.N78_KmnOff

/-!
# Node 78.1, `LineStep`, 3: the boundary line alone

`line_wide`: the whole boundary line is a record with a density, and this density has the values of `WideSides` at the line, also along runs which touch the walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzg

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N78_Kmv (stageOf_path regular_of_facts)
open IGBlueprint.Lib.N78_Mvc (WideSides)

/-- `WideSides` depends only on the values off the set. -/
theorem wide_congr {q : ℝ} {T : Set ℂ} {g g' : ℂ → ℝ} {X : Curve} (h : EqOn g g' (H \ T)) (hs : WideSides q T g' X) :
    ∀ φ a, IsChart T φ a → ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ bar s t) →
      (N78_Mvc.WideFwd φ X s t → ∃ k : ℤ, HasVal q g φ a s t (-lam q - 2 * π * chi q * (k : ℝ))) ∧
      (N78_Mvc.WideBwd φ X s t → ∃ k : ℤ, HasVal q g φ a s t (lam q - 2 * π * chi q * (k : ℝ))) := by
  intro φ a hc s t hst hφ
  obtain ⟨h1, h2⟩ := hs.side φ a hc s t hst hφ
  have hin : ∀ u ∈ H, φ u ∈ H \ T := by
    obtain ⟨z₀, _, _, _, h3, _⟩ := hc
    exact fun u hu => connectedComponentIn_subset _ _ (h3 ▸ mem_image_of_mem φ hu)
  have key : ∀ {v : ℝ}, HasVal q g' φ a s t v → HasVal q g φ a s t v := fun hv x hx => (hv x hx).congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [h (hin u hu)])
  exact ⟨fun hr => (h1 hr).imp fun _ => key, fun hr => (h2 hr).imp fun _ => key⟩

/-- **The whole boundary line.** -/
theorem line_wide {q : ℝ} {w : Word} (hq : flowing q) (hl : w.legal) : ∃ g : Curve → ℂ → ℝ, Rec (w.field q) (graphPath q w) Curve.finiteTrace g ∧
    ∀ᵐ h ∂w.field q, (graphPath q w h).Simple ∧ ∀ φ a, IsChart (graphPath q w h).finiteTrace φ a → ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ bar s t) →
      (N78_Mvc.WideFwd φ (graphPath q w h) s t → ∃ k : ℤ, HasVal q (g (graphPath q w h)) φ a s t (-lam q - 2 * π * chi q * (k : ℝ))) ∧
      (N78_Mvc.WideBwd φ (graphPath q w h) s t → ∃ k : ℤ, HasVal q (g (graphPath q w h)) φ a s t (lam q - 2 * π * chi q * (k : ℝ))) := by
  have hw : w.ready := N5_2.ready_of_legal hl
  obtain ⟨g, R⟩ := N78_Mvk.stop_rec hq hw (C := ∅) isClosed_empty
  have e0 : (fun h => (graphPath q w h).through ∅) = graphPath q w := funext fun h => N78_Kmn.through_none _
  have hs := same_mean hq hw isClosed_empty R
  rw [e0] at R
  refine ⟨g, R, ?_⟩
  filter_upwards [hs, cvg_ae hq hw (C := ∅) isClosed_empty, ae_stage hq hw, N79_1PosSta.ae_graph hq hw] with h e c ⟨a, he, hF, hR, hlf⟩ hgr
  rw [N78_Kmn.through_none] at e c
  refine ⟨hgr.1, ?_⟩
  rw [← he] at e c ⊢
  exact wide_congr e (wideSides_det (env_of hF hR hw.1 hlf (stageOf_path (regular_of_facts hF hlf) hF) c))

end IGBlueprint.Lib.N78_Mzg
