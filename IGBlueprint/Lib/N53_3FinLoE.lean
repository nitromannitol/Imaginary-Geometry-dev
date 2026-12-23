import IGBlueprint.Lib.N53_3FinLoD

/-!
# Node 53.3: the vertex, almost surely

`data_ae`: at almost every visit the marked cut has the logarithmic picture of 53.2 (`Cell`, `Contacts`) and its walls coincide on no interval.
`locStep : LocStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_2Fin (Cell Contacts lo up)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList}

theorem deck_sub (n : ℤ) (S R : Set ℂ) (h : deck n '' S ⊆ deck n '' R) : S ⊆ R := by
  intro x hx
  obtain ⟨y, hy, e⟩ := h ⟨x, hx, rfl⟩
  exact N53_2Fin.deck_inj n e ▸ hy

/-- **The walls of all sections coincide on no interval.** -/
theorem thin_ae (hK : narrow K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
    Thin (wallLines p (sectorWalls p (shift x.rep (n * p.r)))).1.pos (wallLines p (sectorWalls p (shift x.rep (n * p.r)))).2.pos := by
  filter_upwards [N48_6Fin.realStep K p hK hp] with x h n
  obtain ⟨s1, s2⟩ := h.shf n
  rw [s1.pos, s2.pos]
  refine ⟨fun u v huv hs => h.str.na u v huv (deck_sub n _ _ ?_), fun u v huv hs => h.str.nc u v huv (deck_sub n _ _ ?_)⟩ <;>
  · rw [image_image, ← range_comp]; exact hs

/-- **The picture of the marked cut.** -/
theorem data_ae (E : Env K G p z) (i : ℕ) : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i,
    N53_1Fin.valid G (cutAt K G p z i h) ∧ (∃ T l r, Cell (cutAt K G p z i h) (dom G (cutAt K G p z i h)) T l r) ∧
      Contacts (cutAt K G p z i h).p (cutAt K G p z i h).d ∧ Thin (lo (cutAt K G p z i h)) (up (cutAt K G p z i h)) := by
  filter_upwards [cut_ae E i, ae_restrict_of_ae (N53_2Fin.cellStep K G p E.inp.narrow E.sector), ae_restrict_of_ae (N53_2Fin.wallStep K p E.inp.narrow E.sector),
    ae_restrict_of_ae (thin_ae E.inp.narrow E.sector)] with h h1 h2 h3 h4
  exact ⟨h1.1, h2 _ _ h1.1, h3 _, h4 _⟩

/-- **The vertex.** -/
theorem locStep : LocStep := by
  intro K G p z E i
  filter_upwards [data_ae E i] with h h1 o ho
  obtain ⟨-, ⟨T, l, r, C⟩, W, hT⟩ := h1
  exact locates_of C W hT ho

end IGBlueprint.Lib.N53_3Fin
