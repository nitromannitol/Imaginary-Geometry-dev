import MoT.S08BD

/-!
# Section 8, part a: charts of the components (8b1 proved, 8e2 open)

Piece 8b is `S08B.moving_strip`; piece 8f is `S08F.chart_of_driver_chord`, `S08F.chart_of_driver_disk`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk08

open Anc6 Anc8

/-- Almost surely, for all times `T` and each excursion of the chord completed by `T`: there is
a strip chart; the image of each strip chart is the component cut off by the excursion; two strip charts differ by a translation, and so
do their coordinates of the arc. -/
theorem n8b1 {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ a ∂stageLaw k (.one .right 0 (w - 2)), ∀ (T : ℝ≥0) (g : ArcGap a T),
      (∃ F x y, ArcChart g F x y) ∧
      ∀ F x y, ArcChart g F x y → F '' S = g.inside ∧
        ∀ F' x' y', ArcChart g F' x' y' → ∃ c : ℝ, (∀ z ∈ S, F' z = F (z + c)) ∧
          ∀ v ∈ Ioo g.1.1 g.1.2, x' v = x v - c := by
  filter_upwards [S08A.ae_chord hk0 hk hw] with a h T g
  refine ⟨S08B.exists_arcChart h g, fun F x y hF => ⟨(S08B.chart_bij h g hF).image_eq, fun F' x' y' hF' => ?_⟩⟩
  have b := S08B.chart_bij h g hF
  have b' := S08B.chart_bij h g hF'
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ w ∈ g.inside, G w ∈ S ∧ F (G w) = w :=
    ⟨Function.invFunOn F S, fun w hw => ⟨Function.invFunOn_mem (b.surjOn hw), Function.invFunOn_eq (b.surjOn hw)⟩⟩
  obtain ⟨g0, g1⟩ := S08B.inv_end h g hF hG
  obtain ⟨c, hc⟩ := S08G.translate_of_charts hF.conf.1 b hF'.conf.1 b' hG g0 g1 hF'.neg hF'.pos
  refine ⟨c, hc, fun v hv => ?_⟩
  obtain ⟨t, ht, e⟩ := S08B.run_time h g hF (x' v + c)
  have h1 : Tendsto F' (edge (x' v) 0) (𝓝 (a.η t)) :=
    ((e ▸ hF.low t ht).comp (S08B.tendsto_add_edge (x' v) 0 c)).congr'
      (eventually_nhdsWithin_of_forall fun z hz => (hc z hz).symm)
  have h2 : t = v := h.inj (tendsto_nhds_unique h1 (hF'.low v hv))
  rw [← h2, e, h2]; ring

end MoT.Sk08
