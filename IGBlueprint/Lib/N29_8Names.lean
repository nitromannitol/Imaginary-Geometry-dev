import IGBlueprint.Lib.N29_8NameEvent
import IGBlueprint.Lib.N29_8NameSelect
import IGBlueprint.Lib.N29_8NameField

/-! Node 29.8: each name has a measurable event, transit and field. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_8

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

variable {Ω : Type} [mΩ : MeasurableSpace Ω]
variable {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
    {γ : Ω → Fin 2 → Ray}

/-- The transit reads only the closed chart. -/
theorem transit_eq {l j : Lens} (hc : EqOn l.chart j.chart (closure half))
    (t : ℝ) (b : Ray) : l.transit p t b = j.transit p t b := by
  have h0 : pt 0 ∈ closure half :=
    image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨0, by
        show (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im}
        rw [Complex.closure_setOfPred_lt_im]
        simp, rfl⟩
  have he : l.entry = j.entry := hc h0
  have hx : l.exit = j.exit := hc N17_2Chart.pole_mem
  have hi : InverseOn l.chart (closure half) = InverseOn j.chart (closure half) := by
    funext y
    have : (fun x => x ∈ closure half ∧ l.chart x = y)
        = fun x => x ∈ closure half ∧ j.chart x = y := by
      funext x
      exact propext (and_congr_right fun hx => by rw [hc hx])
    simp only [InverseOn, this]
  simp only [Lens.transit, Lens.traversal, he, hx, hi]

/-- For each name `i`: a measurable event of having a lens of that name, its transit and a
measurable version of its field. -/
theorem names (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hb : ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground
      ((γ x 0).companion (γ x 1))) (i : ℕ) :
    ∃ (E : Set Ω) (c : Ω → Curve) (Y : Ω → HField), MeasurableSet E ∧ Measurable Y ∧
      (∀ᵐ x ∂P, x ∈ E ↔ ∃ l, Tag p (θ 0) (γ x 0).ground i l) ∧
      ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
        c x = l.transit p (θ 1) ((γ x 0).companion (γ x 1)) ∧
        Y x = l.field p (θ 1) ((γ x 0).groundField p (h x)) := by
  obtain ⟨F, hF, hFl⟩ := names_chart hp hk hg hd hb i
  obtain ⟨Y, hY, hYl⟩ := names_field hp hk hg hd hb i F hF hFl
  obtain ⟨E, -, hE, hEe⟩ := (names_event hp hk hg hd hb i).exists_measurable_subset_ae_eq
  let c : Ω → Curve := fun x =>
    if he : ∃ l, Tag p (θ 0) (γ x 0).ground i l then
      he.choose.transit p (θ 1) ((γ x 0).companion (γ x 1))
    else Curve.const pole
  refine ⟨E, c, Y, hE, hY, ?_, ?_⟩
  · filter_upwards [hEe.mem_iff] with x hx
    exact hx
  · filter_upwards [chart_unique hp hk hg hd i, hYl] with x hu hy l hl
    have he : ∃ l, Tag p (θ 0) (γ x 0).ground i l := ⟨l, hl⟩
    refine ⟨?_, hy l hl⟩
    simp only [c, dif_pos he]
    exact transit_eq (hu _ l he.choose_spec hl).1 _ _

end IGBlueprint.Lib.N29_8
