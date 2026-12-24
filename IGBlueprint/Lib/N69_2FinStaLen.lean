import IGBlueprint.Lib.N40_4FinWal
import IGBlueprint.Lib.N40_4FinSvw
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N29_8Plane
import IGBlueprint.Lib.N40_4FinQLoc
import IGBlueprint.S29Lifts
import IGBlueprint.S29Banks

/-!
# Node 69.2, `StartStep`: the upper wall in the lenses of the lower wall

`lens_ae`: for a set `C` of samples of full measure, almost surely the crossing of every lens of the lower wall by the upper wall, with the field of the lens, is a sample in
`C`. This is 29.8. Since the lenses depend on the field, the set `C` is put into the map from the field to the path (`mark`): off `C` its value is a constant curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N29_8Geo (Pair)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

/-- The path of the field of a cone, replaced by a constant curve when the sample is not in `C`. -/
def mark (C : Set Sample) (p : Seed) (d : ℝ) (f : HField) : Curve :=
  open Classical in if (coneWord p d, (graphPath p.q (coneWord p d) f, f)) ∈ C then graphPath p.q (coneWord p d) f else Curve.const pole

theorem measurable_mark {C : Set Sample} (hC : MeasurableSet C) {p : Seed} (hp : p.good) (d : ℝ) : Measurable (mark C p d) := by
  classical
  have h1 := measurable_graph hp d
  exact Measurable.ite ((measurable_const.prodMk (h1.prodMk measurable_id)) hC) h1 measurable_const

/-- **The crossings of the lenses are samples in `C`**, for a family of two rays. -/
theorem lens_smp {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} (S : Smp P p θ h γ e j) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (hσ : 0 < p.σ)
    {C : Set Sample} (hC : Carrier p.q C) :
    ∀ᵐ x ∂P, Pair p (θ 0) (θ 1) (e x 0) (nu e j x) ∧ ∀ l : Lens, l.based p (θ 0) (e x 0).sequence → l.scaled →
      (coneWord p ((θ 1 - θ 0) * p.σ), (l.transit p (θ 1) (nu e j x).sequence, l.field p (θ 1) (gr p h j x))) ∈ C := by
  have hp := S.good
  have hk := S.lt
  have h1 : type_of% @IGBlueprint.n29_1 := @IGBlueprint.n29_1
  have h2 : type_of% @IGBlueprint.n29_2 := @IGBlueprint.n29_2
  have h5 : type_of% @IGBlueprint.n29_5 := @IGBlueprint.n29_5
  set d := (θ 1 - θ 0) * p.σ with hdd
  have hd' : d ∈ Ioo 0 p.r := ⟨mul_pos hd.1 hσ, (lt_div_iff₀ hσ).1 hd.2⟩
  have hw : (coneWord p d).ready := N5_2.ready_of_legal (N29_8Fib.cone_legal hp hd')
  -- the law of one field
  have hlaw : ∀ᵐ f ∂(coneHeights p d).law, (coneWord p d, (graphPath p.q (coneWord p d) f, f)) ∈ C := by
    have h3 := hC.2.2 _ hw
    rw [paired_eq hp.1 (cone_ordered p d), cone_field hp] at h3
    exact ae_of_ae_map ((measurable_graph hp d).prodMk measurable_id).aemeasurable h3
  obtain ⟨R, γ', hR, hRe, hstd, S'⟩ := exists_std S
  obtain ⟨ν, κ, Z, hν, hκ, hZ, hdis, hread, hF⟩ := exists_fibres h1 h2 h5 N29_8Fin.banks S' hstd hd
  have h3 := all_lenses hasCode (p := p) (θ := θ 0) (φ := θ 1) (measurable_mark hC.1 hp d) (ν := ν) (κ := κ)
    (hF.mono fun a ha => ⟨ha.clean, ha.pair, fun l hl hs => by
      filter_upwards [N29_8Fib.fibre_graph hp hk hd ha l hl hs, ae_of_ae_map (ha.law l hl).1 ((ha.law l hl).2.symm ▸ hlaw)] with y a1 a2
      unfold mark
      rw [ite_eq_left a2]; exact a1⟩)
  rw [← hdis] at h3
  have h4 : ∀ᵐ x ∂P.map R, Pair p (θ 0) (θ 1) (we x 0) (nu we wj x) ∧ ∀ l : Lens, l.based p (θ 0) (we x 0).sequence → l.scaled →
      l.transit p (θ 1) (nu we wj x).sequence = mark C p d (l.field p (θ 1) (gr p Prod.fst wj x)) := by
    filter_upwards [ae_of_ae_map hZ.aemeasurable h3, hread, N29_8Geo.ae_pair h1 h2 hp hk S'.fam hd, S'.frozen, S'.nice, S'.nu_fine]
      with x h4 h5 h6 h7 h8 h9
    rw [h5.1, h5.2.1, h5.2.2] at h4
    have hP := h6 _ _ (h8 0).2 h9 h7.1 h7.2.1
    exact ⟨hP, h4 hP⟩
  filter_upwards [ae_of_ae_map hR.aemeasurable h4, hRe] with x h4 h5
  rw [h5] at h4
  refine ⟨h4.1, fun l hl hs => ?_⟩
  have h6 : l.transit p (θ 1) (nu e j x).sequence = mark C p d (l.field p (θ 1) (gr p h j x)) := h4.2 l hl hs
  by_cases h7 : (coneWord p d, (graphPath p.q (coneWord p d) (l.field p (θ 1) (gr p h j x)), l.field p (θ 1) (gr p h j x))) ∈ C
  · unfold mark at h6
    rw [ite_eq_left h7] at h6
    rw [h6]; exact h7
  · unfold mark at h6
    rw [ite_eq_right h7] at h6
    obtain ⟨t₀, t₁, χ, T⟩ := Pair.trip h4.1 hl.1
    have h8 : Tendsto (fun u => ‖(value ∘ (l.traversal (sheets p (θ 1) (nu e j x).sequence 0).packedLine).run) u‖) (𝓝[<] (1 : ℝ)) atTop := T.trav.far
    have h9 : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨u, h10, h11⟩ := (h9.and
      (h8.eventually (eventually_gt_atTop ‖value pole‖))).exists
    have h12 : (l.transit p (θ 1) (nu e j x).sequence).run u = pole := by
      rw [h6]
      have : (Curve.const pole).run u ∈ (Curve.const pole).trace := ⟨u, Ioo_subset_Icc_self h10, rfl⟩
      rwa [N40_4Fin.const_trace] at this
    have h13 : ‖value ((l.transit p (θ 1) (nu e j x).sequence).run u)‖ = ‖value pole‖ := by rw [h12]
    exact absurd (h13 ▸ h11 : ‖value pole‖ < ‖value pole‖) (lt_irrefl _)

/-- **The crossings of the lenses of the lower wall by the upper wall are samples in `C`.** -/
theorem lens_ae {K : ℝ} {p : Seed} (hp : p.sector K) (hr : p.r / p.σ = 2 * π) {C : Set Sample} (hC : Carrier p.q C) :
    ∀ᵐ x ∂wpField p.r, ∃ a c : PlaneRay, Pair p (π / 2) (3 * π / 2) a c ∧ sectorWalls p (sectorField p x) = (a.sequence, c.sequence) ∧
      ∀ l : Lens, l.based p (π / 2) a.sequence → l.scaled →
        (coneWord p (π * p.σ), (l.transit p (3 * π / 2) c.sequence, l.field p (3 * π / 2) (sectorField p x))) ∈ C := by
  have hg := hp.2.2.1
  obtain ⟨γ, e, j, S, hw⟩ := N40_4Fin.exists_walls_smp hp (3 * π / 2)
  have S' := N40_4Fin.smp_rep hg S
  have hπ := Real.pi_pos
  have h1 := lens_smp S' (by rw [hr]; show 3 * π / 2 - π / 2 ∈ _; constructor <;> linarith) (N40_3Fin.sigma_facts hp).1 hC
  filter_upwards [h1, hw] with x a1 a2
  refine ⟨_, _, a1.1, Prod.ext a2.2.1 a2.2.2, fun l hl hs => ?_⟩
  have h2 := a1.2 l hl hs
  rw [show (![π / 2, 3 * π / 2] : Fin 2 → ℝ) 1 - (![π / 2, 3 * π / 2] : Fin 2 → ℝ) 0 = π by show 3 * π / 2 - π / 2 = π; ring] at h2
  rw [a2.1]; exact h2

end IGBlueprint.Lib.N69_2Fin
