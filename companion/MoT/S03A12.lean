import MoT.S03A5
import MoT.S03A12C

/-!
# A12.

The proof does not use approximants (the text tilts them and needs uniform integrability).
For one test `φ`: `E e^{(h,φ)} M_h(B)` is, by Cameron and Martin, `e^{V/2} E M_{h+u}(B)` with `u = Cov(h, (h,φ))`; by the Weyl rule and the
mean this is `e^{V/2} ∫_B e^{λu + λ²R/2}`, the same moment of the right side of the formula. These moments determine both measures.

Statements used which are open: `S03A5.mean` (3.A5b), and through `S03A2` those of 3.A1b (`fields_area`, `fields_edge`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A12

open MoT.Anc MoT.S03F1 MoT.S03A5 MoT.S03F4

/-- The area is a case of `Weylian`. -/
theorem weylian_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {g : ℂ → ℂ → ℝ} {μ : Measure (Fld U)} (hg : Cont2 g (points U))
    (hs : ∀ z ∈ points U, ∀ w ∈ points U, g z w = g w z) (hμ : IsGaussField U (bulkKer g) μ) (hl : LocGFF U μ) :
    Weylian μ volume (qArea γ) (points U) id (points U) γ (bulkKer g) g where
  gauss := hμ
  ker := ⟨_, ker_add (ker_kerC U) hs hg, fun z hz w hw => by simp only [bulkKer, kerC, cutK, ite_eq_left (And.intro hz hw)]⟩
  opT := U.isOpen
  cont := continuous_id
  maps := fun _ h => h
  sub := subset_rfl
  cg := hg
  pot := cont_bulk hg
  loc := fun _ hz => loc_bulk hg hz
  meas := ((S03A2M.choice_borel γ).1 U).1
  off := (S03A2.area_class hγ U μ hl).mono fun _ h => h.self.lim.1
  weyl := (S03A2.area_class hγ U μ hl).mono fun _ h => h.weyl
  mean := (S03A5.mean hγ).1 U g μ hg hμ hl

/-- The length is a case of `Weylian`. -/
theorem weylian_edge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} {g : ℂ → ℂ → ℝ} {μ : Measure (Fld U)} (hJ : FlatEdge U J)
    (hg : Cont2 g (points U ∪ onLine J)) (hs : ∀ z ∈ points U, ∀ w ∈ points U, g z w = g w z)
    (hμ : IsGaussField U (edgeKer g) μ) (hl : LocGFFEdge U J μ) :
    Weylian μ volume (edgeLen γ J) J (fun x : ℝ => (x : ℂ)) (points U ∪ onLine J) (γ / 2) (edgeKer g) g where
  gauss := hμ
  ker := ⟨_, ker_add (ker_kerH U) hs (hg.mono (prod_mono subset_union_left subset_union_left)),
    fun z hz w hw => by simp only [edgeKer, cutK, ite_eq_left (And.intro hz hw)]⟩
  opT := hJ.1
  cont := Complex.continuous_ofReal
  maps := fun x hx => Or.inr ⟨x, hx, rfl⟩
  sub := subset_union_left
  cg := hg
  pot := cont_edge subset_union_left hg
  loc := fun _ hz => loc_edge subset_union_left hg hz
  meas := ((S03A2M.choice_borel γ).2 U J hJ).1
  off := (S03A2.edge_class hγ U J μ hJ hl).mono fun _ h => h.self.lim.1
  weyl := (S03A2.edge_class hγ U J μ hJ hl).mono fun _ h => h.weyl
  mean := (S03A5.mean hγ).2 U J g μ hJ hg hμ hl

/-- **A12, the rooted formula** `eq:camp`, for the area (`λ = γ`) and the length on a flat edge (`λ = γ/2`), with a continuous mean `m`. -/
theorem campbell : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (m : ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) →
      (∀ z ∈ points U, ∀ w ∈ points U, g z w = g w z) → ContinuousOn m (points U) →
      IsGaussField U (bulkKer g) μ → LocGFF U μ → ∀ F : Fld U × ℂ → ℝ≥0∞, Measurable F →
        ∫⁻ h, ∫⁻ z, F (h + regular U m, z) ∂qArea γ (h + regular U m) ∂μ =
          ∫⁻ z in points U, ENNReal.ofReal (Real.exp (γ * m z + γ ^ 2 * g z z / 2)) *
            ∫⁻ h, F (h + regular U fun w => m w + γ * bulkKer g w z, z) ∂μ) ∧
    ∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (m : ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
      (∀ z ∈ points U, ∀ w ∈ points U, g z w = g w z) → ContinuousOn m (points U ∪ onLine J) →
      IsGaussField U (edgeKer g) μ → LocGFFEdge U J μ → ∀ F : Fld U × ℝ → ℝ≥0∞, Measurable F →
        ∫⁻ h, ∫⁻ x, F (h + regular U m, x) ∂edgeLen γ J (h + regular U m) ∂μ =
          ∫⁻ x in J, ENNReal.ofReal (Real.exp (γ / 2 * m x + (γ / 2) ^ 2 * g x x / 2)) *
            ∫⁻ h, F (h + regular U fun w => m w + γ / 2 * edgeKer g w x, x) ∂μ := by
  intro γ hγ
  refine ⟨fun U g m μ hg hs hm hμ hl F hF => ?_, fun U J g m μ hJ hg hs hm hμ hl F hF => ?_⟩
  · exact (weylian_area hγ hg hs hμ hl).camp hm hF
  · exact (weylian_edge hγ hJ hg hs hμ hl).camp hm hF

end MoT.S03A12
