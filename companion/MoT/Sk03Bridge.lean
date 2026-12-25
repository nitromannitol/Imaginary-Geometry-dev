import MoT.S03S2
import MoT.S03A2
import MoT.S03A4
import MoT.S03A2M

/-!
# Section 3: the pieces which follow from the statements below (3.S2, 3.A2, 3.A4)

Everything here is proved from `S03S2.lean`, `S03A2.lean`, `S03A4.lean` and `S03A2M.class_test`. So when these files are proved, the pieces
`Sk03.S2b_of`, `Sk03.S2c_of`, `S03S2A.n3_S2d` (first clause), `Sk03.S2e_of`, `Sk03.S2f_of`, `Sk03.A2a_of`, `Sk03.A2b_of`, `Sk03.A2d_of`, `S03A4.area_chart`, `S03A4.edge_chart` need no work of their own.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

open MoT.Anc

theorem S2b_of : (∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ →
      LocGFF U (gaussField U (S03F1.pinKer K σ))) ∧
    (∀ σ : Measure ℂ, S03F1.IsPin hWin σ → LocGFFEdge hWin univ (gaussField hWin (S03F1.pinKer S03F1.kerH σ))) ∧
    (∀ (ρ : Test dWin) (μ : Measure (Fld dWin)), ∫ z, ρ z = 1 → IsGaussField dWin (S03F1.pinT S03F1.kerD ρ) μ → LocGFF dWin μ) ∧
    (LocGFF hWin (gaussField hWin latH) ∧ LocGFFEdge hWin {0}ᶜ (gaussField hWin latH)) ∧
    MarkedGFF ![0] (gaussField ⊤ latC) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := S03S2.fields (γ := 1) ⟨one_pos, one_lt_two⟩
  exact ⟨h1, h2, h3, h4, h5⟩

theorem S2f_of : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ W, γ ^ 2 / 2 ≤ W → LocGFF hWin (thickField γ W) ∧ LocGFFEdge hWin {0}ᶜ (thickField γ W)) ∧
    (∀ c, 0 < c → LocGFF hWin (beadMeasure γ c) ∧ LocGFFEdge hWin {0}ᶜ (beadMeasure γ c)) ∧
    ∀ W, 0 < W → MarkedGFF ![0] (coneField γ W) ∧ MarkedGFF ![0] (sphereField γ W) := by
  intro γ hγ
  obtain ⟨-, -, -, -, -, h6, h7, h8⟩ := S03S2.fields hγ
  exact ⟨h6, h7, h8⟩

theorem S2c_of : ∀ {U : Window} (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U) (u : Ω → ℂ → ℝ) (_ : SFinite P)
    (hh : AEMeasurable h P) (hu : ∀ z, Measurable fun ω => u ω z),
    ((∀ ω, ContinuousOn (u ω) (points U)) → LocGFF U (P.map h) → LocGFF U (P.map fun ω => h ω + regular U (u ω))) ∧
    ∀ J : Set ℝ, FlatEdge U J → (∀ ω, ContinuousOn (u ω) (points U ∪ onLine J)) → LocGFFEdge U J (P.map h) →
      LocGFFEdge U J (P.map fun ω => h ω + regular U (u ω)) := by
  intro U Ω m P h u hP hh hu
  exact (S03S2.closed 1 (U := U) (V := U) (μ := P.map h)).1 Ω m P h u hP hh hu

theorem S2d1_of (γ : ℝ) (U V : Window) (μ : Measure (Fld U)) (ψ : ℂ → ℂ) (hψ : Conf ψ V U) (hμ : LocGFF U μ) :
    LocGFF V (μ.map (chg γ V ψ)) := (S03S2.closed γ).2.1 ψ hψ hμ

theorem S2e_of : ∀ (γ : ℝ) {U V : Window} {μ : Measure (Fld U)} (ψ : ℂ → ℂ) (I J : Set ℝ) (g : ℝ → ℝ) (hJ : FlatEdge U J)
    (hψ : EdgeChart ψ V U I J g) (hμ : LocGFFEdge U J μ), LocGFFEdge V I (μ.map (chg γ V ψ)) := by
  intro γ U V μ ψ I J g hJ hψ hμ
  exact (S03S2.closed γ).2.2 ψ I J g hJ hψ hμ

theorem A2a_of : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ),
    ∀ᵐ h ∂μ, AreaGood γ h ∧ dyadicVague (points U) (localArea γ h) (qArea γ h) := by
  intro γ hγ U μ hμ
  filter_upwards [S03A2.area_class hγ U μ hμ, MoT.S03A2M.class_test.1 U μ hμ] with h H ht
  exact ⟨⟨H.self.lim, H.self.bands, ht⟩, H.self.dyadic⟩

theorem A2b_of : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} {μ : Measure (Fld U)} (hJ : FlatEdge U J)
    (hμ : LocGFFEdge U J μ), ∀ᵐ h ∂μ, EdgeGood γ J h := by
  intro γ hγ U J μ hJ hμ
  filter_upwards [S03A2.edge_class hγ U J μ hJ hμ, MoT.S03A2M.class_test.2.1 U J μ hJ hμ] with h H ht
  exact ⟨H.self.lim, H.self.bands, ht⟩

theorem A2d_of : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ onLine J)),
    EdgeGood γ J (h + regular U u) ∧
      edgeLen γ J (h + regular U u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  intro γ hγ U J hJ h H u hu
  have W := S03A2.edge_event hJ (γ := γ) (h := h) ⟨H.lim, H.bands⟩
  exact ⟨⟨(W.add u hu).lim, (W.add u hu).bands, MoT.S03A2M.class_test.2.2.2 U J h u hJ hu H.test⟩, W.weyl u hu⟩

theorem A4a_of : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U V : Window} {h : Fld U} (H : AreaGood γ h) {ψ : ℂ → ℂ} (hψ : Conf ψ V U),
    AreaGood γ (chg γ V ψ h) ∧
      ∀ B ⊆ points V, MeasurableSet B → qArea γ (chg γ V ψ h) B = qArea γ h (ψ '' B) := by
  intro γ hγ U V h H ψ hψ
  exact S03A4.area_chart hγ H hψ

theorem A4b_of : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U V : Window} {I J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h)
    {ψ : ℂ → ℂ} {g : ℝ → ℝ} (hψ : EdgeChart ψ V U I J g),
    ContinuousOn g I ∧ InjOn g I ∧ EdgeGood γ I (chg γ V ψ h) ∧
      ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ h) B = edgeLen γ J h (g '' B) := by
  intro γ hγ U V I J hJ h H ψ g hψ
  exact S03A4.edge_chart hγ hJ H hψ

end MoT.Sk03
