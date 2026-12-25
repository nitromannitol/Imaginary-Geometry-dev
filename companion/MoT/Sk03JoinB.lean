import MoT.Sk03JoinA
import MoT.S03A10BH
import MoT.S03A12
import MoT.S03A6B
import MoT.S03A8
import MoT.S03A9B
import MoT.S03J1B
import MoT.S03J1E
import MoT.S03J2

/-!
# The join of Section 3, part B: Lemmas 3.1, 3.2, 3.3 and the running text on the class, from the pieces
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

open MoT.Anc

/-- **Lemma 3.1.** -/
theorem lem3_1 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    -- rules
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ᵐ h ∂μ, AreaRule γ U h) ∧
    (∀ (U : Window) (J : Set ℝ) (μ : Measure (Fld U)), FlatEdge U J → LocGFFEdge U J μ → ∀ᵐ h ∂μ, EdgeRule γ U J h) ∧
    -- the choice is Borel
    (∀ U : Window, Measurable (qArea γ : Fld U → Measure ℂ)) ∧
    (∀ (U : Window) (J : Set ℝ), FlatEdge U J → Measurable (edgeLen γ J : Fld U → Measure ℝ)) ∧
    -- circles
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ᵐ h ∂μ, qArea γ h = areaLimit γ h) ∧
    (∀ (x r : ℝ), 0 < r → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW x r)),
      GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) (Z ω)) =
        lengthLimit γ (Ioo (x - r) (x + r)) (S03F1.evenFld (ballW x r) (Z ω))) ∧
    -- mean
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) → IsGaussField U (bulkKer g) μ → LocGFF U μ →
      ∀ B ⊆ points U, MeasurableSet B →
        ∫⁻ h, qArea γ h B ∂μ = ∫⁻ z in B, ENNReal.ofReal (Real.exp (γ ^ 2 * g z z / 2))) ∧
    (∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
      IsGaussField U (edgeKer g) μ → LocGFFEdge U J μ → ∀ B ⊆ J, MeasurableSet B →
        ∫⁻ h, edgeLen γ J h B ∂μ = ∫⁻ x in B, ENNReal.ofReal (Real.exp ((γ / 2) ^ 2 * g x x / 2))) ∧
    -- moments
    (∀ q : ℝ, 0 < q → q < Min.min 1 (2 / γ ^ 2) →
      (∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
        IsGaussField U (edgeKer g) μ → LocGFF U μ → ∀ K ⊆ points U ∪ onLine J, IsCompact K →
          ∫⁻ h, qArea γ h K ^ q ∂μ < ⊤) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ, ∫⁻ Y, qArea γ (latField γ Y) (band x) ^ q ∂gaussField hWin latH ≤ C) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
      ∫⁻ Y, planeArea γ (latField γ Y) (band x) ^ q ∂gaussField ⊤ latC ≤ C) ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (s : Side) (x : ℝ),
      ∫⁻ Y, bankLen γ (latField γ Y) s (Icc (Real.exp x) (Real.exp (x + 1))) ∂gaussField hWin latH ≤ C := by
  intro γ hγ
  refine ⟨fun U μ hμ => ?_, fun U J μ hJ hμ => ?_, fun U => ((MoT.S03A2M.choice_borel γ).1 U).1, fun U J hJ => ((MoT.S03A2M.choice_borel γ).2 U J hJ).1,
    fun U μ hμ => (MoT.Sk03.A2a_of hγ hμ).mono fun h H => area_eq_areaLimit H.2, fun x r hr Ω _ P Z hZ =>
      (S03A1B.fields_edge hγ).2.2 x r hr Z hZ, (MoT.S03A5.mean hγ).1, (MoT.S03A5.mean hγ).2,
    fun q hq hq' => ⟨fun U J g μ hJ hg hμ hl K hK hK' => MoT.S03A6A.moment_edge hγ hq hq' U J g μ hJ hg hμ hl K hK hK', (MoT.S03A6B.band_moments hγ).1 q hq hq'⟩,
    (MoT.S03A6B.band_moments hγ).2.1, (MoT.S03A6B.band_moments hγ).2.2⟩
  · filter_upwards [MoT.Sk03.A2a_of hγ hμ, (MoT.S03A5.diffuse_support hγ).1 U μ hμ] with h H hs using H.1.rule hγ hs
  · filter_upwards [MoT.Sk03.A2b_of hγ hJ hμ, (MoT.S03A5.diffuse_support hγ).2 U J μ hJ hμ] with h H hs using H.rule hγ hJ hs

/-- **Lemma 3.2.** -/
theorem lem3_2 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ →
      (∀ᵐ h ∂μ, ∀ c : ℝ, qArea γ h {z | z.re = c} = 0) ∧
      ∀ z₀ : ℂ, ∀ᵐ h ∂μ, ∀ r : ℝ, qArea γ h (Metric.sphere z₀ r) = 0) ∧
    ∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) → IsGaussField U (bulkKer g) μ → LocGFF U μ →
      ∀ K ⊆ points U, IsCompact K → ∀ p : ℝ, 0 < p → ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 r₀,
        ∫⁻ h, qArea γ h (Metric.ball z r) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D)) := by
  intro γ hγ
  exact ⟨fun U μ hμ => MoT.S03A8.sections_null hγ U μ hμ, fun U g μ hg hμ hl K hK hK' p hp => (MoT.S03A9B.neg_moments hγ hp).1 U g μ hg hμ hl K hK hK'⟩

/-- **Lemma 3.3.** -/
theorem lem3_3 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ U : Window, U = hWin ∨ U = dWin ∨ U = stripWin →
      ∃ Rec : Measure ℂ → Fld U, Measurable Rec ∧ ∀ μ : Measure (Fld U), LocGFF U μ →
        ∀ᵐ h ∂μ, ∀ ψ : ℂ → ℂ, ConfOnto ψ U U → Rec (qArea γ (chg γ U ψ h)) = chg γ U ψ h) ∧
    ∀ n : ℕ, ∃ Rec : (Fin n → ℂ) × Measure ℂ → PlaneField, Measurable Rec ∧
      ∀ (p : Fin n → ℂ) (μ : Measure PlaneField), MarkedGFF p μ → ∀ᵐ h ∂μ, ∀ a b : ℂ, a ≠ 0 →
        let h' := chg γ ⊤ (fun z => a * z + b) h
        let p' := fun i => (p i - b) / a
        Rec (p', qArea γ (restrictField (offMarks p') h')) = h' := by
  intro γ hγ
  refine ⟨fun U hU => ?_, fun n => ?_⟩
  · obtain ⟨Rec, hm, hr⟩ := MoT.S03A10B.rule_aux hγ U
    obtain ⟨Γ, _, ν, _, ψ, hψ, hψm, HJ⟩ := MoT.S03J2.all_auto hγ U hU
    obtain ⟨R', hR', hr'⟩ := HJ Rec hm
    refine ⟨R', hR', fun μ hμ => ?_⟩
    filter_upwards [MoT.Sk03.A2a_of hγ hμ, hr U μ hμ Γ inferInstance ν inferInstance ψ hψ hψm] with h H1 H2
    exact hr' h H1.1 H2
  · obtain ⟨Rec, hm, hr⟩ := MoT.S03A10B.rule_marked_aux hγ n
    obtain ⟨R', hR', hr'⟩ := MoT.S03J1.all_simil_aux hγ n Rec hm
    refine ⟨R', hR', fun p μ hμ => ?_⟩
    have hle : offMarks p ≤ (⊤ : Window) := le_top
    have h1 : ∀ᵐ h ∂μ, AreaGood γ (restrictField (offMarks p) h) :=
      ae_of_ae_map (Lib.N2_3R.measurable_restrictField hle).aemeasurable ((MoT.Sk03.A2a_of hγ hμ.1).mono fun h H => H.1)
    have : SFinite ((volume : Measure (ℂ × ℂ)).comap (Subtype.val : {q : ℂ × ℂ // q.1 ≠ 0} → ℂ × ℂ)) := by
      have : MeasurableSet {q : ℂ × ℂ | q.1 ≠ 0} := (measurable_fst (measurableSet_singleton (0 : ℂ))).compl
      have h2 := (MeasurableEmbedding.subtype_coe this).map_comap (volume : Measure (ℂ × ℂ))
      have : SigmaFinite ((volume : Measure (ℂ × ℂ)).comap (Subtype.val : {q : ℂ × ℂ // q.1 ≠ 0} → ℂ × ℂ)) :=
        SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
          have h3 : SigmaFinite ((volume : Measure (ℂ × ℂ)).restrict (range (Subtype.val : {q : ℂ × ℂ | q.1 ≠ 0} → ℂ × ℂ))) :=
            inferInstance
          rw [← h2] at h3; exact h3)
      infer_instance
    filter_upwards [h1, hr p μ hμ {q : ℂ × ℂ // q.1 ≠ 0} inferInstance _ this (fun q => q.1.1) (fun q => q.1.2)
      (measurable_fst.comp measurable_subtype_coe) (measurable_snd.comp measurable_subtype_coe) fun q => q.2] with h H1 H2
    exact fun a b ha => hr' p h H1 H2 a b ha

/-- The fields of the proof belong to the class. -/
theorem text_fields : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ →
      LocGFF U (gaussField U (S03F1.pinKer K σ))) ∧
    (∀ σ : Measure ℂ, S03F1.IsPin hWin σ → LocGFFEdge hWin univ (gaussField hWin (S03F1.pinKer S03F1.kerH σ))) ∧
    (∀ (ρ : Test dWin) (μ : Measure (Fld dWin)), ∫ z, ρ z = 1 → IsGaussField dWin (S03F1.pinT S03F1.kerD ρ) μ → LocGFF dWin μ) ∧
    (LocGFF hWin (gaussField hWin latH) ∧ LocGFFEdge hWin {0}ᶜ (gaussField hWin latH)) ∧
    MarkedGFF ![0] (gaussField ⊤ latC) ∧
    (∀ W, γ ^ 2 / 2 ≤ W → LocGFF hWin (thickField γ W) ∧ LocGFFEdge hWin {0}ᶜ (thickField γ W)) ∧
    (∀ c, 0 < c → LocGFF hWin (beadMeasure γ c) ∧ LocGFFEdge hWin {0}ᶜ (beadMeasure γ c)) ∧
    ∀ W, 0 < W → MarkedGFF ![0] (coneField γ W) ∧ MarkedGFF ![0] (sphereField γ W) := by
  intro γ hγ
  obtain ⟨h1, h2, h3, h4, h5⟩ := MoT.Sk03.S2b_of
  obtain ⟨h6, h7, h8⟩ := MoT.Sk03.S2f_of hγ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The class is stable. -/
theorem text_closed : ∀ (γ : ℝ) {U V : Window} {μ : Measure (Fld U)},
    (∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U) (u : Ω → ℂ → ℝ), SFinite P → AEMeasurable h P →
      (∀ z, Measurable fun ω => u ω z) →
      ((∀ ω, ContinuousOn (u ω) (points U)) → LocGFF U (P.map h) → LocGFF U (P.map fun ω => h ω + regular U (u ω))) ∧
      ∀ J : Set ℝ, FlatEdge U J → (∀ ω, ContinuousOn (u ω) (points U ∪ onLine J)) → LocGFFEdge U J (P.map h) →
        LocGFFEdge U J (P.map fun ω => h ω + regular U (u ω))) ∧
    (∀ ψ : ℂ → ℂ, Conf ψ V U → LocGFF U μ → LocGFF V (μ.map (chg γ V ψ))) ∧
    ∀ (ψ : ℂ → ℂ) (I J : Set ℝ) (g : ℝ → ℝ), FlatEdge U J → EdgeChart ψ V U I J g → LocGFFEdge U J μ →
      LocGFFEdge V I (μ.map (chg γ V ψ)) := by
  intro γ U V μ
  exact ⟨fun Ω m P h u hP hh hu => MoT.Sk03.S2c_of Ω m P h u hP hh hu, fun ψ hψ hμ => (MoT.S03S2A.n3_S2d γ).1 U V μ ψ hψ hμ,
    fun ψ I J g hJ hψ hμ => MoT.Sk03.S2e_of γ ψ I J g hJ hψ hμ⟩

theorem text_shift : (∀ (U : Window), Bornology.IsBounded (points U) ∨ U ≤ hWin → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld U),
      GFF P Z (fun _ => 0) → ∀ f : Test U, (P.map fun ω => Z ω + regular U f) =
        weight (P.map Z) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2)) ∧
    (∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ → ∀ f : Test U,
      (gaussField U (S03F1.pinKer K σ)).map (fun h => h + regular U fun z => f z - ∫ w, f w ∂σ) =
        weight (gaussField U (S03F1.pinKer K σ)) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2)) ∧
    (∀ f : PlaneTest, (∀ r > 0, ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) = 0) →
      (gaussField ⊤ latC).map (fun h => h + regular ⊤ f) =
        weight (gaussField ⊤ latC) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2)) ∧
    ∀ f : HTest, (∀ r > 0, ∫ θ in (0 : ℝ)..π, f (circleMap 0 r θ) = 0) →
      (gaussField hWin latH).map (fun h => h + regular hWin f) =
        weight (gaussField hWin latH) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2) := MoT.S03J1.shift_dens_aux

/-- The rooted formula. -/
theorem text_campbell : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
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
  exact MoT.S03A12.campbell hγ

/-- Negative moments of the length. -/
theorem text_negLength : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)) (hJ : FlatEdge U J)
    (hg : Cont2 g (points U ∪ onLine J)) (hμ : IsGaussField U (edgeKer g) μ) (hl : LocGFFEdge U J μ) (K : Set ℝ) (hK : K ⊆ J)
    (hK' : IsCompact K) (p : ℝ) (hp : 0 < p),
    ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ K, ∀ r ∈ Ioo 0 r₀,
      ∫⁻ h, edgeLen γ J h (Ioo (x - r) (x + r)) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D)) := by
  intro γ hγ U J g μ hJ hg hμ hl K hK hK' p hp
  exact (MoT.S03A9B.neg_moments hγ hp).2 U J g μ hJ hg hμ hl K hK hK'

end MoT.Sk03
