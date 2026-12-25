import LQGMetric.Papers.CONF.S3D112M2
import MoT.S03F1D
import MoT.S03F2Def

/-!
# F2, part D: a splitting depends only on the law of the field

`Splits.law`: from a space of fields to the law; `Splits.lift`: from the law to any space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (IsZeroBoundaryGFF restrictTo)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F2

open MoT.S03F1

/-- An almost sure property of `X` holds for almost every point of its law, without measurability of the
property. -/
theorem ae_law {Ω E : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace E]
    [StandardBorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} (hX : Measurable X)
    {p : E → Prop} (h : ∀ᵐ ω ∂μ, p (X ω)) : ∀ᵐ x ∂(μ.map X), p x := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ q ∂(μ.map X ⊗ₘ condDistrib id X μ), p q.1 := by
    rw [compProd_map_condDistrib hX.aemeasurable aemeasurable_id]
    have hA : MeasurableSet {q : E × Ω | q.2 ∉ N ∧ q.1 = X q.2} :=
      (measurable_snd hNm.compl).inter
        (measurableSet_eq_fun measurable_fst (hX.comp measurable_snd))
    have h2 : ∀ᵐ q ∂(μ.map fun ω => (X ω, id ω)), q ∈ {q : E × Ω | q.2 ∉ N ∧ q.1 = X q.2} := by
      refine (ae_map_iff (hX.prodMk measurable_id).aemeasurable hA).2 ?_
      have h3 : ∀ᵐ ω ∂μ, ω ∉ N := by simpa [ae_iff] using hN0
      filter_upwards [h3] with ω hω using ⟨hω, rfl⟩
    filter_upwards [h2] with q hq
    rw [hq.2]
    by_contra hp
    exact hq.1 (hN hp)
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with x hx
  exact hx.exists.choose_spec

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- being a zero boundary field depends only on the law -/
theorem zb_of_map_eq {V : Window} {Z : Ω → Fld V} {Z' : Ω' → Fld V} (hZ : IsZeroBoundaryGFF V Z P)
    (hm : Measurable Z') (hl : P'.map Z' = P.map Z) : IsZeroBoundaryGFF V Z' P' := by
  have hev : ∀ φ : Test V, Measurable fun g : Fld V => g φ := measurable_eval
  refine ⟨hm, fun φ => (hev φ).comp hm, ⟨fun I => ?_⟩, fun φ => ?_, fun φ ψ => ?_⟩
  · have hF : Measurable fun g : Fld V => I.restrict (fun φ : Test V => g φ) :=
      measurable_pi_iff.2 fun i => hev _
    refine ⟨(hF.comp hm).aemeasurable, ?_⟩
    change IsGaussian (P'.map ((fun g : Fld V => I.restrict fun φ : Test V => g φ) ∘ Z'))
    rw [← Measure.map_map hF hm, hl, Measure.map_map hF hZ.measurable]
    exact (hZ.process.gaussian.hasGaussianLaw I).isGaussian_map
  · calc ∫ t, Z' t φ ∂P' = ∫ g, (fun g : Fld V => g φ) g ∂(P'.map Z') :=
          (integral_map hm.aemeasurable (hev _).aestronglyMeasurable).symm
      _ = ∫ g, (fun g : Fld V => g φ) g ∂(P.map Z) := by rw [hl]
      _ = ∫ ω, Z ω φ ∂P := integral_map hZ.measurable.aemeasurable (hev _).aestronglyMeasurable
      _ = 0 := hZ.process.centered φ
  · have e1 := covariance_map (μ := P') (X := fun g : Fld V => g φ) (Y := fun g : Fld V => g ψ)
      (hev _).aestronglyMeasurable (hev _).aestronglyMeasurable hm.aemeasurable
    have e2 := covariance_map (μ := P) (X := fun g : Fld V => g φ) (Y := fun g : Fld V => g ψ)
      (hev _).aestronglyMeasurable (hev _).aestronglyMeasurable hZ.measurable.aemeasurable
    have k := e1.symm.trans ((congrArg (fun μ => cov[fun g : Fld V => g φ,
      fun g : Fld V => g ψ; μ]) hl).trans e2)
    exact k.trans (hZ.process.covariance_eq φ ψ)

theorem isLocal_measurable {C : Cell} {Z : Ω → Fld C.dom} (hZ : C.IsLocal P Z) : Measurable Z := by
  cases C
  · exact LQGMetric.IsZeroBoundaryGFF.measurable hZ
  · exact hZ.1

theorem isLocal_of_map_eq {C : Cell} {Z : Ω → Fld C.dom} {Z' : Ω' → Fld C.dom} (hZ : C.IsLocal P Z)
    (hm : Measurable Z') (hl : P'.map Z' = P.map Z) : C.IsLocal P' Z' := by
  cases C
  · exact zb_of_map_eq hZ hm hl
  · obtain ⟨-, Ω₀, m₀, P₀, Z₀, h1, h2⟩ := hZ
    exact ⟨hm, Ω₀, m₀, P₀, Z₀, h1, hl.trans h2⟩

variable {U : Window} {ι : Type} {C : ι → Cell}

theorem Splits.law [StandardBorelSpace Ω] [Nonempty Ω] [Fintype ι] [IsProbabilityMeasure P]
    {h : Ω → Fld U} (hm : Measurable h) {Z : ∀ i, Ω → Fld (C i).dom} {R : Ω → Fld U}
    (H : Splits P h C Z R) :
    ∃ (Φ : ∀ i, Fld U → Fld (C i).dom) (Ψ : Fld U → Fld U), Splits (P.map h) id C Φ Ψ := by
  have : IsProbabilityMeasure (P.map h) := inferInstance
  choose Φ hΦ hZ using H.read
  obtain ⟨Ψ, hΨ, hR⟩ := H.readR
  have hl : ∀ i, (P.map h).map (Φ i) = P.map (Z i) := fun i => by
    rw [Measure.map_map (hΦ i) hm]
    exact Measure.map_congr ((hZ i).mono fun ω hω => hω.symm)
  have hall : ∀ᵐ ω ∂P, (fun i => Z i ω) = fun i => Φ i (h ω) :=
    (ae_all_iff.2 hZ).mono fun ω hω => funext hω
  have hΦ' : Measurable fun g i => Φ i g := measurable_pi_iff.2 hΦ
  refine ⟨Φ, Ψ, ?_, ?_, ?_, hΨ, fun i => ?_, fun i => ?_, ?_, fun i => ?_, ?_⟩
  · exact fun i => isLocal_of_map_eq (H.loc i) (hΦ i) (hl i)
  · rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hΦ i).aemeasurable, Measure.map_map hΦ' hm]
    simp only [hl]
    rw [← H.indep.map_fun_eq_pi_map fun i => (isLocal_measurable (H.loc i)).aemeasurable]
    exact Measure.map_congr (hall.mono fun ω hω => hω.symm)
  · rw [indepFun_iff_map_prod_eq_prod_map_map hΦ'.aemeasurable hΨ.aemeasurable,
      Measure.map_map (hΦ'.prodMk hΨ) hm, Measure.map_map hΦ' hm, Measure.map_map hΨ hm]
    have h1 := H.rest.congr hall hR
    exact h1.map_prod_eq_prod_map_map (hΦ'.comp hm).aemeasurable (hΨ.comp hm).aemeasurable
  · refine ae_law hm ?_
    filter_upwards [H.inside i, hZ i, hR] with ω h1 h2 h3
    rw [← h2, ← h3]; exact h1
  · refine ae_law hm ?_
    filter_upwards [H.harm i, hR] with ω h1 h3
    rw [← h3]; exact h1
  · refine ae_law hm ?_
    filter_upwards [H.outside, hR] with ω h1 h3
    rw [← h3]; exact h1
  · exact ⟨Φ i, hΦ i, Eventually.of_forall fun _ => rfl⟩
  · exact ⟨Ψ, hΨ, Eventually.of_forall fun _ => rfl⟩

theorem Splits.lift [Fintype ι] [IsProbabilityMeasure P] {h : Ω → Fld U} (hm : AEMeasurable h P)
    {Φ : ∀ i, Fld U → Fld (C i).dom} {Ψ : Fld U → Fld U} (H : Splits (P.map h) id C Φ Ψ) :
    ∃ (Z : ∀ i, Ω → Fld (C i).dom) (R : Ω → Fld U), Splits P h C Z R := by
  have : IsProbabilityMeasure (P.map h) := inferInstance
  set k := hm.mk h
  have hk : Measurable k := hm.measurable_mk
  have he : h =ᵐ[P] k := hm.ae_eq_mk
  rw [Measure.map_congr he] at H
  have hΦ : ∀ i, Measurable (Φ i) := fun i => isLocal_measurable (H.loc i)
  have hΦ' : Measurable fun g i => Φ i g := measurable_pi_iff.2 hΦ
  have hΨ := H.meas
  have pull : ∀ {p : Fld U → Prop}, (∀ᵐ g ∂(P.map k), p g) → ∀ᵐ ω ∂P, p (k ω) := fun hp =>
    ae_of_ae_map hk.aemeasurable hp
  refine ⟨fun i => Φ i ∘ k, Ψ ∘ k, ?_, ?_, ?_, hΨ.comp hk, fun i => ?_, fun i => ?_, ?_, fun i => ?_, ?_⟩
  · exact fun i => isLocal_of_map_eq (H.loc i) ((hΦ i).comp hk) (Measure.map_map (hΦ i) hk).symm
  · rw [iIndepFun_iff_map_fun_eq_pi_map fun i => ((hΦ i).comp hk).aemeasurable]
    simp only [← Measure.map_map (hΦ _) hk]
    rw [← H.indep.map_fun_eq_pi_map fun i => (hΦ i).aemeasurable, Measure.map_map hΦ' hk]
    rfl
  · change IndepFun ((fun g i => Φ i g) ∘ k) (Ψ ∘ k) P
    rw [indepFun_iff_map_prod_eq_prod_map_map (hΦ'.comp hk).aemeasurable (hΨ.comp hk).aemeasurable,
      ← Measure.map_map hΦ' hk, ← Measure.map_map hΨ hk,
      ← H.rest.map_prod_eq_prod_map_map hΦ'.aemeasurable hΨ.aemeasurable,
      Measure.map_map (hΦ'.prodMk hΨ) hk]
    rfl
  · filter_upwards [pull (H.inside i), he] with ω h1 h2
    rw [h2]; exact h1
  · exact pull (H.harm i)
  · filter_upwards [pull H.outside, he] with ω h1 h2
    rw [h2]; exact h1
  · exact ⟨Φ i, hΦ i, he.mono fun ω h2 => by rw [h2]; rfl⟩
  · exact ⟨Ψ, hΨ, he.mono fun ω h2 => by rw [h2]; rfl⟩

end

/-! ## Restriction and regular distributions -/

theorem restrictField_eq_restrictTo (V : Window) (h : PlaneField) :
    restrictField V h = restrictTo V h := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [restrict_eval le_top, Lib.N2_3R.asTest_eq le_top]; rfl

/-- `regular V g` is the distribution `φ ↦ ∫ g φ`, if there is one. -/
theorem eq_regular {V : Window} {T : Fld V} {g : ℂ → ℝ} (h : ∀ φ : Test V, T φ = ∫ x, g x * φ x) :
    T = regular V g := by
  have h1 : ∀ φ : Test V, regular V g φ = ∫ z, g z * φ z :=
    Classical.epsilon_spec (p := fun h : Fld V => ∀ φ : Test V, h φ = ∫ z, g z * φ z) ⟨T, h⟩
  exact DFunLike.ext _ _ fun φ => (h φ).trans (h1 φ).symm

theorem ball_bdd (z : ℂ) (r : ℝ) : Bornology.IsBounded (ballWin z r : Set ℂ) := Metric.isBounded_ball

end MoT.S03F2
