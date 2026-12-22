import IGBlueprint.Lib.N9_4FinCnjB
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-!
# Node 9.4: cancellation of the critical chord

`lbal_unique`: a family of left shields which is balanced for a law `Q` against the right ray is
determined by `Q`. The law of the shield is found by cancelling the critical chord in `Q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N3_2 (Free joinRight measurable_free measurable_joinRight diskCode measurable_diskCode)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ}

/-- Balance of a family of left shields against the right ray. -/
def LBal (k : ℝ) (Q : Measure Curve) (K : Curve → Measure Curve) : Prop := ∀ (F g : Curve →ᵇ ℝ),
  ∫ M, ∫ L, F M * g L ∂K M ∂Q = ∫ M, ∫ L, ρI k F (L, alongRay .right) * g L ∂K M ∂Q

/-- The redraw drawn from a shield, with the shield. -/
def JJ (z : Curve × Curve) : Curve × Curve := (joinRight z, z.1)

theorem measurable_JJ : Measurable JJ := measurable_joinRight.prodMk measurable_fst

theorem lbal_form (hk : ordinary k) {Q : Measure Curve} [IsProbabilityMeasure Q] {K : Curve → Measure Curve}
    (a : AEMeasurable K Q) (p : ∀ᵐ M ∂Q, IsProbabilityMeasure (K M)) (s : ∀ᵐ M ∂Q, ∀ᵐ L ∂K M, Free L)
    (b : LBal k Q K) : ∃ κ : Kernel Curve Curve, IsMarkovKernel κ ∧ (∀ᵐ M ∂Q, K M = κ M) ∧
      (∀ᵐ A ∂(Q ⊗ₘ κ).map Prod.snd, Free A) ∧
      Q ⊗ₘ κ = (((Q ⊗ₘ κ).map Prod.snd).prod (adj k)).map JJ := by
  obtain ⟨κ, hκ, he⟩ := exists_markov a p
  have hA := adj_prob hk
  have hf : ∀ᵐ A ∂(Q ⊗ₘ κ).map Prod.snd, Free A := by
    refine (ae_map_iff measurable_snd.aemeasurable measurable_free).2 ?_
    refine (Measure.ae_compProd_iff (measurable_free.preimage measurable_snd)).2 ?_
    filter_upwards [he, s] with M h1 h2
    rwa [← h1]
  have hP : IsProbabilityMeasure ((Q ⊗ₘ κ).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hP' : IsProbabilityMeasure ((((Q ⊗ₘ κ).map Prod.snd).prod (adj k)).map JJ) :=
    (Measure.isProbabilityMeasure_map_iff measurable_JJ.aemeasurable).2 inferInstance
  refine ⟨κ, hκ, he, hf, Measure.ext_of_integral_mul_boundedContinuousFunction fun F g => ?_⟩
  have hgm := g.continuous.measurable
  have hFm := F.continuous.measurable
  set ψ : Curve → ℝ := fun L => ∫ G, F (joinRight (L, G)) ∂adj k with hψ
  have hψm : Measurable ψ :=
    ((hFm.comp measurable_joinRight).stronglyMeasurable.integral_prod_right').measurable
  have hψb : ∀ L, |ψ L| ≤ ‖F‖ := fun L => int_le (.of_forall fun G => bcf_abs F _)
  have hρ : ∀ {L}, Free L → ρI k F (L, alongRay .right) = ψ L := fun {L} hL => by
    unfold ρI
    rw [rd_ray hk hL]
    exact integral_map (measurable_joinRight.comp measurable_prodMk_left).aemeasurable
      F.continuous.aestronglyMeasurable
  have bd : ∀ {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℝ},
      Measurable f → (∀ x, |f x| ≤ ‖F‖ * ‖g‖) → Integrable f ν := fun hf hb =>
    (integrable_const (‖F‖ * ‖g‖)).mono' hf.aestronglyMeasurable (.of_forall hb)
  have b1 : ∀ M L, |F M * g L| ≤ ‖F‖ * ‖g‖ := fun M L => by
    rw [abs_mul]; exact mul_le_mul (bcf_abs F _) (bcf_abs g _) (abs_nonneg _) (norm_nonneg _)
  have b2 : ∀ L, |ψ L * g L| ≤ ‖F‖ * ‖g‖ := fun L => by
    rw [abs_mul]; exact mul_le_mul (hψb _) (bcf_abs g _) (abs_nonneg _) (norm_nonneg _)
  have e1 : ∫ z, F z.1 * g z.2 ∂(Q ⊗ₘ κ) = ∫ M, ∫ L, F M * g L ∂κ M ∂Q :=
    Measure.integral_compProd (bd ((hFm.comp measurable_fst).mul (hgm.comp measurable_snd)) fun z => b1 _ _)
  have e2 : ∫ z, ψ z.2 * g z.2 ∂(Q ⊗ₘ κ) = ∫ M, ∫ L, ψ L * g L ∂κ M ∂Q :=
    Measure.integral_compProd (f := fun z : Curve × Curve => ψ z.2 * g z.2)
      (bd ((hψm.comp measurable_snd).mul (hgm.comp measurable_snd)) fun z => b2 _)
  have e3 : ∫ M, ∫ L, F M * g L ∂κ M ∂Q = ∫ M, ∫ L, F M * g L ∂K M ∂Q :=
    integral_congr_ae (he.mono fun M h => by show ∫ L, F M * g L ∂κ M = ∫ L, F M * g L ∂K M; rw [h])
  have e4 : ∫ M, ∫ L, ρI k F (L, alongRay .right) * g L ∂K M ∂Q = ∫ M, ∫ L, ψ L * g L ∂κ M ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [he, s] with M h h2
    show ∫ L, ρI k F (L, alongRay .right) * g L ∂K M = ∫ L, ψ L * g L ∂κ M
    rw [← h]
    exact integral_congr_ae (h2.mono fun L hL => by
      show ρI k F (L, alongRay .right) * g L = ψ L * g L
      rw [hρ hL])
  rw [e1, e3, b F g, e4, ← e2,
    ← integral_map (f := fun L => ψ L * g L) measurable_snd.aemeasurable (hψm.mul hgm).aestronglyMeasurable,
    integral_map (f := fun z : Curve × Curve => F z.1 * g z.2) measurable_JJ.aemeasurable
      ((hFm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable]
  have e5 := integral_prod (μ := (Q ⊗ₘ κ).map Prod.snd) (ν := adj k)
    (fun z => F (joinRight z) * g z.1)
    (bd ((hFm.comp measurable_joinRight).mul (hgm.comp measurable_fst)) fun z => b1 _ _)
  refine Eq.trans ?_ e5.symm
  refine integral_congr_ae (.of_forall fun L => ?_)
  exact (integral_mul_const _ _).symm

/-- **Cancellation of the critical chord.** -/
theorem lbal_unique (hk : ordinary k) {Q : Measure Curve} [IsProbabilityMeasure Q] (hQ : ∀ᵐ M ∂Q, Middle M)
    {K₁ K₂ : Curve → Measure Curve}
    (a₁ : AEMeasurable K₁ Q) (p₁ : ∀ᵐ M ∂Q, IsProbabilityMeasure (K₁ M)) (s₁ : ∀ᵐ M ∂Q, ∀ᵐ L ∂K₁ M, Free L)
    (b₁ : LBal k Q K₁)
    (a₂ : AEMeasurable K₂ Q) (p₂ : ∀ᵐ M ∂Q, IsProbabilityMeasure (K₂ M)) (s₂ : ∀ᵐ M ∂Q, ∀ᵐ L ∂K₂ M, Free L)
    (b₂ : LBal k Q K₂) : ∀ᵐ M ∂Q, K₁ M = K₂ M := by
  obtain ⟨κ₁, i₁, e₁, f₁, g₁⟩ := lbal_form hk a₁ p₁ s₁ b₁
  obtain ⟨κ₂, i₂, e₂, f₂, g₂⟩ := lbal_form hk a₂ p₂ s₂ b₂
  have hA := adj_prob hk
  set l₁ := (Q ⊗ₘ κ₁).map Prod.snd with hl₁
  set l₂ := (Q ⊗ₘ κ₂).map Prod.snd with hl₂
  have P₁ : IsProbabilityMeasure l₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have P₂ : IsProbabilityMeasure l₂ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have key : ∀ {κ : Kernel Curve Curve} [IsMarkovKernel κ] {l : Measure Curve} [IsProbabilityMeasure l],
      (∀ᵐ A ∂l, Free A) → Q ⊗ₘ κ = (l.prod (adj k)).map JJ →
      Q.map diskCode = N3_1.Law (l.map diskCode) ((adj k).map diskCode) := fun {κ} _ {l} _ f g => by
    have h1 : Q = (l.prod (adj k)).map joinRight := by
      have h2 : (Q ⊗ₘ κ).map Prod.fst = Q := Measure.fst_compProd _ _
      rw [g, Measure.map_map measurable_fst measurable_JJ] at h2
      exact h2.symm
    have h3 : ∀ᵐ z ∂l.prod (adj k), Free (joinRight z) := by
      have : ∀ᵐ c ∂(l.prod (adj k)).map joinRight, Free c := by
        rw [← h1]; exact hQ.mono fun M hM => middle_free hM
      exact ae_of_ae_map measurable_joinRight.aemeasurable this
    have h4 : ∀ᵐ z ∂l.prod (adj k), Free z.1 := Measure.quasiMeasurePreserving_fst.ae f
    have h5 : ∀ᵐ z ∂l.prod (adj k), Free z.2 :=
      Measure.quasiMeasurePreserving_snd.ae ((adj_mid hk).mono fun M hM => middle_free hM)
    conv_lhs => rw [h1]
    refine N3_2.law_of_code measurable_diskCode measurable_joinRight ?_
    filter_upwards [h3, h4, h5] with z h3 h4 h5
    exact N3_2.product_code h4 h5 h3
  have h1 := (key f₁ g₁).symm.trans (key f₂ g₂)
  have hd := measurable_diskCode
  have c₁ : IsProbabilityMeasure (l₁.map diskCode) := (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 P₁
  have c₂ : IsProbabilityMeasure (l₂.map diskCode) := (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 P₂
  have c₃ : IsProbabilityMeasure ((adj k).map diskCode) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 hA
  have h2 := (N3_2.cancel_law h1).2 rfl
  obtain ⟨D, hD, h3⟩ := N3_2.exists_decode
  have dec : ∀ {l : Measure Curve}, (∀ᵐ A ∂l, Free A) → (l.map diskCode).map D = l := fun {l} f => by
    rw [Measure.map_map hD hd]
    exact (Measure.map_congr (g := id) (f.mono fun c hc => h3 c hc)).trans Measure.map_id
  have h4 : l₁ = l₂ := by rw [← dec f₁, h2, dec f₂]
  have h5 : Q ⊗ₘ κ₁ = Q ⊗ₘ κ₂ := by rw [g₁, g₂, h4]
  filter_upwards [e₁, e₂, Kernel.ae_eq_of_compProd_eq h5] with M a b c
  rw [a, b, c]

end IGBlueprint.Lib.N9_4Fin
