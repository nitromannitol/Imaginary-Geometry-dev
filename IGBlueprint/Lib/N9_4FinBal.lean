import IGBlueprint.Lib.N9_4FinVar
import IGBlueprint.Lib.N9_4FinStep

/-!
# Node 9.4: balance of a law, tested on products

`Bal k p μ`: the input and the two shields drawn from it have the same law as the redraw from the shields
and the shields. `bal_of`: this follows from `balanced`. `stat_of_bal`: it implies stationarity.
`shK_lim`: the shields of a fixed path converge when one wall changes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- The mean of a test function under the redraw. -/
def ρI (k : ℝ) (F : Curve → ℝ) (S : Shields) : ℝ := ∫ c, F c ∂rd k S

/-- **Balance**, tested on products of bounded continuous functions. -/
def Bal (k : ℝ) (p : Profile) (μ : Measure Curve) : Prop := ∀ (F : Curve →ᵇ ℝ) (h : Shields →ᵇ ℝ),
  ∫ M, ∫ W, F M * h (shields W) ∂wk k p M ∂μ = ∫ M, ∫ W, ρI k F (shields W) * h (shields W) ∂wk k p M ∂μ

theorem bcf_abs {X : Type} [TopologicalSpace X] (F : X →ᵇ ℝ) (x : X) : |F x| ≤ ‖F‖ := F.norm_coe_le_norm x

theorem ρI_abs (hk : ordinary k) (F : Curve →ᵇ ℝ) {z : Curve × Shields} (hz : z ∈ GP) : |ρI k F z.2| ≤ ‖F‖ := by
  have := rd_prob hk hz
  have h := norm_integral_le_of_norm_le (μ := rd k z.2) (f := fun c => F c) (integrable_const ‖F‖)
    (.of_forall fun c => bcf_abs F c)
  refine h.trans ?_
  simp

theorem ρI_cont (hk : ordinary k) (F : Curve →ᵇ ℝ) (M : Curve) :
    ContinuousOn (ρI k F) {S : Shields | (M, S) ∈ GP} := by
  intro S hS
  refine tendsto_of_seq_tendsto fun S' hS' => ?_
  rw [tendsto_nhdsWithin_iff] at hS'
  obtain ⟨h1, h2⟩ := hS'
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  rw [← tendsto_add_atTop_iff_nat N]
  exact rd_tendsto hk (z := fun n => (M, S' (n + N))) (z' := (M, S)) (fun n => hN _ (by omega)) hS
    (tendsto_const_nhds.prodMk_nhds ((tendsto_add_atTop_iff_nat N).2 h1)) F.continuous (bcf_abs F)

/-- The redraw means are measurable along a joint law. -/
theorem ρI_aem (hk : ordinary k) {L : Measure (Curve × Walks)} [IsProbabilityMeasure L]
    (hG : ∀ᵐ z ∂L, (z.1, shields z.2) ∈ GP) (F : Curve →ᵇ ℝ) : AEMeasurable (fun z => ρI k F (shields z.2)) L := by
  obtain ⟨J, hJ, h1, h2⟩ := exists_second hk hG
  exact (joint_int h1 h2 (Λ := fun z => F z.2) (F.continuous.measurable.comp measurable_snd).aemeasurable
    (.of_forall fun z => bcf_abs F z.2)).1

/-- The two sides of the balance as means under the joint law of the input and its walks. -/
theorem bal_sides (hk : ordinary k) {μ : Measure Curve} {L : Measure (Curve × Walks)} [IsProbabilityMeasure L]
    (h1 : L.map Prod.fst = μ) (h2 : Given L Prod.fst Prod.snd (wk k p))
    (hG : ∀ᵐ z ∂L, (z.1, shields z.2) ∈ GP) (F : Curve →ᵇ ℝ) (h : Shields →ᵇ ℝ) :
    (AEMeasurable (fun M => ∫ W, F M * h (shields W) ∂wk k p M) μ ∧
      ∫ M, ∫ W, F M * h (shields W) ∂wk k p M ∂μ = ∫ z, F z.1 * h (shields z.2) ∂L) ∧
    (AEMeasurable (fun M => ∫ W, ρI k F (shields W) * h (shields W) ∂wk k p M) μ ∧
      ∫ M, ∫ W, ρI k F (shields W) * h (shields W) ∂wk k p M ∂μ =
        ∫ z, ρI k F (shields z.2) * h (shields z.2) ∂L) := by
  have hh : Measurable fun z : Curve × Walks => h (shields z.2) :=
    h.continuous.measurable.comp (measurable_shields.comp measurable_snd)
  constructor
  · refine joint_int h1 h2 (Λ := fun z => F z.1 * h (shields z.2))
      ((F.continuous.measurable.comp measurable_fst).mul hh).aemeasurable (C := ‖F‖ * ‖h‖) (.of_forall fun z => ?_)
    rw [abs_mul]
    exact mul_le_mul (bcf_abs F _) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _)
  · refine joint_int h1 h2 (Λ := fun z => ρI k F (shields z.2) * h (shields z.2))
      ((ρI_aem hk hG F).mul hh.aemeasurable) (C := ‖F‖ * ‖h‖) (hG.mono fun z hz => ?_)
    rw [abs_mul]
    exact mul_le_mul (ρI_abs hk F (z := (z.1, shields z.2)) hz) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _)

/-- **`balanced` implies balance on products.** -/
theorem bal_of (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) {μ : Measure Curve}
    (hμ : ∀ᵐ M ∂μ, Middle M) (h : p.balanced k μ) : Bal k p μ := by
  obtain ⟨J, hJ, j1, j2, -, j3⟩ := h
  have e1 : p.K k = wk k p := funext (K_eq h1)
  have e2 : p.redraw k = rd k := funext (redraw_eq h1)
  rw [e1] at j2; rw [e2] at j3
  have H := fam hk
  have hs : ∀ᵐ M ∂μ, ∀ᵐ W ∂wk k p M, (M, shields W) ∈ GP := by
    filter_upwards [hμ] with M hM
    exact wk_safe H hp hM
  have hG : ∀ᵐ z ∂J, (z.1, shields z.2) ∈ GP :=
    joint_ae (G := {z : Curve × Walks | (z.1, shields z.2) ∈ GP}) j1 j2
      (measurableSet_gp.preimage measurable_msh) hs
  intro F h
  obtain ⟨⟨-, a1⟩, -, a2⟩ := bal_sides hk j1 j2 hG F h
  rw [a1, a2]
  have := (given_int j3 (Λ := fun z => F z.2 * h z.1)
    ((F.continuous.measurable.comp measurable_fst).mul (h.continuous.measurable.comp
      (measurable_shields.comp measurable_snd))).aemeasurable (C := ‖F‖ * ‖h‖) (.of_forall fun z => by
        rw [abs_mul]; exact mul_le_mul (bcf_abs F _) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _))).2
  refine Eq.trans this.symm ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  show ∫ y, F y * h (shields z.2) ∂rd k (shields z.2) = _
  rw [integral_mul_const]; rfl

/-- **Balance implies stationarity.** -/
theorem stat_of_bal (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) {μ : Measure Curve}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ M ∂μ, Middle M) (h : Bal k p μ) : p.stationary k μ := by
  refine (stat_iff hk (fam hk) hp h1).2 ⟨inferInstance, hμ, fun F hF => ?_⟩
  obtain ⟨L, hL, l1, l2, hG⟩ := exists_first hk (fam hk) hp hμ
  obtain ⟨J, hJ, j1, j2⟩ := exists_second hk hG
  have e : J.map Prod.snd = μ := by
    have : IsProbabilityMeasure (J.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hJ
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have a0 := h f 1
    obtain ⟨⟨-, a1⟩, -, a2⟩ := bal_sides hk l1 l2 hG f 1
    rw [a1, a2] at a0
    simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one] at a0
    have a3 := (joint_int j1 j2 (Λ := fun z => f z.2) (f.continuous.measurable.comp measurable_snd).aemeasurable
      (.of_forall fun z => bcf_abs f z.2)).2
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable, ← a3, ← l1,
      integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable, a0]
    rfl
  obtain ⟨b1, b2⟩ := joint_lint j1 j2 (Λ := fun z => F z.2) (hF.comp measurable_snd).aemeasurable
  obtain ⟨-, b3⟩ := joint_lint l1 l2 (Λ := fun z => ∫⁻ c, F c ∂rd k (shields z.2)) b1
  rw [b3, b2]
  conv_lhs => rw [← e]
  exact lintegral_map hF measurable_snd

/-! ### One wall changes -/

theorem wk_shields (hp : p.valid) (hk : ordinary k) {M : Curve} (hM : Middle M) : (wk k p M).map shields =
    (shieldLaw k .left (p.wall .left) M).prod (shieldLaw k .right (p.wall .right) M) := by
  have := ((fam hk).safe .left (p.wall .left) M (hp.1 _) hM).1
  have := ((fam hk).safe .right (p.wall .right) M (hp.1 _) hM).1
  exact (Measure.map_prod_map _ _ N8_1Fin.measurable_shield N8_1Fin.measurable_shield).symm

theorem shl_facts (hk : ordinary k) {u : Wall} (hu : u.valid) (s : Side) {M : Curve} (hM : Middle M) :
    IsProbabilityMeasure (shieldLaw k s u M) ∧ ∀ᵐ S ∂shieldLaw k s u M, (M, S) ∈ GS s := by
  obtain ⟨h1, h2⟩ := (fam hk).safe s u M hu hM
  refine ⟨(Measure.isProbabilityMeasure_map_iff N8_1Fin.measurable_shield.aemeasurable).2 h1, ?_⟩
  refine (ae_map_iff N8_1Fin.measurable_shield.aemeasurable
    ((measurableSet_gs s).preimage measurable_prodMk_left)).2 ?_
  exact h2.mono fun W hW => ⟨hM, N9_3Fin.shield_of hW⟩

theorem weak_lip {ν : ℕ → Measure Curve} {ν' : Measure Curve} (h : WeakFor Curve.fd atTop ν ν') {g : Curve → ℝ}
    (hg : LipT g) : Tendsto (fun n => ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂ν')) := by
  obtain ⟨⟨K, hK⟩, hC⟩ := hg
  refine h g (fun x ε hε => ?_) hC
  obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 hK.continuous x ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h2 := h1 y (by rw [dist_comm]; exact hy)
  rwa [Real.dist_eq, abs_sub_comm] at h2

/-- **The shields of a fixed path when one wall changes.** -/
theorem shK_lim (hk : ordinary k) (hp : p.valid) {q : ℕ → Profile} (hq : ∀ n, (q n).valid) {s₀ : Side}
    (ho : ∀ n, (q n).wall s₀.opp = p.wall s₀.opp) {M : Curve} (hM : Middle M)
    (hsl : (p.wall s₀).shieldLimit (fun n => (q n).wall s₀) k s₀ M) {H : Shields → ℝ}
    (hH : ContinuousOn H {S | (M, S) ∈ GP}) {C : ℝ} (hC : ∀ S, (M, S) ∈ GP → |H S| ≤ C) :
    Tendsto (fun n => ∫ W, H (shields W) ∂wk k (q n) M) atTop (𝓝 (∫ W, H (shields W) ∂wk k p M)) := by
  have hAB : {S : Shields | (M, S) ∈ GP} = {x | (M, x) ∈ GS .left} ×ˢ {y | (M, y) ∈ GS .right} := rfl
  have e : ∀ {p : Profile}, p.valid → ∫ W, H (shields W) ∂wk k p M =
      ∫ S, H S ∂(shieldLaw k .left (p.wall .left) M).prod (shieldLaw k .right (p.wall .right) M) := fun {p} hp => by
    rw [← wk_shields hp hk hM]
    refine (integral_map measurable_shields.aemeasurable ?_).symm
    have hP := wk_prob (fam hk) hp hM
    have : IsProbabilityMeasure ((wk k p M).map shields) :=
      (Measure.isProbabilityMeasure_map_iff measurable_shields.aemeasurable).2 hP
    refine (good_int (G := {S | (M, S) ∈ GP}) ?_ hH hC).aestronglyMeasurable
    exact (ae_map_iff measurable_shields.aemeasurable (measurableSet_gp.preimage measurable_prodMk_left)).2
      (wk_safe (fam hk) hp hM)
  rw [e hp]
  simp only [fun n => e (hq n)]
  have f1 := fun (p : Profile) (hp : p.valid) (s : Side) => shl_facts hk (hp.1 s) s hM
  have p1 : ∀ s, IsProbabilityMeasure (shieldLaw k s (p.wall s) M) := fun s => (f1 p hp s).1
  have p2 : ∀ n s, IsProbabilityMeasure (shieldLaw k s ((q n).wall s) M) := fun n s => (f1 _ (hq n) s).1
  cases s₀
  · have ho' : ∀ n, (q n).wall .right = p.wall .right := ho
    simp only [ho']
    exact prod_lim (fun g hg => weak_lip hsl hg) (fun n => (f1 _ (hq n) .left).2) (f1 _ hp .left).2
      (f1 _ hp .right).2 hH fun z hz => hC z hz
  · have ho' : ∀ n, (q n).wall .left = p.wall .left := ho
    simp only [ho']
    have h1 := prod_lim (fun g hg => weak_lip hsl hg) (fun n => (f1 _ (hq n) .right).2) (f1 _ hp .right).2
      (f1 _ hp .left).2 (H := H ∘ Prod.swap) (hH.comp continuous_swap.continuousOn fun z hz => ⟨hz.2, hz.1⟩)
      (C := C) fun z hz => hC _ ⟨hz.2, hz.1⟩
    simp only [Function.comp_def, integral_prod_swap] at h1
    exact h1

end IGBlueprint.Lib.N9_4Fin
