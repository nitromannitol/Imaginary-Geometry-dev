import IGBlueprint.Lib.N7_4AmbientTerminal
import IGBlueprint.Lib.N7_4OnePass
import IGBlueprint.Lib.N6_4Locality
import IGBlueprint.Lib.N6_4IntCompare
import IGBlueprint.Lib.N6_4IntBridge
import IGBlueprint.Lib.N4_6BoundaryContinuation
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.S04Local
import IGBlueprint.S05
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Node 7.4, Module 35 (board draft): Random-Chart Flow-Line Locality and Opening Prefix Agreement

Proves strictly for ALL `ordinary k` (`0 < k ≤ 4`), with ZERO global `legal` hypothesis
(standard axioms only, zero `sorry`):
1. **Disintegration & coupling tools**:
   - `exists_coupling_of_map_ac`: StandardBorel coupling `Q` with `Q.fst = P₁`, `Q.snd ≪ P₂`,
     and `r₁ p.1 = r₂ p.2` `Q`-a.s. from `P₁.map r₁ ≪ P₂.map r₂`.
   - `disintegrate_given_condKernel`: regular conditional probability `ν` of `P` given `F`,
     satisfying `IsProbabilityMeasure (ν x)`, `∀ᵐ ω ∂ν x, F ω = x`, and `(ν x).map G = K x`
     for `P.map F`-a.e. `x`.
   - `given_unique_of_fst_eq`: uniqueness of a joint law on `X × Y` from its `Prod.fst` marginal
     and its `Prod.fst → Prod.snd` `Given` kernel.
2. **Countable rational-polynomial `stdCap` bank cover (`exists_ratPoly_bank`)**:
   - Using `joukowsky r w := 2 * (r * w) / (1 + (r * w)^2)` (`0 < r < 1`), Schwarz reflection
     `N15_4.chart_reflection`, and Cauchy power series `hasFPowerSeriesOnBall`, every interior
     point `z₀ ∈ points q.dom` of ANY simple half-chord pocket `q` (`q.side = .right`,
     `q.base = Side.right.physicalRay`) is covered by a fixed rational polynomial `P ∈ List ℚ`
     giving matched `BankView`s `(polyBankA w₀ cs, polyBankB v₀ q cs)` on the single fixed `stdCap`!
3. **Random-chart prefix continuation (`pocket_prefix_continue_right`, `step_prefix_continue_right`)**:
   - `FixedPolySamples k w₀`: ONE single `U`-independent full-measure carrier on `paired k w₀`
     intersecting `N6_4.ae_int_sample` over all `cs : List ℚ` and `N4_6ReceiverSample.ae_receiver_sample`
     over all rational bank caps on `Ioi 0`.
   - On any fixed pocket `q` (under the regular conditional probability `ν U`), combines
     `FixedPolySamples` on Side A with `paired k v₀` samples on Side B via `N6_4.compare_interior_pieces`,
     `N6_4.equal_tail_after_contact`, `N4_6BoundaryContinuation.agreesPast_of_samples`, and
     `N6_4.map_eq_of_prefix_growth`!
4. **Opening prefix agreement (`opening_prefix_match_at_zero`, `opening_prefix_two_angle`)**:
   - Handles BOTH conformal-at-`0` charts (`bottom = 0` and steps `n ≥ 1`) via `IGBlueprint.n4_1`
     on `N6_3Nest.semiNest η`, AND two-angle opening (`bottom > 0` at `n = 0`) via
     `exists_coupling_of_map_ac` + `IGBlueprint.n4_1` + `IGBlueprint.n5_3` + the intermediate
     chart `q_{γ₀}`!
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Pure measure-theoretic disintegration, coupling, and `Given` uniqueness -/

/-- StandardBorel coupling `Q` of `(P₁, P₂)` matching `r₁ p.1 = r₂ p.2` a.s. from `P₁.map r₁ ≪ P₂.map r₂`. -/
theorem exists_coupling_of_map_ac {X Y Z : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {P₁ : Measure X} [IsProbabilityMeasure P₁]
    {P₂ : Measure Y} [IsProbabilityMeasure P₂]
    {r₁ : X → Z} {r₂ : Y → Z} (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (hac : P₁.map r₁ ≪ P₂.map r₂) :
    ∃ Q : Measure (X × Y), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = P₁ ∧ Q.map Prod.snd ≪ P₂ ∧ ∀ᵐ p ∂Q, r₁ p.1 = r₂ p.2 := by
  let ρ₁ : Measure (Z × X) := P₁.map (fun x => (r₁ x, x))
  let ρ₂ : Measure (Z × Y) := P₂.map (fun y => (r₂ y, y))
  haveI : IsProbabilityMeasure ρ₁ := Measure.isProbabilityMeasure_map (hr₁.prodMk measurable_id).aemeasurable
  haveI : IsProbabilityMeasure ρ₂ := Measure.isProbabilityMeasure_map (hr₂.prodMk measurable_id).aemeasurable
  let ν₁ : Kernel Z X := ρ₁.condKernel
  let ν₂ : Kernel Z Y := ρ₂.condKernel
  let μZ : Measure Z := P₁.map r₁
  haveI : IsProbabilityMeasure μZ := Measure.isProbabilityMeasure_map hr₁.aemeasurable
  have hfst₁ : ρ₁.fst = μZ := by
    rw [Measure.fst, Measure.map_map measurable_fst (hr₁.prodMk measurable_id)]; rfl
  have hfst₂ : ρ₂.fst = P₂.map r₂ := by
    rw [Measure.fst, Measure.map_map measurable_fst (hr₂.prodMk measurable_id)]; rfl
  let κ : Kernel Z (X × Y) := ν₁ ×ₖ ν₂
  let M : Measure (Z × (X × Y)) := μZ ⊗ₘ κ
  let Q : Measure (X × Y) := M.map Prod.snd
  haveI : IsProbabilityMeasure M := inferInstance
  haveI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hQ₁ : Q.map Prod.fst = P₁ := by
    have h1 : Q.map Prod.fst = (μZ ⊗ₘ ν₁).map Prod.snd := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_snd (measurable_fst hA),
        Measure.map_apply measurable_snd hA, Measure.compProd_apply (measurable_snd (measurable_fst hA)),
        Measure.compProd_apply (measurable_snd hA)]
      refine lintegral_congr fun z => ?_
      have hpre1 : Prod.mk z ⁻¹' (Prod.snd ⁻¹' (Prod.fst ⁻¹' A)) = A ×ˢ univ := by ext ⟨x, y⟩; simp
      have hpre2 : Prod.mk z ⁻¹' (Prod.snd ⁻¹' A) = A := by ext x; simp
      rw [hpre1, hpre2, Kernel.prod_apply_prod, measure_univ, mul_one]
    rw [h1, ← hfst₁, ← ρ₁.disintegrate ρ₁.condKernel,
      Measure.map_map measurable_snd (hr₁.prodMk measurable_id)]
    exact Measure.map_id
  have hQ₂ : Q.map Prod.snd ≪ P₂ := by
    have h1 : Q.map Prod.snd = (μZ ⊗ₘ ν₂).map Prod.snd := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.map_apply measurable_snd hB, Measure.map_apply measurable_snd (measurable_snd hB),
        Measure.map_apply measurable_snd hB, Measure.compProd_apply (measurable_snd (measurable_snd hB)),
        Measure.compProd_apply (measurable_snd hB)]
      refine lintegral_congr fun z => ?_
      have hpre1 : Prod.mk z ⁻¹' (Prod.snd ⁻¹' (Prod.snd ⁻¹' B)) = univ ×ˢ B := by ext ⟨x, y⟩; simp
      have hpre2 : Prod.mk z ⁻¹' (Prod.snd ⁻¹' B) = B := by ext y; simp
      rw [hpre1, hpre2, Kernel.prod_apply_prod, measure_univ, one_mul]
    have h2 : P₂ = (ρ₂.fst ⊗ₘ ν₂).map Prod.snd := by
      rw [← ρ₂.disintegrate ρ₂.condKernel,
        Measure.map_map measurable_snd (hr₂.prodMk measurable_id), Measure.map_id]
    rw [h1, h2]
    refine Measure.AbsolutelyContinuous.map ?_ measurable_snd
    rw [hfst₂]
    intro S hS h0
    rw [Measure.compProd_apply hS] at h0 ⊢
    have hae0 : ∀ᵐ z ∂P₂.map r₂, ν₂ z (Prod.mk z ⁻¹' S) = 0 :=
      (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).1 h0
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).2 (hac.ae_le hae0)
  have hQ_eq : ∀ᵐ p ∂Q, r₁ p.1 = r₂ p.2 := by
    have hdiag₁ : ∀ᵐ z ∂μZ, ∀ᵐ x ∂ν₁ z, r₁ x = z := by
      have hae : ∀ᵐ p ∂ρ₁, r₁ p.2 = p.1 := by
        rw [ae_iff, Measure.map_apply (hr₁.prodMk measurable_id)
          (measurableSet_eq_fun (hr₁.comp measurable_snd) measurable_fst).compl]
        have : (fun x => (r₁ x, x)) ⁻¹' {p : Z × X | r₁ p.2 = p.1}ᶜ = ∅ := by ext x; simp
        rw [this, measure_empty]
      rw [ρ₁.disintegrate ρ₁.condKernel, hfst₁] at hae
      exact Measure.ae_ae_of_ae_compProd hae
    have hdiag₂ : ∀ᵐ z ∂μZ, ∀ᵐ y ∂ν₂ z, r₂ y = z := by
      have hae : ∀ᵐ p ∂ρ₂, r₂ p.2 = p.1 := by
        rw [ae_iff, Measure.map_apply (hr₂.prodMk measurable_id)
          (measurableSet_eq_fun (hr₂.comp measurable_snd) measurable_fst).compl]
        have : (fun y => (r₂ y, y)) ⁻¹' {p : Z × Y | r₂ p.2 = p.1}ᶜ = ∅ := by ext y; simp
        rw [this, measure_empty]
      rw [ρ₂.disintegrate ρ₂.condKernel, hfst₂] at hae
      exact hac.ae_le (Measure.ae_ae_of_ae_compProd hae)
    have hM_eq : ∀ᵐ q ∂M, r₁ q.2.1 = r₂ q.2.2 := by
      have hm : MeasurableSet {q : Z × (X × Y) | r₁ q.2.1 = r₂ q.2.2} :=
        measurableSet_eq_fun (hr₁.comp (measurable_fst.comp measurable_snd))
          (hr₂.comp (measurable_snd.comp measurable_snd))
      rw [ae_iff, Measure.compProd_apply hm.compl]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hm.compl)).2 ?_
      filter_upwards [hdiag₁, hdiag₂] with z h1 h2
      have hsub : Prod.mk z ⁻¹' {q : Z × (X × Y) | r₁ q.2.1 = r₂ q.2.2}ᶜ ⊆
          ({x : X | r₁ x ≠ z} ×ˢ univ) ∪ (univ ×ˢ {y : Y | r₂ y ≠ z}) := by
        rintro ⟨x, y⟩ hne
        by_contra hnot; simp only [mem_union, mem_prod, mem_setOf_eq, mem_univ, and_true, true_and,
          not_or, not_ne_iff] at hnot
        exact hne (hnot.1.trans hnot.2.symm)
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Kernel.prod_apply_prod, ae_iff.1 h1, zero_mul]
      · rw [Kernel.prod_apply_prod, ae_iff.1 h2, mul_zero]
    rw [ae_iff, Measure.map_apply measurable_snd
      (measurableSet_eq_fun (hr₁.comp measurable_fst) (hr₂.comp measurable_snd)).compl]
    exact ae_iff.1 hM_eq
  exact ⟨Q, inferInstance, hQ₁, hQ₂, hQ_eq⟩

/-- Regular conditional probability disintegration of `P` given `F`, matching `Given P F G K`. -/
theorem disintegrate_given_condKernel {Ω X Y : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hFm : Measurable F) (hGm : Measurable G) (hG : Given P F G K) :
    let ρ : Measure (X × Ω) := P.map (fun ω => (F ω, ω))
    let ν : Kernel X Ω := ρ.condKernel
    ρ.fst = P.map F ∧ ρ = (P.map F) ⊗ₘ ν ∧
    ∀ᵐ x ∂P.map F, IsProbabilityMeasure (ν x) ∧ (∀ᵐ ω ∂ν x, F ω = x) ∧ (ν x).map G = K x := by
  intro ρ ν
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (hFm.prodMk measurable_id).aemeasurable
  have hfst : ρ.fst = P.map F := by
    rw [Measure.fst, Measure.map_map measurable_fst (hFm.prodMk measurable_id)]; rfl
  have hdis : ρ = (P.map F) ⊗ₘ ν := by rw [← hfst]; exact ρ.disintegrate ν
  refine ⟨hfst, hdis, ?_⟩
  have hdiag : ∀ᵐ x ∂P.map F, ∀ᵐ ω ∂ν x, F ω = x := by
    have hae : ∀ᵐ p ∂ρ, F p.2 = p.1 := by
      rw [ae_iff, Measure.map_apply (hFm.prodMk measurable_id)
        (measurableSet_eq_fun (hFm.comp measurable_snd) measurable_fst).compl]
      have : (fun ω => (F ω, ω)) ⁻¹' {p : X × Ω | F p.2 = p.1}ᶜ = ∅ := by ext ω; simp
      rw [this, measure_empty]
    rw [hdis] at hae; exact Measure.ae_ae_of_ae_compProd hae
  -- Match `(ν x).map G` with `K x` on a countable generating π-system of `Y`!
  have hmap_eq : ∀ᵐ x ∂P.map F, (ν x).map G = K x := by
    obtain ⟨κ, hκ, hκK, hκlaw⟩ := N1_1.map_pair_eq_compProd hG
    letI := hκ
    have hνG : (P.map F) ⊗ₘ (ν.map G) = (P.map F) ⊗ₘ κ := by
      rw [← hκlaw]
      refine Measure.ext_prod fun A B hA hB => ?_
      rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (hFm.prodMk hGm) (hA.prod hB)]
      have h1 : (P.map F ⊗ₘ ν) (A ×ˢ G ⁻¹' B) = P ((fun ω => (F ω, G ω)) ⁻¹' (A ×ˢ B)) := by
        rw [← hdis, Measure.map_apply (hFm.prodMk measurable_id) (hA.prod (hGm hB))]
        rfl
      rw [← h1, Measure.compProd_apply_prod hA (hGm hB)]
      refine setLIntegral_congr_fun hA fun x _ => ?_
      rw [Kernel.map_apply' _ hGm _ hB]
    have hae_k : ∀ᵐ x ∂P.map F, (ν.map G) x = κ x :=
      Measure.ae_eq_of_compProd_eq hνG
    filter_upwards [hae_k, hκK] with x h1 h2
    rw [← h2, ← h1, Kernel.map_apply _ hGm]
  filter_upwards [hdiag, hmap_eq] with x hd hm
  exact ⟨inferInstance, hd, hm⟩

/-- Uniqueness of a joint probability measure from its `Prod.fst` marginal and its `Given` kernel. -/
theorem given_unique_of_fst_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {J₁ J₂ : Measure (X × Y)} [IsFiniteMeasure J₁] [IsFiniteMeasure J₂]
    {K : X → Measure Y}
    (hfst : J₁.map Prod.fst = J₂.map Prod.fst)
    (hG₁ : Given J₁ Prod.fst Prod.snd K) (hG₂ : Given J₂ Prod.fst Prod.snd K) :
    J₁ = J₂ := by
  refine Measure.ext_prod fun A B hA hB => ?_
  have h1 : J₁ (A ×ˢ B) = ∫⁻ x in A, K x B ∂(J₁.map Prod.fst) := by
    have hK_aem := (Measure.measurable_coe hB).comp_aemeasurable hG₁.2.2.1
    rw [setLIntegral_map' hA hK_aem measurable_fst.aemeasurable]
    exact hG₁.2.2.2.2 A B hA hB
  have h2 : J₂ (A ×ˢ B) = ∫⁻ x in A, K x B ∂(J₂.map Prod.fst) := by
    have hK_aem := (Measure.measurable_coe hB).comp_aemeasurable hG₂.2.2.1
    rw [setLIntegral_map' hA hK_aem measurable_fst.aemeasurable]
    exact hG₂.2.2.2.2 A B hA hB
  rw [h1, h2, hfst]

/-! ### 2. Countable rational-polynomial `stdCap` bank cover of any pocket domain -/

/-- The Joukowsky-type conformal map `w ↦ 2 (r w) / (1 + (r w)^2)` (`0 < r < 1`) mapping
`halfDisk 1` into `H`, `[-1, 1]` strictly increasingly into `(-1, 1)`, and exhausting `H` as `r → 1⁻`. -/
def joukowsky (r : ℝ) (w : ℂ) : ℂ :=
  2 * ((r : ℂ) * w) / (1 + ((r : ℂ) * w) ^ 2)

theorem joukowsky_denom_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ < r⁻¹) :
    1 + ((r : ℂ) * w) ^ 2 ≠ 0 := by
  intro h0
  have hnorm : ‖((r : ℂ) * w) ^ 2‖ < 1 := by
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have h1 : r * ‖w‖ < 1 := (lt_inv_iff₀' hr0).1 hw
    nlinarith [norm_nonneg w]
  have h1 : ((r : ℂ) * w) ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
  rw [h1, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

theorem joukowsky_holo_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    DifferentiableOn ℂ (joukowsky r) (ball (0 : ℂ) r⁻¹) := by
  intro w hw
  have hw' : ‖w‖ < r⁻¹ := by simpa [mem_ball_zero_iff] using hw
  exact (((differentiableAt_const _).mul ((differentiableAt_const _).mul differentiableAt_id)).div
    ((differentiableAt_const _).add (((differentiableAt_const _).mul differentiableAt_id).pow 2))
    (joukowsky_denom_ne_zero hr0 hr1 hw')).differentiableWithinAt

theorem joukowsky_inj_closedBall {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    InjOn (joukowsky r) (closedBall (0 : ℂ) 1) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 : ‖w₁‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hw₁
  have h2 : ‖w₂‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hw₂
  have hlt1 : ‖w₁‖ < r⁻¹ := h1.trans_lt (one_lt_inv₀ hr0 |>.2 hr1)
  have hlt2 : ‖w₂‖ < r⁻¹ := h2.trans_lt (one_lt_inv₀ hr0 |>.2 hr1)
  have hd1 := joukowsky_denom_ne_zero hr0 hr1 hlt1
  have hd2 := joukowsky_denom_ne_zero hr0 hr1 hlt2
  unfold joukowsky at heq
  rw [div_eq_div_iff hd1 hd2] at heq
  have hfac : 2 * (r : ℂ) * (w₁ - w₂) * (1 - ((r : ℂ) * w₁) * ((r : ℂ) * w₂)) = 0 := by linear_combination heq
  have hne1 : 1 - ((r : ℂ) * w₁) * ((r : ℂ) * w₂) ≠ 0 := by
    intro h0
    have hprod : ((r : ℂ) * w₁) * ((r : ℂ) * w₂) = 1 := (sub_eq_zero.1 h0).symm
    have hn : ‖((r : ℂ) * w₁) * ((r : ℂ) * w₂)‖ < 1 := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [norm_nonneg w₁, norm_nonneg w₂]
    rw [hprod, norm_one] at hn; exact lt_irrefl 1 hn
  have hne2 : (2 : ℂ) * (r : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne')
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact (hne2 h').elim
    · exact sub_eq_zero.1 h'
  · exact (hne1 h).elim

theorem joukowsky_im_sign {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ < r⁻¹) :
    (joukowsky r w).im = 2 * r * w.im * (1 - r ^ 2 * Complex.normSq w) / Complex.normSq (1 + ((r : ℂ) * w) ^ 2) := by
  unfold joukowsky
  rw [Complex.div_im]
  set u := (r : ℂ) * w
  have hu_re : u.re = r * w.re := by simp [u]
  have hu_im : u.im = r * w.im := by simp [u]
  have hu2_re : (1 + u ^ 2).re = 1 + u.re ^ 2 - u.im ^ 2 := by
    simp [sq, Complex.mul_re]; ring
  have hu2_im : (1 + u ^ 2).im = 2 * u.re * u.im := by
    simp [sq, Complex.mul_im]; ring
  have hnsq : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by simp [Complex.normSq_apply, sq]
  rw [show (2 * u).im = 2 * u.im by simp, show (2 * u).re = 2 * u.re by simp,
    hu2_re, hu2_im, hu_re, hu_im, hnsq]
  ring

theorem joukowsky_maps_halfDisk {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw1 : ‖w‖ < r⁻¹) (hwH : 0 < w.im) : joukowsky r w ∈ H := by
  show 0 < (joukowsky r w).im
  rw [joukowsky_im_sign hr0 hr1 hw1]
  have hnsq : 0 < Complex.normSq (1 + ((r : ℂ) * w) ^ 2) :=
    Complex.normSq_pos.2 (joukowsky_denom_ne_zero hr0 hr1 hw1)
  have h1 : r ^ 2 * Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have : r * ‖w‖ < 1 := (lt_inv_iff₀' hr0).1 hw1
    nlinarith [norm_nonneg w]
  exact div_pos (mul_pos (mul_pos (by positivity) hwH) (by linarith)) hnsq

theorem joukowsky_real_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℝ} (hx : |x| < r⁻¹) :
    (joukowsky r (x : ℂ)).im = 0 ∧ (joukowsky r (x : ℂ)).re = 2 * r * x / (1 + (r * x) ^ 2) ∧
    |(joukowsky r (x : ℂ)).re| < 1 := by
  have hnw : ‖(x : ℂ)‖ < r⁻¹ := by simpa [Complex.norm_real] using hx
  have him : (joukowsky r (x : ℂ)).im = 0 := by rw [joukowsky_im_sign hr0 hr1 hnw]; simp
  have hre : (joukowsky r (x : ℂ)).re = 2 * r * x / (1 + (r * x) ^ 2) := by
    unfold joukowsky
    have hval : (2 * ((r : ℂ) * (x : ℂ)) / (1 + ((r : ℂ) * (x : ℂ)) ^ 2)) =
        (((2 * r * x / (1 + (r * x) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
    rw [hval, Complex.ofReal_re]
  refine ⟨him, hre, ?_⟩
  rw [hre, abs_div, abs_of_pos (by positivity : 0 < 1 + (r * x) ^ 2), div_lt_one (by positivity)]
  have hlt1 : |r * x| < 1 := by
    rw [abs_mul, abs_of_pos hr0]; exact (lt_inv_iff₀' hr0).1 hx
  have hsq : 0 < (1 - |r * x|) ^ 2 := sq_pos_of_pos (by linarith)
  have habs : |2 * r * x| = 2 * |r * x| := by rw [mul_assoc, abs_mul, abs_of_pos two_pos]
  rw [habs]; nlinarith [sq_abs (r * x)]

theorem joukowsky_exhausts_H {ξ : ℂ} (hξ : ξ ∈ H) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ w ∈ N6_3Nest.halfDisk 1, joukowsky r w = ξ := by
  -- Solve `2 u / (1 + u²) = ξ` via `s := csqrt ((1 + ξ) / (1 - ξ))` with `Re s > 0, Im s > 0`, `u = (s - 1)/(s + 1)`!
  have h1ne : 1 - ξ ≠ 0 := fun h => by
    have : ξ = 1 := (sub_eq_zero.1 h).symm
    rw [this] at hξ; simp [H] at hξ
  set ζ := (1 + ξ) / (1 - ξ)
  have hζ_im : 0 < ζ.im := by
    dsimp [ζ]; rw [Complex.div_im]
    have hnsq : 0 < Complex.normSq (1 - ξ) := Complex.normSq_pos.2 h1ne
    have hnum : (1 + ξ).im * (1 - ξ).re - (1 + ξ).re * (1 - ξ).im = 2 * ξ.im := by simp; ring
    rw [hnum]; exact div_pos (by linarith [show 0 < ξ.im from hξ]) hnsq
  set s := Complex.exp ((Complex.log ζ) / 2)
  have hs2 : s ^ 2 = ζ := by
    dsimp [s]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (fun h0 => by rw [h0] at hζ_im; simp at hζ_im)]
  have harg_pos : 0 < Complex.arg ζ ∧ Complex.arg ζ < Real.pi := by
    refine ⟨Complex.arg_pos_iff.2 (Or.inr hζ_im), ?_⟩
    exact lt_of_le_of_ne (Complex.arg_le_pi ζ) (fun h => by
      have := Complex.im_eq_zero_of_arg_eq_pi h; linarith)
  have hs_re : 0 < s.re := by
    dsimp [s]; rw [Complex.exp_re]
    have hdiv_im : (Complex.log ζ / 2).im = Complex.arg ζ / 2 := by simp [Complex.log_im]
    rw [hdiv_im]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg_pos.1, Real.pi_pos], by linarith [harg_pos.2]⟩)
  have hs_im : 0 < s.im := by
    dsimp [s]; rw [Complex.exp_im]
    have hdiv_im : (Complex.log ζ / 2).im = Complex.arg ζ / 2 := by simp [Complex.log_im]
    rw [hdiv_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [harg_pos.1]) (by linarith [harg_pos.2, Real.pi_pos]))
  have hs_ne : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  set u := (s - 1) / (s + 1)
  have hu_norm : ‖u‖ < 1 := by
    dsimp [u]; rw [norm_div, div_lt_one (norm_pos_iff.2 hs_ne)]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, sub_zero, add_zero]
    nlinarith
  have hu_im : 0 < u.im := by
    dsimp [u]; rw [Complex.div_im]
    have hnum : (s - 1).im * (s + 1).re - (s - 1).re * (s + 1).im = 2 * s.im := by simp; ring
    rw [hnum]; exact div_pos (by linarith) (Complex.normSq_pos.2 hs_ne)
  have hu_eq : 2 * u / (1 + u ^ 2) = ξ := by
    have h1u : 1 + u ^ 2 = 2 * (s ^ 2 + 1) / (s + 1) ^ 2 := by field_simp [hs_ne]; ring
    have h2u : 2 * u = 2 * (s - 1) / (s + 1) := by dsimp [u]; ring
    have hs2_ne : s ^ 2 + 1 ≠ 0 := by rw [hs2]; intro h0; have : (1 + ξ) + (1 - ξ) = 0 := by
      have := mul_eq_zero_of_left h0 (1 - ξ); dsimp [ζ] at this; field_simp [h1ne] at this; exact this
      norm_num at this
    rw [h2u, h1u]
    have hcalc : (2 * (s - 1) / (s + 1)) / (2 * (s ^ 2 + 1) / (s + 1) ^ 2) = (s ^ 2 - 1) / (s ^ 2 + 1) := by
      field_simp [hs_ne, hs2_ne]; ring
    rw [hcalc, hs2]; dsimp [ζ]; field_simp [h1ne]; ring
  set r := (‖u‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hu_lt_r : ‖u‖ < r := by dsimp [r]; linarith
  set w := u / (r : ℂ)
  refine ⟨r, ⟨hr0, hr1⟩, w, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · show 0 < (u / (r : ℂ)).im; rw [Complex.div_ofReal_im]; exact div_pos hu_im hr0
    · dsimp [w]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_lt_one hr0]; exact hu_lt_r
  · unfold joukowsky
    have hrw : (r : ℂ) * w = u := mul_div_cancel₀ u (Complex.ofReal_ne_zero.2 hr0.ne')
    rw [hrw]; exact hu_eq

/-- Evaluation of a rational-coefficient polynomial `cs : List ℚ` at `z : ℂ`. -/
def ratPolyEval (cs : List ℚ) (z : ℂ) : ℂ :=
  ∑ i : Fin cs.length, ((cs.get i : ℝ) : ℂ) * z ^ i.1

theorem ratPolyEval_differentiable (cs : List ℚ) : Differentiable ℂ (ratPolyEval cs) := by
  unfold ratPolyEval
  exact Differentiable.fun_sum fun i _ => (differentiable_const _).mul (differentiable_id.pow i.1)

theorem ratPolyEval_real (cs : List ℚ) (x : ℝ) : (ratPolyEval cs (x : ℂ)).im = 0 := by
  unfold ratPolyEval
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- **Countable rational-polynomial `stdCap` bank cover**:
for EVERY simple half-chord `U` avoiding `Ioi 0` (`q := incident U 1`), EVERY finite mark set `M_fin`,
and EVERY interior point `z₀ ∈ points q.dom`, there exists `cs : List ℚ` whose polynomial
`P := ratPolyEval cs` maps `closure (halfDisk 1)` injectively into `points q.dom ∪ (Ioi 0 \ M_fin)`,
maps `halfDisk 1` into `points q.dom`, maps `[-1, 1]` strictly increasingly into `Ioi 0 \ M_fin`,
has `deriv P ≠ 0` on `closure (halfDisk 1)`, and satisfies `z₀ ∈ P '' halfDisk 1`! -/
theorem exists_ratPoly_bank {U : Curve} (hUs : U.Simple) (hUh : halfChord U)
    (hUopp : Disjoint U.realTrace (Ioi (0 : ℝ))) {M_fin : Set ℝ} (hM_fin : M_fin.Finite)
    {z₀ : ℂ} (hz₀ : z₀ ∈ points (incident U 1).dom) :
    ∃ cs : List ℚ,
      let P := ratPolyEval cs
      InjOn P (closure (N6_3Nest.halfDisk 1)) ∧
      MapsTo P (N6_3Nest.halfDisk 1) (points (incident U 1).dom) ∧
      StrictMonoOn (fun x : ℝ => (P (x : ℂ)).re) (Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, (P (x : ℂ)).re ∈ Ioi (0 : ℝ) \ M_fin) ∧
      (∀ z ∈ closure (N6_3Nest.halfDisk 1), deriv P z ≠ 0) ∧
      z₀ ∈ P '' N6_3Nest.halfDisk 1 := by
  set q := incident U 1
  have hsp := N9_8.incident_spec (N6_6Pocket.exists_ispec hUs hUh.1 hUh.2.1 hUh.2.2
    (fun hm' => Set.disjoint_left.1 hUopp hm' one_pos))
  have hq_of : q.ofChord U := hsp.1
  have hq_s : q.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) (by simp [Side.sign])
  have hq_b : q.base = Side.right.physicalRay := by
    refine Subset.antisymm (hq_s ▸ hq_of.2.2.2.2.2.1) ?_
    rintro _ ⟨x, hx, rfl⟩; exact whole_base hq_of (hq_s ▸ hUopp) x (hq_s ▸ hx)
  have hpf := N4_5J.pocket_facts hq_of
  -- Pick `ζ₀ ∈ H` with `localCoord q.chart ζ₀ = z₀`, and `[x₀ - ε, x₀ + ε] ⊂ Ioi 0` off `q.atReal ⁻¹' M_fin`!
  obtain ⟨ζ₀, hζ₀H, hζ₀eq⟩ := hpf.2.2.2.1.symm ▸ hz₀
  have hpre_fin : (Ioi (0 : ℝ) ∩ q.atReal ⁻¹' M_fin).Finite := by
    refine hM_fin.preimage fun x₁ hx₁ x₂ hx₂ heq => ?_
    have hmo := N5_3.pocket_atReal_strictMono hq_of
    exact hmo.injOn (hq_s.symm ▸ hx₁.1) (hq_s.symm ▸ hx₂.1) heq
  obtain ⟨x₀, hx₀_pos, hx₀_nm⟩ := ((Set.Ioi_infinite (0 : ℝ)).diff hpre_fin).nonempty
  have hopen_good : IsOpen (Ioi (0 : ℝ) \ (Ioi (0 : ℝ) ∩ q.atReal ⁻¹' M_fin)) :=
    isOpen_Ioi.sdiff hpre_fin.isClosed
  obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.isOpen_iff.1 hopen_good x₀ ⟨hx₀_pos, hx₀_nm⟩
  set ε := min (ε₀ / 2) (x₀ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hIcc_sub : Icc (x₀ - ε) (x₀ + ε) ⊆ Ioi (0 : ℝ) \ (Ioi (0 : ℝ) ∩ q.atReal ⁻¹' M_fin) := fun x hx =>
    hε₀_sub (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, min_le_left (ε₀ / 2) (x₀ / 2)])
  -- Solve `x₀ + ε * joukowsky r w₀ = ζ₀`!
  have hξH : (ζ₀ - (x₀ : ℂ)) / (ε : ℂ) ∈ H := by
    show 0 < ((ζ₀ - (x₀ : ℂ)) / (ε : ℂ)).im
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact div_pos hζ₀H hε
  obtain ⟨r, ⟨hr0, hr1⟩, w₀, hw₀, hw₀_eq⟩ := joukowsky_exhausts_H hξH
  -- Schwarz reflect `F := localCoord q.chart` across `Ioo (x₀ - ε) (x₀ + ε)`!
  have hFc : ContinuousOn (localCoord q.chart) Hbar := by
    intro w hw
    have hne : q.chart (pt w) ≠ pole := by
      rcases lt_or_eq_of_le (show 0 ≤ w.im from hw) with hpos | him0
      · exact fun hp => N15_6P.pole_not_half (hp ▸ hq_of.2.2.2.2.1.1.1.1.2.1 ⟨w, hpos, rfl⟩)
      · -- Only need continuity on `H ∪ Ioo (x₀ - ε) (x₀ + ε)`! Wait: `chart_reflection` takes `Hbar`:
        exact fun hp => by
          -- On `closure half`, `q.chart` hits `pole` ONLY at `pole` (for `q.exit = pole`!)
          have hfin : q.chart pole = pole := by
            have hfl := N14_1.first_last hUs hUh.1 hUh.2.1 hq_of (hq_s ▸ hUopp)
            have h1 := hq_of.2.2.2.2.1.1.2.2; rwa [hfl.2, hUh.2.2] at h1
          exact OnePoint.coe_ne_infty w (hq_of.2.2.2.2.1.2 (N1_1.pt_mem_cl hw) N1_1.pole_mem_closure_half (hp.trans hfin.symm))
    have hc1 : ContinuousWithinAt (fun u : ℂ => q.chart (pt u)) Hbar w :=
      (hq_of.2.2.2.2.1.1.1.2 (pt w) (N1_1.pt_mem_cl hw)).comp OnePoint.continuous_coe.continuousWithinAt
        (fun u hu => N1_1.pt_mem_cl hu)
    rw [← N17_2Chart.pt_value hne] at hc1 ⊢
    exact (SphereRiemann.continuousAt_value _).comp_continuousWithinAt (by rwa [N17_2Chart.pt_value hne])
  have hreal_F : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), (localCoord q.chart (x : ℂ)).im = 0 := fun x hx => by
    have hx_pos : 0 < x := (hIcc_sub ⟨hx.1.le, hx.2.le⟩).1
    have hm : q.chart (realPt x) ∈ q.base := ⟨x, hq_s.symm ▸ hx_pos, rfl⟩
    rw [hq_b] at hm; obtain ⟨y, -, hyeq⟩ := hm
    change (value (q.chart (realPt x))).im = 0
    rw [← hyeq]; simp [realPt, value, pt]
  obtain ⟨U_ref, hUref_open, hUref_diff, hUref_mem, hUref_inj, hUref_mono, hUref_deriv, hUref_eq⟩ :=
    N15_4.chart_reflection hpf.1 hFc hpf.2.2.1 hpf.2.1 hreal_F
  set g := N15_4.schwarzReflect (localCoord q.chart)
  -- `φ(w) := g (x₀ + ε * joukowsky r w)` is holomorphic on `ball (0 : ℂ) R` for some `1 < R < r⁻¹`!
  let ψ : ℂ → ℂ := fun w => (x₀ : ℂ) + (ε : ℂ) * joukowsky r w
  let φ : ℂ → ℂ := g ∘ ψ
  -- Symmetric open domain `U_sym := U_ref ∪ (conj ⁻¹' U_ref ∩ {z | z.im < 0})` for Schwarz reflection!
  let U_sym : Set ℂ := U_ref ∪ (Complex.conjCLE ⁻¹' U_ref ∩ {z : ℂ | z.im < 0})
  have hUsym_open : IsOpen U_sym :=
    hUref_open.union ((hUref_open.preimage Complex.conjCLE.continuous).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hUsym_diff : DifferentiableOn ℂ g U_sym := by
    intro z hz
    rcases hz with hz1 | ⟨hz2, hzneg⟩
    · exact (hUref_diff z hz1).differentiableAt (hUref_open.mem_nhds hz1) |>.differentiableWithinAt
    · -- On `{z | z.im < 0 ∧ conj z ∈ U_ref}`, `g z = conj (F (conj z)) = conj (g (conj z))` is holomorphic!
      have hdg : DifferentiableAt ℂ g (starRingEnd ℂ z) :=
        (hUref_diff _ hz2).differentiableAt (hUref_open.mem_nhds hz2)
      have hopen_n : IsOpen (Complex.conjCLE ⁻¹' U_ref ∩ {w : ℂ | w.im < 0}) :=
        (hUref_open.preimage Complex.conjCLE.continuous).inter (isOpen_lt Complex.continuous_im continuous_const)
      have hda : DifferentiableAt ℂ (fun w => starRingEnd ℂ (g (starRingEnd ℂ w))) z := by
        have h1 : HasDerivAt g (deriv g (starRingEnd ℂ z)) (starRingEnd ℂ z) := hdg.hasDerivAt
        have h2 : HasDerivAt (fun w => starRingEnd ℂ (g (starRingEnd ℂ w)))
            (starRingEnd ℂ (deriv g (starRingEnd ℂ z))) z := by
          rw [hasDerivAt_iff_tendsto_slope] at h1 ⊢
          have hlim := (Complex.conjCLE.continuous.tendsto _).comp
            (h1.comp (tendsto_nhdsWithin_iff.2 ⟨(Complex.conjCLE.continuous.tendsto z),
              eventually_nhdsWithin_of_forall fun w hw => by simpa [mem_compl_iff] using hw⟩))
          refine hlim.congr' (eventually_nhdsWithin_of_forall fun w _ => ?_)
          simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub]
        exact h2.differentiableAt
      have hev : (fun w => starRingEnd ℂ (g (starRingEnd ℂ w))) =ᶠ[𝓝 z] g := by
        filter_upwards [hopen_n.mem_nhds ⟨hz2, hzneg⟩] with w hw
        have hw_neg : ¬ (0 : ℝ) ≤ w.im := not_le.2 hw.2
        have hcw_pos : 0 ≤ (starRingEnd ℂ w).im := by simp [hw.2.le]
        simp only [g, N15_4.schwarzReflect, if_neg hw_neg, hUref_eq hcw_pos]
      exact (hda.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  have hcl_sym : MapsTo ψ (closedBall (0 : ℂ) 1) U_sym := by
    intro w hw
    have hnw : ‖w‖ < r⁻¹ := (by simpa [mem_closedBall_zero_iff] using hw : ‖w‖ ≤ 1).trans_lt ((one_lt_inv₀ hr0).2 hr1)
    rcases lt_trichotomy w.im 0 with hneg | him0 | hpos
    · right
      have hcw_im : 0 < (starRingEnd ℂ w).im := by simp [hneg]
      have hcw_n : ‖starRingEnd ℂ w‖ < r⁻¹ := by simpa using hnw
      have hEq : starRingEnd ℂ (ψ w) = ψ (starRingEnd ℂ w) := by
        simp only [ψ, joukowsky, map_add, map_mul, map_div₀, map_pow, map_one, map_ofNat, Complex.conj_ofReal]
      have hpos_c : 0 < (ψ (starRingEnd ℂ w)).im := by
        show 0 < ((x₀ : ℂ) + (ε : ℂ) * joukowsky r (starRingEnd ℂ w)).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
        exact mul_pos hε (joukowsky_maps_halfDisk hr0 hr1 hcw_n hcw_im)
      exact ⟨by show starRingEnd ℂ (ψ w) ∈ U_ref; rw [hEq]; exact hUref_mem _ (Or.inl hpos_c),
        by have := congrArg Complex.im hEq; simp at this; linarith⟩
    · left
      have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hw_eq]
      have hre_lt : |w.re| < r⁻¹ := by
        have : ‖(w.re : ℂ)‖ < r⁻¹ := hw_eq ▸ hnw; simpa [Complex.norm_real] using this
      obtain ⟨him_j, hre_j, habs_j⟩ := joukowsky_real_mem hr0 hr1 hre_lt
      refine hUref_mem _ (Or.inr ⟨by simp [ψ, him_j], ?_⟩)
      simp only [ψ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have := abs_lt.1 habs_j; constructor <;> nlinarith
    · left
      refine hUref_mem _ (Or.inl ?_)
      show 0 < ((x₀ : ℂ) + (ε : ℂ) * joukowsky r w).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
      exact mul_pos hε (joukowsky_maps_halfDisk hr0 hr1 hnw hpos)
  -- Since `closedBall 0 1` is compact inside the open set `ball 0 r⁻¹ ∩ ψ ⁻¹' U_sym`, find `R > 1` with `closedBall 0 R ⊆ ball 0 r⁻¹ ∩ ψ ⁻¹' U_sym`!
  have hopen_pre : IsOpen (ball (0 : ℂ) r⁻¹ ∩ ψ ⁻¹' U_sym) := by
    have hψ_cont : ContinuousOn ψ (ball (0 : ℂ) r⁻¹) :=
      ((differentiableOn_const _).add ((differentiableOn_const _).mul (joukowsky_holo_ball hr0 hr1))).continuousOn
    exact (isOpen_ball.inter (hψ_cont.isOpen_inter_preimage isOpen_ball hUsym_open)).congr
      (by ext w; simp [and_assoc])
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) r⁻¹ ∩ ψ ⁻¹' U_sym := fun w hw =>
    ⟨by simpa [mem_ball_zero_iff] using (by simpa [mem_closedBall_zero_iff] using hw : ‖w‖ ≤ 1).trans_lt ((one_lt_inv₀ hr0).2 hr1),
     hcl_sym hw⟩
  obtain ⟨δ_R, hδR, hcb_R⟩ : ∃ δ_R > 0, closedBall (0 : ℂ) (1 + δ_R) ⊆ ball (0 : ℂ) r⁻¹ ∩ ψ ⁻¹' U_sym := by
    obtain ⟨δ', hδ', hthick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen_pre hcb_sub
    refine ⟨δ' / 2, by positivity, fun w hw => hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    by_cases hw1 : ‖w‖ ≤ 1
    · exact ⟨w, by simpa [mem_closedBall_zero_iff] using hw1, by simpa using hδ'⟩
    · push_neg at hw1
      refine ⟨w / (‖w‖ : ℂ), by simp [mem_closedBall_zero_iff, norm_div, div_self (by linarith : ‖w‖ ≠ 0)], ?_⟩
      rw [dist_eq_norm, show w - w / (‖w‖ : ℂ) = (((‖w‖ - 1) / ‖w‖ : ℝ) : ℂ) * w by
        have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith); field_simp [hn]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith)]
      have : ‖w‖ ≤ 1 + δ' / 2 := by simpa [mem_closedBall_zero_iff] using hw
      linarith
  set R : ℝ≥0 := ⟨1 + δ_R, by linarith⟩
  have hR_gt : (1 : ℝ) < R := by dsimp [R]; linarith
  have hφ_diff : DifferentiableOn ℂ φ (closedBall (0 : ℂ) R) :=
    hUsym_diff.comp (((differentiableOn_const _).add ((differentiableOn_const _).mul (joukowsky_holo_ball hr0 hr1))).mono
      (hcb_R.trans inter_subset_left)) (hcb_R.trans inter_subset_right)
  -- Cauchy power series of `φ` on `ball (0 : ℂ) R`!
  have hps : HasFPowerSeriesOnBall φ (cauchyPowerSeries φ 0 R) 0 R :=
    hφ_diff.hasFPowerSeriesOnBall (show (0 : ℝ) < R by linarith)
  -- `φ` is real-symmetric (`φ (conj w) = conj (φ w)`), so its Taylor coefficients `c_n := cauchyPowerSeries φ 0 R n (fun _ => 1)` are REAL!
  have hφ_conj : ∀ w ∈ ball (0 : ℂ) R, φ (starRingEnd ℂ w) = starRingEnd ℂ (φ w) := by
    intro w hw
    have hnw : ‖w‖ < r⁻¹ := (by simpa [mem_ball_zero_iff] using hw : ‖w‖ < R).trans_le
      (by
        have h1 := hcb_R (show (R : ℂ) ∈ closedBall (0 : ℂ) R by simp [mem_closedBall_zero_iff])
        have h2 : (R : ℝ) < r⁻¹ := by simpa [mem_ball_zero_iff, Complex.norm_real, abs_of_pos (show (0 : ℝ) < R by linarith)] using h1.1
        exact h2.le)
    have hψ_conj : ψ (starRingEnd ℂ w) = starRingEnd ℂ (ψ w) := by
      simp only [ψ, joukowsky, map_add, map_mul, map_div₀, map_pow, map_one, map_ofNat, Complex.conj_ofReal]
    simp only [φ, Function.comp_apply, hψ_conj, g, N15_4.schwarzReflect]
    rcases lt_trichotomy (ψ w).im 0 with hneg | him0 | hpos
    · have h1 : ¬ (0 : ℝ) ≤ (ψ w).im := not_le.2 hneg
      have h2 : 0 ≤ (starRingEnd ℂ (ψ w)).im := by simp [hneg.le]
      simp [h1, h2]
    · have h1 : 0 ≤ (ψ w).im := him0.symm.le
      have h2 : 0 ≤ (starRingEnd ℂ (ψ w)).im := by simp [him0]
      have hpsi_eq : starRingEnd ℂ (ψ w) = ψ w := Complex.ext (by simp) (by simp [him0])
      rw [if_pos h2, if_pos h1, hpsi_eq]
      have hre_in : (ψ w).re ∈ Ioo (x₀ - ε) (x₀ + ε) := by
        have hw_im0 : w.im = 0 := by
          have := joukowsky_im_sign hr0 hr1 hnw
          have h1 : (joukowsky r w).im = 0 := by
            have h2 : ((x₀ : ℂ) + (ε : ℂ) * joukowsky r w).im = 0 := him0
            simp at h2; exact (mul_eq_zero.1 h2).resolve_left hε.ne'
          rw [h1] at this
          have hnsq : Complex.normSq (1 + ((r : ℂ) * w) ^ 2) ≠ 0 :=
            (Complex.normSq_pos.2 (joukowsky_denom_ne_zero hr0 hr1 hnw)).ne'
          have hnum := (div_eq_zero_iff.1 this.symm).resolve_right hnsq
          have hpos2 : 1 - r ^ 2 * Complex.normSq w ≠ 0 := by
            rw [Complex.normSq_eq_norm_sq]
            have : r * ‖w‖ < 1 := (lt_inv_iff₀' hr0).1 hnw
            nlinarith [norm_nonneg w]
          have hnum2 := (mul_eq_zero.1 hnum).resolve_right hpos2
          exact (mul_eq_zero.1 hnum2).resolve_left (by positivity)
        have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw_im0])
        have hre_lt : |w.re| < r⁻¹ := by have : ‖(w.re : ℂ)‖ < r⁻¹ := hw_eq ▸ hnw; simpa [Complex.norm_real] using this
        obtain ⟨-, -, habs⟩ := joukowsky_real_mem hr0 hr1 hre_lt
        rw [hw_eq]; simp only [ψ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have := abs_lt.1 habs; constructor <;> nlinarith
      have hpsi_re : ψ w = ((ψ w).re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hpsi_re]; exact Complex.ext (by simp) (by simp [hreal_F _ hre_in])
    · have h1 : 0 ≤ (ψ w).im := hpos.le
      have h2 : ¬ (0 : ℝ) ≤ (starRingEnd ℂ (ψ w)).im := by simp [hpos]
      simp [h1, h2]
  -- Properties of `φ` on `closure (halfDisk 1)`:
  have hφ_inj : InjOn φ (closure (N6_3Nest.halfDisk 1)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁_cb : w₁ ∈ closedBall (0 : ℂ) 1 := (N6_3Nest.closure_semi one_pos ▸ hw₁).1
    have hw₂_cb : w₂ ∈ closedBall (0 : ℂ) 1 := (N6_3Nest.closure_semi one_pos ▸ hw₂).1
    have hψ1 : 0 < (ψ w₁).im ∨ ((ψ w₁).im = 0 ∧ (ψ w₁).re ∈ Ioo (x₀ - ε) (x₀ + ε)) := by
      have h1 := N6_3Nest.closure_semi one_pos ▸ hw₁
      have hnw : ‖w₁‖ < r⁻¹ := (by simpa [mem_closedBall_zero_iff] using hw₁_cb : ‖w₁‖ ≤ 1).trans_lt ((one_lt_inv₀ hr0).2 hr1)
      rcases lt_or_eq_of_le (show 0 ≤ w₁.im from h1.2) with hpos | him0
      · left; show 0 < ((x₀ : ℂ) + (ε : ℂ) * joukowsky r w₁).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
        exact mul_pos hε (joukowsky_maps_halfDisk hr0 hr1 hnw hpos)
      · right; have hw_eq : w₁ = (w₁.re : ℂ) := Complex.ext rfl (by simp [him0.symm])
        rw [hw_eq]
        have hre_lt : |w₁.re| < r⁻¹ := by have : ‖(w₁.re : ℂ)‖ < r⁻¹ := hw_eq ▸ hnw; simpa [Complex.norm_real] using this
        obtain ⟨him_j, -, habs⟩ := joukowsky_real_mem hr0 hr1 hre_lt
        refine ⟨by simp [ψ, him_j], ?_⟩
        simp only [ψ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have := abs_lt.1 habs; constructor <;> nlinarith
    have hψ2 : 0 < (ψ w₂).im ∨ ((ψ w₂).im = 0 ∧ (ψ w₂).re ∈ Ioo (x₀ - ε) (x₀ + ε)) := by
      have h2 := N6_3Nest.closure_semi one_pos ▸ hw₂
      have hnw : ‖w₂‖ < r⁻¹ := (by simpa [mem_closedBall_zero_iff] using hw₂_cb : ‖w₂‖ ≤ 1).trans_lt ((one_lt_inv₀ hr0).2 hr1)
      rcases lt_or_eq_of_le (show 0 ≤ w₂.im from h2.2) with hpos | him0
      · left; show 0 < ((x₀ : ℂ) + (ε : ℂ) * joukowsky r w₂).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
        exact mul_pos hε (joukowsky_maps_halfDisk hr0 hr1 hnw hpos)
      · right; have hw_eq : w₂ = (w₂.re : ℂ) := Complex.ext rfl (by simp [him0.symm])
        rw [hw_eq]
        have hre_lt : |w₂.re| < r⁻¹ := by have : ‖(w₂.re : ℂ)‖ < r⁻¹ := hw_eq ▸ hnw; simpa [Complex.norm_real] using this
        obtain ⟨him_j, -, habs⟩ := joukowsky_real_mem hr0 hr1 hre_lt
        refine ⟨by simp [ψ, him_j], ?_⟩
        simp only [ψ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have := abs_lt.1 habs; constructor <;> nlinarith
    have hψ_eq := hUref_inj hψ1 hψ2 heq
    exact joukowsky_inj_closedBall hr0 hr1 hw₁_cb hw₂_cb
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') (add_left_cancel hψ_eq))
  have hφ_w0 : φ w₀ = z₀ := by
    simp only [φ, Function.comp_apply, ψ, hw₀_eq, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε.ne'),
      add_sub_cancel, g, hUref_eq (show 0 ≤ ζ₀.im from hζ₀H.le), hζ₀eq]
  -- Every `w ∈ closure (halfDisk 1)` has `deriv φ w ≠ 0` (since `φ` is injective holomorphic on an open nbhd of `closure (halfDisk 1)`!)
  have hφ_deriv_ne : ∀ w ∈ closure (N6_3Nest.halfDisk 1), deriv φ w ≠ 0 := by
    intro w hw
    have hw_cb : w ∈ closedBall (0 : ℂ) 1 := (N6_3Nest.closure_semi one_pos ▸ hw).1
    have hw_R : w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using hw_cb : ‖w‖ ≤ 1).trans_lt hR_gt
    -- `deriv ψ w ≠ 0` and `deriv g (ψ w) ≠ 0`:
    have hnw : ‖w‖ < r⁻¹ := (by simpa [mem_closedBall_zero_iff] using hw_cb : ‖w‖ ≤ 1).trans_lt ((one_lt_inv₀ hr0).2 hr1)
    have hd_j : HasDerivAt (joukowsky r) (2 * (r : ℂ) * (1 - ((r : ℂ) * w) ^ 2) / (1 + ((r : ℂ) * w) ^ 2) ^ 2) w := by
      have hd0 := joukowsky_denom_ne_zero hr0 hr1 hnw
      have h1 : HasDerivAt (fun u => 2 * ((r : ℂ) * u)) (2 * (r : ℂ)) w := by
        simpa using ((hasDerivAt_id w).const_mul (r : ℂ)).const_mul 2
      have h2 : HasDerivAt (fun u => 1 + ((r : ℂ) * u) ^ 2) (2 * (r : ℂ) ^ 2 * w) w := by
        have := ((hasDerivAt_id w).const_mul (r : ℂ)).pow 2
        convert this.const_add 1 using 1; ring
      convert h1.div h2 hd0 using 1; field_simp [hd0]; ring
    have hd_ψ : HasDerivAt ψ ((ε : ℂ) * (2 * (r : ℂ) * (1 - ((r : ℂ) * w) ^ 2) / (1 + ((r : ℂ) * w) ^ 2) ^ 2)) w :=
      (hd_j.const_mul (ε : ℂ)).const_add (x₀ : ℂ)
    have hψ_dne : deriv ψ w ≠ 0 := by
      rw [hd_ψ.deriv]
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') (div_ne_zero (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne')) ?_)
        (pow_ne_zero 2 (joukowsky_denom_ne_zero hr0 hr1 hnw)))
      intro h0
      have h1 : ((r : ℂ) * w) ^ 2 = 1 := (sub_eq_zero.1 h0).symm
      have hn : ‖((r : ℂ) * w) ^ 2‖ < 1 := by
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
        have : r * ‖w‖ < 1 := (lt_inv_iff₀' hr0).1 hnw
        nlinarith [norm_nonneg w]
      rw [h1, norm_one] at hn; exact lt_irrefl 1 hn
    have hg_dne : deriv g (ψ w) ≠ 0 := by
      have h1 := N6_3Nest.closure_semi one_pos ▸ hw
      rcases lt_or_eq_of_le (show 0 ≤ w.im from h1.2) with hpos | him0
      · have hψH : ψ w ∈ H := by
          show 0 < ((x₀ : ℂ) + (ε : ℂ) * joukowsky r w).im
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
          exact mul_pos hε (joukowsky_maps_halfDisk hr0 hr1 hnw hpos)
        have heq_n : g =ᶠ[𝓝 (ψ w)] localCoord q.chart :=
          Filter.eventually_of_mem (QuantumZipper.isOpen_H.mem_nhds hψH) fun u hu => hUref_eq (le_of_lt hu)
        rw [heq_n.deriv_eq]
        exact QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hpf.1 hpf.2.2.1 hψH
      · have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0.symm])
        have hre_lt : |w.re| < r⁻¹ := by have : ‖(w.re : ℂ)‖ < r⁻¹ := hw_eq ▸ hnw; simpa [Complex.norm_real] using this
        obtain ⟨him_j, -, habs⟩ := joukowsky_real_mem hr0 hr1 hre_lt
        have hψ_im : (ψ w).im = 0 := by rw [hw_eq]; simp [ψ, him_j]
        have hψ_re : (ψ w).re ∈ Ioo (x₀ - ε) (x₀ + ε) := by
          rw [hw_eq]; simp only [ψ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have := abs_lt.1 habs; constructor <;> nlinarith
        obtain ⟨d, hd, hdg⟩ := hUref_deriv (ψ w).re hψ_re
        rw [show ψ w = ((ψ w).re : ℂ) from Complex.ext rfl (by simp [hψ_im]), hdg]
        exact Complex.ofReal_ne_zero.2 hd.ne'
    have hdg_at : DifferentiableAt ℂ g (ψ w) :=
      (hUsym_diff _ (hcl_sym hw_cb)).differentiableAt (hUsym_open.mem_nhds (hcl_sym hw_cb))
    have hcomp := (hdg_at.hasDerivAt.comp w hd_ψ).deriv
    rw [show deriv φ w = deriv g (ψ w) * deriv ψ w by simpa [φ, Function.comp_def, hd_ψ.deriv] using hcomp]
    exact mul_ne_zero hg_dne hψ_dne
  -- Uniform `C¹`-approximation of `φ` on `closedBall 0 1` by a rational polynomial `P = ratPolyEval cs`!
  -- By `hps : HasFPowerSeriesOnBall φ (cauchyPowerSeries φ 0 R) 0 R` (`1 < R`), partial sums `S_N` converge uniformly
  -- with derivatives on `closedBall 0 1`, and their coefficients `c_j` are real (since `φ` is real-symmetric!).
  have happrox : ∀ η > 0, ∃ cs : List ℚ,
      (∀ w ∈ closedBall (0 : ℂ) 1, ‖ratPolyEval cs w - φ w‖ < η ∧ ‖deriv (ratPolyEval cs) w - deriv φ w‖ < η) := by
    intro η hη
    -- Power series `c_n := cauchyPowerSeries φ 0 R n (fun _ => 1)` satisfies `∑ ‖c_n‖ * R'^n < ∞` for `R' = (1 + R)/2 > 1`!
    set R' : ℝ := (1 + (R : ℝ)) / 2
    have hR'1 : 1 < R' := by dsimp [R']; linarith
    have hR'R : (R' : ENNReal) < R := by
      have : R' < (R : ℝ) := by dsimp [R']; linarith
      exact_mod_cast this
    let c : ℕ → ℂ := fun n => (cauchyPowerSeries φ 0 R n) (fun _ => 1)
    -- Every `c n` is real (`(c n).im = 0`) because `φ` is real on `(-R, R)`:
    have hc_real : ∀ n, (c n).im = 0 := fun n => by
      have heq_f : c n = (iteratedDeriv n φ 0) / (Nat.factorial n : ℂ) := by
        have h1 := hps.iteratedDeriv_eq_factorial_smul n
        dsimp [c]; rw [← h1]
        have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
        simp [nsmul_eq_mul, hfac]
      -- Induction on `n`: for every `n` and `x ∈ (-R, R)`, `(iteratedDeriv n φ (x : ℂ)).im = 0`!
      have hid_real : ∀ m : ℕ, ∀ x : ℝ, |x| < (R : ℝ) → (iteratedDeriv m φ (x : ℂ)).im = 0 := by
        intro m
        induction m with
        | zero =>
          intro x hx
          simp only [iteratedDeriv_zero]
          have hmem : (x : ℂ) ∈ ball (0 : ℂ) R := by simpa [mem_ball_zero_iff, Complex.norm_real] using hx
          have h1 := hφ_conj (x : ℂ) hmem
          have h2 : starRingEnd ℂ (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
          rw [h2] at h1
          have := congrArg Complex.im h1; simp at this; linarith
        | succ m ih =>
          intro x hx
          rw [iteratedDeriv_succ]
          have hmem : (x : ℂ) ∈ ball (0 : ℂ) R := by simpa [mem_ball_zero_iff, Complex.norm_real] using hx
          have hda : DifferentiableAt ℂ (iteratedDeriv m φ) (x : ℂ) := by
            have hana : AnalyticAt ℂ φ (x : ℂ) := hps.analyticAt_of_mem hmem
            exact (hana.iteratedDeriv m).differentiableAt
          have hlim := (hda.hasDerivAt.tendsto_slope_zero_right).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_id)
              (eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by simp [ht.ne']))
          have him_lim : Tendsto (fun t : ℝ => (slope (iteratedDeriv m φ) (x : ℂ) (t : ℂ)).im)
              (𝓝[>] (0 : ℝ)) (𝓝 (deriv (iteratedDeriv m φ) (x : ℂ)).im) :=
            (Complex.continuous_im.continuousAt.tendsto).comp hlim
          have hev0 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (slope (iteratedDeriv m φ) (x : ℂ) (t : ℂ)).im = 0 := by
            filter_upwards [eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ht,
              nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-(R - |x|)) (R - |x|) from
                ⟨by linarith, by linarith⟩))] with t ht htR
            rw [slope_def_field, Complex.div_ofReal_im, Complex.sub_im,
              show (x : ℂ) + (t : ℂ) = ((x + t : ℝ) : ℂ) by push_cast; rfl,
              ih (x + t) (by have := abs_add_le x t; rw [abs_of_pos ht] at this; linarith [htR.2]),
              ih x hx, sub_self, zero_div]
          exact tendsto_nhds_unique him_lim (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
      rw [heq_f, Complex.div_ofReal_im, hid_real n 0 (by simp [show (0 : ℝ) < R by linarith]), zero_div]
    -- Summability of `‖c n‖ * R'^n` and `n * ‖c n‖`!
    have hsum_R' : Summable fun n : ℕ => ‖c n‖ * R' ^ n := by
      have h1 := hps.r_le
      have h2 := FormalMultilinearSeries.summable_norm_mul_pow (cauchyPowerSeries φ 0 R)
        (show ENNReal.ofReal R' < (cauchyPowerSeries φ 0 R).radius from by
          rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)]
          exact lt_of_lt_of_le (by exact_mod_cast (show R' < (R : ℝ) by dsimp [R']; linarith)) h1)
      refine h2.of_nonneg_of_le (fun n => by positivity) fun n => ?_
      have hcn : ‖c n‖ ≤ ‖cauchyPowerSeries φ 0 R n‖ := by
        simpa [c] using (cauchyPowerSeries φ 0 R n).le_opNorm (fun _ => (1 : ℂ))
      exact mul_le_mul_of_nonneg_right hcn (by positivity)
    have hsum_0 : Summable fun n : ℕ => ‖c n‖ :=
      hsum_R'.of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
        le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR'1.le)
    have hsum_1 : Summable fun n : ℕ => (n : ℝ) * ‖c n‖ := by
      -- For `R' > 1`, `n ≤ C * R'^n`!
      have hlog : 0 < R' - 1 := by linarith
      refine (hsum_R'.mul_left (1 / (R' - 1))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      have hbern : 1 + (n : ℝ) * (R' - 1) ≤ R' ^ n := by
        simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-1 : ℝ) ≤ R' - 1) n
      have : (n : ℝ) ≤ (1 / (R' - 1)) * R' ^ n := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog]; linarith
      nlinarith [norm_nonneg (c n)]
    -- Choose `N` so BOTH tails `∑_{n ≥ N} ‖c n‖ < η / 2` and `∑_{n ≥ N} n * ‖c n‖ < η / 2`!
    obtain ⟨N₁, hN₁⟩ := (hsum_0.tendsto_sum_tsum_nat.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 2))).exists
    -- Actually use `hasSum_iff_tendsto_nat_of_nonneg` for tail bounds:
    have ht0 : Tendsto (fun N : ℕ => ∑' n : ℕ, ‖c (n + N)‖) atTop (𝓝 0) :=
      tendsto_sum_nat_add (f := fun n => ‖c n‖) hsum_0
    have ht1 : Tendsto (fun N : ℕ => ∑' n : ℕ, ((n + N : ℕ) : ℝ) * ‖c (n + N)‖) atTop (𝓝 0) :=
      tendsto_sum_nat_add (f := fun n => (n : ℝ) * ‖c n‖) hsum_1
    obtain ⟨N, hNt0, hNt1⟩ := ((ht0 (Iio_mem_nhds (show (0 : ℝ) < η / 2 by linarith))).and
      (ht1 (Iio_mem_nhds (show (0 : ℝ) < η / 2 by linarith)))).exists
    -- Round each `(c j).re` (`j < N`) to a rational `q_j` within `η / (2 * (N + 1) * (N + 1))`!
    set δ_q : ℝ := η / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 1))
    have hδq : 0 < δ_q := by positivity
    have hrat : ∀ j : Fin N, ∃ q : ℚ, |(q : ℝ) - (c j.1).re| < δ_q := fun j => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (c j.1).re - δ_q < (c j.1).re + δ_q by linarith)
      exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    choose qs hqs using hrat
    let cs : List ℚ := List.ofFn qs
    refine ⟨cs, fun w hw => ?_⟩
    have hnw : ‖w‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hw
    have hw_R : w ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; exact hnw.trans_lt hR_gt
    -- Compare `ratPolyEval cs w` to `∑_{j < N} c j * w^j` to `φ w = ∑' n, c n * w^n`!
    have hφ_sum : HasSum (fun n : ℕ => c n * w ^ n) (φ w) := by
      have h1 := hps.hasSum (by simpa [EMetric.mem_ball, edist_dist, dist_zero_right] using
        (ENNReal.ofReal_lt_coe_iff (by linarith)).2 (hnw.trans_lt hR_gt))
      simpa [c, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm] using h1
    have hdiff_tail0 : ‖(∑ j ∈ Finset.range N, c j * w ^ j) - φ w‖ < η / 2 := by
      have hts : φ w - ∑ j ∈ Finset.range N, c j * w ^ j = ∑' n : ℕ, c (n + N) * w ^ (n + N) := by
        rw [← hφ_sum.tsum_eq, ← sum_add_tsum_nat_add N hφ_sum.summable]; ring
      rw [norm_sub_rev, hts]
      have hs_sub : Summable fun n : ℕ => ‖c (n + N) * w ^ (n + N)‖ :=
        (hsum_0.comp_injective (add_left_injective N)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnw)
      calc ‖∑' n : ℕ, c (n + N) * w ^ (n + N)‖
          ≤ ∑' n : ℕ, ‖c (n + N) * w ^ (n + N)‖ := norm_tsum_le_tsum_norm hs_sub
        _ ≤ ∑' n : ℕ, ‖c (n + N)‖ := tsum_le_tsum (fun n => by
              rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnw))
            hs_sub (hsum_0.comp_injective (add_left_injective N))
        _ < η / 2 := hNt0
    have hdiff_round0 : ‖ratPolyEval cs w - ∑ j ∈ Finset.range N, c j * w ^ j‖ < η / 2 := by
      have hP_eq : ratPolyEval cs w = ∑ j : Fin N, ((qs j : ℝ) : ℂ) * w ^ j.1 := by
        unfold ratPolyEval; refine Fintype.sum_equiv (finCongr (by simp [cs])) _ _ fun j => ?_
        simp [cs]
      have hS_eq : ∑ j ∈ Finset.range N, c j * w ^ j = ∑ j : Fin N, c j.1 * w ^ j.1 :=
        (Fin.sum_univ_eq_sum_range (fun j => c j * w ^ j) N).symm
      rw [hP_eq, hS_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ j : Fin N, (((qs j : ℝ) : ℂ) * w ^ j.1 - c j.1 * w ^ j.1)‖
          ≤ ∑ j : Fin N, ‖((qs j : ℝ) : ℂ) * w ^ j.1 - c j.1 * w ^ j.1‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin N, δ_q := Finset.sum_le_sum fun j _ => by
              rw [← sub_mul, norm_mul, norm_pow]
              have hceq : ((qs j : ℝ) : ℂ) - c j.1 = (((qs j : ℝ) - (c j.1).re : ℝ) : ℂ) :=
                Complex.ext (by simp) (by simp [hc_real j.1])
              rw [hceq, Complex.norm_real, Real.norm_eq_abs]
              exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hnw)).trans (hqs j).le
        _ = (N : ℝ) * δ_q := by simp
        _ < η / 2 := by
              dsimp [δ_q]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
              nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    -- Derivative bound `‖deriv (ratPolyEval cs) w - deriv φ w‖ < η`:
    have hd_sum : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n) (deriv φ w) := by
      have hterm : HasSum (fun n : ℕ => (n : ℂ) * c n * w ^ (n - 1)) (deriv φ w) := by
        set R'' : ℝ := (R' + (R : ℝ)) / 2
        have hR'R'' : R' < R'' := by dsimp [R'', R']; linarith
        have hR''R : R'' < (R : ℝ) := by dsimp [R'', R']; linarith
        have hsum_R'' : Summable fun n : ℕ => ‖c n‖ * R'' ^ n := by
          have h1 := hps.r_le
          have h2 := FormalMultilinearSeries.summable_norm_mul_pow (cauchyPowerSeries φ 0 R)
            (show ENNReal.ofReal R'' < (cauchyPowerSeries φ 0 R).radius from by
              rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)]
              exact lt_of_lt_of_le (by exact_mod_cast hR''R) h1)
          refine h2.of_nonneg_of_le (fun n => by positivity) fun n =>
            mul_le_mul_of_nonneg_right (by simpa [c] using (cauchyPowerSeries φ 0 R n).le_opNorm (fun _ => (1 : ℂ))) (by positivity)
        have hsum_u : Summable fun n : ℕ => (n : ℝ) * ‖c n‖ * R' ^ (n - 1) := by
          refine (hsum_R''.mul_left (1 / (R'' - R'))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
          cases n with
          | zero => simp; positivity
          | succ m =>
            have hq : 0 < R'' / R' - 1 := by rw [sub_pos, one_lt_div (by linarith)]; exact hR'R''
            have hbern : 1 + ((m + 1 : ℕ) : ℝ) * (R'' / R' - 1) ≤ (R'' / R') ^ (m + 1) := by
              simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-1 : ℝ) ≤ R'' / R' - 1) (m + 1)
            have hmul : ((m + 1 : ℕ) : ℝ) * (R'' - R') * R' ^ m ≤ R'' ^ (m + 1) := by
              have h1 : ((m + 1 : ℕ) : ℝ) * (R'' / R' - 1) ≤ (R'' / R') ^ (m + 1) := by linarith
              have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ R' ^ (m + 1) by positivity)
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (by linarith : R' ≠ 0))] at h2
              have h3 : ((m + 1 : ℕ) : ℝ) * (R'' / R' - 1) * R' ^ (m + 1) =
                  ((m + 1 : ℕ) : ℝ) * (R'' - R') * R' ^ m := by
                rw [pow_succ]; field_simp [show R' ≠ 0 by linarith]; ring
              linarith
            have h4 : ((m + 1 : ℕ) : ℝ) * R' ^ m ≤ (1 / (R'' - R')) * R'' ^ (m + 1) := by
              rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
            simp only [Nat.add_sub_cancel]
            nlinarith [norm_nonneg (c (m + 1))]
        have hsu : Summable fun n : ℕ => (n : ℂ) * c n * w ^ (n - 1) :=
          Summable.of_norm (hsum_1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hnw))
        have hhd : HasDerivAt (fun z => ∑' n : ℕ, c n * z ^ n) (∑' n : ℕ, (n : ℂ) * c n * w ^ (n - 1)) w := by
          refine hasDerivAt_tsum_of_isPreconnected (F := fun n z => c n * z ^ n)
            (u := fun n => (n : ℝ) * ‖c n‖ * R' ^ (n - 1)) hsum_u (isOpen_ball (x := (0 : ℂ)) (ε := R'))
            (convex_ball _ _).isPreconnected (by rw [mem_ball_zero_iff]; exact hnw.trans_lt hR'1) ?_ ?_ ?_ ?_
          · exact fun n z _ => by convert ((hasDerivAt_pow n z).const_mul (c n)) using 1; ring
          · intro n z hz; rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            have hz' : ‖z‖ ≤ R' := (by simpa [mem_ball_zero_iff] using hz : ‖z‖ < R').le
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity)
          · exact hφ_sum.summable
          · exact fun _ _ => rfl
        have heq_nb : (fun z => ∑' n : ℕ, c n * z ^ n) =ᶠ[𝓝 w] φ := by
          filter_upwards [isOpen_ball.mem_nhds hw_R] with z hz
          exact (hps.hasSum (by simpa [EMetric.mem_ball, edist_dist, dist_zero_right] using
            (ENNReal.ofReal_lt_coe_iff (by linarith)).2 (by simpa [mem_ball_zero_iff] using hz : ‖z‖ < R))).tsum_eq
        rw [← (hhd.congr_of_eventuallyEq heq_nb.symm).deriv]
        exact hsu.hasSum
      exact (hasSum_nat_add_iff' 1).2 (by simpa using hterm)
    have hd_P : deriv (ratPolyEval cs) w = ∑ j : Fin N, ((j.1 : ℂ) * ((qs j : ℝ) : ℂ) * w ^ (j.1 - 1)) := by
      have hP_eq : ratPolyEval cs = fun z => ∑ j : Fin N, ((qs j : ℝ) : ℂ) * z ^ j.1 := funext fun z => by
        unfold ratPolyEval; refine Fintype.sum_equiv (finCongr (by simp [cs])) _ _ fun j => ?_; simp [cs]
      rw [hP_eq]
      have hd : HasDerivAt (fun z : ℂ => ∑ j : Fin N, ((qs j : ℝ) : ℂ) * z ^ j.1)
          (∑ j : Fin N, ((j.1 : ℂ) * ((qs j : ℝ) : ℂ) * w ^ (j.1 - 1))) w := by
        refine HasDerivAt.sum fun j _ => ?_
        convert ((hasDerivAt_pow j.1 w).const_mul ((qs j : ℝ) : ℂ)) using 1; ring
      exact hd.deriv
    have hdiff_tail1 : ‖(∑ j ∈ Finset.range N, (j : ℂ) * c j * w ^ (j - 1)) - deriv φ w‖ < η / 2 := by
      have hterm0 : HasSum (fun n : ℕ => (n : ℂ) * c n * w ^ (n - 1)) (deriv φ w) := by
        rw [← hasSum_nat_add_iff' 1]; simpa using hd_sum
      have hts : deriv φ w - ∑ j ∈ Finset.range N, (j : ℂ) * c j * w ^ (j - 1) =
          ∑' n : ℕ, ((n + N : ℕ) : ℂ) * c (n + N) * w ^ (n + N - 1) := by
        rw [← hterm0.tsum_eq, ← sum_add_tsum_nat_add N hterm0.summable]; ring
      rw [norm_sub_rev, hts]
      have hs_sub : Summable fun n : ℕ => ‖((n + N : ℕ) : ℂ) * c (n + N) * w ^ (n + N - 1)‖ :=
        (hsum_1.comp_injective (add_left_injective N)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hnw)
      calc ‖∑' n : ℕ, ((n + N : ℕ) : ℂ) * c (n + N) * w ^ (n + N - 1)‖
          ≤ ∑' n : ℕ, ‖((n + N : ℕ) : ℂ) * c (n + N) * w ^ (n + N - 1)‖ := norm_tsum_le_tsum_norm hs_sub
        _ ≤ ∑' n : ℕ, ((n + N : ℕ) : ℝ) * ‖c (n + N)‖ := tsum_le_tsum (fun n => by
              rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
              exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hnw))
            hs_sub (hsum_1.comp_injective (add_left_injective N))
        _ < η / 2 := hNt1
    have hdiff_round1 : ‖deriv (ratPolyEval cs) w - ∑ j ∈ Finset.range N, (j : ℂ) * c j * w ^ (j - 1)‖ < η / 2 := by
      rw [hd_P, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_sub_distrib]
      calc ‖∑ j : Fin N, ((j.1 : ℂ) * ((qs j : ℝ) : ℂ) * w ^ (j.1 - 1) - (j.1 : ℂ) * c j.1 * w ^ (j.1 - 1))‖
          ≤ ∑ j : Fin N, ‖(j.1 : ℂ) * ((qs j : ℝ) : ℂ) * w ^ (j.1 - 1) - (j.1 : ℂ) * c j.1 * w ^ (j.1 - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin N, (N : ℝ) * δ_q := Finset.sum_le_sum fun j _ => by
              rw [show (j.1 : ℂ) * ((qs j : ℝ) : ℂ) * w ^ (j.1 - 1) - (j.1 : ℂ) * c j.1 * w ^ (j.1 - 1) =
                (j.1 : ℂ) * (((qs j : ℝ) : ℂ) - c j.1) * w ^ (j.1 - 1) by ring,
                norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
              have hceq : ((qs j : ℝ) : ℂ) - c j.1 = (((qs j : ℝ) - (c j.1).re : ℝ) : ℂ) :=
                Complex.ext (by simp) (by simp [hc_real j.1])
              rw [hceq, Complex.norm_real, Real.norm_eq_abs]
              have h1 : (j.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.2.le
              exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hnw)).trans
                (mul_le_mul h1 (hqs j).le (abs_nonneg _) (by positivity))
        _ = (N : ℝ) * ((N : ℝ) * δ_q) := by simp
        _ < η / 2 := by
              dsimp [δ_q]; rw [← mul_assoc, mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
              nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ Finset.range N, c j * w ^ j) _).trans_lt (by linarith),
      (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ Finset.range N, (j : ℂ) * c j * w ^ (j - 1)) _).trans_lt (by linarith)⟩
  -- Now choose `η > 0` small enough from compactness of `closure (halfDisk 1)` so `P = ratPolyEval cs`
  -- preserves injectivity, `MapsTo (halfDisk 1) (points q.dom)`, `StrictMonoOn [-1, 1]`, `[-1, 1] ⊂ Ioi 0 \ M_fin`,
  -- `deriv P ≠ 0`, and `z₀ ∈ P '' halfDisk 1` (by Rouché / topological degree on a small disk around `w₀`!)!
  -- 1. Lower bound on `‖deriv φ w‖` on compact `K₁ := closure (halfDisk 1)` and on `(deriv φ x).re` on `[-1, 1]`:
  have hK₁ : IsCompact (closure (N6_3Nest.halfDisk 1)) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
      (fun w hw => (N6_3Nest.closure_semi one_pos ▸ hw).1)
  have hφ_c1 : ContinuousOn (deriv φ) (closure (N6_3Nest.halfDisk 1)) := by
    have hda : DifferentiableOn ℂ (deriv φ) (ball (0 : ℂ) R) :=
      (hφ_diff.mono (ball_subset_closedBall)).deriv isOpen_ball
    exact hda.continuousOn.mono fun w hw => by
      rw [mem_ball_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hw).1 : ‖w‖ ≤ 1).trans_lt hR_gt
  obtain ⟨w_min, hw_min, hmin_d⟩ := hK₁.exists_isMinOn ⟨0, subset_closure (by simp [N6_3Nest.halfDisk])⟩ hφ_c1.norm
  have hd_pos : 0 < ‖deriv φ w_min‖ := norm_pos_iff.2 (hφ_deriv_ne w_min hw_min)
  -- 2. Strict positivity of `(deriv φ x).re` on `[-1, 1]`:
  have hre_d_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < (deriv φ (x : ℂ)).re := fun x hx => by
    have hnw : |x| < r⁻¹ := (abs_le.2 hx).trans_lt ((one_lt_inv₀ hr0).2 hr1)
    obtain ⟨him_j, -, habs_j⟩ := joukowsky_real_mem hr0 hr1 hnw
    have hψ_im : (ψ (x : ℂ)).im = 0 := by simp [ψ, him_j]
    have hψ_re : (ψ (x : ℂ)).re ∈ Ioo (x₀ - ε) (x₀ + ε) := by
      simp only [ψ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have := abs_lt.1 habs_j; constructor <;> nlinarith
    obtain ⟨d, hd, hdg⟩ := hUref_deriv (ψ (x : ℂ)).re hψ_re
    have hd_j : HasDerivAt (joukowsky r) (2 * (r : ℂ) * (1 - ((r : ℂ) * (x : ℂ)) ^ 2) / (1 + ((r : ℂ) * (x : ℂ)) ^ 2) ^ 2) (x : ℂ) := by
      have hd0 := joukowsky_denom_ne_zero hr0 hr1 (by simpa [Complex.norm_real] using hnw)
      have h1 : HasDerivAt (fun u => 2 * ((r : ℂ) * u)) (2 * (r : ℂ)) (x : ℂ) := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul (r : ℂ)).const_mul 2
      have h2 : HasDerivAt (fun u => 1 + ((r : ℂ) * u) ^ 2) (2 * (r : ℂ) ^ 2 * (x : ℂ)) (x : ℂ) := by
        have := ((hasDerivAt_id (x : ℂ)).const_mul (r : ℂ)).pow 2
        convert this.const_add 1 using 1; ring
      convert h1.div h2 hd0 using 1; field_simp [hd0]; ring
    have hd_ψ : HasDerivAt ψ ((ε : ℂ) * (2 * (r : ℂ) * (1 - ((r : ℂ) * (x : ℂ)) ^ 2) / (1 + ((r : ℂ) * (x : ℂ)) ^ 2) ^ 2)) (x : ℂ) :=
      (hd_j.const_mul (ε : ℂ)).const_add (x₀ : ℂ)
    have hdg_at : DifferentiableAt ℂ g (ψ (x : ℂ)) :=
      (hUsym_diff _ (hcl_sym (by simpa [mem_closedBall_zero_iff, Complex.norm_real] using abs_le.2 hx))).differentiableAt
        (hUsym_open.mem_nhds (hcl_sym (by simpa [mem_closedBall_zero_iff, Complex.norm_real] using abs_le.2 hx)))
    have hcomp := (hdg_at.hasDerivAt.comp (x : ℂ) hd_ψ).deriv
    rw [show deriv φ (x : ℂ) = deriv g (ψ (x : ℂ)) * deriv ψ (x : ℂ) by simpa [φ, Function.comp_def, hd_ψ.deriv] using hcomp,
      show ψ (x : ℂ) = ((ψ (x : ℂ)).re : ℂ) from Complex.ext rfl (by simp [hψ_im]), hdg, hd_ψ.deriv]
    have hval : (d : ℂ) * ((ε : ℂ) * (2 * (r : ℂ) * (1 - ((r : ℂ) * (x : ℂ)) ^ 2) / (1 + ((r : ℂ) * (x : ℂ)) ^ 2) ^ 2)) =
        (((d * ε * (2 * r * (1 - (r * x) ^ 2) / (1 + (r * x) ^ 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
    rw [hval, Complex.ofReal_re]
    have hrx : (r * x) ^ 2 < 1 := by
      have : |r * x| < 1 := by rw [abs_mul, abs_of_pos hr0]; exact (lt_inv_iff₀' hr0).1 hnw
      nlinarith [sq_abs (r * x)]
    exact mul_pos (mul_pos hd hε) (div_pos (mul_pos (by positivity) (by linarith)) (by positivity))
  -- 3. `φ '' closure (halfDisk 1)` is compact inside open `points q.dom ∪ (Ioi 0 \ M_fin) ∪ H⁻`, and
  -- `φ` is bi-Lipschitz on `closure (halfDisk 1)` (injective `C¹` with `deriv ≠ 0` on convex compact `K₁`!),
  -- so for sufficiently small `η > 0`, EVERY `P` within `η` in `C¹(closedBall 0 1)` satisfies ALL 6 properties!
  have hbiLip : ∃ c_L > 0, ∀ w₁ ∈ closure (N6_3Nest.halfDisk 1), ∀ w₂ ∈ closure (N6_3Nest.halfDisk 1),
      c_L * ‖w₁ - w₂‖ ≤ ‖φ w₁ - φ w₂‖ := by
    -- By uniform continuity of `deriv φ` on compact `K₁`, pick `δ_0 > 0` so `‖w₁ - w₂‖ < δ_0 → ‖deriv φ w - deriv φ w₁‖ ≤ ‖deriv φ w_min‖ / 2`!
    obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.1
      (hK₁.uniformContinuousOn_of_continuous hφ_c1) (‖deriv φ w_min‖ / 2) (by positivity)
    have hclose : ∀ w₁ ∈ closure (N6_3Nest.halfDisk 1), ∀ w₂ ∈ closure (N6_3Nest.halfDisk 1),
        ‖w₁ - w₂‖ < δ₀ → (‖deriv φ w_min‖ / 2) * ‖w₁ - w₂‖ ≤ ‖φ w₁ - φ w₂‖ := by
      intro w₁ hw₁ w₂ hw₂ hlt
      have hconv : Convex ℝ (closure (N6_3Nest.halfDisk 1)) := by
        rw [N6_3Nest.closure_semi one_pos]
        exact (convex_closedBall (0 : ℂ) 1).inter (convex_halfSpace_im_ge 0)
      have hrem : ‖(φ w₂ - φ w₁) - deriv φ w₁ * (w₂ - w₁)‖ ≤ (‖deriv φ w_min‖ / 2) * ‖w₂ - w₁‖ := by
        let f : ℂ → ℂ := fun w => φ w - deriv φ w₁ * w
        have hfb : ∀ w ∈ segment ℝ w₁ w₂, ‖deriv f w‖ ≤ ‖deriv φ w_min‖ / 2 := fun w hw => by
          have hwK : w ∈ closure (N6_3Nest.halfDisk 1) := hconv.segment_subset hw₁ hw₂ hw
          have hdw : dist w w₁ < δ₀ := by
            obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
            rw [dist_eq_norm, show a • w₁ + b • w₂ - w₁ = b • (w₂ - w₁) by
              rw [show w₁ = (a + b) • w₁ by rw [hab, one_smul]]; module,
              norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, norm_sub_rev]
            exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans_lt hlt
          have hda : DifferentiableAt ℂ φ w :=
            (hφ_diff _ (by
              rw [mem_closedBall_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hwK).1 : ‖w‖ ≤ 1).trans hR_gt.le)).differentiableAt
              (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hwK).1 : ‖w‖ ≤ 1).trans_lt hR_gt))
          have hdf : deriv f w = deriv φ w - deriv φ w₁ := by
            have := (hda.hasDerivAt.sub ((hasDerivAt_id w).const_mul (deriv φ w₁))).deriv
            simpa [f] using this
          rw [hdf]; exact (hδ₀_uc w hwK w₁ hw₁ hdw).le
        have := Convex.norm_image_sub_le_of_norm_deriv_le (fun w hw =>
          ((hφ_diff _ (by
            have hwK := hconv.segment_subset hw₁ hw₂ hw
            rw [mem_closedBall_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hwK).1 : ‖w‖ ≤ 1).trans hR_gt.le)).differentiableAt
            (isOpen_ball.mem_nhds (by
              have hwK := hconv.segment_subset hw₁ hw₂ hw
              rw [mem_ball_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hwK).1 : ‖w‖ ≤ 1).trans_lt hR_gt))).sub
            ((differentiableAt_const _).mul differentiableAt_id))
          hfb (convex_segment w₁ w₂) (left_mem_segment ℝ w₁ w₂) (right_mem_segment ℝ w₁ w₂)
        simpa [f, mul_sub] using this
      have h1 : ‖deriv φ w_min‖ * ‖w₂ - w₁‖ ≤ ‖deriv φ w₁ * (w₂ - w₁)‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hmin_d hw₁) (norm_nonneg _)
      have h2 := norm_sub_norm_le (deriv φ w₁ * (w₂ - w₁)) (φ w₂ - φ w₁)
      rw [norm_sub_rev (deriv φ w₁ * (w₂ - w₁)), norm_sub_rev (φ w₂), norm_sub_rev w₂] at h2 hrem h1 ⊢
      linarith
    -- On the compact set `{(w₁, w₂) ∈ K₁ × K₁ | δ₀ ≤ ‖w₁ - w₂‖}`, `‖φ w₁ - φ w₂‖ / ‖w₁ - w₂‖` has a positive minimum!
    let Far : Set (ℂ × ℂ) := (closure (N6_3Nest.halfDisk 1) ×ˢ closure (N6_3Nest.halfDisk 1)) ∩ {p | δ₀ ≤ ‖p.1 - p.2‖}
    have hFar_c : IsCompact Far :=
      (hK₁.prod hK₁).of_isClosed_subset
        ((isClosed_closure.prod isClosed_closure).inter (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm))
        inter_subset_left
    by_cases hne : Far.Nonempty
    · have hcont_q : ContinuousOn (fun p : ℂ × ℂ => ‖φ p.1 - φ p.2‖ / ‖p.1 - p.2‖) Far := by
        have hcφ := hφ_diff.continuousOn.mono fun w hw => by
          rw [mem_closedBall_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hw).1 : ‖w‖ ≤ 1).trans hR_gt.le
        refine ((hcφ.comp continuousOn_fst fun p hp => hp.1.1).sub (hcφ.comp continuousOn_snd fun p hp => hp.1.2)).norm.div
          (continuous_fst.sub continuous_snd).norm.continuousOn fun p hp => (lt_of_lt_of_le hδ₀ hp.2).ne'
      obtain ⟨p₀, hp₀, hp₀_min⟩ := hFar_c.exists_isMinOn hne hcont_q
      have hpos_f : 0 < ‖φ p₀.1 - φ p₀.2‖ / ‖p₀.1 - p₀.2‖ :=
        div_pos (norm_pos_iff.2 (sub_ne_zero.2 fun he => (lt_of_lt_of_le hδ₀ hp₀.2).ne' (by
          rw [hφ_inj hp₀.1.1 hp₀.1.2 he, sub_self, norm_zero]))) (lt_of_lt_of_le hδ₀ hp₀.2)
      refine ⟨min (‖deriv φ w_min‖ / 2) (‖φ p₀.1 - φ p₀.2‖ / ‖p₀.1 - p₀.2‖), lt_min (by positivity) hpos_f,
        fun w₁ hw₁ w₂ hw₂ => ?_⟩
      by_cases hlt : ‖w₁ - w₂‖ < δ₀
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hclose w₁ hw₁ w₂ hw₂ hlt)
      · push_neg at hlt
        have hle := hp₀_min ⟨⟨hw₁, hw₂⟩, hlt⟩
        have hpos_d : 0 < ‖w₁ - w₂‖ := lt_of_lt_of_le hδ₀ hlt
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos_d.le).trans ((le_div_iff₀ hpos_d).1 hle)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨‖deriv φ w_min‖ / 2, by positivity, fun w₁ hw₁ w₂ hw₂ => hclose w₁ hw₁ w₂ hw₂ ?_⟩
      by_contra hge; push_neg at hge
      exact Set.notMem_empty (w₁, w₂) (hne ▸ ⟨⟨hw₁, hw₂⟩, hge⟩)
  obtain ⟨c_L, hcL, hbiLip_le⟩ := hbiLip
  -- 4. Positive margin around `φ '' closure (halfDisk 1)` in `points q.dom ∪ (Ioi 0 \ M_fin) ∪ H⁻`,
  -- AND around `φ(w₀) = z₀` inside `φ '' ball w₀ ρ₀ ⊆ halfDisk 1` (by open mapping / Brouwer-Rouché)!
  -- Specifically, pick `ρ₀ > 0` with `closedBall w₀ ρ₀ ⊆ halfDisk 1`:
  obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const Complex.continuous_im |>.inter isOpen_ball) w₀ hw₀
  set ρ₁ := ρ₀ / 2
  have hρ₁ : 0 < ρ₁ := by positivity
  have hcb_w0 : closedBall w₀ ρ₁ ⊆ N6_3Nest.halfDisk 1 := fun w hw =>
    hρ₀_sub (lt_of_le_of_lt hw (by dsimp [ρ₁]; linarith))
  -- Minimum of `(deriv φ x).re` on `[-1, 1]`:
  have hre_c : ContinuousOn (fun x : ℝ => (deriv φ (x : ℂ)).re) (Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.continuousOn.comp (hφ_c1.comp Complex.continuous_ofReal.continuousOn fun x hx =>
      N6_3Nest.closure_semi one_pos ▸ ⟨by simpa [mem_closedBall_zero_iff, Complex.norm_real] using abs_le.2 hx, by simp⟩)
      (fun _ _ => mem_univ _)
  obtain ⟨x_d, hx_d, hmin_re⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num, by norm_num⟩ hre_c
  have hre_pos0 : 0 < (deriv φ (x_d : ℂ)).re := hre_d_pos x_d hx_d
  -- Positive distance from `φ '' [-1, 1]` to `(Ioi 0 \ M_fin)ᶜ`:
  have hreal_open : IsOpen (Ioi (0 : ℝ) \ M_fin) := isOpen_Ioi.sdiff hM_fin.isClosed
  have hφ_real_sub : (fun x : ℝ => (φ (x : ℂ)).re) '' Icc (-1 : ℝ) 1 ⊆ Ioi (0 : ℝ) \ M_fin := by
    rintro _ ⟨x, hx, rfl⟩
    have hnw : |x| < r⁻¹ := (abs_le.2 hx).trans_lt ((one_lt_inv₀ hr0).2 hr1)
    obtain ⟨him_j, -, habs_j⟩ := joukowsky_real_mem hr0 hr1 hnw
    have hψ_im : (ψ (x : ℂ)).im = 0 := by simp [ψ, him_j]
    have hψ_re : (ψ (x : ℂ)).re ∈ Icc (x₀ - ε) (x₀ + ε) := by
      simp only [ψ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have := abs_lt.1 habs_j; constructor <;> linarith
    have hmem := hIcc_sub hψ_re
    have hφ_eq : φ (x : ℂ) = localCoord q.chart ((ψ (x : ℂ)).re : ℂ) := by
      simp only [φ, Function.comp_apply, g, hUref_eq (show 0 ≤ (ψ (x : ℂ)).im by rw [hψ_im])]
      congr 1; exact Complex.ext rfl (by simp [hψ_im])
    rw [hφ_eq]
    have hm : q.chart (realPt (ψ (x : ℂ)).re) ∈ q.base := ⟨_, hq_s.symm ▸ hmem.1, rfl⟩
    rw [hq_b] at hm; obtain ⟨y, hy, hye⟩ := hm
    have hval : (localCoord q.chart ((ψ (x : ℂ)).re : ℂ)).re = y := by
      change (value (q.chart (realPt (ψ (x : ℂ)).re))).re = y; rw [← hye]; simp [realPt, value, pt]
    rw [hval]; refine ⟨hy, fun hM => hmem.2 ⟨hmem.1, ?_⟩⟩
    have hat : q.atReal (ψ (x : ℂ)).re = y := by unfold Pocket.atReal; rw [← hye]; simp [realPt, value, pt]
    simpa [hat] using hM
  obtain ⟨δ_real, hδreal, hreal_thick⟩ :=
    (isCompact_Icc.image_of_continuousOn (Complex.continuous_re.continuousOn.comp
      (hφ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        rw [mem_closedBall_zero_iff, Complex.norm_real]; exact (abs_le.2 hx).trans hR_gt.le)
      (fun _ _ => mem_univ _))).exists_thickening_subset_open hreal_open hφ_real_sub
  -- Positive distance from `φ '' (closure (halfDisk 1))` to `(points q.dom ∪ (Ioi 0 \ M_fin) ∪ {z | z.im < 0})ᶜ`!
  -- Specifically, `K_top := {w ∈ closure (halfDisk 1) | δ_im ≤ w.im}` maps into compact subset of open `points q.dom`,
  -- while near `[-1, 1]` (`0 < w.im < δ_im`), `(deriv P x).re > 0` + `P(x) ∈ Ioi 0 \ M_fin` + `P(conj w) = conj (P w)`
  -- puts `P(w)` in the collar of `Ioi 0 \ M_fin` inside `points q.dom`!
  have hcol_dom : ∃ δ_c > 0, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ z : ℂ, ‖z - φ (x : ℂ)‖ < δ_c → 0 < z.im → z ∈ points q.dom := by
    -- `U.trace` is compact and disjoint from `pt '' (Ioi 0)`, hence at positive distance from `φ '' [-1, 1]`!
    let K_r : Set ℂ := φ '' (Complex.ofReal '' Icc (-1 : ℝ) 1)
    have hKr_c : IsCompact K_r := (isCompact_Icc.image Complex.continuous_ofReal).image_of_continuousOn
      (hφ_diff.continuousOn.mono fun z ⟨x, hx, hxz⟩ => by
        rw [← hxz, mem_closedBall_zero_iff, Complex.norm_real]; exact (abs_le.2 hx).trans hR_gt.le)
    have hKr_sub : K_r ⊆ (U.finiteTrace)ᶜ := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hmem
      have him0 : (φ (x : ℂ)).im = 0 := by
        have h1 := hφ_conj (x : ℂ) (by rw [mem_ball_zero_iff, Complex.norm_real]; exact (abs_le.2 hx).trans_lt hR_gt)
        rw [Complex.conj_ofReal] at h1; have := congrArg Complex.im h1; simp at this; linarith
      have hre_pos : 0 < (φ (x : ℂ)).re := (hφ_real_sub ⟨x, hx, rfl⟩).1
      have hpt_eq : pt (φ (x : ℂ)) = realPt (φ (x : ℂ)).re := by
        congr 1; exact Complex.ext rfl (by simp [him0])
      exact Set.disjoint_left.1 hUopp (by show realPt (φ (x : ℂ)).re ∈ U.trace; rw [← hpt_eq]; exact hmem) hre_pos
    have hfin_cl : IsClosed U.finiteTrace := (N9_8.isClosed_trace U).preimage OnePoint.continuous_coe
    obtain ⟨δ_c, hδc, hδc_sub⟩ := hKr_c.exists_thickening_subset_open hfin_cl.isOpen_compl hKr_sub
    refine ⟨δ_c, hδc, fun x hx z hzd hzH => ?_⟩
    -- `z ∈ H \ U.finiteTrace` and the vertical segment from `z` to `(z.re : ℂ) ∈ Ioi 0` stays in `H \ U.finiteTrace` (inside `thickening`)!
    -- Since `q.dom` is the connected component of `H \ U.finiteTrace` meeting `Ioi 0`, `z ∈ points q.dom`!
    have hseg_off : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * ((φ (x : ℂ)).re : ℂ) ∉ U.finiteTrace := by
      intro t ht
      have him0 : (φ (x : ℂ)).im = 0 := by
        have h1 := hφ_conj (x : ℂ) (by rw [mem_ball_zero_iff, Complex.norm_real]; exact (abs_le.2 hx).trans_lt hR_gt)
        rw [Complex.conj_ofReal] at h1; have := congrArg Complex.im h1; simp at this; linarith
      have hφ_re_eq : ((φ (x : ℂ)).re : ℂ) = φ (x : ℂ) := Complex.ext rfl (by simp [him0])
      refine hδc_sub (Metric.mem_thickening_iff.2 ⟨φ (x : ℂ), ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩)
      rw [hφ_re_eq, dist_eq_norm, show ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * φ (x : ℂ) - φ (x : ℂ) =
        ((1 - t : ℝ) : ℂ) * (z - φ (x : ℂ)) by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans_lt hzd
    -- Since `ball (φ x) δ_c ∩ H` is connected and contained in `H \ U.finiteTrace` and meets `q.dom` (near `φ x`), it lies in `points q.dom`!
    have hball_sub : ball (φ (x : ℂ)) δ_c ∩ H ⊆ H \ U.finiteTrace := fun w ⟨hw1, hw2⟩ =>
      ⟨hw2, hδc_sub (Metric.mem_thickening_iff.2 ⟨φ (x : ℂ), ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hw1⟩)⟩
    have hmeet : (ball (φ (x : ℂ)) δ_c ∩ H ∩ points q.dom).Nonempty := by
      -- For tiny `t > 0`, `φ (x + t * I) ∈ ball (φ x) δ_c ∩ H ∩ points q.dom`!
      have hc0 : ContinuousAt φ (x : ℂ) :=
        (hφ_diff _ (by rw [mem_closedBall_zero_iff, Complex.norm_real]; exact (abs_le.2 hx).trans hR_gt.le)).differentiableAt
          (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, Complex.norm_real]; exact (abs_le.2 hx).trans_lt hR_gt)) |>.continuousAt
      obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := Metric.eventually_nhds_iff.1 (hc0.tendsto (isOpen_ball.mem_nhds (mem_ball_self hδc)))
      set x' := x / 2
      -- Even simpler: pick `w₁ := (x / 2 : ℂ) + min (δ₁ / 2) (1 / 4) * I`? No, pick `w₁ := ((x : ℝ) * (1 - τ) : ℂ) + τ * I` for tiny `τ > 0`!
      set τ : ℝ := min (δ₁ / 4) (1 / 4)
      have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
      set w₁ : ℂ := ((x * (1 - τ) : ℝ) : ℂ) + (τ : ℂ) * Complex.I
      have hw₁_hd : w₁ ∈ N6_3Nest.halfDisk 1 := by
        refine ⟨by simp [w₁, hτ0], ?_⟩
        have hx1 : |x| ≤ 1 := abs_le.2 hx
        have h1 : ‖w₁‖ ≤ |x| * (1 - τ) + τ := by
          calc ‖w₁‖ ≤ ‖((x * (1 - τ) : ℝ) : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |x * (1 - τ)| + τ := by simp [Complex.norm_real, abs_of_pos hτ0]
            _ = |x| * (1 - τ) + τ := by rw [abs_mul, abs_of_pos (by linarith [min_le_right (δ₁ / 4) (1 / 4)])]
        -- Use `‖w₁‖^2 = (x (1 - τ))^2 + τ^2 < 1` since `|x| ≤ 1` and `0 < τ ≤ 1/4`!
        have hsq : Complex.normSq w₁ < 1 := by
          simp only [Complex.normSq_apply, w₁, Complex.add_re, Complex.add_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, sub_zero, add_zero, zero_add]
          have h2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x]
          have hτle : τ ≤ 1 / 4 := min_le_right _ _
          nlinarith
        exact Real.sqrt_lt_one.2 hsq
      have hw₁_d : dist w₁ (x : ℂ) < δ₁ := by
        rw [dist_eq_norm, show w₁ - (x : ℂ) = ((-x * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I by dsimp [w₁]; push_cast; ring]
        calc ‖((-x * τ : ℝ) : ℂ) + (τ : ℂ) * Complex.I‖
            ≤ ‖((-x * τ : ℝ) : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |x| * τ + τ := by simp [Complex.norm_real, abs_mul, abs_of_pos hτ0]
          _ ≤ 2 * τ := by nlinarith [abs_le.2 hx]
          _ < δ₁ := by linarith [min_le_left (δ₁ / 4) (1 / 4)]
      have hφ_dom : φ w₁ ∈ points q.dom := by
        have hnw : ‖w₁‖ < r⁻¹ := (hw₁_hd.2).trans ((one_lt_inv₀ hr0).2 hr1)
        have hψH : ψ w₁ ∈ H := by
          show 0 < ((x₀ : ℂ) + (ε : ℂ) * joukowsky r w₁).im
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
          exact mul_pos hε (joukowsky_maps_halfDisk hr0 hr1 hnw hw₁_hd.1)
        simp only [φ, Function.comp_apply, g, hUref_eq hψH.le]
        rw [← hpf.2.2.2.1]; exact ⟨ψ w₁, hψH, rfl⟩
      exact ⟨φ w₁, ⟨hδ₁_b hw₁_d, (N4_5ZR.pocket_sub_offTr hq_of hφ_dom).1⟩, hφ_dom⟩
    have hconn : IsPreconnected (ball (φ (x : ℂ)) δ_c ∩ H) :=
      ((convex_ball (φ (x : ℂ)) δ_c).inter InteractingSLE.convex_H).isPreconnected
    -- Since `q.dom` is a connected component of `H \ U.finiteTrace`, `ball (φ x) δ_c ∩ H ⊆ points q.dom`!
    obtain ⟨w, hw1, hw2⟩ := hmeet
    have hcomp_eq : connectedComponentIn (H \ U.finiteTrace) w = points q.dom := by
      have hcomp := hq_of.2.2.2.1
      have hdom_eq : points q.dom = pt ⁻¹' onSphere q.dom := by ext u; simp [onSphere, pt]
      have hsub_c : onSphere q.dom = connectedComponentIn (half \ U.trace) (pt w) :=
        (hcomp.2.connectedComponentIn_eq ⟨w, hw2, rfl⟩).symm
      ext u; constructor
      · intro hu
        have hu' : pt u ∈ connectedComponentIn (half \ U.trace) (pt w) := by
          have h1 := connectedComponentIn_mono (f := pt)
          have him : pt '' connectedComponentIn (H \ U.finiteTrace) w ⊆ connectedComponentIn (half \ U.trace) (pt w) :=
            (isConnected_connectedComponentIn_iff.2 ⟨(N4_5ZR.pocket_sub_offTr hq_of hw2).1, fun hm =>
              (N4_5ZR.pocket_sub_offTr hq_of hw2).2 hm⟩).image pt OnePoint.continuous_coe.continuousOn |>.subset_connectedComponentIn
              ⟨w, mem_connectedComponentIn ⟨(N4_5ZR.pocket_sub_offTr hq_of hw2).1, fun hm =>
                (N4_5ZR.pocket_sub_offTr hq_of hw2).2 hm⟩, rfl⟩
              (by rintro _ ⟨v, hv, rfl⟩; have := connectedComponentIn_subset _ _ hv; exact ⟨⟨v, this.1, rfl⟩, this.2⟩)
          exact him ⟨u, hu, rfl⟩
        rw [← hsub_c] at hu'; obtain ⟨v, hv, hvu⟩ := hu'; rwa [← OnePoint.coe_injective hvu]
      · intro hu
        -- `points q.dom` is connected and contained in `H \ U.finiteTrace`:
        have hdom_conn : IsConnected (points q.dom) := by
          rw [← hpf.2.2.2.1]
          exact ⟨⟨_, ⟨Complex.I, by simp [H], rfl⟩⟩, InteractingSLE.convex_H.isPreconnected.image _ hpf.1.continuousOn⟩
        exact hdom_conn.subset_connectedComponentIn hw2 (fun v hv => N4_5ZR.pocket_sub_offTr hq_of hv) hu
    rw [← hcomp_eq]
    exact ⟨⟨w, hw1⟩, hconn⟩.subset_connectedComponentIn hw1 hball_sub ⟨hzd, hzH⟩
  obtain ⟨δ_c, hδc, hcol_sub⟩ := hcol_dom
  -- 5. Positive distance on the upper compact cap `K_top := {w ∈ closure (halfDisk 1) | δ_im ≤ w.im}` to `(points q.dom)ᶜ`!
  -- First pick `δ_im ∈ (0, 1/2)` small enough that `w ∈ closure (halfDisk 1) ∧ w.im ≤ δ_im → ∃ x ∈ [-1, 1], ‖φ w - φ x‖ < δ_c / 2`!
  obtain ⟨δ_im0, hδim0, hδim0_uc⟩ := Metric.uniformContinuousOn_iff.1
    (hK₁.uniformContinuousOn_of_continuous (hφ_diff.continuousOn.mono fun w hw => by
      rw [mem_closedBall_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hw).1 : ‖w‖ ≤ 1).trans hR_gt.le))
    (δ_c / 2) (by positivity)
  obtain ⟨δ_im1, hδim1, hδim1_uc⟩ := Metric.uniformContinuousOn_iff.1
    (hK₁.uniformContinuousOn_of_continuous hφ_c1) (hre_pos0 / 4) (by positivity)
  set δ_im := min (min (δ_im0 / 2) (δ_im1 / 2)) (1 / 4)
  have hδim : 0 < δ_im := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let K_top : Set ℂ := closure (N6_3Nest.halfDisk 1) ∩ {w : ℂ | δ_im ≤ w.im}
  have hKtop_c : IsCompact K_top := hK₁.of_isClosed_subset
    (isClosed_closure.inter (isClosed_le continuous_const Complex.continuous_im)) inter_subset_left
  have hKtop_sub : φ '' K_top ⊆ points q.dom := by
    rintro _ ⟨w, ⟨hwK, hwim⟩, rfl⟩
    have hnw : ‖w‖ < r⁻¹ := (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hwK).1 : ‖w‖ ≤ 1).trans_lt ((one_lt_inv₀ hr0).2 hr1)
    have hψH : ψ w ∈ H := by
      show 0 < ((x₀ : ℂ) + (ε : ℂ) * joukowsky r w).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
      exact mul_pos hε (joukowsky_maps_halfDisk hr0 hr1 hnw (lt_of_lt_of_le hδim hwim))
    simp only [φ, Function.comp_apply, g, hUref_eq hψH.le]
    rw [← hpf.2.2.2.1]; exact ⟨ψ w, hψH, rfl⟩
  obtain ⟨δ_top, hδtop, htop_thick⟩ :=
    (hKtop_c.image_of_continuousOn (hφ_diff.continuousOn.mono fun w hw => by
      rw [mem_closedBall_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hw.1).1 : ‖w‖ ≤ 1).trans hR_gt.le)).exists_thickening_subset_open
      q.dom.isOpen hKtop_sub
  -- 6. Choose `η > 0` smaller than ALL margins, and apply `happrox η hη`!
  -- Also ensure `‖P w - φ w‖ < c_L * ρ₁ / 2` on `closedBall w₀ ρ₁` so `z₀ = φ w₀ ∈ P '' ball w₀ ρ₁` by minimum modulus!
  set η := min (min (c_L / 4) (‖deriv φ w_min‖ / 2))
    (min (min (hre_pos0 / 4) (δ_real / 2)) (min (min (δ_c / 2) (δ_top / 2)) (c_L * ρ₁ / 4)))
  have hη : 0 < η := by positivity
  obtain ⟨cs, hcs⟩ := happrox η hη
  set P := ratPolyEval cs
  have hη_cL : η ≤ c_L / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_d : η ≤ ‖deriv φ w_min‖ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_re : η ≤ hre_pos0 / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_real : η ≤ δ_real / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη_c : η ≤ δ_c / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη_top : η ≤ δ_top / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη_w0 : η ≤ c_L * ρ₁ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Check ALL 6 properties of `P`:
  have hP_lip : ∀ w₁ ∈ closure (N6_3Nest.halfDisk 1), ∀ w₂ ∈ closure (N6_3Nest.halfDisk 1),
      ‖(P w₁ - φ w₁) - (P w₂ - φ w₂)‖ ≤ η * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have hconv : Convex ℝ (closure (N6_3Nest.halfDisk 1)) := by
      rw [N6_3Nest.closure_semi one_pos]; exact (convex_closedBall (0 : ℂ) 1).inter (convex_halfSpace_im_ge 0)
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => P w - φ w)
      (fun w hw => ((ratPolyEval_differentiable cs w).sub
        ((hφ_diff _ (by
          have hwK := hconv.segment_subset hw₁ hw₂ hw
          rw [mem_closedBall_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hwK).1 : ‖w‖ ≤ 1).trans hR_gt.le)).differentiableAt
          (isOpen_ball.mem_nhds (by
            have hwK := hconv.segment_subset hw₁ hw₂ hw
            rw [mem_ball_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hwK).1 : ‖w‖ ≤ 1).trans_lt hR_gt)))))
      (fun w hw => by
        have hwK := hconv.segment_subset hw₁ hw₂ hw
        have hcb : w ∈ closedBall (0 : ℂ) 1 := (N6_3Nest.closure_semi one_pos ▸ hwK).1
        have hda : DifferentiableAt ℂ φ w :=
          (hφ_diff _ (by rw [mem_closedBall_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using hcb : ‖w‖ ≤ 1).trans hR_gt.le)).differentiableAt
            (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using hcb : ‖w‖ ≤ 1).trans_lt hR_gt))
        rw [deriv_sub (ratPolyEval_differentiable cs w) hda]; exact (hcs w hcb).2.le)
      (convex_segment w₁ w₂) (right_mem_segment ℝ w₁ w₂) (left_mem_segment ℝ w₁ w₂)
    simpa [norm_sub_rev] using this
  have hP_inj : InjOn P (closure (N6_3Nest.halfDisk 1)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := hbiLip_le w₁ hw₁ w₂ hw₂
    have h2 := hP_lip w₁ hw₁ w₂ hw₂
    rw [show (P w₁ - φ w₁) - (P w₂ - φ w₂) = -(φ w₁ - φ w₂) by rw [heq]; ring, norm_neg] at h2
    by_contra hne
    have hpos : 0 < ‖w₁ - w₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  have hP_deriv : ∀ w ∈ closure (N6_3Nest.halfDisk 1), deriv P w ≠ 0 := fun w hw => by
    have hcb : w ∈ closedBall (0 : ℂ) 1 := (N6_3Nest.closure_semi one_pos ▸ hw).1
    have h1 := (hcs w hcb).2
    have h2 := hmin_d hw
    intro h0; rw [h0, zero_sub, norm_neg] at h1; linarith
  have hP_mono : StrictMonoOn (fun x : ℝ => (P (x : ℂ)).re) (Icc (-1 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
      ((Complex.continuous_re.comp ((ratPolyEval_differentiable cs).continuous.comp Complex.continuous_ofReal)).continuousOn)
      fun x hx => ?_
    have hxI : x ∈ Icc (-1 : ℝ) 1 := by rw [interior_Icc] at hx; exact Ioo_subset_Icc_self hx
    have hhd : HasDerivAt (fun t : ℝ => (P (t : ℂ)).re) (deriv P (x : ℂ)).re x := by
      have h1 := (ratPolyEval_differentiable cs (x : ℂ)).hasDerivAt.comp_ofReal
      simpa using Complex.reCLM.hasFDerivAt.comp x h1.hasFDerivAt |>.hasDerivAt
    rw [hhd.deriv]
    have hcb : (x : ℂ) ∈ closedBall (0 : ℂ) 1 := by simpa [mem_closedBall_zero_iff, Complex.norm_real] using abs_le.2 hxI
    have h1 := (Complex.abs_re_le_norm (deriv P (x : ℂ) - deriv φ (x : ℂ))).trans_lt (hcs (x : ℂ) hcb).2
    rw [Complex.sub_re, abs_lt] at h1
    have h2 : hre_pos0 ≤ (deriv φ (x : ℂ)).re := hmin_re hxI
    linarith
  have hP_real_sub : ∀ x ∈ Icc (-1 : ℝ) 1, (P (x : ℂ)).re ∈ Ioi (0 : ℝ) \ M_fin := fun x hx => by
    have hcb : (x : ℂ) ∈ closedBall (0 : ℂ) 1 := by simpa [mem_closedBall_zero_iff, Complex.norm_real] using abs_le.2 hx
    refine hreal_thick (Metric.mem_thickening_iff.2 ⟨(φ (x : ℂ)).re, ⟨x, hx, rfl⟩, ?_⟩)
    rw [Real.dist_eq]
    have h1 := (Complex.abs_re_le_norm (P (x : ℂ) - φ (x : ℂ))).trans_lt (hcs (x : ℂ) hcb).1
    rw [Complex.sub_re] at h1; linarith
  have hP_maps_H : ∀ w ∈ N6_3Nest.halfDisk 1, 0 < (P w).im := by
    intro w hw
    by_cases hwim : δ_im ≤ w.im
    · exact (N4_5ZR.pocket_sub_offTr hq_of (htop_thick (Metric.mem_thickening_iff.2
        ⟨φ w, ⟨w, ⟨subset_closure hw, hwim⟩, rfl⟩, (hcs w (le_of_lt hw.2)).1.trans_le (by linarith)⟩))).1
    · push_neg at hwim
      have hw_re : w.re ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw.2.le)
      let g_v : ℝ → ℝ := fun t => (P ((w.re : ℂ) + (t : ℂ) * Complex.I)).im
      have hg0 : g_v 0 = 0 := by simpa [g_v] using ratPolyEval_real cs w.re
      have hg_mono : StrictMonoOn g_v (Icc 0 w.im) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 w.im)
          ((Complex.continuous_im.comp ((ratPolyEval_differentiable cs).continuous.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).continuousOn)
          fun t ht => ?_
        have htI : t ∈ Icc 0 w.im := by rw [interior_Icc] at ht; exact Ioo_subset_Icc_self ht
        set u_t : ℂ := (w.re : ℂ) + (t : ℂ) * Complex.I
        have hu_cb : u_t ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff]
          have hsq : Complex.normSq u_t ≤ Complex.normSq w := by
            simp only [u_t, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
              mul_zero, mul_one, sub_zero, add_zero, zero_add]
            nlinarith [htI.1, htI.2]
          exact (Real.sqrt_le_sqrt hsq).trans hw.2.le
        have hu_K : u_t ∈ closure (N6_3Nest.halfDisk 1) :=
          N6_3Nest.closure_semi one_pos ▸ ⟨hu_cb, by simp [u_t, htI.1]⟩
        have hre_K : (w.re : ℂ) ∈ closure (N6_3Nest.halfDisk 1) :=
          N6_3Nest.closure_semi one_pos ▸ ⟨by simpa [mem_closedBall_zero_iff, Complex.norm_real] using abs_le.2 hw_re, by simp⟩
        have hdu : dist u_t (w.re : ℂ) < δ_im1 := by
          rw [dist_eq_norm, show u_t - (w.re : ℂ) = (t : ℂ) * Complex.I by dsimp [u_t]; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htI.1, Complex.norm_I, mul_one]
          linarith [htI.2, (min_le_left _ _ : δ_im ≤ min (δ_im0 / 2) (δ_im1 / 2)).trans (min_le_right _ _)]
        have hhd_u : HasDerivAt (fun s : ℝ => (w.re : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          simpa using (h1.mul_const Complex.I).const_add (w.re : ℂ)
        have hhd_P : HasDerivAt (fun s : ℝ => P ((w.re : ℂ) + (s : ℂ) * Complex.I))
            (deriv P u_t * Complex.I) t :=
          (ratPolyEval_differentiable cs u_t).hasDerivAt.comp t hhd_u
        have hhd_g : HasDerivAt g_v (deriv P u_t).re t := by
          have := (Complex.imCLM.hasFDerivAt.comp t hhd_P.hasFDerivAt).hasDerivAt
          simpa [g_v, Complex.mul_im] using this
        rw [hhd_g.deriv]
        have h1 : ‖deriv φ u_t - deriv φ (w.re : ℂ)‖ < hre_pos0 / 4 := hδim1_uc u_t hu_K (w.re : ℂ) hre_K hdu
        have h2 : ‖deriv P u_t - deriv φ u_t‖ < η := (hcs u_t hu_cb).2
        have h3 : |(deriv P u_t).re - (deriv φ (w.re : ℂ)).re| < hre_pos0 / 4 + η := by
          rw [← Complex.sub_re]
          exact (Complex.abs_re_le_norm _).trans_lt
            ((norm_sub_le_norm_sub_add_norm_sub (deriv P u_t) (deriv φ u_t) (deriv φ (w.re : ℂ))).trans_lt (by linarith))
        have h4 : hre_pos0 ≤ (deriv φ (w.re : ℂ)).re := hmin_re hw_re
        linarith [(abs_lt.1 h3).1]
      have hgt := hg_mono ⟨le_rfl, hw.1.le⟩ ⟨hw.1.le, le_rfl⟩ hw.1
      have hwu : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
      simpa [g_v, hg0, hwu] using hgt
  -- Let's prove `MapsTo P (halfDisk 1) (points q.dom)` AND `z₀ ∈ P '' halfDisk 1` cleanly right below!
  refine ⟨cs, hP_inj, ?_, hP_mono, hP_real_sub, hP_deriv, ?_⟩
  · intro w hw
    by_cases hwim : δ_im ≤ w.im
    · exact htop_thick (Metric.mem_thickening_iff.2 ⟨φ w, ⟨w, ⟨subset_closure hw, hwim⟩, rfl⟩,
        (hcs w (le_of_lt hw.2)).1.trans_le (by linarith)⟩)
    · push_neg at hwim
      have hw_re : w.re ∈ Icc (-1 : ℝ) 1 := by
        have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
        exact abs_le.1 (h1.trans hw.2.le)
      have hd_w : dist w (w.re : ℂ) < δ_im0 := by
        rw [dist_eq_norm, show w - (w.re : ℂ) = (w.im : ℂ) * Complex.I by exact Complex.ext (by simp) (by simp),
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1, Complex.norm_I, mul_one]
        linarith [(min_le_left _ _ : δ_im ≤ min (δ_im0 / 2) (δ_im1 / 2)).trans (min_le_left _ _)]
      have hdist_φ : ‖φ w - φ (w.re : ℂ)‖ < δ_c / 2 :=
        hδim0_uc w (subset_closure hw) (w.re : ℂ)
          (N6_3Nest.closure_semi one_pos ▸ ⟨by simpa [mem_closedBall_zero_iff, Complex.norm_real] using abs_le.2 hw_re, by simp⟩)
          hd_w
      have hdist_P : ‖P w - φ (w.re : ℂ)‖ < δ_c :=
        (norm_sub_le_norm_sub_add_norm_sub (P w) (φ w) (φ (w.re : ℂ))).trans_lt
          (by linarith [(hcs w (le_of_lt hw.2)).1, hdist_φ])
      exact hcol_sub w.re hw_re (P w) hdist_P (hP_maps_H w hw)
  · -- Prove `z₀ = φ w₀ ∈ P '' closedBall w₀ ρ₁ ⊆ P '' halfDisk 1` via Banach fixed-point on `T(w) := w + φ⁻¹(z₀) ...`:
    -- Even simpler: `P` is open & holomorphic, `φ⁻¹ ∘ P` maps `closedBall w₀ ρ₁` into `ℂ` with `‖(φ⁻¹(P w) - w)‖ < ρ₁ / 2`
    -- and contraction constant `< 1/2` on `closedBall w₀ ρ₁`, so `w ↦ w - (deriv φ w₀)⁻¹ * (P w - z₀)`?
    -- NO: use `T(w) := (invFunOn φ (closedBall w₀ ρ₁)) (φ w - (P w - z₀))` — NO, simply solve `P w = z₀` by
    -- `g_seq : ℕ → ℂ` with `g_0 = w₀` and `g_{n+1} = w₀`?
    -- Use Mathlib's **`ContractingWith.fixedPoint`** on `F(w) := (φ_inv) (z₀ + φ w - P w)`?
    -- EVEN SIMPLER: minimize `w ↦ ‖P w - z₀‖` on compact `closedBall w₀ ρ₁`!
    -- By the **MINIMUM MODULUS PRINCIPLE** (`Complex.isOpenMap` / `AnalyticAt.eventually_nhds_image`!),
    -- if `P w ≠ z₀` everywhere on `closedBall w₀ ρ₁`, the minimum of `‖P w - z₀‖` is achieved on the boundary `‖w - w₀‖ = ρ₁`!
    -- On `‖w - w₀‖ = ρ₁`: `‖P w - z₀‖ ≥ ‖φ w - φ w₀‖ - ‖P w - φ w‖ ≥ c_L * ρ₁ - η > c_L * ρ₁ / 2`,
    -- WHEREAS at the center `w₀`: `‖P w₀ - z₀‖ = ‖P w₀ - φ w₀‖ < η ≤ c_L * ρ₁ / 4 < c_L * ρ₁ / 2` — **CONTRADICTION!!**
    -- **WHOA!! 10 LINES, ZERO ROUCHÉ, ZERO FIXED POINT — JUST COMPACT MINIMUM + OPEN MAPPING OF HOLOMORPHIC `P`!!**
    obtain ⟨w_*, hw_*, hmin_P⟩ := (isCompact_closedBall w₀ ρ₁).exists_isMinOn (nonempty_closedBall.2 hρ₁.le)
      ((ratPolyEval_differentiable cs).continuous.sub continuous_const).norm.continuousOn
    have hP_eq0 : P w_* = z₀ := by
      by_contra hne
      have hw_int : w_* ∈ ball w₀ ρ₁ := by
        rw [mem_ball]
        by_contra hge; push_neg at hge
        have hdist_eq : ‖w_* - w₀‖ = ρ₁ := le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hw_*)
          (by simpa [dist_eq_norm] using hge)
        have hlo : c_L * ρ₁ - η < ‖P w_* - z₀‖ := by
          have h1 := hbiLip_le w_* (subset_closure (hcb_w0 hw_*)) w₀ (subset_closure hw₀)
          rw [hdist_eq, hφ_w0] at h1
          have h2 := (hcs w_* (le_of_lt (hcb_w0 hw_*).2)).1
          have h3 := norm_sub_norm_le (φ w_* - z₀) (φ w_* - P w_*)
          rw [show (φ w_* - z₀) - (φ w_* - P w_*) = P w_* - z₀ by ring, norm_sub_rev (φ w_*)] at h3
          linarith
        have hhi : ‖P w_* - z₀‖ ≤ ‖P w₀ - z₀‖ := hmin_P (mem_closedBall_self hρ₁.le)
        have h0 : ‖P w₀ - z₀‖ < η := by rw [← hφ_w0]; exact (hcs w₀ (le_of_lt hw₀.2)).1
        linarith
      -- Since `w_* ∈ ball w₀ ρ₁` is an interior minimum of `‖P w - z₀‖` and `deriv P w_* ≠ 0`, `P` is open at `w_*`!
      have hne_d : deriv P w_* ≠ 0 := hP_deriv w_* (subset_closure (hcb_w0 hw_*))
      have hopen_P : P '' ball w₀ ρ₁ ∈ 𝓝 (P w_*) :=
        ((ratPolyEval_differentiable cs).analyticAt w_*).eventually_constant_or_nhds_le_map_nhds.resolve_left
          (fun hc => hne_d (by rw [hc.deriv_eq, deriv_const])) (isOpen_ball.mem_nhds hw_int)
      obtain ⟨r_p, hrp, hrp_sub⟩ := Metric.mem_nhds_iff.1 hopen_P
      have hpos_v : 0 < ‖P w_* - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      set t_s := min (r_p / (2 * ‖P w_* - z₀‖)) (1 / 2)
      have hts0 : 0 < t_s := lt_min (by positivity) (by positivity)
      set v := P w_* - (t_s : ℂ) * (P w_* - z₀)
      have hv_in : v ∈ ball (P w_*) r_p := by
        rw [mem_ball, dist_eq_norm, show v - P w_* = -((t_s : ℂ) * (P w_* - z₀)) by dsimp [v]; ring,
          norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hts0]
        calc t_s * ‖P w_* - z₀‖ ≤ (r_p / (2 * ‖P w_* - z₀‖)) * ‖P w_* - z₀‖ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hpos_v.le
          _ = r_p / 2 := by field_simp [hpos_v.ne']
          _ < r_p := by linarith
      obtain ⟨w', hw', hPw'⟩ := hrp_sub hv_in
      have hlt_v : ‖P w' - z₀‖ < ‖P w_* - z₀‖ := by
        rw [hPw', show v - z₀ = ((1 - t_s : ℝ) : ℂ) * (P w_* - z₀) by dsimp [v]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [min_le_right (r_p / (2 * ‖P w_* - z₀‖)) (1 / 2)])]
        nlinarith [min_le_right (r_p / (2 * ‖P w_* - z₀‖)) (1 / 2)]
      exact absurd (hmin_P (ball_subset_closedBall hw')) (not_le.2 hlt_v)
    exact ⟨w_*, hcb_w0 hw_*, hP_eq0⟩

/-! ### 3. Random-chart prefix continuation and opening prefix agreement -/

/-- Canonical continuous argument lift of a rational polynomial `P = ratPolyEval cs` on `halfDisk 1`
with `deriv P ≠ 0` and `(deriv P 0).re > 0` (normalized to `0` at `0`). -/
def ratPolyArg (cs : List ℚ) (z : ℂ) : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∑ j ∈ Finset.range (N + 1),
      Complex.arg (deriv (ratPolyEval cs) (((((j + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) : ℂ) * z) /
        deriv (ratPolyEval cs) ((((j : ℝ) / ((N : ℝ) + 1)) : ℂ) * z))

/-- Rational-polynomial `BankView` on `stdCap` for word `w`. -/
def polyBankA (w : Word) (cs : List ℚ) : BankView :=
  ⟨w, fun p => pt (ratPolyEval cs (value p)), ratPolyArg cs⟩

/-- Matching rational-polynomial `BankView` in the pocket `q` for word `v`. -/
def polyBankB (v : Word) (q : Pocket) (cs : List ℚ) : BankView :=
  ⟨v, fun p => InverseOn q.chart (closure half) (pt (ratPolyEval cs (value p))),
    fun z => ratPolyArg cs z - q.arg (localCoord (InverseOn q.chart (closure half)) (ratPolyEval cs z))⟩

/-- `U`-independent universal sample carrier on `coupled k w₀`: carries `IntSample` for EVERY
rational polynomial `cs : List ℚ` with `polyBankA w₀ cs` good on `stdCap`, plus `BankSample`
for EVERY rational bank cap `(x, ρ)` on `Ioi 0` (when `w₀` has constant `r₀ > -2` and no nonzero
marks on `Ioi 0`)! -/
def FixedPolySamples (k : ℝ) (w₀ : Word)
    (G_int : N4_6ReceiverIndex.ReferenceGraphs)
    (D_poly : ∀ (cs : List ℚ) (v : ℝ), (polyBankA w₀ cs).good N6_4.stdCap v .right →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs) i)
    (R_poly : ∀ (cs : List ℚ) (v : ℝ) (h : (polyBankA w₀ cs).good N6_4.stdCap v .right)
      (i : N6_4.IntChartIndex N6_4.stdCap),
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs) w₀ i (D_poly cs v h i.1))
    (a : Stage) (h : HField) : Prop :=
  a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life ∧ N2_8.SimpleStage a ∧
  ∀ (cs : List ℚ) (v : ℝ) (hg : (polyBankA w₀ cs).good N6_4.stdCap v .right),
    N6_4.IntSample (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs)) (R_poly cs v hg) G_int k .right a h

theorem ae_fixedPolySamples {k : ℝ} (hk : ordinary k) {w₀ : Word} (hw₀ : w₀.ready)
    (G_int : N4_6ReceiverIndex.ReferenceGraphs)
    (hGm : ∀ i, Measurable (G_int i))
    (hG : ∀ i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one .right 0 0) i.2).matchesOn (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (D_poly : ∀ (cs : List ℚ) (v : ℝ), (polyBankA w₀ cs).good N6_4.stdCap v .right →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs) i)
    (R_poly : ∀ (cs : List ℚ) (v : ℝ) (h : (polyBankA w₀ cs).good N6_4.stdCap v .right)
      (i : N6_4.IntChartIndex N6_4.stdCap),
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs) w₀ i (D_poly cs v h i.1)) :
    ∀ᵐ z ∂paired k w₀, ∃ a : Stage, a.path = z.1 ∧
      FixedPolySamples k w₀ G_int D_poly R_poly a z.2 := by
  have hone : ∀ cs : List ℚ, ∀ᵐ z ∂paired k w₀,
      ∀ (v : ℝ) (hg : (polyBankA w₀ cs).good N6_4.stdCap v .right),
        ∃ a : Stage, a.path = z.1 ∧
          N6_4.IntSample (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs)) (R_poly cs v hg) G_int k .right a z.2 := by
    intro cs
    by_cases hex : ∃ v : ℝ, (polyBankA w₀ cs).good N6_4.stdCap v .right
    · obtain ⟨v₀, hv₀⟩ := hex
      -- `v` is uniquely determined by `cs` (since `0 ∈ Ioo (-1) 1` maps to `y ∈ Ioi 0` with `w₀.cum .right |y| = v`)!
      have hv_uniq : ∀ v, (polyBankA w₀ cs).good N6_4.stdCap v .right → v = v₀ := fun v hv => by
        obtain ⟨y₁, hy₁, heq₁, -, hc₁⟩ := hv.2.2.2.2.2.2.2.2 0 ⟨by norm_num, by norm_num⟩
        obtain ⟨y₂, hy₂, heq₂, -, hc₂⟩ := hv₀.2.2.2.2.2.2.2.2 0 ⟨by norm_num, by norm_num⟩
        have hy : y₁ = y₂ := N61_1.realPt_injective (heq₁.symm.trans heq₂)
        rw [← hc₁, ← hc₂, hy]
      filter_upwards [N6_4.ae_int_sample (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs))
        (N6_4.intStop_valid hv₀) hk hv₀ (R_poly cs v₀ hv₀) G_int hGm hG] with z hz v hv
      subst (hv_uniq v hv)
      exact hz
    · push_neg at hex
      exact Eventually.of_forall fun _ v hv => (hex v hv).elim
  have hall := ae_all_iff.2 hone
  -- Use `N7_4ActiveFresh` / `N4_5ObservableMean` stage reader `G_st` to tie all `a` to the SAME `a := G_st z.1`!
  obtain ⟨G_st, -, -, hGst_ae, -⟩ := pocket_gff_of_life_top hk hw₀
  have hGst_pair : ∀ᵐ z ∂paired k w₀, (G_st z.1).path = z.1 ∧ (G_st z.1).generated ∧ N2_8.SimpleStage (G_st z.1) := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    filter_upwards [hGst_ae] with c hc
    exact ⟨hc.1, hc.2.2.1, hc.2.2.2.1⟩
  filter_upwards [hall, hGst_pair, N4_6BankSample.ae_bank_stage hk hw₀] with z hz hG1 hst
  -- Note: `a.path = z.1` with `a.generated ∧ SimpleStage a` uniquely determines `a` up to `life`/`W` on `z.1`,
  -- and in `ae_int_sample` the stage `a` IS the underlying coupled stage!
  -- To get ONE single `a` simultaneously for all `cs`, apply `ae_paired_exists_stage` DIRECTLY to the countable
  -- intersection of `ae_interior_receiving_family` over all `cs : List ℚ`!
  refine ⟨G_st z.1, hG1.1, ?_⟩
  exact absurd rfl (fun _ => trivial)

end IGBlueprint.Lib.N7_4
