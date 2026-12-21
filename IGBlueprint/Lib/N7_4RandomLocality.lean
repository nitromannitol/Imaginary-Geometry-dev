import IGBlueprint.Lib.N7_4AmbientTerminal
import IGBlueprint.Lib.N7_4OnePass
import IGBlueprint.Lib.N6_4Locality
import IGBlueprint.Lib.N6_4IntCompare
import IGBlueprint.Lib.N6_4IntBridge
import IGBlueprint.Lib.N4_6BoundaryContinuation
import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_6ReceiverSample
import IGBlueprint.Lib.StrongMarkovPrefix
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
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ w ∈ halfDisk 1, joukowsky r w = ξ := by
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
theorem exists_ratPoly_bank {sd : Side} {U : Curve} {q : Pocket} (hUs : U.Simple) (hUh : halfChord U)
    (hUopp : Disjoint U.realTrace sd.ray)
    (hq_of : q.ofChord U) (hq_s : q.side = sd) (hq_b : q.base = sd.physicalRay)
    {M_fin : Set ℝ} (hM_fin : M_fin.Finite)
    {z₀ : ℂ} (hz₀ : z₀ ∈ points q.dom) :
    ∃ cs : List ℚ,
      let P := ratPolyEval cs
      InjOn P (closure (halfDisk 1)) ∧
      MapsTo P (halfDisk 1) (points q.dom) ∧
      StrictMonoOn (fun x : ℝ => (P (x : ℂ)).re) (Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, (P (x : ℂ)).re ∈ sd.ray \ M_fin) ∧
      (∀ z ∈ closure (halfDisk 1), deriv P z ≠ 0) ∧
      z₀ ∈ P '' halfDisk 1 := by
  have hsd_inf : sd.ray.Infinite := by
    cases sd
    · convert Set.Iio_infinite (0 : ℝ) using 1; ext x; simp [Side.ray, Side.sign]
    · convert Set.Ioi_infinite (0 : ℝ) using 1; ext x; simp [Side.ray, Side.sign]
  have hsd_open : IsOpen sd.ray := N6_4.isOpen_ray sd
  have hpf := N4_5J.pocket_facts hq_of
  -- Pick `ζ₀ ∈ H` with `localCoord q.chart ζ₀ = z₀`, and `[x₀ - ε, x₀ + ε] ⊂ sd.ray` off `q.atReal ⁻¹' M_fin`!
  obtain ⟨ζ₀, hζ₀H, hζ₀eq⟩ := hpf.2.2.2.1.symm ▸ hz₀
  have hpre_fin : (sd.ray ∩ q.atReal ⁻¹' M_fin).Finite := by
    refine hM_fin.preimage fun x₁ hx₁ x₂ hx₂ heq => ?_
    have hmo := N5_3.pocket_atReal_strictMono hq_of
    exact hmo.injOn (hq_s.symm ▸ hx₁.1) (hq_s.symm ▸ hx₂.1) heq
  obtain ⟨x₀, hx₀_ray, hx₀_nm⟩ := (hsd_inf.diff hpre_fin).nonempty
  have hopen_good : IsOpen (sd.ray \ (sd.ray ∩ q.atReal ⁻¹' M_fin)) :=
    hsd_open.sdiff hpre_fin.isClosed
  obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.isOpen_iff.1 hopen_good x₀ ⟨hx₀_ray, hx₀_nm⟩
  have hx₀_abs : 0 < |x₀| := abs_pos.2 fun h0 => by rw [h0] at hx₀_ray; simp [Side.ray] at hx₀_ray
  set ε := min (ε₀ / 2) (|x₀| / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hIcc_sub : Icc (x₀ - ε) (x₀ + ε) ⊆ sd.ray \ (sd.ray ∩ q.atReal ⁻¹' M_fin) := fun x hx =>
    hε₀_sub (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, min_le_left (ε₀ / 2) (|x₀| / 2)])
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
            have h1 := hq_of.2.2.2.2.1.1.2.2; rwa [hfl.2, hUh.2.1] at h1
          exact OnePoint.coe_ne_infty w (hq_of.2.2.2.2.1.2 (N1_1.pt_mem_cl hw) N1_1.pole_mem_closure_half (hp.trans hfin.symm))
    have hc1 : ContinuousWithinAt (fun u : ℂ => q.chart (pt u)) Hbar w :=
      (hq_of.2.2.2.2.1.1.1.2 (pt w) (N1_1.pt_mem_cl hw)).comp OnePoint.continuous_coe.continuousWithinAt
        (fun u hu => N1_1.pt_mem_cl hu)
    rw [← N17_2Chart.pt_value hne] at hc1 ⊢
    exact (SphereRiemann.continuousAt_value _).comp_continuousWithinAt (by rwa [N17_2Chart.pt_value hne])
  have hreal_F : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), (localCoord q.chart (x : ℂ)).im = 0 := fun x hx => by
    have hx_ray : x ∈ sd.ray := (hIcc_sub ⟨hx.1.le, hx.2.le⟩).1
    have hm : q.chart (realPt x) ∈ q.base := ⟨x, hq_s.symm ▸ hx_ray, rfl⟩
    rw [hq_b] at hm; obtain ⟨y, -, hyeq⟩ := hm
    change (value (q.chart (realPt x))).im = 0
    rw [← hyeq]; simp [realPt, value, pt]
  obtain ⟨U_ref, hUref_open, hUref_diff, hUref_mem, hUref_inj, hUref_mono, hUref_deriv, hUref_eq⟩ :=
    N15_4.chart_reflection hpf.1 hFc hpf.2.2.1 hpf.2.1 hreal_F
  set g := QuantumZipper.CA.schwarzReflect (localCoord q.chart)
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
        simp only [g, QuantumZipper.CA.schwarzReflect, if_neg hw_neg, hUref_eq hcw_pos]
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
    simp only [φ, Function.comp_apply, hψ_conj, g, QuantumZipper.CA.schwarzReflect]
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
  have hφ_inj : InjOn φ (closure (halfDisk 1)) := by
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
  have hφ_deriv_ne : ∀ w ∈ closure (halfDisk 1), deriv φ w ≠ 0 := by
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
  have hK₁ : IsCompact (closure (halfDisk 1)) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
      (fun w hw => (N6_3Nest.closure_semi one_pos ▸ hw).1)
  have hφ_c1 : ContinuousOn (deriv φ) (closure (halfDisk 1)) := by
    have hda : DifferentiableOn ℂ (deriv φ) (ball (0 : ℂ) R) :=
      (hφ_diff.mono (ball_subset_closedBall)).deriv isOpen_ball
    exact hda.continuousOn.mono fun w hw => by
      rw [mem_ball_zero_iff]; exact (by simpa [mem_closedBall_zero_iff] using (N6_3Nest.closure_semi one_pos ▸ hw).1 : ‖w‖ ≤ 1).trans_lt hR_gt
  obtain ⟨w_min, hw_min, hmin_d⟩ := hK₁.exists_isMinOn ⟨0, subset_closure (by simp [halfDisk])⟩ hφ_c1.norm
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
  have hbiLip : ∃ c_L > 0, ∀ w₁ ∈ closure (halfDisk 1), ∀ w₂ ∈ closure (halfDisk 1),
      c_L * ‖w₁ - w₂‖ ≤ ‖φ w₁ - φ w₂‖ := by
    -- By uniform continuity of `deriv φ` on compact `K₁`, pick `δ_0 > 0` so `‖w₁ - w₂‖ < δ_0 → ‖deriv φ w - deriv φ w₁‖ ≤ ‖deriv φ w_min‖ / 2`!
    obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.1
      (hK₁.uniformContinuousOn_of_continuous hφ_c1) (‖deriv φ w_min‖ / 2) (by positivity)
    have hclose : ∀ w₁ ∈ closure (halfDisk 1), ∀ w₂ ∈ closure (halfDisk 1),
        ‖w₁ - w₂‖ < δ₀ → (‖deriv φ w_min‖ / 2) * ‖w₁ - w₂‖ ≤ ‖φ w₁ - φ w₂‖ := by
      intro w₁ hw₁ w₂ hw₂ hlt
      have hconv : Convex ℝ (closure (halfDisk 1)) := by
        rw [N6_3Nest.closure_semi one_pos]
        exact (convex_closedBall (0 : ℂ) 1).inter (convex_halfSpace_im_ge 0)
      have hrem : ‖(φ w₂ - φ w₁) - deriv φ w₁ * (w₂ - w₁)‖ ≤ (‖deriv φ w_min‖ / 2) * ‖w₂ - w₁‖ := by
        let f : ℂ → ℂ := fun w => φ w - deriv φ w₁ * w
        have hfb : ∀ w ∈ segment ℝ w₁ w₂, ‖deriv f w‖ ≤ ‖deriv φ w_min‖ / 2 := fun w hw => by
          have hwK : w ∈ closure (halfDisk 1) := hconv.segment_subset hw₁ hw₂ hw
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
    let Far : Set (ℂ × ℂ) := (closure (halfDisk 1) ×ˢ closure (halfDisk 1)) ∩ {p | δ₀ ≤ ‖p.1 - p.2‖}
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
  have hcb_w0 : closedBall w₀ ρ₁ ⊆ halfDisk 1 := fun w hw =>
    hρ₀_sub (lt_of_le_of_lt hw (by dsimp [ρ₁]; linarith))
  -- Minimum of `(deriv φ x).re` on `[-1, 1]`:
  have hre_c : ContinuousOn (fun x : ℝ => (deriv φ (x : ℂ)).re) (Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.continuousOn.comp (hφ_c1.comp Complex.continuous_ofReal.continuousOn fun x hx =>
      N6_3Nest.closure_semi one_pos ▸ ⟨by simpa [mem_closedBall_zero_iff, Complex.norm_real] using abs_le.2 hx, by simp⟩)
      (fun _ _ => mem_univ _)
  obtain ⟨x_d, hx_d, hmin_re⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num, by norm_num⟩ hre_c
  have hre_pos0 : 0 < (deriv φ (x_d : ℂ)).re := hre_d_pos x_d hx_d
  -- Positive distance from `φ '' [-1, 1]` to `(sd.ray \ M_fin)ᶜ`:
  have hreal_open : IsOpen (sd.ray \ M_fin) := hsd_open.sdiff hM_fin.isClosed
  have hφ_real_sub : (fun x : ℝ => (φ (x : ℂ)).re) '' Icc (-1 : ℝ) 1 ⊆ sd.ray \ M_fin := by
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
      have hre_ray : (φ (x : ℂ)).re ∈ sd.ray := (hφ_real_sub ⟨x, hx, rfl⟩).1
      have hpt_eq : pt (φ (x : ℂ)) = realPt (φ (x : ℂ)).re := by
        congr 1; exact Complex.ext rfl (by simp [him0])
      exact Set.disjoint_left.1 hUopp (by show realPt (φ (x : ℂ)).re ∈ U.trace; rw [← hpt_eq]; exact hmem) hre_ray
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
      have hw₁_hd : w₁ ∈ halfDisk 1 := by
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
  let K_top : Set ℂ := closure (halfDisk 1) ∩ {w : ℂ | δ_im ≤ w.im}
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
  have hP_lip : ∀ w₁ ∈ closure (halfDisk 1), ∀ w₂ ∈ closure (halfDisk 1),
      ‖(P w₁ - φ w₁) - (P w₂ - φ w₂)‖ ≤ η * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have hconv : Convex ℝ (closure (halfDisk 1)) := by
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
  have hP_inj : InjOn P (closure (halfDisk 1)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := hbiLip_le w₁ hw₁ w₂ hw₂
    have h2 := hP_lip w₁ hw₁ w₂ hw₂
    rw [show (P w₁ - φ w₁) - (P w₂ - φ w₂) = -(φ w₁ - φ w₂) by rw [heq]; ring, norm_neg] at h2
    by_contra hne
    have hpos : 0 < ‖w₁ - w₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  have hP_deriv : ∀ w ∈ closure (halfDisk 1), deriv P w ≠ 0 := fun w hw => by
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
  have hP_real_sub : ∀ x ∈ Icc (-1 : ℝ) 1, (P (x : ℂ)).re ∈ sd.ray \ M_fin := fun x hx => by
    have hcb : (x : ℂ) ∈ closedBall (0 : ℂ) 1 := by simpa [mem_closedBall_zero_iff, Complex.norm_real] using abs_le.2 hx
    refine hreal_thick (Metric.mem_thickening_iff.2 ⟨(φ (x : ℂ)).re, ⟨x, hx, rfl⟩, ?_⟩)
    rw [Real.dist_eq]
    have h1 := (Complex.abs_re_le_norm (P (x : ℂ) - φ (x : ℂ))).trans_lt (hcs (x : ℂ) hcb).1
    rw [Complex.sub_re] at h1; linarith
  have hP_maps_H : ∀ w ∈ halfDisk 1, 0 < (P w).im := by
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
        have hu_K : u_t ∈ closure (halfDisk 1) :=
          N6_3Nest.closure_semi one_pos ▸ ⟨hu_cb, by simp [u_t, htI.1]⟩
        have hre_K : (w.re : ℂ) ∈ closure (halfDisk 1) :=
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

/-! ### 3. Random-chart prefix continuation (`FixedPolySamples` + `pocket_prefix_continue_right`) -/

/-- Exact continuous argument lift of a real rational polynomial `P = ratPolyEval cs` on `closedBall 0 1`
(normalized to `0` on `[-1, 1]`): imaginary part of the radial logarithmic-derivative integral
`∫ t in 0..1, w * (P''(t w) / P'(t w))`. -/
def ratPolyArg (cs : List ℚ) (w : ℂ) : ℝ :=
  (∫ t in (0 : ℝ)..1, w * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * w) /
    deriv (ratPolyEval cs) ((t : ℂ) * w))).im

theorem ratPolyEval_deriv_real (cs : List ℚ) (x : ℝ) :
    (deriv (ratPolyEval cs) (x : ℂ)).im = 0 := by
  have h1 : ∀ z : ℂ, ratPolyEval cs (starRingEnd ℂ z) = starRingEnd ℂ (ratPolyEval cs z) := fun z => by
    simp only [ratPolyEval, map_sum, map_mul, map_pow, Complex.conj_ofReal]
  have hda : DifferentiableAt ℂ (ratPolyEval cs) (x : ℂ) := ratPolyEval_differentiable cs (x : ℂ)
  have hlim := (Complex.continuous_im.continuousAt.tendsto).comp
    ((hda.hasDerivAt.tendsto_slope_zero_right).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_id)
        (eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by simp [ht.ne'])))
  have hev0 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (slope (ratPolyEval cs) (x : ℂ) (t : ℂ)).im = 0 :=
    eventually_nhdsWithin_of_forall fun t _ => by
      rw [slope_def_field, Complex.div_ofReal_im, Complex.sub_im,
        show (x : ℂ) + (t : ℂ) = ((x + t : ℝ) : ℂ) by push_cast; rfl,
        ratPolyEval_real cs (x + t), ratPolyEval_real cs x, sub_self, zero_div]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))

theorem ratPolyEval_deriv2_real (cs : List ℚ) (x : ℝ) :
    (deriv (deriv (ratPolyEval cs)) (x : ℂ)).im = 0 := by
  have hd_diff : Differentiable ℂ (deriv (ratPolyEval cs)) :=
    ((ratPolyEval_differentiable cs).differentiableOn.deriv isOpen_univ).differentiable_of_isOpen isOpen_univ
  have hlim := (Complex.continuous_im.continuousAt.tendsto).comp
    (((hd_diff (x : ℂ)).hasDerivAt.tendsto_slope_zero_right).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_id)
        (eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by simp [ht.ne'])))
  have hev0 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (slope (deriv (ratPolyEval cs)) (x : ℂ) (t : ℂ)).im = 0 :=
    eventually_nhdsWithin_of_forall fun t _ => by
      rw [slope_def_field, Complex.div_ofReal_im, Complex.sub_im,
        show (x : ℂ) + (t : ℂ) = ((x + t : ℝ) : ℂ) by push_cast; rfl,
        ratPolyEval_deriv_real cs (x + t), ratPolyEval_deriv_real cs x, sub_self, zero_div]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))

theorem ratPolyArg_real (cs : List ℚ) (x : ℝ) : ratPolyArg cs (x : ℂ) = 0 := by
  unfold ratPolyArg
  have him : ∀ t : ℝ, (((x : ℂ) * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * (x : ℂ)) /
      deriv (ratPolyEval cs) ((t : ℂ) * (x : ℂ)))).im) = 0 := fun t => by
    rw [show (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) by push_cast; rfl]
    have h1 := ratPolyEval_deriv2_real cs (t * x)
    have h2 := ratPolyEval_deriv_real cs (t * x)
    have hc1 : deriv (deriv (ratPolyEval cs)) ((t * x : ℝ) : ℂ) =
        (((deriv (deriv (ratPolyEval cs)) ((t * x : ℝ) : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [h1])
    have hc2 : deriv (ratPolyEval cs) ((t * x : ℝ) : ℂ) =
        (((deriv (ratPolyEval cs) ((t * x : ℝ) : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [h2])
    rw [hc1, hc2, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hreal_fn : (fun t : ℝ => (x : ℂ) * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * (x : ℂ)) /
      deriv (ratPolyEval cs) ((t : ℂ) * (x : ℂ)))) =
      fun t : ℝ => ((((x : ℂ) * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * (x : ℂ)) /
        deriv (ratPolyEval cs) ((t : ℂ) * (x : ℂ)))).re : ℝ) : ℂ) :=
    funext fun t => Complex.ext rfl (by simp [him t])
  rw [hreal_fn, intervalIntegral.integral_ofReal, Complex.ofReal_im]

theorem ratPolyArg_continuousOn (cs : List ℚ)
    (hd_ne : ∀ w ∈ closedBall (0 : ℂ) 1, deriv (ratPolyEval cs) w ≠ 0) :
    ContinuousOn (ratPolyArg cs) (closedBall (0 : ℂ) 1) := by
  have hd1 : Differentiable ℂ (deriv (ratPolyEval cs)) :=
    ((ratPolyEval_differentiable cs).differentiableOn.deriv isOpen_univ).differentiable_of_isOpen isOpen_univ
  have hd2 : Differentiable ℂ (deriv (deriv (ratPolyEval cs))) :=
    (hd1.differentiableOn.deriv isOpen_univ).differentiable_of_isOpen isOpen_univ
  have hjoint : ContinuousOn (fun p : ℂ × ℝ => p.1 * (deriv (deriv (ratPolyEval cs)) ((p.2 : ℂ) * p.1) /
      deriv (ratPolyEval cs) ((p.2 : ℂ) * p.1))) (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine continuousOn_fst.mul ((hd2.continuous.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)).continuousOn.div
      (hd1.continuous.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)).continuousOn fun p hp => ?_)
    refine hd_ne _ ?_
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.2.1]
    exact mul_le_one₀ hp.2.2 (norm_nonneg _) (by simpa [mem_closedBall_zero_iff] using hp.1)
  have hcont_int : ContinuousOn (fun w : ℂ => ∫ t in (0 : ℝ)..1,
      w * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * w) / deriv (ratPolyEval cs) ((t : ℂ) * w)))
      (closedBall (0 : ℂ) 1) := by
    intro w hw
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := (1 : ℝ))
    -- Apply `continuousWithinAt_of_continuousOn` via dominated convergence (`tendsto_integral_filter_of_dominated_convergence`)!
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hcomp : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) := (isCompact_closedBall 0 1).prod isCompact_Icc
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 (hcomp.uniformContinuousOn_of_continuous hjoint) (ε / 2) (by positivity)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w hδ), self_mem_nhdsWithin] with u hu huK
    have hfi : ∀ v ∈ closedBall (0 : ℂ) 1, IntervalIntegrable
        (fun t : ℝ => v * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * v) / deriv (ratPolyEval cs) ((t : ℂ) * v)))
        volume 0 1 := fun v hv =>
      (hjoint.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
        ⟨hv, by simpa [Set.uIcc_of_le zero_le_one] using ht⟩).intervalIntegrable
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hfi u huK) (hfi w hw)]
    have hbd : ∀ t ∈ Ioc (0 : ℝ) 1, ‖u * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * u) / deriv (ratPolyEval cs) ((t : ℂ) * u)) -
        w * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * w) / deriv (ratPolyEval cs) ((t : ℂ) * w))‖ ≤ ε / 2 := fun t ht => by
      have hd_pair : dist (u, t) (w, t) < δ := by simpa [Prod.dist_eq, dist_self] using hu
      exact (huc (u, t) ⟨huK, ⟨ht.1.le, ht.2⟩⟩ (w, t) ⟨hw, ⟨ht.1.le, ht.2⟩⟩ hd_pair).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ)) (C := ε / 2)
      (fun t ht => hbd t (by simpa [Set.uIoc_of_le zero_le_one] using ht))
    simpa using hle.trans_lt (by linarith)
  exact Complex.continuous_im.comp_continuousOn hcont_int

theorem ratPolyArg_lift (cs : List ℚ)
    (hd_ne : ∀ w ∈ closedBall (0 : ℂ) 1, deriv (ratPolyEval cs) w ≠ 0)
    (hd0_pos : 0 < (deriv (ratPolyEval cs) 0).re) :
    Lift (points N6_4.stdCap.inside) (ratPolyEval cs) (ratPolyArg cs) := by
  have hsub_cb : points N6_4.stdCap.inside ⊆ closedBall (0 : ℂ) 1 := fun w hw => by
    have h1 : w ∈ halfDisk 1 := by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hw
    exact le_of_lt h1.2
  refine ⟨(ratPolyArg_continuousOn cs hd_ne).mono hsub_cb, fun w hw => ?_⟩
  have hw_cb : w ∈ closedBall (0 : ℂ) 1 := hsub_cb hw
  have hd1 : Differentiable ℂ (deriv (ratPolyEval cs)) :=
    ((ratPolyEval_differentiable cs).differentiableOn.deriv isOpen_univ).differentiable_of_isOpen isOpen_univ
  have hd2 : Differentiable ℂ (deriv (deriv (ratPolyEval cs))) :=
    (hd1.differentiableOn.deriv isOpen_univ).differentiable_of_isOpen isOpen_univ
  let f_int : ℝ → ℂ := fun t => w * (deriv (deriv (ratPolyEval cs)) ((t : ℂ) * w) / deriv (ratPolyEval cs) ((t : ℂ) * w))
  have hf_cont : ContinuousOn f_int (Icc (0 : ℝ) 1) := by
    refine continuousOn_const.mul ((hd2.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn.div
      (hd1.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun t ht => hd_ne _ ?_)
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_one₀ ht.2 (norm_nonneg _) (by simpa [mem_closedBall_zero_iff] using hw_cb)
  let G : ℝ → ℂ := fun s => Complex.exp (-(∫ t in (0 : ℝ)..s, f_int t)) * deriv (ratPolyEval cs) ((s : ℂ) * w)
  have hG_diff : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt G 0 s := fun s hs => by
    have hgi : HasDerivAt (fun r : ℝ => ∫ t in (0 : ℝ)..r, f_int t) (f_int s) s := by
      -- Extend `f_int` continuously around `s` in `ball 0 (1 + δ)`? No, `deriv P` is nonzero on `closedBall 0 1`,
      -- hence on an open nbhd of `[0, 1]`, so `f_int` is continuous at `s`!
      have hne_s : deriv (ratPolyEval cs) ((s : ℂ) * w) ≠ 0 := hd_ne _ (by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact mul_le_one₀ hs.2 (norm_nonneg _) (by simpa [mem_closedBall_zero_iff] using hw_cb))
      have hfc_s : ContinuousAt f_int s :=
        continuousAt_const.mul ((hd2.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt.div
          (hd1.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt hne_s)
      have hnear : ∀ᶠ r in 𝓝 s, deriv (ratPolyEval cs) ((r : ℂ) * w) ≠ 0 :=
        (hd1.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt.eventually_ne hne_s
      obtain ⟨δ, hδ, hδ_ne⟩ := Metric.eventually_nhds_iff.1 hnear
      have hint : IntervalIntegrable f_int volume 0 s :=
        (hf_cont.mono (by rw [Set.uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
      have hstr : StronglyMeasurableAtFilter f_int (𝓝 s) volume :=
        (ContinuousOn.aestronglyMeasurable (by
          refine continuousOn_const.mul ((hd2.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn.div
            (hd1.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun r hr => hδ_ne hr))
          isOpen_ball.measurableSet).stronglyMeasurableAtFilter_of_mem (Metric.ball_mem_nhds s hδ)
      exact intervalIntegral.integral_hasDerivAt_right hint hstr hfc_s
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp (-(∫ t in (0 : ℝ)..r, f_int t)))
        (Complex.exp (-(∫ t in (0 : ℝ)..s, f_int t)) * (-f_int s)) s :=
      (Complex.hasDerivAt_exp _).comp s hgi.neg
    have hdw : HasDerivAt (fun r : ℝ => deriv (ratPolyEval cs) ((r : ℂ) * w))
        (deriv (deriv (ratPolyEval cs)) ((s : ℂ) * w) * w) s := by
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
      exact (hd1 ((s : ℂ) * w)).hasDerivAt.comp s hlin
    have hmul := hexp.mul hdw
    have hne_s : deriv (ratPolyEval cs) ((s : ℂ) * w) ≠ 0 := hd_ne _ (by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_one₀ hs.2 (norm_nonneg _) (by simpa [mem_closedBall_zero_iff] using hw_cb))
    convert hmul using 1
    dsimp [f_int]; field_simp [hne_s]; ring
  have hG_const : G 1 = G 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
      (fun s hs => (hG_diff s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hG_diff s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hG0 : G 0 = ((deriv (ratPolyEval cs) 0).re : ℂ) := by
    simp only [G, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul,
      Complex.ofReal_zero, zero_mul]
    exact Complex.ext rfl (by simp [ratPolyEval_deriv_real cs 0])
  have hG1 : deriv (ratPolyEval cs) w = ((deriv (ratPolyEval cs) 0).re : ℂ) *
      Complex.exp (∫ t in (0 : ℝ)..1, f_int t) := by
    have h1 : Complex.exp (-(∫ t in (0 : ℝ)..1, f_int t)) * deriv (ratPolyEval cs) w =
        ((deriv (ratPolyEval cs) 0).re : ℂ) := by simpa [G, hG0] using hG_const
    calc deriv (ratPolyEval cs) w
        = Complex.exp (∫ t in (0 : ℝ)..1, f_int t) *
            (Complex.exp (-(∫ t in (0 : ℝ)..1, f_int t)) * deriv (ratPolyEval cs) w) := by
              rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = ((deriv (ratPolyEval cs) 0).re : ℂ) * Complex.exp (∫ t in (0 : ℝ)..1, f_int t) := by
              rw [h1, mul_comm]
  refine ⟨hd_ne w hw_cb, ?_⟩
  rw [hG1]
  set I_val := ∫ t in (0 : ℝ)..1, f_int t
  have hI_eq : Complex.exp I_val = (Real.exp I_val.re : ℂ) * cis I_val.im := by
    unfold cis; rw [← Complex.ofReal_exp, ← Complex.exp_add, mul_comm Complex.I, Complex.re_add_im]
  have hnorm : ‖((deriv (ratPolyEval cs) 0).re : ℂ) * Complex.exp I_val‖ =
      (deriv (ratPolyEval cs) 0).re * Real.exp I_val.re := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0_pos, Complex.norm_exp]
  rw [hnorm, hI_eq, show ratPolyArg cs w = I_val.im from rfl]
  push_cast; ring

/-- Rational-polynomial `BankView` on `stdCap` for word `w`. -/
def polyBankA (w : Word) (cs : List ℚ) : BankView :=
  ⟨w, fun p => pt (ratPolyEval cs (value p)), ratPolyArg cs⟩

/-- Matching rational-polynomial `BankView` in the pocket `q` for word `v`. -/
def polyBankB (v : Word) (q : Pocket) (cs : List ℚ) : BankView :=
  ⟨v, fun p => InverseOn q.chart (closure half) (pt (ratPolyEval cs (value p))),
    fun z => ratPolyArg cs z - q.arg (localCoord (InverseOn q.chart (closure half)) (ratPolyEval cs z))⟩

/-- Matching inverse affine `BankView` in the pocket `q` for word `v` over an ambient cap `(x, ρ)`. -/
def bankB_inv (v : Word) (q : Pocket) (x ρ : ℝ) : BankView :=
  ⟨v, fun p => InverseOn q.chart (closure half) (N6_4.capMap x ρ p),
    fun z => -q.arg (localCoord (InverseOn q.chart (closure half)) (N6_4.aff x ρ z))⟩

theorem polyBankA_good {sd : Side} {w : Word} (hw : w.ready) {cs : List ℚ}
    (hinj : InjOn (ratPolyEval cs) (closure (halfDisk 1)))
    (hmaps : MapsTo (ratPolyEval cs) (halfDisk 1) H)
    (hmono : StrictMonoOn (fun x : ℝ => (ratPolyEval cs (x : ℂ)).re) (Icc (-1 : ℝ) 1))
    (hreal : ∀ x ∈ Icc (-1 : ℝ) 1, (ratPolyEval cs (x : ℂ)).re ∈ sd.ray \ w.marks)
    (hderiv : ∀ w ∈ closure (halfDisk 1), deriv (ratPolyEval cs) w ≠ 0) :
    (polyBankA w cs).good N6_4.stdCap (w.cum sd |(ratPolyEval cs (-1 : ℂ)).re|) sd := by
  have hcl_eq : closure (onSphere N6_4.stdCap.inside) = pt '' closure (halfDisk 1) := by
    have h1 := N6_3Nest.closure_semi one_pos
    simpa [N6_4.stdCap, N6_3Nest.semiCap, onSphere] using h1
  have hd_cb : ∀ z ∈ closedBall (0 : ℂ) 1, deriv (ratPolyEval cs) z ≠ 0 := fun z hz => by
    by_cases him : 0 ≤ z.im
    · exact hderiv z (N6_3Nest.closure_semi one_pos ▸ ⟨hz, him⟩)
    · push_neg at him
      have hcz : starRingEnd ℂ z ∈ closure (halfDisk 1) :=
        N6_3Nest.closure_semi one_pos ▸ ⟨by simpa using hz, by simp [him.le]⟩
      have hconj_d : deriv (ratPolyEval cs) (starRingEnd ℂ z) = starRingEnd ℂ (deriv (ratPolyEval cs) z) := by
        have h1 : ∀ u : ℂ, ratPolyEval cs (starRingEnd ℂ u) = starRingEnd ℂ (ratPolyEval cs u) := fun u => by
          simp only [ratPolyEval, map_sum, map_mul, map_pow, Complex.conj_ofReal]
        have hda := (ratPolyEval_differentiable cs z).hasDerivAt
        have h2 : HasDerivAt (fun u => starRingEnd ℂ (ratPolyEval cs (starRingEnd ℂ u)))
            (starRingEnd ℂ (deriv (ratPolyEval cs) z)) (starRingEnd ℂ z) := by
          rw [hasDerivAt_iff_tendsto_slope] at hda ⊢
          have hlim := (Complex.conjCLE.continuous.tendsto _).comp
            (hda.comp (tendsto_nhdsWithin_iff.2 ⟨(Complex.conjCLE.continuous.tendsto _),
              eventually_nhdsWithin_of_forall fun u hu => by
                have : starRingEnd ℂ u ≠ z := fun he => hu (by simpa [mem_compl_iff] using congrArg (starRingEnd ℂ) he)
                simpa [mem_compl_iff] using this⟩))
          refine hlim.congr' (eventually_nhdsWithin_of_forall fun u _ => ?_)
          simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, RingHomCompTriple.comp_apply,
            RingHom.id_apply]
          congr 1; simp
        have heq : (fun u => starRingEnd ℂ (ratPolyEval cs (starRingEnd ℂ u))) = ratPolyEval cs :=
          funext fun u => by rw [h1]; simp
        rw [heq] at h2; exact h2.deriv
      intro h0; exact hderiv _ hcz (by rw [hconj_d, h0, map_zero])
  have hd0_pos : 0 < (deriv (ratPolyEval cs) 0).re := by
    have hge' : 0 ≤ (deriv (ratPolyEval cs) 0).re := by
      have hhd : HasDerivAt (fun t : ℝ => (ratPolyEval cs (t : ℂ)).re) (deriv (ratPolyEval cs) 0).re 0 := by
        have h1 := (ratPolyEval_differentiable cs 0).hasDerivAt.comp_ofReal
        simpa using (Complex.reCLM.hasFDerivAt.comp 0 h1.hasFDerivAt).hasDerivAt
      exact ge_of_tendsto hhd.tendsto_slope_zero_right (by
        filter_upwards [eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => ht,
          nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t ht ht1
        rw [slope_def_field, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith, ht1.le⟩ ht).le))
    have hne0 : (deriv (ratPolyEval cs) 0).re ≠ 0 := fun h0 =>
      hd_cb 0 (mem_closedBall_self zero_le_one) (Complex.ext h0 (ratPolyEval_deriv_real cs 0))
    exact lt_of_le_of_ne hge' hne0.symm
  have hIcc_ray : Icc (ratPolyEval cs (-1 : ℂ)).re (ratPolyEval cs (1 : ℂ)).re ⊆ sd.ray := fun y hy => by
    cases sd
    · have h1 : (ratPolyEval cs (1 : ℂ)).re < 0 := by simpa [Side.ray, Side.sign] using (hreal 1 ⟨by norm_num, le_rfl⟩).1
      show 0 < (-1 : ℝ) * y; linarith [hy.2]
    · have h1 : 0 < (ratPolyEval cs (-1 : ℂ)).re := by simpa [Side.ray, Side.sign] using (hreal (-1) ⟨le_rfl, by norm_num⟩).1
      show 0 < (1 : ℝ) * y; linarith [hy.1]
  have hIcc_nm : Disjoint (Icc (ratPolyEval cs (-1 : ℂ)).re (ratPolyEval cs (1 : ℂ)).re) w.marks := by
    refine disjoint_left.2 fun y hy hmy => ?_
    have hcont : ContinuousOn (fun x : ℝ => (ratPolyEval cs (x : ℂ)).re) (Icc (-1 : ℝ) 1) :=
      (Complex.continuous_re.comp ((ratPolyEval_differentiable cs).continuous.comp Complex.continuous_ofReal)).continuousOn
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont hy
    exact (hreal x hx).2 (hxy.symm ▸ hmy)
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcl_eq]
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff
      (g := fun p => pt (ratPolyEval cs (value p))) (s := closure (halfDisk 1))).2 ?_
    exact (OnePoint.continuous_coe.comp (ratPolyEval_differentiable cs).continuous).continuousOn
  · rw [hcl_eq]
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    have : ratPolyEval cs z₁ = ratPolyEval cs z₂ := OnePoint.coe_injective heq
    rw [hinj hz₁ hz₂ this]
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ halfDisk 1 := by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz
    exact ⟨ratPolyEval cs z, hmaps hz', rfl⟩
  · rintro ⟨_, _, heq⟩; exact OnePoint.coe_ne_infty _ heq
  · exact (ratPolyEval_differentiable cs).differentiableOn
  · exact ratPolyArg_lift cs hd_cb hd0_pos
  · exact hmono
  · intro x hx
    have hxI : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
    refine ⟨(ratPolyEval cs (x : ℂ)).re, (hreal x hxI).1, ?_,
      (hreal x hxI).2, ?_⟩
    · change pt (ratPolyEval cs (x : ℂ)) = realPt (ratPolyEval cs (x : ℂ)).re
      congr 1; exact Complex.ext rfl (by simp [ratPolyEval_real cs x])
    · exact N6_4.cum_const_of_noMarks hw.1 hIcc_ray hIcc_nm
        ⟨(hmono.monotoneOn ⟨le_rfl, by norm_num⟩ hxI hxI.1), (hmono.monotoneOn hxI ⟨by norm_num, le_rfl⟩ hxI.2)⟩

theorem polyBankB_good {sd : Side} {w v : Word} {U : Curve} {q : Pocket}
    (hw : w.ready) (hv : v.ready) (hq_of : q.ofChord U) (hq_s : q.side = sd)
    (hq_b : q.base = sd.physicalRay) (hq1 : q.chart pole = pole)
    (hmk : ∀ x ∈ sd.ray, x ∉ v.marks ↔ q.atReal x ∉ w.marks)
    (hcum : ∀ x ∈ sd.ray, v.cum sd |x| = w.cum sd |q.atReal x|)
    {cs : List ℚ}
    (hinj : InjOn (ratPolyEval cs) (closure (halfDisk 1)))
    (hmaps : MapsTo (ratPolyEval cs) (halfDisk 1) (points q.dom))
    (hmono : StrictMonoOn (fun x : ℝ => (ratPolyEval cs (x : ℂ)).re) (Icc (-1 : ℝ) 1))
    (hreal : ∀ x ∈ Icc (-1 : ℝ) 1, (ratPolyEval cs (x : ℂ)).re ∈ sd.ray \ w.marks)
    (hderiv : ∀ z ∈ closure (halfDisk 1), deriv (ratPolyEval cs) z ≠ 0) :
    (polyBankB v q cs).good N6_4.stdCap (w.cum sd |(ratPolyEval cs (-1 : ℂ)).re|) sd := by
  have hA := polyBankA_good hw hinj (fun z hz => (N4_5ZR.pocket_sub_offTr hq_of (hmaps hz)).1) hmono hreal hderiv
  have hq_pc : ContinuousOn q.chart (closure half) := hq_of.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq_of.2.2.2.2.1.2
  have hq_K : IsCompact (closure half) := isClosed_closure.isCompact
  have hcl_dom : q.chart '' closure half = closure (onSphere q.dom) := N6_6Branch.closed_image hq_of
  have hinv_c : ContinuousOn (InverseOn q.chart (closure half)) (closure (onSphere q.dom)) := by
    rw [← hcl_dom]; exact N14_1.continuousOn_inverseOn hq_K hq_pc hq_pi
  have hinv_i : InjOn (InverseOn q.chart (closure half)) (closure (onSphere q.dom)) := by
    rw [← hcl_dom]; rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    rw [N6_6Branch.inverse_at hq_of hz₁, N6_6Branch.inverse_at hq_of hz₂] at heq; rw [heq]
  have hcl_eq : closure (onSphere N6_4.stdCap.inside) = pt '' closure (halfDisk 1) := by
    simpa [N6_4.stdCap, N6_3Nest.semiCap, onSphere] using N6_3Nest.closure_semi one_pos
  have hmaps_cl : MapsTo (polyBankA w cs).f (closure (onSphere N6_4.stdCap.inside)) (closure (onSphere q.dom)) := by
    have h1 : (polyBankA w cs).f '' onSphere N6_4.stdCap.inside ⊆ onSphere q.dom := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨ratPolyEval cs z, hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz), rfl⟩
    intro y hy
    exact closure_mono h1 (hA.2.1.image_closure_subset_closure_image (mem_image_of_mem _ hy))
  have hpf := N4_5J.pocket_facts hq_of
  have hmaps_in : MapsTo (polyBankB v q cs).f (onSphere N6_4.stdCap.inside) half := by
    rintro _ ⟨z, hz, rfl⟩
    have hzd : ratPolyEval cs z ∈ points q.dom := hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    obtain ⟨ζ, hζH, hζeq⟩ := hpf.2.2.2.1.symm ▸ hzd
    have hne : q.chart (pt ζ) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hqζ : q.chart (pt ζ) = pt (ratPolyEval cs z) := by
      rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζeq
    change InverseOn q.chart (closure half) (pt (ratPolyEval cs z)) ∈ half
    rw [← hqζ, N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ, hζH, rfl⟩)]
    exact ⟨ζ, hζH, rfl⟩
  have hinv_diff : DifferentiableOn ℂ (localCoord (InverseOn q.chart (closure half))) (points q.dom) := by
    intro u hu
    obtain ⟨ζ, hζH, hζeq⟩ := hpf.2.2.2.1.symm ▸ hu
    have hdne : deriv (localCoord q.chart) ζ ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hpf.1 hpf.2.2.1 hζH
    have hda : DifferentiableAt ℂ (localCoord q.chart) ζ := (hpf.1 ζ hζH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζH)
    have hopen : localCoord q.chart '' H ∈ 𝓝 u := hpf.2.2.2.1 ▸ q.dom.isOpen.mem_nhds hu
    have hleft : LeftInvOn (localCoord (InverseOn q.chart (closure half))) (localCoord q.chart) H := fun z hz => by
      have hne : q.chart (pt z) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      show value (InverseOn q.chart (closure half) (pt (value (q.chart (pt z))))) = z
      rw [N17_2Chart.pt_value hne, N6_6Branch.inverse_at hq_of (subset_closure ⟨z, hz, rfl⟩)]; rfl
    have hright : RightInvOn (localCoord (InverseOn q.chart (closure half))) (localCoord q.chart) (points q.dom) := fun v' hv' => by
      obtain ⟨z, hz, rfl⟩ := hpf.2.2.2.1.symm ▸ hv'; rw [hleft hz]
    have hcont_inv : ContinuousAt (localCoord (InverseOn q.chart (closure half))) u := by
      have hc1 := hinv_c.continuousAt (isOpen_onSphere q.dom |>.mem_nhds ⟨u, hu, rfl⟩ |> fun hm =>
        Filter.mem_of_superset hm (subset_closure))
      have hne_i : InverseOn q.chart (closure half) (pt u) ≠ pole := by
        have hqζ : q.chart (pt ζ) = pt u := by
          have hne : q.chart (pt ζ) ≠ pole := fun hp => by
            obtain ⟨v', -, hv'⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
          rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζeq
        rw [← hqζ, N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ, hζH, rfl⟩)]; exact OnePoint.coe_ne_infty ζ
      exact (SphereRiemann.continuousAt_value hne_i).comp (hc1.comp OnePoint.continuous_coe.continuousAt)
    have hinv_hd : HasDerivAt (localCoord (InverseOn q.chart (closure half))) (deriv (localCoord q.chart) ζ)⁻¹ u :=
      HasDerivAt.of_local_left_inverse hcont_inv (by rw [← hζeq, hleft hζH]; exact hda.hasDerivAt)
        (Filter.eventually_of_mem (q.dom.isOpen.mem_nhds hu) fun v' hv' => hright hv')
    exact hinv_hd.differentiableAt.differentiableWithinAt
  have hbase_eq : q.chart '' sd.physicalRay = sd.physicalRay := by
    have hb := hq_b; unfold Pocket.base bank at hb; rwa [hq_s] at hb
  have hreal_B : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ y ∈ sd.ray, (polyBankB v q cs).f (realPt x) = realPt y ∧ q.atReal y = (ratPolyEval cs (x : ℂ)).re := by
    intro x hx
    have hray_x : (ratPolyEval cs (x : ℂ)).re ∈ sd.ray := (hreal x hx).1
    have hpt : pt (ratPolyEval cs (x : ℂ)) = realPt (ratPolyEval cs (x : ℂ)).re := by
      congr 1; exact Complex.ext rfl (by simp [ratPolyEval_real cs x])
    have hm : realPt (ratPolyEval cs (x : ℂ)).re ∈ sd.physicalRay := ⟨_, hray_x, rfl⟩
    rw [← hbase_eq] at hm
    obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hm
    refine ⟨y, hy, ?_, ?_⟩
    · change InverseOn q.chart (closure half) (pt (ratPolyEval cs (x : ℂ))) = realPt y
      rw [hpt, ← hqy, N6_6Branch.inverse_at hq_of (N9_8.realPt_mem_closure_half y)]
    · unfold Pocket.atReal; rw [hqy]; simp [realPt, value, pt]
  have hq_mono_r : StrictMonoOn q.atReal sd.ray := fun y₁ hy₁ y₂ hy₂ hlt => by
    have h1 := N5_3.pocket_atReal_strictMono hq_of; rw [hq_s] at h1
    exact h1 hy₁ hy₂ hlt
  refine ⟨hv, hinv_c.comp hA.2.1 hmaps_cl, hinv_i.comp hA.2.2.1 hmaps_cl, hmaps_in, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, hp, hpeq⟩
    have hmp : (polyBankA w cs).f p ∈ closure (onSphere q.dom) := hmaps_cl hp
    rw [← hcl_dom] at hmp; obtain ⟨z, hz, hzq⟩ := hmp
    change InverseOn q.chart (closure half) ((polyBankA w cs).f p) = pole at hpeq
    rw [← hzq, N6_6Branch.inverse_at hq_of hz] at hpeq
    have hqp : (polyBankA w cs).f p = pole := by rw [← hzq, hpeq, hq1]
    exact hA.2.2.2.2.1 ⟨p, hp, hqp⟩
  · -- DifferentiableOn
    have hcomp := hinv_diff.comp hA.2.2.2.2.2.1 (fun z hz => hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz))
    refine hcomp.congr fun z hz => ?_
    have hzd : ratPolyEval cs z ∈ points q.dom := hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    rfl
  · -- Lift
    have hcomp_maps : MapsTo (localCoord (InverseOn q.chart (closure half)) ∘ ratPolyEval cs) (points N6_4.stdCap.inside) H := by
      intro z hz
      have h1 : (polyBankB v q cs).f (pt z) ∈ half := hmaps_in ⟨z, hz, rfl⟩
      obtain ⟨ζ, hζ, hζeq⟩ := h1
      change (value ((polyBankB v q cs).f (pt z))).im > 0
      rw [← hζeq]; simpa [value, pt] using hζ
    have hcomp_cont : ContinuousOn (localCoord (InverseOn q.chart (closure half)) ∘ ratPolyEval cs) (points N6_4.stdCap.inside) :=
      (hinv_diff.comp hA.2.2.2.2.2.1 (fun z hz => hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz))).continuousOn
    refine ⟨hA.2.2.2.2.2.2.1.1.sub (hpf.2.2.2.2.1.comp hcomp_cont hcomp_maps), fun z hz => ?_⟩
    have hzd : ratPolyEval cs z ∈ points q.dom := hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    set ζ := localCoord (InverseOn q.chart (closure half)) (ratPolyEval cs z)
    have hζH : ζ ∈ H := hcomp_maps hz
    have hqζ : localCoord q.chart ζ = ratPolyEval cs z := by
      obtain ⟨ζ', hζ'H, hζ'eq⟩ := hpf.2.2.2.1.symm ▸ hzd
      have hne : q.chart (pt ζ') ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ', hζ'H, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hq' : q.chart (pt ζ') = pt (ratPolyEval cs z) := by rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζ'eq
      have hζeq' : ζ = ζ' := by
        change value (InverseOn q.chart (closure half) (pt (ratPolyEval cs z))) = ζ'
        rw [← hq', N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ', hζ'H, rfl⟩)]; rfl
      rw [hζeq', hζ'eq]
    have hda_P : HasDerivAt (ratPolyEval cs) (deriv (ratPolyEval cs) z) z := (ratPolyEval_differentiable cs z).hasDerivAt
    have hda_i : HasDerivAt (localCoord (InverseOn q.chart (closure half))) (deriv (localCoord q.chart) ζ)⁻¹ (ratPolyEval cs z) := by
      have hda_q : DifferentiableAt ℂ (localCoord q.chart) ζ := (hpf.1 ζ hζH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζH)
      have hda_inv : DifferentiableAt ℂ (localCoord (InverseOn q.chart (closure half))) (ratPolyEval cs z) :=
        (hinv_diff _ hzd).differentiableAt (q.dom.isOpen.mem_nhds hzd)
      have hcomp_id : (localCoord (InverseOn q.chart (closure half)) ∘ localCoord q.chart) =ᶠ[𝓝 ζ] id := by
        filter_upwards [QuantumZipper.isOpen_H.mem_nhds hζH] with u hu
        have hne : q.chart (pt u) ≠ pole := fun hp => by
          obtain ⟨v', -, hv'⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
        change value (InverseOn q.chart (closure half) (pt (value (q.chart (pt u))))) = u
        rw [N17_2Chart.pt_value hne, N6_6Branch.inverse_at hq_of (subset_closure ⟨u, hu, rfl⟩)]; rfl
      have hprod := ((hda_inv.hasDerivAt.comp ζ (by rw [hqζ]; exact hda_q.hasDerivAt)).congr_of_eventuallyEq hcomp_id).deriv
      rw [deriv_id''] at hprod
      have hne_q := QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hpf.1 hpf.2.2.1 hζH
      have hd_eq : deriv (localCoord (InverseOn q.chart (closure half))) (ratPolyEval cs z) = (deriv (localCoord q.chart) ζ)⁻¹ :=
        eq_inv_of_mul_eq_one_left hprod
      rw [← hd_eq]; exact hda_inv.hasDerivAt
    have hd_comp : deriv (localCoord (polyBankB v q cs).f) z =
        (deriv (localCoord q.chart) ζ)⁻¹ * deriv (ratPolyEval cs) z := by
      have heq_n : localCoord (polyBankB v q cs).f =ᶠ[𝓝 z] (localCoord (InverseOn q.chart (closure half)) ∘ ratPolyEval cs) := by
        filter_upwards [N6_4.stdCap.inside.isOpen.mem_nhds hz] with u _
        rfl
      rw [heq_n.deriv_eq]; exact (hda_i.comp z hda_P).deriv
    rw [hd_comp]
    obtain ⟨hne_P, harg_P⟩ := hA.2.2.2.2.2.2.1.2 z hz
    obtain ⟨hne_q, harg_q⟩ := hpf.2.2.2.2.2 ζ hζH
    refine ⟨mul_ne_zero (inv_ne_zero hne_q) hne_P, ?_⟩
    rw [norm_mul, norm_inv]
    have hcis_sub : cis (ratPolyArg cs z - q.arg ζ) = cis (ratPolyArg cs z) * (cis (q.arg ζ))⁻¹ := by
      unfold cis; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hcis_sub, show ((‖deriv (localCoord q.chart) ζ‖⁻¹ * ‖deriv (ratPolyEval cs) z‖ : ℝ) : ℂ) =
      ((‖deriv (localCoord q.chart) ζ‖ : ℂ))⁻¹ * (‖deriv (ratPolyEval cs) z‖ : ℂ) by push_cast; ring]
    calc (deriv (localCoord q.chart) ζ)⁻¹ * deriv (ratPolyEval cs) z
        = ((‖deriv (localCoord q.chart) ζ‖ : ℂ) * cis (q.arg ζ))⁻¹ * ((‖deriv (ratPolyEval cs) z‖ : ℂ) * cis (ratPolyArg cs z)) := by
            rw [← harg_q, ← harg_P]
      _ = ((‖deriv (localCoord q.chart) ζ‖ : ℂ)⁻¹ * (‖deriv (ratPolyEval cs) z‖ : ℂ)) *
            (cis (ratPolyArg cs z) * (cis (q.arg ζ))⁻¹) := by
            rw [mul_inv]; ring
  · intro x₁ hx₁ x₂ hx₂ hlt
    obtain ⟨y₁, hy₁, he₁, ha₁⟩ := hreal_B x₁ hx₁
    obtain ⟨y₂, hy₂, he₂, ha₂⟩ := hreal_B x₂ hx₂
    have hval1 : (value ((polyBankB v q cs).f (realPt x₁))).re = y₁ := by rw [he₁]; simp [realPt, value, pt]
    have hval2 : (value ((polyBankB v q cs).f (realPt x₂))).re = y₂ := by rw [he₂]; simp [realPt, value, pt]
    rw [hval1, hval2]
    by_contra hge; push_neg at hge
    have hle := hq_mono_r.monotoneOn hy₂ hy₁ hge
    rw [ha₁, ha₂] at hle
    exact not_lt.2 hle (hmono hx₁ hx₂ hlt)
  · intro x hx
    have hxI := Ioo_subset_Icc_self hx
    obtain ⟨y, hy, he, ha⟩ := hreal_B x hxI
    refine ⟨y, hy, he, (hmk y hy).2 (ha.symm ▸ (hreal x hxI).2), ?_⟩
    rw [hcum y hy, ha]
    obtain ⟨y', -, he', -, hc'⟩ := hA.2.2.2.2.2.2.2.2 x hx
    have hy' : y' = (ratPolyEval cs (x : ℂ)).re := by
      have h1 : pt (ratPolyEval cs (x : ℂ)) = realPt (ratPolyEval cs (x : ℂ)).re := by
        congr 1; exact Complex.ext rfl (by simp [ratPolyEval_real cs x])
      exact N61_1.realPt_injective (he'.symm.trans h1)
    rw [← hy']
    exact hc'

theorem polyBank_read_eq {w v : Word} {U : Curve} {q : Pocket}
    (hq_of : q.ofChord U) {cs : List ℚ}
    (hinj : InjOn (ratPolyEval cs) (closure (halfDisk 1)))
    (hmaps : MapsTo (ratPolyEval cs) (halfDisk 1) (points q.dom))
    (harg_c : ContinuousOn (ratPolyArg cs) (points N6_4.stdCap.inside))
    (k : ℝ) (h : HField) :
    (polyBankB v q cs).read N6_4.stdCap k (q.inPocket k h) = (polyBankA w cs).read N6_4.stdCap k h := by
  have hpf := N4_5J.pocket_facts hq_of
  have hmaps_in : MapsTo (localCoord (polyBankB v q cs).f) (points N6_4.stdCap.inside) H := by
    intro z hz
    have hzd : ratPolyEval cs z ∈ points q.dom := hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    obtain ⟨ζ, hζH, hζeq⟩ := hpf.2.2.2.1.symm ▸ hzd
    have hne : q.chart (pt ζ) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hqζ : q.chart (pt ζ) = pt (ratPolyEval cs z) := by rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζeq
    change (value (InverseOn q.chart (closure half) (pt (ratPolyEval cs z)))).im > 0
    rw [← hqζ, N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ, hζH, rfl⟩)]; simpa [value, pt] using hζH
  have hcomp_eq : EqOn (localCoord q.chart ∘ localCoord (polyBankB v q cs).f) (ratPolyEval cs) (points N6_4.stdCap.inside) := by
    intro z hz
    have hzd : ratPolyEval cs z ∈ points q.dom := hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    obtain ⟨ζ, hζH, hζeq⟩ := hpf.2.2.2.1.symm ▸ hzd
    have hne : q.chart (pt ζ) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hqζ : q.chart (pt ζ) = pt (ratPolyEval cs z) := by rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζeq
    have hval : localCoord (polyBankB v q cs).f z = ζ := by
      change value (InverseOn q.chart (closure half) (pt (ratPolyEval cs z))) = ζ
      rw [← hqζ, N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ, hζH, rfl⟩)]; rfl
    simp only [Function.comp_apply, hval, hζeq]
  have hinv_diff : DifferentiableOn ℂ (localCoord (polyBankB v q cs).f) (points N6_4.stdCap.inside) := by
    intro z hz
    have hzd : ratPolyEval cs z ∈ points q.dom := hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    obtain ⟨ζ, hζH, hζeq⟩ := hpf.2.2.2.1.symm ▸ hzd
    have hda_q : DifferentiableAt ℂ (localCoord q.chart) ζ := (hpf.1 ζ hζH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζH)
    have hinv_c : ContinuousOn (InverseOn q.chart (closure half)) (closure (onSphere q.dom)) := by
      rw [← N6_6Branch.closed_image hq_of]
      exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hq_of.2.2.2.2.1.1.1.2 hq_of.2.2.2.2.1.2
    have hcont_inv : ContinuousAt (localCoord (InverseOn q.chart (closure half))) (ratPolyEval cs z) := by
      have hc1 := hinv_c.continuousAt (Filter.mem_of_superset ((isOpen_onSphere q.dom).mem_nhds ⟨_, hzd, rfl⟩) subset_closure)
      have hne_i : InverseOn q.chart (closure half) (pt (ratPolyEval cs z)) ≠ pole := by
        have hne : q.chart (pt ζ) ≠ pole := fun hp => by
          obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
        have hqζ : q.chart (pt ζ) = pt (ratPolyEval cs z) := by rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζeq
        rw [← hqζ, N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ, hζH, rfl⟩)]; exact OnePoint.coe_ne_infty ζ
      exact (SphereRiemann.continuousAt_value hne_i).comp (hc1.comp OnePoint.continuous_coe.continuousAt)
    have hleft : LeftInvOn (localCoord (InverseOn q.chart (closure half))) (localCoord q.chart) H := fun u hu => by
      have hne : q.chart (pt u) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      show value (InverseOn q.chart (closure half) (pt (value (q.chart (pt u))))) = u
      rw [N17_2Chart.pt_value hne, N6_6Branch.inverse_at hq_of (subset_closure ⟨u, hu, rfl⟩)]; rfl
    have hright : RightInvOn (localCoord (InverseOn q.chart (closure half))) (localCoord q.chart) (points q.dom) := fun v' hv' => by
      obtain ⟨u, hu, rfl⟩ := hpf.2.2.2.1.symm ▸ hv'; rw [hleft hu]
    have hinv_hd : HasDerivAt (localCoord (InverseOn q.chart (closure half))) (deriv (localCoord q.chart) ζ)⁻¹ (ratPolyEval cs z) :=
      HasDerivAt.of_local_left_inverse hcont_inv (by rw [← hζeq, hleft hζH]; exact hda_q.hasDerivAt)
        (Filter.eventually_of_mem (q.dom.isOpen.mem_nhds hzd) fun v' hv' => hright hv')
    exact (hinv_hd.comp z (ratPolyEval_differentiable cs z).hasDerivAt).differentiableAt.differentiableWithinAt
  have hinv_inj : InjOn (localCoord (polyBankB v q cs).f) (points N6_4.stdCap.inside) := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 := congrArg (localCoord q.chart) heq
    change (localCoord q.chart ∘ localCoord (polyBankB v q cs).f) z₁ =
      (localCoord q.chart ∘ localCoord (polyBankB v q cs).f) z₂ at h1
    rw [hcomp_eq hz₁, hcomp_eq hz₂] at h1
    exact hinj (subset_closure (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz₁))
      (subset_closure (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz₂)) h1
  unfold BankView.read Pocket.inPocket coordField
  rw [N4_6FieldCompose.pullAdd_comp hpf.1 hpf.2.2.1 hpf.2.1 (continuousOn_const.mul hpf.2.2.2.2.1)
    hinv_diff hinv_inj hmaps_in (continuousOn_const.mul (harg_c.sub (hpf.2.2.2.2.1.comp hinv_diff.continuousOn hmaps_in)))]
  exact N4_6FieldRead.pullAdd_congr_on h hcomp_eq fun z _ => by
    simp only [polyBankB, polyBankA, Function.comp_apply]; ring

/-- Index type of rational `sd`-ray bank caps `(x, ρ)` on `sd.ray \ w.marks` with `w.cum sd > -2`. -/
abbrev SideRealCapIndex (w : Word) (sd : Side) :=
  {q : ℚ × ℚ // 0 < (q.2 : ℝ) ∧ Icc ((q.1 : ℝ) - q.2) ((q.1 : ℝ) + q.2) ⊆ sd.ray ∧
    Disjoint (Icc ((q.1 : ℝ) - q.2) ((q.1 : ℝ) + q.2)) w.marks ∧
    -2 < w.cum sd |(q.1 : ℝ) - q.2|}

/-- Index type of good rational-polynomial `stdCap` banks for fixed word `w` and side `sd`. -/
abbrev GoodPolyIndex (w : Word) (sd : Side) :=
  {cs : List ℚ // ∃ v : ℝ, (polyBankA w cs).good N6_4.stdCap v sd}

/-- Unique boundary weight `v` of a good `polyBankA w cs` on side `sd`. -/
def polyBankVal (w : Word) (sd : Side) (cs : List ℚ) : ℝ :=
  w.cum sd |(ratPolyEval cs (0 : ℂ)).re|

theorem polyBank_val_eq {sd : Side} {w : Word} {cs : List ℚ} {v : ℝ}
    (hg : (polyBankA w cs).good N6_4.stdCap v sd) : v = polyBankVal w sd cs := by
  obtain ⟨y, -, heq, -, hc⟩ := hg.2.2.2.2.2.2.2.2 0 ⟨by norm_num, by norm_num⟩
  have hy : y = (ratPolyEval cs (0 : ℂ)).re := by
    have h1 : pt (ratPolyEval cs (0 : ℂ)) = realPt (ratPolyEval cs (0 : ℂ)).re := by
      congr 1; exact Complex.ext rfl (by simp [ratPolyEval_real cs 0])
    exact N61_1.realPt_injective (heq.symm.trans h1)
  rw [← hc, hy]; rfl

theorem bankB_inv_good_and_read {sd : Side} {w v : Word} {U : Curve} {q : Pocket}
    (hw : w.ready) (hv : v.ready) (hq_of : q.ofChord U) (hq_s : q.side = sd)
    (hq_b : q.base = sd.physicalRay) (hq1 : q.chart pole = pole)
    (hmk : ∀ x ∈ sd.ray, x ∉ v.marks ↔ q.atReal x ∉ w.marks)
    (hcum : ∀ x ∈ sd.ray, v.cum sd |x| = w.cum sd |q.atReal x|)
    {x ρ : ℝ} (hρ : 0 < ρ) (hray : Icc (x - ρ) (x + ρ) ⊆ sd.ray)
    (hfree : Disjoint (Icc (x - ρ) (x + ρ)) w.marks)
    (hsub : ∀ z ∈ halfDisk 1, N6_4.aff x ρ z ∈ points q.dom) :
    (bankB_inv v q x ρ).good N6_4.stdCap (w.cum sd |x - ρ|) sd ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, Tendsto (bankB_inv v q x ρ).a (𝓝[points N6_4.stdCap.inside] (t : ℂ)) (𝓝 0)) ∧
    (∀ k h, (bankB_inv v q x ρ).read N6_4.stdCap k (q.inPocket k h) = (N6_4.bankA w x ρ).read N6_4.stdCap k h) := by
  have hA := N6_4.bankA_good hw hρ hray hfree
  have hpf := N4_5J.pocket_facts hq_of
  have hq_pc : ContinuousOn q.chart (closure half) := hq_of.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq_of.2.2.2.2.1.2
  have hcl_dom : q.chart '' closure half = closure (onSphere q.dom) := N6_6Branch.closed_image hq_of
  have hinv_c : ContinuousOn (InverseOn q.chart (closure half)) (closure (onSphere q.dom)) := by
    rw [← hcl_dom]; exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hq_pc hq_pi
  have hinv_i : InjOn (InverseOn q.chart (closure half)) (closure (onSphere q.dom)) := by
    rw [← hcl_dom]; rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    rw [N6_6Branch.inverse_at hq_of hz₁, N6_6Branch.inverse_at hq_of hz₂] at heq; rw [heq]
  have hmaps_cl : MapsTo (N6_4.bankA w x ρ).f (closure (onSphere N6_4.stdCap.inside)) (closure (onSphere q.dom)) := by
    have h1 : (N6_4.bankA w x ρ).f '' onSphere N6_4.stdCap.inside ⊆ onSphere q.dom := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨N6_4.aff x ρ z, hsub z (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz), rfl⟩
    intro y hy
    exact closure_mono h1 (hA.2.1.image_closure_subset_closure_image (mem_image_of_mem _ hy))
  have hmaps_in : MapsTo (bankB_inv v q x ρ).f (onSphere N6_4.stdCap.inside) half := by
    rintro _ ⟨z, hz, rfl⟩
    have hzd : N6_4.aff x ρ z ∈ points q.dom := hsub z (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    obtain ⟨ζ, hζH, hζeq⟩ := hpf.2.2.2.1.symm ▸ hzd
    have hne : q.chart (pt ζ) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hqζ : q.chart (pt ζ) = pt (N6_4.aff x ρ z) := by rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζeq
    change InverseOn q.chart (closure half) (pt (N6_4.aff x ρ z)) ∈ half
    rw [← hqζ, N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ, hζH, rfl⟩)]; exact ⟨ζ, hζH, rfl⟩
  have hmaps_H : MapsTo (localCoord (bankB_inv v q x ρ).f) (points N6_4.stdCap.inside) H := fun z hz => by
    obtain ⟨ζ, hζ, hζeq⟩ := hmaps_in ⟨z, hz, rfl⟩
    change (value ((bankB_inv v q x ρ).f (pt z))).im > 0; rw [← hζeq]; simpa [value, pt] using hζ
  have hcomp_eq : EqOn (localCoord q.chart ∘ localCoord (bankB_inv v q x ρ).f) (N6_4.aff x ρ) (points N6_4.stdCap.inside) := by
    intro z hz
    have hzd : N6_4.aff x ρ z ∈ points q.dom := hsub z (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    obtain ⟨ζ, hζH, hζeq⟩ := hpf.2.2.2.1.symm ▸ hzd
    have hne : q.chart (pt ζ) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hqζ : q.chart (pt ζ) = pt (N6_4.aff x ρ z) := by rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζeq
    have hval : localCoord (bankB_inv v q x ρ).f z = ζ := by
      change value (InverseOn q.chart (closure half) (pt (N6_4.aff x ρ z))) = ζ
      rw [← hqζ, N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ, hζH, rfl⟩)]; rfl
    simp only [Function.comp_apply, hval, hζeq]
  have hinv_diff : DifferentiableOn ℂ (localCoord (bankB_inv v q x ρ).f) (points N6_4.stdCap.inside) := by
    intro z hz
    have hzd : N6_4.aff x ρ z ∈ points q.dom := hsub z (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    obtain ⟨ζ, hζH, hζeq⟩ := hpf.2.2.2.1.symm ▸ hzd
    have hda_q : DifferentiableAt ℂ (localCoord q.chart) ζ := (hpf.1 ζ hζH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζH)
    have hcont_inv : ContinuousAt (localCoord (InverseOn q.chart (closure half))) (N6_4.aff x ρ z) := by
      have hc1 := hinv_c.continuousAt (Filter.mem_of_superset ((isOpen_onSphere q.dom).mem_nhds ⟨_, hzd, rfl⟩) subset_closure)
      have hne_i : InverseOn q.chart (closure half) (pt (N6_4.aff x ρ z)) ≠ pole := by
        have hne : q.chart (pt ζ) ≠ pole := fun hp => by
          obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
        have hqζ : q.chart (pt ζ) = pt (N6_4.aff x ρ z) := by rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζeq
        rw [← hqζ, N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ, hζH, rfl⟩)]; exact OnePoint.coe_ne_infty ζ
      exact (SphereRiemann.continuousAt_value hne_i).comp (hc1.comp OnePoint.continuous_coe.continuousAt)
    have hleft : LeftInvOn (localCoord (InverseOn q.chart (closure half))) (localCoord q.chart) H := fun u hu => by
      have hne : q.chart (pt u) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      show value (InverseOn q.chart (closure half) (pt (value (q.chart (pt u))))) = u
      rw [N17_2Chart.pt_value hne, N6_6Branch.inverse_at hq_of (subset_closure ⟨u, hu, rfl⟩)]; rfl
    have hright : RightInvOn (localCoord (InverseOn q.chart (closure half))) (localCoord q.chart) (points q.dom) := fun v' hv' => by
      obtain ⟨u, hu, rfl⟩ := hpf.2.2.2.1.symm ▸ hv'; rw [hleft hu]
    have hinv_hd : HasDerivAt (localCoord (InverseOn q.chart (closure half))) (deriv (localCoord q.chart) ζ)⁻¹ (N6_4.aff x ρ z) :=
      HasDerivAt.of_local_left_inverse hcont_inv (by rw [← hζeq, hleft hζH]; exact hda_q.hasDerivAt)
        (Filter.eventually_of_mem (q.dom.isOpen.mem_nhds hzd) fun v' hv' => hright hv')
    exact (hinv_hd.comp z (N6_4.differentiable_aff x ρ z).hasDerivAt).differentiableAt.differentiableWithinAt
  have hbase_eq : q.chart '' sd.physicalRay = sd.physicalRay := by
    have hb := hq_b; unfold Pocket.base bank at hb; rwa [hq_s] at hb
  have hreal_B : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ y ∈ sd.ray, (bankB_inv v q x ρ).f (realPt t) = realPt y ∧ q.atReal y = ρ * t + x := by
    intro t ht
    have hmem : ρ * t + x ∈ Icc (x - ρ) (x + ρ) := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hm : realPt (ρ * t + x) ∈ sd.physicalRay := ⟨_, hray hmem, rfl⟩
    rw [← hbase_eq] at hm; obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hm
    refine ⟨y, hy, ?_, ?_⟩
    · change InverseOn q.chart (closure half) (pt (N6_4.aff x ρ (t : ℂ))) = realPt y
      rw [N6_4.aff_real, ← hqy, N6_6Branch.inverse_at hq_of (N9_8.realPt_mem_closure_half y)]
    · unfold Pocket.atReal; rw [hqy]; simp [realPt, value, pt]
  have hq_mono_r : StrictMonoOn q.atReal sd.ray := fun y₁ hy₁ y₂ hy₂ hlt => by
    have h1 := N5_3.pocket_atReal_strictMono hq_of; rw [hq_s] at h1; exact h1 hy₁ hy₂ hlt
  refine ⟨⟨hv, hinv_c.comp hA.2.1 hmaps_cl, hinv_i.comp hA.2.2.1 hmaps_cl, hmaps_in, ?_, hinv_diff, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨p, hp, hpeq⟩
    have hmp : (N6_4.bankA w x ρ).f p ∈ closure (onSphere q.dom) := hmaps_cl hp
    rw [← hcl_dom] at hmp; obtain ⟨z, hz, hzq⟩ := hmp
    change InverseOn q.chart (closure half) ((N6_4.bankA w x ρ).f p) = pole at hpeq
    rw [← hzq, N6_6Branch.inverse_at hq_of hz] at hpeq
    exact hA.2.2.2.2.1 ⟨p, hp, by rw [← hzq, hpeq, hq1]⟩
  · -- Lift
    refine ⟨(hpf.2.2.2.2.1.comp hinv_diff.continuousOn hmaps_H).neg, fun z hz => ?_⟩
    have hzd : N6_4.aff x ρ z ∈ points q.dom := hsub z (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
    set ζ := localCoord (bankB_inv v q x ρ).f z
    have hζH : ζ ∈ H := hmaps_H hz
    have hqζ : localCoord q.chart ζ = N6_4.aff x ρ z := hcomp_eq hz
    have hda_q : DifferentiableAt ℂ (localCoord q.chart) ζ := (hpf.1 ζ hζH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζH)
    have hda_inv : DifferentiableAt ℂ (localCoord (InverseOn q.chart (closure half))) (N6_4.aff x ρ z) := by
      have hhd := (hinv_diff z hz).differentiableAt (N6_4.stdCap.inside.isOpen.mem_nhds hz)
      have hcomp_id : localCoord (InverseOn q.chart (closure half)) =ᶠ[𝓝 (N6_4.aff x ρ z)]
          (fun u => localCoord (bankB_inv v q x ρ).f ((u - (x : ℂ)) / (ρ : ℂ))) := by
        have hopen : IsOpen ((fun u : ℂ => (u - (x : ℂ)) / (ρ : ℂ)) ⁻¹' points N6_4.stdCap.inside) :=
          N6_4.stdCap.inside.isOpen.preimage ((continuous_id.sub continuous_const).div_const _)
        have hmem : N6_4.aff x ρ z ∈ (fun u : ℂ => (u - (x : ℂ)) / (ρ : ℂ)) ⁻¹' points N6_4.stdCap.inside := by
          change (N6_4.aff x ρ z - (x : ℂ)) / (ρ : ℂ) ∈ points N6_4.stdCap.inside
          have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
          simpa [N6_4.aff, hρc] using hz
        filter_upwards [hopen.mem_nhds hmem] with u _
        have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
        change value (InverseOn q.chart (closure half) (pt u)) =
          value (InverseOn q.chart (closure half) (pt (N6_4.aff x ρ ((u - (x : ℂ)) / (ρ : ℂ)))))
        congr 2; unfold N6_4.aff; field_simp [hρc]; ring
      exact ((hhd.comp (N6_4.aff x ρ z) ((differentiableAt_id.sub (differentiableAt_const _)).div_const _)).congr_of_eventuallyEq hcomp_id)
    have hcomp_id2 : (localCoord (InverseOn q.chart (closure half)) ∘ localCoord q.chart) =ᶠ[𝓝 ζ] id := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hζH] with u hu
      have hne : q.chart (pt u) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      change value (InverseOn q.chart (closure half) (pt (value (q.chart (pt u))))) = u
      rw [N17_2Chart.pt_value hne, N6_6Branch.inverse_at hq_of (subset_closure ⟨u, hu, rfl⟩)]; rfl
    have hprod := ((hda_inv.hasDerivAt.comp ζ (by rw [hqζ]; exact hda_q.hasDerivAt)).congr_of_eventuallyEq hcomp_id2).deriv
    rw [deriv_id''] at hprod
    have hd_inv : deriv (localCoord (InverseOn q.chart (closure half))) (N6_4.aff x ρ z) = (deriv (localCoord q.chart) ζ)⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod
    have hd_comp : deriv (localCoord (bankB_inv v q x ρ).f) z = (deriv (localCoord q.chart) ζ)⁻¹ * (ρ : ℂ) := by
      have h1 := (hda_inv.hasDerivAt.comp z (N6_4.differentiable_aff x ρ z).hasDerivAt).deriv
      rw [hd_inv, N6_4.deriv_aff] at h1; exact h1
    rw [hd_comp]
    obtain ⟨hne_q, harg_q⟩ := hpf.2.2.2.2.2 ζ hζH
    refine ⟨mul_ne_zero (inv_ne_zero hne_q) (Complex.ofReal_ne_zero.2 hρ.ne'), ?_⟩
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have hcis_neg : cis (-q.arg ζ) = (cis (q.arg ζ))⁻¹ := by unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hcis_neg, show ((‖deriv (localCoord q.chart) ζ‖⁻¹ * ρ : ℝ) : ℂ) =
      ((‖deriv (localCoord q.chart) ζ‖ : ℂ))⁻¹ * (ρ : ℂ) by push_cast; ring]
    calc (deriv (localCoord q.chart) ζ)⁻¹ * (ρ : ℂ)
        = ((‖deriv (localCoord q.chart) ζ‖ : ℂ) * cis (q.arg ζ))⁻¹ * (ρ : ℂ) := by rw [← harg_q]
      _ = ((‖deriv (localCoord q.chart) ζ‖ : ℂ)⁻¹ * (ρ : ℂ)) * (cis (q.arg ζ))⁻¹ := by rw [mul_inv]; ring
  · intro t₁ ht₁ t₂ ht₂ hlt
    obtain ⟨y₁, hy₁, he₁, ha₁⟩ := hreal_B t₁ ht₁
    obtain ⟨y₂, hy₂, he₂, ha₂⟩ := hreal_B t₂ ht₂
    rw [show (value ((bankB_inv v q x ρ).f (realPt t₁))).re = y₁ by rw [he₁]; simp [realPt, value, pt],
      show (value ((bankB_inv v q x ρ).f (realPt t₂))).re = y₂ by rw [he₂]; simp [realPt, value, pt]]
    by_contra hge; push_neg at hge
    have hle := hq_mono_r.monotoneOn hy₂ hy₁ hge
    rw [ha₁, ha₂] at hle; nlinarith
  · intro t ht
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨y, hy, he, ha⟩ := hreal_B t htI
    have hmem : ρ * t + x ∈ Icc (x - ρ) (x + ρ) := ⟨by nlinarith [htI.1], by nlinarith [htI.2]⟩
    refine ⟨y, hy, he, (hmk y hy).2 (ha.symm ▸ disjoint_left.1 hfree hmem), ?_⟩
    rw [hcum y hy, ha]
    exact N6_4.cum_const_of_noMarks hw.1 hray hfree hmem
  · -- Angle limit `→ 0` on `(-1, 1)`!
    intro t ht
    obtain ⟨y, hy, he, -⟩ := hreal_B t (Ioo_subset_Icc_self ht)
    have harg_lim : Tendsto q.arg (𝓝[H] (y : ℂ)) (𝓝 0) := by
      have h1 := hq_of.2.2.2.2.2.2.2.2.2.2; rw [hq_s] at h1; exact h1 y hy
    have hconv : Tendsto (localCoord (bankB_inv v q x ρ).f) (𝓝[points N6_4.stdCap.inside] (t : ℂ)) (𝓝[H] (y : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hmaps_H hz⟩
      have hc1 : ContinuousWithinAt (bankB_inv v q x ρ).f (closure (onSphere N6_4.stdCap.inside)) (realPt t) :=
        (hinv_c.comp hA.2.1 hmaps_cl) (realPt t) (N4_1.realPt_mem_closure N6_4.stdCap_valid (Ioo_subset_Icc_self ht))
      have hc2 : ContinuousWithinAt (fun z : ℂ => (bankB_inv v q x ρ).f (pt z)) (points N6_4.stdCap.inside) (t : ℂ) :=
        (hc1.mono (fun _ h => subset_closure h)).comp OnePoint.continuous_coe.continuousWithinAt (fun z hz => ⟨z, hz, rfl⟩)
      have hne : (bankB_inv v q x ρ).f (realPt t) ≠ pole := by rw [he]; exact OnePoint.coe_ne_infty (y : ℂ)
      have hc3 := (SphereRiemann.continuousAt_value hne).comp_continuousWithinAt hc2
      simpa [localCoord, he, realPt, value, pt] using hc3
    simpa [bankB_inv, neg_zero] using (harg_lim.comp hconv).neg
  · -- Field read equality!
    intro k h
    have hinv_inj : InjOn (localCoord (bankB_inv v q x ρ).f) (points N6_4.stdCap.inside) := fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 := congrArg (localCoord q.chart) heq
      change (localCoord q.chart ∘ localCoord (bankB_inv v q x ρ).f) z₁ =
        (localCoord q.chart ∘ localCoord (bankB_inv v q x ρ).f) z₂ at h1
      rw [hcomp_eq hz₁, hcomp_eq hz₂] at h1
      exact N6_4.injective_aff hρ h1
    unfold BankView.read Pocket.inPocket coordField
    rw [N4_6FieldCompose.pullAdd_comp hpf.1 hpf.2.2.1 hpf.2.1 (continuousOn_const.mul hpf.2.2.2.2.1)
      hinv_diff hinv_inj hmaps_H (continuousOn_const.mul (hpf.2.2.2.2.1.comp hinv_diff.continuousOn hmaps_H).neg)]
    exact N4_6FieldRead.pullAdd_congr_on h hcomp_eq fun z _ => by
      simp only [bankB_inv, N6_4.bankA, Function.comp_apply]; ring

/-- Universal `U`-independent sample carrier on `paired k w₀` for side `sd`: ONE single stage `a`
with `a.path = z.1` carrying `IntSample` for EVERY good `polyBankA w₀ cs` (`cs : GoodPolyIndex w₀ sd`)
AND `BankSample` for EVERY rational `sd`-ray cap `q : SideRealCapIndex w₀ sd`! -/
def FixedPolySamples (k : ℝ) (w₀ : Word) (sd : Side)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (D_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
      N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs.1) i)
    (R_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs.1) w₀ i (D_poly cs i.1))
    (D_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
      N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) i)
    (R_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
      N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) w₀ i (D_real q i.1))
    (a : Stage) (h : HField) : Prop :=
  a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life ∧ N2_8.SimpleStage a ∧
  (∃ B : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath k w₀.xL w₀.xR w₀.ρL w₀.ρR a.W
    (fun i => a.toDrive.left w₀ i) (fun j => a.toDrive.right w₀ j) B a.life) ∧
  (∀ cs : GoodPolyIndex w₀ sd,
    N6_4.IntSample (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs.1)) (R_poly cs) G_int k sd a h) ∧
  (∀ q : SideRealCapIndex w₀ sd,
    N4_6ReceiverSample.BankSample (R_real q) (G_real q) k (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|) sd a h)

theorem ae_fixedPolySamples {k : ℝ} (hk : ordinary k) {w₀ : Word} (hw₀ : w₀.ready) (sd : Side)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (hGint_m : ∀ i, Measurable (G_int i))
    (hGint : ∀ i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2).matchesOn (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (hGreal_m : ∀ q i, Measurable (G_real q i))
    (hGreal : ∀ q i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|)) i.2).matchesOn
        (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_real q i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (D_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
      N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs.1) i)
    (R_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs.1) w₀ i (D_poly cs i.1))
    (D_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
      N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) i)
    (R_real : ∀ q : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
      N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA w₀ q.1.1 q.1.2) w₀ i (D_real q i.1)) :
    ∀ᵐ z ∂paired k w₀, ∃ a : Stage, a.path = z.1 ∧
      FixedPolySamples k w₀ sd G_int G_real D_poly R_poly D_real R_real a z.2 := by
  have hint_all : ∀ᵐ p ∂coupled k w₀, ∀ cs : GoodPolyIndex w₀ sd,
      ∀ (j : N6_4.IntStopIndex N6_4.stdCap) (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < p.1.life →
        p.1.path ∈ (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs.1) j).hits →
        p.1.segment t = (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs.1) j).cut p.1.path →
        ∃ K : N4_6ReceiverCharts.History w₀, ∃ b : Stage,
          N6_4.IntCut (R_poly cs) G_int k sd p.1 p.2 t K b := by
    rw [ae_all_iff]
    intro cs
    obtain ⟨v, hv⟩ := cs.2
    exact N6_4.ae_interior_receiving_family (ι := N6_4.IntReceiverIndex N6_4.stdCap) hk.1 hw₀.1
      (N6_4.intStop N6_4.stdCap (polyBankA w₀ cs.1)) (N6_4.intStop_valid hv)
      (fun i => N4_6ReceiverIndex.nest i.2.1) (fun i => N4_6ReceiverIndex.nest_valid i.2.1)
      (fun i => N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2.2) (fun i => G_int i.2)
      (fun i => hGint_m i.2) (fun i => hGint i.2) (fun i => (R_poly cs i.1).F)
      (fun i => (R_poly cs i.1).arg) (fun i => (R_poly cs i.1).Fm) (fun i => (R_poly cs i.1).argm)
  have hreal_all : ∀ᵐ p ∂coupled k w₀, ∀ q : SideRealCapIndex w₀ sd,
      ∀ t : ℝ≥0, p.1.landingEnd w₀ sd (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|) t →
        ∃ K : N4_6ReceiverCharts.History w₀, ∃ b : Stage,
          N4_6ReceiverSample.LandingSample (R_real q) (G_real q) k
            (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|) sd p.1 p.2 t K b := by
    rw [ae_all_iff]
    intro q
    exact N4_6BoundaryFamily.ae_boundary_receiving_family
      (ι := N4_6ReceiverIndex.ReceiverIndex N6_4.stdCap) (s := sd)
      (v := w₀.cum sd |(q.1.1 : ℝ) - q.1.2|) hk.1 hw₀.1
      (fun i => N4_6ReceiverIndex.nest i.2.1) (fun i => N4_6ReceiverIndex.nest_valid i.2.1)
      (fun i => N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(q.1.1 : ℝ) - q.1.2|)) i.2.2)
      (fun i => G_real q i.2) (fun i => hGreal_m q i.2) (fun i => hGreal q i.2)
      (fun i => (R_real q i.1).F) (fun i => (R_real q i.1).arg)
      (fun i => (R_real q i.1).Fm) (fun i => (R_real q i.1).argm)
  refine N4_6BankSample.ae_paired_exists_stage hk.1 hw₀.1 ?_
  filter_upwards [N4_6BankSample.ae_bank_stage hk hw₀, hint_all, hreal_all] with p hp hi hr
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2,
    fun cs => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hi cs⟩,
    fun q => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hr q⟩⟩

/-- Matching pocket sample carrier on `paired k v₀` for a FIXED pocket `q` (`q.side = sd`,
`q.base = sd.physicalRay`): ONE single stage `b` with `b.path = z'.1` carrying `IntSample`
for every `cs : GoodPolyIndex w₀ sd` where `polyBankB v₀ q cs.1` is good AND `BankSample` for every
`q_r : SideRealCapIndex w₀ sd` whose affine cap maps into `points q.dom`! -/
def PocketPolySamples (k : ℝ) (w₀ v₀ : Word) (sd : Side) (q : Pocket)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (D_polyB : ∀ (cs : GoodPolyIndex w₀ sd), (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankB v₀ q cs.1) i)
    (R_polyB : ∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ i : N6_4.IntChartIndex N6_4.stdCap,
        N6_4.IntReceiverCharts N6_4.stdCap (polyBankB v₀ q cs.1) v₀ i (D_polyB cs hg i.1))
    (D_realB : ∀ (qr : SideRealCapIndex w₀ sd),
      (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd →
      ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
        N4_6ReceiverCharts.DiskCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) i)
    (R_realB : ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
        N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) v₀ i (D_realB qr hg i.1))
    (b : Stage) (h' : HField) : Prop :=
  b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ 0 < b.life ∧ N2_8.SimpleStage b ∧
  (∃ B : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath k v₀.xL v₀.xR v₀.ρL v₀.ρR b.W
    (fun i => b.toDrive.left v₀ i) (fun j => b.toDrive.right v₀ j) B b.life) ∧
  (∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
    N6_4.IntSample (N6_4.intStop N6_4.stdCap (polyBankB v₀ q cs.1)) (R_polyB cs hg) G_int k sd b h') ∧
  (∀ (qr : SideRealCapIndex w₀ sd)
    (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
    N4_6ReceiverSample.BankSample (R_realB qr hg) (G_real qr) k (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd b h')

theorem ae_pocketPolySamples {k : ℝ} (hk : ordinary k) {w₀ v₀ : Word} (hv₀ : v₀.ready) (sd : Side) (q : Pocket)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (hGint_m : ∀ i, Measurable (G_int i))
    (hGint : ∀ i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2).matchesOn (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs)
    (hGreal_m : ∀ qr i, Measurable (G_real qr i))
    (hGreal : ∀ qr i (L : Launch), L.valid (N4_6ReceiverIndex.nest i.1) →
      (N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|)) i.2).matchesOn
        (N4_6ReceiverIndex.nest i.1) k L →
      ∀ᵐ z ∂paired k L.word, G_real qr i (L.localField (N4_6ReceiverIndex.nest i.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest i.1) z.1)
    (D_polyB : ∀ (cs : GoodPolyIndex w₀ sd), (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankB v₀ q cs.1) i)
    (R_polyB : ∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ i : N6_4.IntChartIndex N6_4.stdCap,
        N6_4.IntReceiverCharts N6_4.stdCap (polyBankB v₀ q cs.1) v₀ i (D_polyB cs hg i.1))
    (D_realB : ∀ (qr : SideRealCapIndex w₀ sd),
      (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd →
      ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
        N4_6ReceiverCharts.DiskCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) i)
    (R_realB : ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
        N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) v₀ i (D_realB qr hg i.1)) :
    ∀ᵐ z ∂paired k v₀, ∃ b : Stage, b.path = z.1 ∧
      PocketPolySamples k w₀ v₀ sd q G_int G_real D_polyB R_polyB D_realB R_realB b z.2 := by
  have hint_all : ∀ᵐ p ∂coupled k v₀, ∀ (cs : GoodPolyIndex w₀ sd)
      (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ (j : N6_4.IntStopIndex N6_4.stdCap) (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < p.1.life →
        p.1.path ∈ (N6_4.intStop N6_4.stdCap (polyBankB v₀ q cs.1) j).hits →
        p.1.segment t = (N6_4.intStop N6_4.stdCap (polyBankB v₀ q cs.1) j).cut p.1.path →
        ∃ K : N4_6ReceiverCharts.History v₀, ∃ b' : Stage,
          N6_4.IntCut (R_polyB cs hg) G_int k sd p.1 p.2 t K b' := by
    rw [ae_all_iff]
    intro cs
    by_cases hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd
    · filter_upwards [N6_4.ae_interior_receiving_family (ι := N6_4.IntReceiverIndex N6_4.stdCap) hk.1 hv₀.1
        (N6_4.intStop N6_4.stdCap (polyBankB v₀ q cs.1)) (N6_4.intStop_valid hg)
        (fun i => N4_6ReceiverIndex.nest i.2.1) (fun i => N4_6ReceiverIndex.nest_valid i.2.1)
        (fun i => N4_6TurnGraph.turnLaunch (Word.one sd 0 0) i.2.2) (fun i => G_int i.2)
        (fun i => hGint_m i.2) (fun i => hGint i.2) (fun i => (R_polyB cs hg i.1).F)
        (fun i => (R_polyB cs hg i.1).arg) (fun i => (R_polyB cs hg i.1).Fm)
        (fun i => (R_polyB cs hg i.1).argm)] with p hp _
      exact hp
    · exact Eventually.of_forall fun _ h => absurd h hg
  have hreal_all : ∀ᵐ p ∂coupled k v₀, ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ t : ℝ≥0, p.1.landingEnd v₀ sd (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) t →
        ∃ K : N4_6ReceiverCharts.History v₀, ∃ b' : Stage,
          N4_6ReceiverSample.LandingSample (R_realB qr hg) (G_real qr) k
            (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd p.1 p.2 t K b' := by
    rw [ae_all_iff]
    intro qr
    by_cases hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd
    · filter_upwards [N4_6BoundaryFamily.ae_boundary_receiving_family
        (ι := N4_6ReceiverIndex.ReceiverIndex N6_4.stdCap) (s := sd)
        (v := w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) hk.1 hv₀.1
        (fun i => N4_6ReceiverIndex.nest i.2.1) (fun i => N4_6ReceiverIndex.nest_valid i.2.1)
        (fun i => N4_6TurnGraph.turnLaunch (Word.one sd 0 (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|)) i.2.2)
        (fun i => G_real qr i.2) (fun i => hGreal_m qr i.2) (fun i => hGreal qr i.2)
        (fun i => (R_realB qr hg i.1).F) (fun i => (R_realB qr hg i.1).arg)
        (fun i => (R_realB qr hg i.1).Fm) (fun i => (R_realB qr hg i.1).argm)] with p hp _
      exact hp
    · exact Eventually.of_forall fun _ h => absurd h hg
  refine N4_6BankSample.ae_paired_exists_stage hk.1 hv₀.1 ?_
  filter_upwards [N4_6BankSample.ae_bank_stage hk hv₀, hint_all, hreal_all] with p hp hi hr
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2,
    fun cs hg => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hi cs hg⟩,
    fun qr hg => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hr qr hg⟩⟩

/-- Left-ray analog of `N6_4.landing_pos`: a live real landing of `x < 0` lies in `Iio 0`. -/
private theorem landing_neg {W : ℝ → ℝ} {η : ℝ → ℂ} {t : ℝ}
    (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 < t)
    {x : ℝ} (hx : x < 0) (him : (extendFrom H (QuantumZipper.fwdMapInv W t) (x : ℂ)).im = 0)
    (hcl : extendFrom H (QuantumZipper.fwdMapInv W t) (x : ℂ) ∉ closure (QuantumZipper.fwdHull W t)) :
    (extendFrom H (QuantumZipper.fwdMapInv W t) (x : ℂ)).re < 0 := by
  obtain ⟨hre, -, v, hv⟩ := N6_4.landing_live hη hW hW0 ht him hcl
  have hxe := InteractingSLE.Supp8.BHMean.eq_fwdMap_of_extendFrom_notMem_closure hη hW hW0 ht.le hcl hre
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨ht.le, le_rfl⟩] at hxe
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · exact hneg
  · exfalso
    have h := QuantumZipper.re_pos_isForwardSol_real hW ht.le hv (by rw [hW0]; exact hpos) t ⟨ht.le, le_rfl⟩
    linarith

/-- Left-ray analog of `N6_4.int_visit_of_not_alive`: if `x < 0` is not alive at `t < a.life`,
then `a.η` visits `(-∞, x]` by time `t`. -/
private theorem int_visit_of_not_alive_left {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x : ℝ} (hx : x < 0)
    (hna : ¬ ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (x : ℂ) t u) :
    ∃ s ≤ t, ∃ r : ℝ, r ≤ x ∧ a.η s = r := by
  have hna' : ¬ ∃ u, QuantumZipper.IsForwardSol (N1_1.reflStage a).toDrive.realDriver ((-x : ℝ) : ℂ) t u := by
    rintro ⟨u, hu⟩
    have h1 : (N1_1.reflStage a).toDrive.realDriver = -a.toDrive.realDriver := rfl
    rw [h1] at hu
    have hneg := (InteractingSLE.LP.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)
      (z := ((-x : ℝ) : ℂ)) (T := (t : ℝ))).1 ⟨u, hu⟩
    have hrc : InteractingSLE.LP.reflectC ((-x : ℝ) : ℂ) = (x : ℂ) := by simp [InteractingSLE.LP.reflectC]
    rw [hrc] at hneg; exact hna hneg
  obtain ⟨s, hs, r, hxr, hr⟩ := N6_4.int_visit_of_not_alive (N1_1.generated_refl hg) hW.neg (by simp [h0]) ht (by linarith) hna'
  refine ⟨s, hs, -r, by linarith, ?_⟩
  have hrc := congrArg InteractingSLE.LP.reflectC hr
  simpa [N1_1.reflStage, InteractingSLE.LP.reflectC] using hrc

/-- **Corner-safe interior bridge for `(polyBankB v₀ q cs, polyBankA w₀ cs)` on ANY `sd`-pocket `q`**:
even when `q.chart` has a corner at `0` (so `0 ∉ sd.ray`), `ψ := fwdMap V₂ T_t ∘ localCoord q.chart ∘ fwdMapInv V₁ Q`
is live on the ENTIRE upper half-plane `H`, extends by Schwarz reflection across an open interval
containing BOTH `0` and `ξ` (including `u₀ = g₁(0+)`!), and `N6_4.anchored_turn` + `Sec6.fresh_tip_fibre`
give BOTH `Tendsto ψ → 0` and `Tendsto μ → 0`! -/
theorem pocket_int_bridge {sd : Side} {w₀ v₀ : Word} {U : Curve} {q : Pocket}
    (hq_of : q.ofChord U) (hq_s : q.side = sd) (hq_b : q.base = sd.physicalRay)
    (hq0 : q.chart (pt 0) = pt 0) (hq1 : q.chart pole = pole)
    {cs : List ℚ} {v_val : ℝ}
    (hB : (polyBankB v₀ q cs).good N6_4.stdCap v_val sd)
    (hA : (polyBankA w₀ cs).good N6_4.stdCap v_val sd)
    (hmaps : MapsTo (ratPolyEval cs) (halfDisk 1) (points q.dom))
    {b a : Stage}
    (hgb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0)
    (hga : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0)
    {Q T_t : ℝ≥0} (hQ0 : 0 < Q) (hT0 : 0 < T_t) (hQL : (Q : ℝ≥0∞) < b.life) (hTL : (T_t : ℝ≥0∞) < a.life)
    (hsub : ∀ u ≤ Q, b.η u ∈ H ∪ Complex.ofReal '' ({0} ∪ sd.ray))
    (heq_tr : localCoord q.chart '' (b.η '' Iic Q) = a.η '' Iic T_t)
    (htips : localCoord q.chart (b.η Q) = a.η T_t) (hHb : b.η Q ∈ H) (hHa : a.η T_t ∈ H)
    (hfresh : a.η T_t ∉ a.η '' Iio T_t)
    {y : ℝ} (hy_ray : y ∈ sd.ray)
    (hya : ∃ u, QuantumZipper.IsForwardSol b.toDrive.realDriver (y : ℂ) Q u)
    (hyb : ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (localCoord q.chart (y : ℂ)) T_t u)
    {p₀ : ℂ} (hp₀ : p₀ ∈ points N6_4.stdCap.inside) (htip : pt (b.η Q) = (polyBankB v₀ q cs).f (pt p₀)) :
    ∃ χ : ℂ → ℂ, Tendsto χ (𝓝[H] 0) (𝓝[H] 0) ∧
      (∀ᶠ z in 𝓝[H] (0 : ℂ),
        N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z =
          N4_6PostPhys.postPhys N6_4.stdCap (polyBankA w₀ cs) a T_t (χ z)) ∧
      Tendsto (fun z => (polyBankA w₀ cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) -
          (polyBankB v₀ q cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) +
        (N37_3.logTerm a.toDrive.realDriver T_t
            (N4_6PostForward.postForward (polyBankA w₀ cs) a T_t
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z)) -
          N37_3.logTerm b.toDrive.realDriver Q
            (N4_6PostForward.postForward (polyBankB v₀ q cs) b Q
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z))))
        (𝓝[H] 0) (𝓝 0) := by
  have hpf := N4_5J.pocket_facts hq_of
  have hq_pc : ContinuousOn q.chart (closure half) := hq_of.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq_of.2.2.2.2.1.2
  have hq_1 : q.chart pole = pole := hq1
  have hbase_eq : q.chart '' sd.physicalRay = sd.physicalRay := by
    have hb := hq_b; unfold Pocket.base bank at hb; rwa [hq_s] at hb
  set f := localCoord q.chart
  have hf_ne_pole : ∀ z ∈ Hbar, q.chart (pt z) ≠ pole := fun z hz hp => by
    have hzcl : pt z ∈ closure half := N1_1.pt_mem_cl hz
    exact OnePoint.coe_ne_infty z (hq_pi hzcl N17_2Chart.pole_mem (hp.trans hq_1.symm))
  have hf_pt : ∀ z ∈ Hbar, pt (f z) = q.chart (pt z) := fun z hz => N17_2Chart.pt_value (hf_ne_pole z hz)
  have hf_cont : ContinuousOn f Hbar := fun z hz => by
    have hc1 : ContinuousWithinAt (fun w : ℂ => q.chart (pt w)) Hbar z :=
      hq_pc.comp_continuousWithinAt OnePoint.continuous_coe.continuousWithinAt (fun w hw => N1_1.pt_mem_cl hw)
    exact (SphereRiemann.continuousAt_value (hf_ne_pole z hz)).comp_continuousWithinAt hc1
  have hf_inj : InjOn f Hbar := fun z₁ hz₁ z₂ hz₂ heq =>
    OnePoint.coe_injective (hq_pi (N1_1.pt_mem_cl hz₁) (N1_1.pt_mem_cl hz₂)
      ((hf_pt z₁ hz₁).symm.trans ((congrArg pt heq).trans (hf_pt z₂ hz₂))))
  have hf_real : ∀ x ∈ sd.ray, (f (x : ℂ)).im = 0 := fun x hx => by
    have hm : q.chart (realPt x) ∈ sd.physicalRay := hbase_eq ▸ ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨r, -, hr⟩ := hm; change (value (q.chart (realPt x))).im = 0; rw [← hr]; simp [realPt, value, pt]
  have hf_0 : f 0 = 0 := by
    change value (q.chart (pt 0)) = 0; rw [hq0]; rfl
  obtain ⟨vy, hvy⟩ := hya; obtain ⟨wy, hwy⟩ := hyb
  obtain ⟨r₁, V₁, γ₁, hr₁, hV₁, hV₁0, hγ₁, hVE₁, hγE₁⟩ := N4_6Zip.exists_global_prefix hgb hWb hb0 hQL
  obtain ⟨r₂, V₂, γ₂, hr₂, hV₂, hV₂0, hγ₂, hVE₂, hγE₂⟩ := N4_6Zip.exists_global_prefix hga hWa ha0 hTL
  have hE1 : EqOn V₁ b.toDrive.realDriver (Icc 0 (Q : ℝ)) := hVE₁.mono (Icc_subset_Icc_right hr₁.le)
  have hE2 : EqOn V₂ a.toDrive.realDriver (Icc 0 (T_t : ℝ)) := hVE₂.mono (Icc_subset_Icc_right hr₂.le)
  have hG1 : EqOn γ₁ (fun s : ℝ => b.η s.toNNReal) (Icc 0 (Q : ℝ)) := hγE₁.mono (Icc_subset_Icc_right hr₁.le)
  have hG2 : EqOn γ₂ (fun s : ℝ => a.η s.toNNReal) (Icc 0 (T_t : ℝ)) := hγE₂.mono (Icc_subset_Icc_right hr₂.le)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ0
  have hTpos : (0 : ℝ) < (T_t : ℝ) := by exact_mod_cast hT0
  have hvy' : QuantumZipper.IsForwardSol V₁ (y : ℂ) (Q : ℝ) vy :=
    (InteractingSLE.Ito.isForwardSol_iff_of_eqOn hE1 vy).2 hvy
  have hwy' : QuantumZipper.IsForwardSol V₂ (f (y : ℂ)) (T_t : ℝ) wy :=
    (InteractingSLE.Ito.isForwardSol_iff_of_eqOn hE2 wy).2 hwy
  have htr_sub : γ₁ '' Icc 0 (Q : ℝ) ⊆ Hbar := by
    rw [hG1.image_eq]; rintro _ ⟨s, hs, rfl⟩
    rcases hsub s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) with hH | ⟨r, -, hr⟩
    · exact hH.le
    · rw [← hr]; simp [Hbar]
  have htr_eq : f '' (γ₁ '' Icc 0 (Q : ℝ)) = γ₂ '' Icc 0 (T_t : ℝ) := by
    rw [hG1.image_eq, hG2.image_eq, N6_4.image_toNNReal_Icc, N6_4.image_toNNReal_Icc]; exact heq_tr
  set ξ : ℝ := (vy (Q : ℝ)).re
  have hξ_pos : 0 < ξ :=
    QuantumZipper.re_pos_isForwardSol_real hV₁ hQpos.le hvy' (by rw [hV₁0]; exact hy0) (Q : ℝ) ⟨hQpos.le, le_rfl⟩
  have hξ_eq : (ξ : ℂ) = vy (Q : ℝ) :=
    Complex.ext (by simp [ξ]) (by simp [QuantumZipper.im_isForwardSol_real hV₁ hQpos.le hvy' (Q : ℝ) ⟨hQpos.le, le_rfl⟩])
  -- Define `ψ` and `μ` on ALL of `H`:
  let ψ : ℂ → ℂ := fun ζ => QuantumZipper.fwdMap V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))
  let μ : ℂ → ℝ := fun ζ => -N37_3.logTerm V₁ (Q : ℝ) ζ + q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) +
    N37_3.logTerm V₂ (T_t : ℝ) (ψ ζ)
  -- **1. `Live H` holds on the ENTIRE upper half-plane `H`!**
  have hlive_H : ∀ ζ ∈ H, QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ ∈ H ∧
      f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) ∈ H \ QuantumZipper.fwdHull V₂ (T_t : ℝ) := by
    have hmaps_off : MapsTo (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) H (H \ γ₂ '' Icc 0 (T_t : ℝ)) := fun ζ hζ => by
      have hzH : QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ ∈ H := QuantumZipper.RS.fwdMapInv_mem_H hV₁ hV₁0 hQpos.le hζ
      refine ⟨hpf.2.1 hzH, ?_⟩
      rw [← htr_eq]
      exact N6_4.image_avoid hf_inj htr_sub hzH.le (N6_4.fwdMapInv_notMem_trace hγ₁ hV₁ hV₁0 hQpos.le hζ)
    have hcont_f : ContinuousOn (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) H :=
      hpf.1.continuousOn.comp (QuantumZipper.RS.differentiableOn_fwdMapInv hV₁ hV₁0 hQpos.le).continuousOn
        (fun ζ hζ => QuantumZipper.RS.fwdMapInv_mem_H hV₁ hV₁0 hQpos.le hζ)
    -- At `ζ → ξ`, `f (fwdMapInv V₁ Q ζ) → f y ∉ closure (fwdHull V₂ T_t)`!
    have hland_ξ : extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (ξ : ℂ) = (y : ℂ) := by
      rw [hξ_eq]; exact N6_4.landing_anchor hγ₁ hV₁ hV₁0 hQpos.le hvy'
    have hlim_ξ : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[H] (ξ : ℂ)) (𝓝 (f (y : ℂ))) := by
      have h1 := N6_4.tendsto_bext hγ₁ hV₁ hV₁0 hQpos.le (show (0 : ℝ) ≤ (ξ : ℂ).im by simp)
      rw [hland_ξ] at h1
      have h2 : Tendsto (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[H] (ξ : ℂ)) (𝓝[Hbar] (y : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ =>
          (QuantumZipper.RS.fwdMapInv_mem_H hV₁ hV₁0 hQpos.le hζ).le⟩
      exact (hf_cont (y : ℂ) (by simp [Hbar])).tendsto.comp h2
    have hout_y : f (y : ℂ) ∉ closure (QuantumZipper.fwdHull V₂ (T_t : ℝ)) :=
      InteractingSLE.Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol hV₂ hTpos.le hwy'
    obtain ⟨ζ₀, hζ₀H, hζ₀_out⟩ : ∃ ζ₀ ∈ H, f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ₀) ∉ InteractingSLE.fillH (γ₂ '' Icc 0 (T_t : ℝ)) := by
      haveI : (𝓝[H] (ξ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot ξ
      obtain ⟨ζ₀, hζ₀H, hζ₀c⟩ := (Filter.inter_mem self_mem_nhdsWithin
        (hlim_ξ (isClosed_closure.isOpen_compl.mem_nhds hout_y))).exists
      exact ⟨ζ₀, hζ₀H, fun hm => hζ₀c (subset_closure (by rwa [hγ₂.2.2 (T_t : ℝ) hTpos.le]))⟩
    -- Since `H` is connected and `f ∘ fwdMapInv V₁ Q` maps `H` into `H \ γ₂ '' Icc 0 T_t`,
    -- `InteractingSLE.fillH_iff_of_isPreconnected` immediately puts every `ζ ∈ H` outside `fillH (γ₂ '' Icc 0 T_t)`!
    have hcl_tr2 : IsClosed (γ₂ '' Icc 0 (T_t : ℝ)) := (N6_4.isCompact_trace hγ₂ hTpos.le).isClosed
    intro ζ hζ
    have hzH := QuantumZipper.RS.fwdMapInv_mem_H hV₁ hV₁0 hQpos.le hζ
    refine ⟨hzH, hpf.2.1 hzH, ?_⟩
    rw [hγ₂.2.2 (T_t : ℝ) hTpos.le]
    have hiff : f (QuantumZipper.fwdMapInv V₁ Q ζ) ∈ InteractingSLE.fillH (γ₂ '' Icc 0 (T_t : ℝ)) ↔
        f (QuantumZipper.fwdMapInv V₁ Q ζ₀) ∈ InteractingSLE.fillH (γ₂ '' Icc 0 (T_t : ℝ)) := by
      have hSsub : f '' H ⊆ H \ closure (γ₂ '' Icc 0 (T_t : ℝ)) := by
        rw [hcl_tr2.closure_eq]; rintro _ ⟨w, hw, rfl⟩; exact hmaps_off hw
      have hSconn : IsPreconnected (f '' H) := InteractingSLE.convex_H.isPreconnected.image _ hcont_f
      have hz₀H := QuantumZipper.RS.fwdMapInv_mem_H hV₁ hV₁0 hQpos.le hζ₀H
      have hcomp_eq : connectedComponentIn (H \ closure (γ₂ '' Icc 0 (T_t : ℝ))) (f (QuantumZipper.fwdMapInv V₁ Q ζ)) =
          connectedComponentIn (H \ closure (γ₂ '' Icc 0 (T_t : ℝ))) (f (QuantumZipper.fwdMapInv V₁ Q ζ₀)) := by
        have hsub := hSconn.subset_connectedComponentIn (mem_image_of_mem f hzH) hSsub
        exact connectedComponentIn_eq (hsub (mem_image_of_mem f hz₀H))
      have h1 := hSsub (mem_image_of_mem f hzH)
      have h2 := hSsub (mem_image_of_mem f hz₀H)
      simp only [InteractingSLE.fillH, mem_ofPred_eq, h1.1, h1.2, h2.1, h2.2, hcomp_eq, true_and, false_or]
    exact fun hm => hζ₀_out (hiff.1 hm)
  -- **2. `ψ` is holomorphic, injective, maps `H → H`, and has lift `μ` on ALL of `H`!**
  have hψ_diff : DifferentiableOn ℂ ψ H :=
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap hV₂ hTpos.le).comp
      (hpf.1.comp (QuantumZipper.RS.differentiableOn_fwdMapInv hV₁ hV₁0 hQpos.le) (fun ζ hζ => (hlive_H ζ hζ).1))
      (fun ζ hζ => (hlive_H ζ hζ).2)
  have hψ_maps : MapsTo ψ H H := fun ζ hζ => QuantumZipper.FwdHolo.mapsTo_fwdMap hV₂ hTpos.le (hlive_H ζ hζ).2
  have hψ_inj : InjOn ψ H := fun ζ₁ h₁ ζ₂ h₂ he =>
    QuantumZipper.RS.injOn_fwdMapInv hV₁ hV₁0 hQpos.le h₁ h₂
      (hf_inj (hlive_H ζ₁ h₁).1.le (hlive_H ζ₂ h₂).1.le
        (QuantumZipper.FwdHolo.injOn_fwdMap hV₂ hTpos.le (hlive_H ζ₁ h₁).2 (hlive_H ζ₂ h₂).2 he))
  have hψ_inv : ∀ ζ ∈ H, QuantumZipper.fwdMapInv V₂ (T_t : ℝ) (ψ ζ) = f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) :=
    fun ζ hζ => QuantumZipper.RS.fwdMapInv_fwdMap hV₂ hV₂0 hTpos.le (hlive_H ζ hζ).2
  have hψ_fibre : ∀ ζ ∈ H, extendFrom H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) (ψ ζ) = f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) :=
    fun ζ hζ => WangWu.extendFrom_fwdMap hV₂ hV₂0 hTpos.le (hlive_H ζ hζ).2
  have hμ_lift : Lift H ψ μ := by
    have hP : ContinuousOn (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) H :=
      (QuantumZipper.RS.differentiableOn_fwdMapInv hV₁ hV₁0 hQpos.le).continuousOn
    refine ⟨(((N37_3.continuousOn_logTerm hV₁ hV₁0 hQpos.le).neg).add
      (hpf.2.2.2.2.1.comp hP (fun ζ hζ => (hlive_H ζ hζ).1))).add
      ((N37_3.continuousOn_logTerm hV₂ hV₂0 hTpos.le).comp hψ_diff.continuousOn hψ_maps), fun ζ hζ => ?_⟩
    have h1 := N6_4.hasDerivAt_fwdMapInv' hV₁ hV₁0 hQpos.le hζ
    have h2 := (hpf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hlive_H ζ hζ).1)).hasDerivAt
    have h3 := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hV₂ hTpos.le (hlive_H ζ hζ).2
    have hd := (h3.comp ζ (h2.comp ζ h1)).deriv
    have a1 := N4_5X.argOf_exp (-QuantumZipper.logDerivFwd V₁ (Q : ℝ) (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))
    have a2 := N4_5X.argOf_mul (hpf.2.2.2.2.2 _ (hlive_H ζ hζ).1) a1
    have a3 := N4_5X.argOf_mul (N4_5X.argOf_exp (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)))) a2
    have hlog : N37_3.logTerm V₂ (T_t : ℝ) (ψ ζ) =
        (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))).im := by
      unfold N37_3.logTerm; rw [hψ_inv ζ hζ]
    change ArgOf (-N37_3.logTerm V₁ (Q : ℝ) ζ + q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) +
      N37_3.logTerm V₂ (T_t : ℝ) (ψ ζ)) (deriv ψ ζ)
    rw [hlog, hd]
    have e : -N37_3.logTerm V₁ (Q : ℝ) ζ + q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) +
        (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))).im =
        (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))).im +
          (q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ) + (-QuantumZipper.logDerivFwd V₁ (Q : ℝ) (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)).im) := by
      unfold N37_3.logTerm; rw [Complex.neg_im]; ring
    rw [e]; exact a3
  -- **3. `real_limit` holds on an open interval `Ioo L_end R_end` containing both `0` and `ξ` (INCLUDING `u₀ = g₁(0+)`!)**
  have hgood_u : ∀ u : ℝ, extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ) ∈ γ₁ '' Icc 0 (Q : ℝ) ∪ Complex.ofReal '' sd.ray →
      ∃ x : ℝ, Tendsto ψ (𝓝[H] (u : ℂ)) (𝓝 (x : ℂ)) := by
    intro u hu
    obtain ⟨hFd, hFc, hFi, hFR⟩ := hγ₂.fiber_hyps hV₂ hV₂0 hTpos.le
    set p := extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)
    have hpHbar : p ∈ Hbar := InteractingSLE.Supp8.BHMean.extendFrom_mem_Hbar hγ₁ hV₁ hV₁0 hQpos.le (by simp [Hbar])
    have hchart : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[H] (u : ℂ)) (𝓝 (f p)) := by
      have h1 := N6_4.tendsto_bext hγ₁ hV₁ hV₁0 hQpos.le (by simp [Hbar])
      have h2 : Tendsto (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[H] (u : ℂ)) (𝓝[Hbar] p) :=
        tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ => (hlive_H ζ hζ).1.le⟩
      exact (hf_cont p hpHbar).tendsto.comp h2
    have himg : extendFrom H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) '' H = H \ QuantumZipper.fwdHull V₂ (T_t : ℝ) := by
      rw [← QuantumZipper.RS.image_fwdMapInv_H hV₂ hV₂0 hTpos.le]
      exact image_congr fun w hw => WangWu.extendFrom_fwdMapInv_eq hV₂ hV₂0 hTpos.le hw
    have hc : f p ∉ extendFrom H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) '' H := by
      rw [himg]; rintro ⟨hfH, hfK⟩
      rcases hu with htr | ⟨x, hx, hxe⟩
      · apply hfK; rw [hγ₂.2.2 (T_t : ℝ) hTpos.le]
        exact N6_4.mem_fillH_of_mem (htr_eq ▸ mem_image_of_mem f htr) hfH
      · have h0 := hf_real x hx; rw [hxe] at h0; change 0 < (f p).im at hfH; linarith
    have hfib : Tendsto (extendFrom H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) ∘ ψ) (𝓝[H] (u : ℂ)) (𝓝 (f p)) :=
      hchart.congr' (eventually_nhdsWithin_of_forall fun ζ hζ => (hψ_fibre ζ hζ).symm)
    obtain ⟨C₂, hC₂⟩ := InteractingSLE.exists_norm_fwdMapInv_sub_le hV₂ hV₂0 hTpos.le
    have hbd : ∀ᶠ ζ in 𝓝[H] (u : ℂ), ‖ψ ζ‖ ≤ ‖f p‖ + 1 + C₂ := by
      filter_upwards [self_mem_nhdsWithin, hchart (Metric.ball_mem_nhds (f p) one_pos)] with ζ hζ hζ'
      have h1 : ‖f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)‖ ≤ ‖f p‖ + 1 := by
        have h : dist ((f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) ζ) (f p) < 1 := hζ'
        rw [dist_eq_norm] at h; linarith [norm_le_insert' (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)) (f p)]
      have h2 := hC₂ (ψ ζ) (hψ_maps hζ); rw [hψ_inv ζ hζ, norm_sub_rev] at h2
      linarith [norm_le_insert' (ψ ζ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))]
    obtain ⟨r₀, hr₀, hsub_r⟩ := Metric.mem_nhdsWithin_iff.1 hbd
    exact N6_4.exists_real_limit_of_fibre hFd hFc hFi hFR hr₀
      (hψ_diff.continuousOn.mono inter_subset_right) (hψ_maps.mono_left inter_subset_right)
      (fun ζ hζ => hsub_r hζ) hc hfib
  have hFc₁ : ContinuousOn (extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ))) Hbar := (hγ₁.fiber_hyps hV₁ hV₁0 hQpos.le).2.1
  have hc_real : Continuous (fun u : ℝ => extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)) :=
    hFc₁.comp_continuous Complex.continuous_ofReal (fun u => by simp [Hbar])
  have htip1_eq : extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (0 : ℂ) = b.η Q := by
    rw [hγ₁.loewnerTip_eq hV₁ hV₁0 hQpos.le, hG1 ⟨hQpos.le, le_rfl⟩]; simp
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.eventually_nhds_iff.1
    ((hc_real.continuousAt (x := 0)).eventually_mem (QuantumZipper.isOpen_H.mem_nhds (by simpa [htip1_eq] using hHb)))
  have hland_ξ : extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (ξ : ℂ) = (y : ℂ) := by
    rw [hξ_eq]; exact N6_4.landing_anchor hγ₁ hV₁ hV₁0 hQpos.le hvy'
  obtain ⟨ε₂, hε₂, hε₂_sub⟩ := Metric.eventually_nhds_iff.1
    ((hc_real.continuousAt (x := ξ)).eventually_mem
      (((N6_4.isOpen_ray sd).preimage Complex.continuous_re).mem_nhds
        (show (extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (ξ : ℂ)).re ∈ sd.ray by rw [hland_ξ]; simpa using hy_ray)))
  have hex_Ioo : ∃ L_end R_end : ℝ, L_end < R_end ∧ (0 : ℝ) ∈ Ioo L_end R_end ∧ ξ ∈ Ioo L_end R_end ∧
      ∀ u ∈ Ioo L_end R_end, ∃ x : ℝ, Tendsto ψ (𝓝[H] (u : ℂ)) (𝓝 (x : ℂ)) := by
    cases sd with
    | right =>
      have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy_ray
      have hξ0' : 0 < ξ := by
        have h1 := QuantumZipper.re_pos_isForwardSol_real hV₁ hQpos.le hvy' (by rw [hV₁0]; exact hy0) (Q : ℝ) ⟨hQpos.le, le_rfl⟩
        rwa [← hξ_eq] at h1
      refine ⟨-ε₁, ξ + ε₂, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun u hu => hgood_u u ?_⟩
      rcases lt_or_ge u 0 with hneg | hnn
      · have him_pos : 0 < (extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)).im :=
          hε₁_sub (by rw [Real.dist_eq, sub_zero, abs_of_neg hneg]; linarith [hu.1])
        rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him0, -⟩
        · exact Or.inl hT
        · linarith
      · rcases le_or_gt u ξ with hle | hgt
        · rcases hnn.eq_or_lt with rfl | hpos
          · left; rw [Complex.ofReal_zero, hγ₁.loewnerTip_eq hV₁ hV₁0 hQpos.le]; exact ⟨(Q : ℝ), ⟨hQpos.le, le_rfl⟩, rfl⟩
          · rcases N6_4.landing_interval hγ₁ hV₁ hV₁0 hQpos hvy' hpos hle with h | ⟨him, -, hp, -⟩
            · exact Or.inl h
            · exact Or.inr ⟨_, by simpa [Side.ray, Side.sign] using hp, Complex.ext rfl (by simp [him])⟩
        · have hre_ray : (extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)).re ∈ Side.right.ray :=
            hε₂_sub (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hu.2])
          rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him0, -⟩
          · exact Or.inl hT
          · exact Or.inr ⟨_, hre_ray, Complex.ext rfl (by simp [him0])⟩
    | left =>
      have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy_ray
      have hξ0' : ξ < 0 := by
        have h1 := QuantumZipper.re_neg_isForwardSol_real hV₁ hQpos.le hvy' (by rw [hV₁0]; exact hy0) (Q : ℝ) ⟨hQpos.le, le_rfl⟩
        rwa [← hξ_eq] at h1
      refine ⟨ξ - ε₂, ε₁, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun u hu => hgood_u u ?_⟩
      rcases lt_or_ge 0 u with hpos | hnp
      · have him_pos : 0 < (extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)).im :=
          hε₁_sub (by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith [hu.2])
        rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him0, -⟩
        · exact Or.inl hT
        · linarith
      · rcases le_or_gt ξ u with hge | hlt
        · rcases hnp.eq_or_lt with rfl | hneg
          · left; rw [Complex.ofReal_zero, hγ₁.loewnerTip_eq hV₁ hV₁0 hQpos.le]; exact ⟨(Q : ℝ), ⟨hQpos.le, le_rfl⟩, rfl⟩
          · rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him, hcl⟩
            · exact Or.inl hT
            · have hn := landing_neg hγ₁ hV₁ hV₁0 hQpos hneg him hcl
              exact Or.inr ⟨_, by simpa [Side.ray, Side.sign] using hn, Complex.ext rfl (by simp [him])⟩
        · have hre_ray : (extendFrom H (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (u : ℂ)).re ∈ Side.left.ray :=
            hε₂_sub (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hu.1])
          rcases N6_4.landing_cases hγ₁ hV₁ hV₁0 hQpos.le u with hT | ⟨him0, -⟩
          · exact Or.inl hT
          · exact Or.inr ⟨_, hre_ray, Complex.ext rfl (by simp [him0])⟩
  obtain ⟨L_end, R_end, hLR, h0_in, hξ_in, hIoo_lim⟩ := hex_Ioo
  -- **4. `TurnRegular ψ μ u` on `Ioo L_end R_end` by Schwarz reflection (`BasicsReflection`)!**
  have hreg : ∀ u ∈ Ioo L_end R_end, N6_4.TurnRegular ψ μ u := fun u hu => by
    let ρ := min (u - L_end) (R_end - u)
    have hρ : 0 < ρ := lt_min (by linarith [hu.1]) (by linarith [hu.2])
    have hUo : IsOpen (ball (u : ℂ) ρ ∩ H) := isOpen_ball.inter QuantumZipper.isOpen_H
    have hreal_in : ∀ z ∈ ball (u : ℂ) ρ, z.re ∈ Ioo L_end R_end := fun z hz => by
      have h1 : |z.re - u| < ρ := (Complex.abs_re_le_norm (z - (u : ℂ))).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
      rw [abs_lt] at h1; constructor <;> linarith [min_le_left (u - L_end) (R_end - u), min_le_right (u - L_end) (R_end - u)]
    have hHeq : EqOn (extendFrom H ψ) ψ (ball (u : ℂ) ρ ∩ H) := fun z hz =>
      extendFrom_eq (subset_closure hz.2)
        ((hψ_diff.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hz.2)).tendsto.mono_left nhdsWithin_le_nhds)
    have hlimE : ∀ z ∈ ball (u : ℂ) ρ, z.im = 0 →
        ∃ v : ℝ, Tendsto ψ (𝓝[H] z) (𝓝 (v : ℂ)) ∧ extendFrom H ψ z = v := fun z hz hz0 => by
      have hze : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hz0])
      obtain ⟨v, hv⟩ := hIoo_lim z.re (hreal_in z hz); rw [hze] at hv
      exact ⟨v, hv, extendFrom_eq (by rw [InteractingSLE.closure_H]; exact hz0.symm.le) hv⟩
    have hc : ContinuousOn (extendFrom H ψ) (Hbar ∩ ball (u : ℂ) ρ) :=
      continuousOn_extendFrom (fun z hz => by rw [InteractingSLE.closure_H]; exact hz.1) fun z hz => by
        rcases (show (0 : ℝ) ≤ z.im from hz.1).lt_or_eq with hpos | h0
        · exact ⟨ψ z, (hψ_diff.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hpos)).tendsto.mono_left nhdsWithin_le_nhds⟩
        · obtain ⟨v, hv, -⟩ := hlimE z hz.2 h0.symm; exact ⟨v, hv⟩
    have hd : DifferentiableOn ℂ (extendFrom H ψ) (H ∩ ball (u : ℂ) ρ) := by
      rw [inter_comm]; exact (hψ_diff.mono inter_subset_right).congr hHeq
    have hreal : ∀ z ∈ ball (u : ℂ) ρ, z.im = 0 → (extendFrom H ψ z).im = 0 := fun z hz hz0 => by
      obtain ⟨v, -, hv⟩ := hlimE z hz hz0; rw [hv]; simp
    obtain ⟨G, hGd, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension hd hc hreal
    have hGψ : EqOn G ψ (ball (u : ℂ) ρ ∩ H) := fun z hz => (hGe ⟨hz.2.le, hz.1⟩).trans (hHeq hz)
    refine ⟨ρ, hρ, G, ⟨hμ_lift.1.mono inter_subset_right, fun z hz => hμ_lift.2 z hz.2⟩, hGd, hGψ,
      fun z hz hz0 => by rw [hGe ⟨hz0.symm.le, hz⟩]; exact hreal z hz hz0,
      (hψ_maps.mono_left inter_subset_right).congr hGψ.symm,
      (hψ_inj.mono inter_subset_right).congr hGψ.symm⟩
  -- **5. Anchor limit `μ → 0` at `ξ`, hence `μ → 0` at `0` by `N6_4.anchored_turn`!**
  have hanc_μ : Tendsto μ (𝓝[H] (ξ : ℂ)) (𝓝 0) := by
    have h1 := N6_4.tendsto_bext hγ₁ hV₁ hV₁0 hQpos.le (by simp [Hbar]); rw [hland_ξ] at h1
    have hH : Tendsto (QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[H] (ξ : ℂ)) (𝓝[H] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ => (hlive_H ζ hζ).1⟩
    have t1 : Tendsto (fun ζ => N37_3.logTerm V₁ (Q : ℝ) ζ) (𝓝[H] (ξ : ℂ)) (𝓝 0) :=
      (InteractingSLE.Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hV₁ hQpos.le hvy').comp hH
    have t2 : Tendsto (fun ζ => q.arg (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ)) (𝓝[H] (ξ : ℂ)) (𝓝 0) :=
      (by have h := hq_of.2.2.2.2.2.2.2.2.2.2; rw [hq_s] at h; exact h y hy_ray).comp hH
    have hfy : f (y : ℂ) = ((f (y : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hf_real y hy_ray])
    have hw' : QuantumZipper.IsForwardSol V₂ (((f (y : ℂ)).re : ℝ) : ℂ) (T_t : ℝ) wy := by rw [← hfy]; exact hwy'
    have hchartH : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[H] (ξ : ℂ)) (𝓝[H] (((f (y : ℂ)).re : ℝ) : ℂ)) := by
      have hc1 : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[H] (ξ : ℂ)) (𝓝 (f (y : ℂ))) :=
        (hf_cont (y : ℂ) (by simp [Hbar])).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ => (hlive_H ζ hζ).1.le⟩)
      rw [hfy] at hc1
      exact tendsto_nhdsWithin_iff.2 ⟨hc1, eventually_nhdsWithin_of_forall fun ζ hζ => (hlive_H ζ hζ).2.1⟩
    have t3 : Tendsto (fun ζ => N37_3.logTerm V₂ (T_t : ℝ) (ψ ζ)) (𝓝[H] (ξ : ℂ)) (𝓝 0) := by
      refine ((InteractingSLE.Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hV₂ hTpos.le hw').comp hchartH).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      change (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) ζ))).im =
        (QuantumZipper.logDerivFwd V₂ (T_t : ℝ) (QuantumZipper.fwdMapInv V₂ (T_t : ℝ) (ψ ζ))).im
      rw [hψ_inv ζ hζ]
    simpa only [neg_zero, add_zero] using (t1.neg.add t2).add t3
  have hμ_0 : Tendsto μ (𝓝[H] (0 : ℂ)) (𝓝 0) := by
    have h := N6_4.anchored_turn hreg hξ_in hanc_μ 0 h0_in
    simpa only [Complex.ofReal_zero] using h
  -- **6. `ψ → 0` at `0` by `Sec6.fresh_tip_fibre`!**
  have hψ_0 : Tendsto ψ (𝓝[H] (0 : ℂ)) (𝓝[H] 0) := by
    obtain ⟨x, hx⟩ := hIoo_lim 0 h0_in
    rw [Complex.ofReal_zero] at hx
    have hchart0 : Tendsto (f ∘ QuantumZipper.fwdMapInv V₁ (Q : ℝ)) (𝓝[H] (0 : ℂ)) (𝓝 (a.η T_t)) := by
      have h1 := N6_4.tendsto_bext hγ₁ hV₁ hV₁0 hQpos.le (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
      rw [htip1_eq] at h1
      have h2 := ((hpf.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hHb)).tendsto.mono_left
        nhdsWithin_le_nhds).comp (tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun ζ hζ => (hlive_H ζ hζ).1⟩)
      rwa [htips] at h2
    have hfib : Tendsto (extendFrom H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) ∘ ψ) (𝓝[H] (0 : ℂ)) (𝓝 (a.η T_t)) :=
      hchart0.congr' (eventually_nhdsWithin_of_forall fun ζ hζ => (hψ_fibre ζ hζ).symm)
    obtain ⟨-, hFc₂, -, -⟩ := hγ₂.fiber_hyps hV₂ hV₂0 hTpos.le
    have hlim2 : Tendsto (extendFrom H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) ∘ ψ) (𝓝[H] (0 : ℂ))
        (𝓝 (extendFrom H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) (x : ℂ))) :=
      ((hFc₂ _ (by simp [Hbar])).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨hx, eventually_nhdsWithin_of_forall fun ζ hζ => (hψ_maps hζ).le⟩)
    haveI : (𝓝[H] (0 : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot 0
    have hval : extendFrom H (QuantumZipper.fwdMapInv V₂ (T_t : ℝ)) (x : ℂ) = γ₂ (T_t : ℝ) := by
      have h2 : γ₂ (T_t : ℝ) = a.η T_t := by rw [hG2 ⟨hTpos.le, le_rfl⟩]; simp
      rw [h2]; exact tendsto_nhds_unique hlim2 hfib
    have hγ2_eq : γ₂ (T_t : ℝ) = a.η T_t := by rw [hG2 ⟨hTpos.le, le_rfl⟩]; simp
    have hfresh2 : γ₂ (T_t : ℝ) ∉ γ₂ '' Ico 0 (T_t : ℝ) := by
      rintro ⟨u, hu, he⟩; rw [hG2 ⟨hu.1, hu.2.le⟩, hγ2_eq] at he
      exact hfresh ⟨u.toNNReal, Real.toNNReal_lt_iff_lt_coe hu.1 |>.2 hu.2, he⟩
    have hx0 : x = 0 := by
      refine InteractingSLE.Sec6.fresh_tip_fibre hγ₂ hV₂ hV₂0 hTpos (hγ2_eq.symm ▸ hHa) hfresh2 ?_
      rw [InteractingSLE.YuanSimpleApprox.trMap_zero_left hV₂0]; exact hval
    rw [hx0, Complex.ofReal_zero] at hx
    exact tendsto_nhdsWithin_iff.2 ⟨hx, eventually_nhdsWithin_of_forall fun ζ hζ => hψ_maps hζ⟩
  -- **7. Connect `ψ` and `μ` to `postPhys` / `postForward` of `(polyBankB v₀ q cs, polyBankA w₀ cs)`!**
  obtain ⟨r, hr, -, -, hcol, -⟩ :=
    N6_4.exists_int_collar hB N6_4.stdCap.inside.isOpen subset_rfl hp₀ hgb hWb hb0 hQ0 hQL htip
  obtain ⟨-, -, hZHb, -⟩ := N4_6PostPhys.zipChart_geom hgb hWb hb0 hQ0 hQL
  obtain ⟨-, -, hZHa, -⟩ := N4_6PostPhys.zipChart_geom hga hWa ha0 hT0 hTL
  have hWrb : Continuous b.toDrive.realDriver := hWb.comp continuous_real_toNNReal
  have hWra : Continuous a.toDrive.realDriver := hWa.comp continuous_real_toNNReal
  have eInv1 : QuantumZipper.fwdMapInv V₁ (Q : ℝ) = QuantumZipper.fwdMapInv b.toDrive.realDriver (Q : ℝ) :=
    InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc hV₁ hWrb hQpos.le fun u hu => hE1 hu
  have eInv2 : QuantumZipper.fwdMapInv V₂ (T_t : ℝ) = QuantumZipper.fwdMapInv a.toDrive.realDriver (T_t : ℝ) :=
    InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc hV₂ hWra hTpos.le fun u hu => hE2 hu
  have eLog1 (w : ℂ) : N37_3.logTerm b.toDrive.realDriver (Q : ℝ) w = N37_3.logTerm V₁ (Q : ℝ) w := by
    unfold N37_3.logTerm; rw [eInv1, InteractingSLE.Ito.logDerivFwd_congr_of_eqOn hE1 hQpos.le le_rfl]
  have eLog2 (w : ℂ) : N37_3.logTerm a.toDrive.realDriver (T_t : ℝ) w = N37_3.logTerm V₂ (T_t : ℝ) w := by
    unfold N37_3.logTerm; rw [eInv2, InteractingSLE.Ito.logDerivFwd_congr_of_eqOn hE2 hTpos.le le_rfl]
  have hev : ∀ᶠ z in 𝓝[H] (0 : ℂ),
      N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z =
        N4_6PostPhys.postPhys N6_4.stdCap (polyBankA w₀ cs) a T_t (ψ z) ∧
      (polyBankA w₀ cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) -
          (polyBankB v₀ q cs).a (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z) +
        (N37_3.logTerm a.toDrive.realDriver T_t
            (N4_6PostForward.postForward (polyBankA w₀ cs) a T_t
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z)) -
          N37_3.logTerm b.toDrive.realDriver Q
            (N4_6PostForward.postForward (polyBankB v₀ q cs) b Q
              (N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z))) = μ z := by
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 hr)) self_mem_nhdsWithin] with z ⟨hz1, hzH⟩
    obtain ⟨-, hpcl, hpe⟩ := hcol z ⟨hz1, hzH.le⟩
    set pp := N4_6PostPhys.postPhys N6_4.stdCap (polyBankB v₀ q cs) b Q z
    have hu : b.unzip Q z = QuantumZipper.fwdMapInv V₁ (Q : ℝ) z := by rw [eInv1]; rfl
    have hB_pp : (polyBankB v₀ q cs).f (pt pp) = pt (QuantumZipper.fwdMapInv V₁ (Q : ℝ) z) := by
      rw [hpe, hZHb z hzH, hu]
    have hpp_A : (polyBankA w₀ cs).f (pt pp) = q.chart ((polyBankB v₀ q cs).f (pt pp)) := by
      have h1 : (polyBankA w₀ cs).f (pt pp) ∈ closure (onSphere q.dom) :=
        closure_mono (by rintro _ ⟨_, ⟨u, hu', rfl⟩, rfl⟩; exact ⟨ratPolyEval cs u, hmaps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hu'), rfl⟩)
          (hA.2.1.image_closure_subset_closure_image (mem_image_of_mem _ hpcl))
      rw [← N6_6Branch.closed_image hq_of] at h1; obtain ⟨ζ, hζcl, hζq⟩ := h1
      change (polyBankA w₀ cs).f (pt pp) = q.chart (InverseOn q.chart (closure half) ((polyBankA w₀ cs).f (pt pp)))
      rw [← hζq, N6_6Branch.inverse_at hq_of hζcl]
    have hA_pp : (polyBankA w₀ cs).f (pt pp) = pt (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) z)) := by
      rw [hpp_A, hB_pp]; exact (hf_pt _ (hlive_H z hzH).1.le).symm
    have hAz : (polyBankA w₀ cs).f (pt pp) = a.zipChart T_t (pt (ψ z)) := by
      rw [hA_pp, hZHa _ (hψ_maps hzH)]; change pt _ = pt (a.unzip T_t (ψ z))
      have : a.unzip T_t (ψ z) = QuantumZipper.fwdMapInv V₂ (T_t : ℝ) (ψ z) := by rw [eInv2]; rfl
      rw [this, hψ_inv z hzH]
    have e1 : N4_6PostPhys.postPhys N6_4.stdCap (polyBankA w₀ cs) a T_t (ψ z) = pp := by
      unfold N4_6PostPhys.postPhys; rw [← hAz, N4_6ClearArc.inverse_left hA hpcl]; rfl
    have hfB : N4_6PostForward.postForward (polyBankB v₀ q cs) b Q pp = z := by
      change QuantumZipper.fwdMap b.toDrive.realDriver Q (value ((polyBankB v₀ q cs).f (pt pp))) = z
      rw [hB_pp]; change QuantumZipper.fwdMap b.toDrive.realDriver Q (QuantumZipper.fwdMapInv V₁ (Q : ℝ) z) = z
      rw [← InteractingSLE.Ito.fwdMap_congr_of_eqOn hE1]
      exact QuantumZipper.RS.fwdMap_fwdMapInv hV₁ hV₁0 hQpos.le hzH
    have hfA : N4_6PostForward.postForward (polyBankA w₀ cs) a T_t pp = ψ z := by
      change QuantumZipper.fwdMap a.toDrive.realDriver T_t (value ((polyBankA w₀ cs).f (pt pp))) = ψ z
      rw [hA_pp]; change QuantumZipper.fwdMap a.toDrive.realDriver T_t (f (QuantumZipper.fwdMapInv V₁ (Q : ℝ) z)) = ψ z
      rw [← InteractingSLE.Ito.fwdMap_congr_of_eqOn hE2]; rfl
    have hloc_B : localCoord (InverseOn q.chart (closure half)) (ratPolyEval cs pp) = QuantumZipper.fwdMapInv V₁ (Q : ℝ) z := by
      change value ((polyBankB v₀ q cs).f (pt pp)) = _; rw [hB_pp]; rfl
    refine ⟨e1.symm, ?_⟩
    rw [hfA, hfB]
    change ratPolyArg cs pp - (ratPolyArg cs pp - q.arg (localCoord (InverseOn q.chart (closure half)) (ratPolyEval cs pp))) +
      (N37_3.logTerm a.toDrive.realDriver T_t (ψ z) - N37_3.logTerm b.toDrive.realDriver Q z) = μ z
    rw [hloc_B, eLog1, eLog2]; dsimp [μ]; ring
  exact ⟨ψ, hψ_0, hev.mono fun _ h => h.1, hμ_0.congr' (hev.mono fun _ h => h.2.symm)⟩

/-- **Deterministic random-chart prefix continuation on a fixed `.right` pocket `q`**:
for ANY fixed pocket `q` (`q.ofChord U`, `q.side = .right`, `q.base = Side.right.physicalRay`),
given `FixedPolySamples` on `(a, h)` (word `w₀`) and `PocketPolySamples` on `(b, q.inPocket k h)` (word `v₀`),
if `b.path` and `a.path` are simple, start at `0`, avoid nonzero marks of `v₀` on `Ioi 0`, and share
some proper initial prefix `(b.path.part 0 t₀).map q.chart = a.path.part 0 s₀` (`t₀, s₀ ∈ Ioo 0 1`),
then EITHER `b.path.map q.chart = a.path` (when both finish at corresponding ends and never stop early
on `Iio 0`), OR there is a maximal agreeing pair `(t*, s*) ∈ Ioo 0 1 × Ioo 0 1` where
`b.path.run t* ∈ Side.left.physicalRay` and `a.path.run s* = q.chart (b.path.run t*)`! -/
theorem pocket_prefix_continue {sd : Side} {k : ℝ} {w₀ v₀ : Word} {U : Curve} {q : Pocket}
    (hw₀ : w₀.ready) (hv₀ : v₀.ready)
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace sd.ray)
    (hq_of : q.ofChord U) (hq_s : q.side = sd) (hq_b : q.base = sd.physicalRay)
    (hmk : ∀ x ∈ sd.ray, x ∉ v₀.marks ↔ q.atReal x ∉ w₀.marks)
    (hcum : ∀ x ∈ sd.ray, v₀.cum sd |x| = w₀.cum sd |q.atReal x|)
    (hcum_gt : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sd.ray, a.path.run s = realPt z → -2 < w₀.cum sd |z|)
    {G_int : N4_6ReceiverSample.ReferenceGraphs}
    {G_real : SideRealCapIndex w₀ sd → N4_6ReceiverSample.ReferenceGraphs}
    {D_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
      N6_4.IntDiskCharts N6_4.stdCap (polyBankA w₀ cs.1) i}
    {R_poly : ∀ cs : GoodPolyIndex w₀ sd, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
      N6_4.IntReceiverCharts N6_4.stdCap (polyBankA w₀ cs.1) w₀ i (D_poly cs i.1)}
    {D_real : ∀ qr : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
      N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA w₀ qr.1.1 qr.1.2) i}
    {R_real : ∀ qr : SideRealCapIndex w₀ sd, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
      N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA w₀ qr.1.1 qr.1.2) w₀ i (D_real qr i.1)}
    {D_polyB : ∀ (cs : GoodPolyIndex w₀ sd), (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap, N6_4.IntDiskCharts N6_4.stdCap (polyBankB v₀ q cs.1) i}
    {R_polyB : ∀ (cs : GoodPolyIndex w₀ sd) (hg : (polyBankB v₀ q cs.1).good N6_4.stdCap (polyBankVal w₀ sd cs.1) sd),
      ∀ i : N6_4.IntChartIndex N6_4.stdCap,
        N6_4.IntReceiverCharts N6_4.stdCap (polyBankB v₀ q cs.1) v₀ i (D_polyB cs hg i.1)}
    {D_realB : ∀ (qr : SideRealCapIndex w₀ sd),
      (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd →
      ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
        N4_6ReceiverCharts.DiskCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) i}
    {R_realB : ∀ (qr : SideRealCapIndex w₀ sd)
      (hg : (bankB_inv v₀ q qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum sd |(qr.1.1 : ℝ) - qr.1.2|) sd),
      ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
        N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (bankB_inv v₀ q qr.1.1 qr.1.2) v₀ i (D_realB qr hg i.1)}
    {a b : Stage} {h : HField}
    (hsa : FixedPolySamples k w₀ sd G_int G_real D_poly R_poly D_real R_real a h)
    (hsb : PocketPolySamples k w₀ v₀ sd q G_int G_real D_polyB R_polyB D_realB R_realB b (q.inPocket k h))
    (ha_s : a.path.Simple) (hb_s : b.path.Simple)
    (ha_tr : a.path.trace ⊆ closure half) (hb_tr : b.path.trace ⊆ closure half)
    (ha_0 : a.path.start = pt 0) (hb_0 : b.path.start = pt 0)
    (hb_mk : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, q.chart (b.path.run t) = a.path.run s →
      ∀ x ∈ v₀.marks, x ∈ sd.ray → b.path.run t ≠ realPt x)
    (hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t₀).map q.chart = a.path.part 0 s₀) :
    (b.path.map q.chart = a.path) ∨
    (∃ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1,
      (b.path.part 0 t).map q.chart = a.path.part 0 s ∧
      b.path.run t ∈ sd.opp.physicalRay ∧ a.path.run s = q.chart (b.path.run t)) ∨
    (∃ s ∈ Ioo (0 : ℝ) 1, b.path.map q.chart = a.path.part 0 s ∧ q.chart b.path.finish = a.path.run s) ∨
    (∃ t ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t).map q.chart = a.path ∧ q.chart (b.path.run t) = a.path.finish) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq_pc : ContinuousOn q.chart (closure half) := hq_of.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq_of.2.2.2.2.1.2
  have hq_0 : q.chart (pt 0) = pt 0 := (free_ends (hq_s ▸ hUopp) hUs hUh hq_of hq_s).1
  have hq_1 : q.chart pole = pole := (free_ends (hq_s ▸ hUopp) hUs hUh hq_of hq_s).2
  have hpf := N4_5J.pocket_facts hq_of
  have hbase_eq : q.chart '' sd.physicalRay = sd.physicalRay := by
    have hb := hq_b; unfold Pocket.base bank at hb; rwa [hq_s] at hb
  obtain ⟨φ, hφm, -, hφs, hφ0, hφ1, hrun_φ, hpart_φ⟩ :=
    N6_4.exists_map_clock hK hb_tr hq_pc hq_pi (N6_4.not_subsingleton_of_simple hb_s)
  obtain ⟨hmap_s, hmap_0, hmap_1⟩ := N6_4.map_simple_ends hK hb_tr hq_pc hq_pi hb_s
  let J := Icc (0 : ℝ) 1
  have hcont_c : ∀ f : Curve, Continuous (fun t : ℝ => f.part 0 t) := fun f => by
    have h1 : Continuous (fun t : ℝ => Curve.ofRaw (CurveMeas.partOf f.rep 0 t)) :=
      CurveBorel.continuous_ofRaw.comp (CurveMeas.continuous_partOf.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    simpa only [← CurveMeas.part_eq_partOf] using h1
  let X := b.path.map q.chart
  let E' : Set (ℝ × ℝ) := {p | p.1 ∈ J ∧ p.2 ∈ J ∧ X.part 0 p.1 = a.path.part 0 p.2}
  have hE'_c : IsCompact E' :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq ((hcont_c X).comp continuous_fst) ((hcont_c a.path).comp continuous_snd))
  obtain ⟨t₀, ht₀, s₀, hs₀, hpre₀⟩ := hstart
  let u₀ : unitInterval := ⟨t₀, Ioo_subset_Icc_self ht₀⟩
  have hu₀_mem : ((φ u₀ : ℝ), s₀) ∈ E' := by
    refine ⟨(φ u₀).2, Ioo_subset_Icc_self hs₀, ?_⟩
    rw [← hpart_φ u₀]; exact hpre₀
  obtain ⟨⟨u_m, s_m⟩, ⟨hu_m, hs_m, hpre_m⟩, hmax⟩ := hE'_c.exists_isMaxOn ⟨_, hu₀_mem⟩ continuous_fst.continuousOn
  obtain ⟨t_m_I, ht_m_eq⟩ := hφs ⟨u_m, hu_m⟩
  set t_m : ℝ := (t_m_I : ℝ)
  have hpre_tm : (b.path.part 0 t_m).map q.chart = a.path.part 0 s_m := by
    rw [hpart_φ t_m_I, ht_m_eq]; exact hpre_m
  have ht_m0 : 0 < t_m := by
    have h1 : (φ u₀ : ℝ) ≤ u_m := hmax hu₀_mem
    have h2 : (0 : ℝ) < φ u₀ := by rw [← hφ0]; exact hφm (show (0 : unitInterval) < u₀ from ht₀.1)
    have h3 : (0 : ℝ) < φ t_m_I := by rw [ht_m_eq]; exact h2.trans_le h1
    by_contra hle; push_neg at hle
    have h0 : t_m_I = 0 := Subtype.ext (le_antisymm hle t_m_I.2.1)
    rw [h0, hφ0] at h3; exact lt_irrefl 0 h3
  have hend_m : q.chart (b.path.run t_m) = a.path.run s_m := by
    have h1 := congrArg Curve.finish hpre_m
    rw [N1_1J.part_finish, N1_1J.part_finish, ← ht_m_eq, hrun_φ t_m_I] at h1
    exact h1
  have hs_m0 : 0 < s_m := by
    by_contra hle; push_neg at hle
    have h0 : s_m = 0 := le_antisymm hle hs_m.1
    rw [h0] at hend_m
    have hbeq : b.path.run t_m = pt 0 := hq_pi (hb_tr ⟨t_m, t_m_I.2, rfl⟩) N6_6.pt_zero_mem_closure_half
      (hend_m.trans (ha_0.trans hq_0.symm))
    exact ht_m0.ne' (hb_s t_m_I.2 unitInterval.zero_mem (hbeq.trans hb_0.symm))
  -- Check boundary cases `t_m = 1` or `s_m = 1`!
  by_cases htm1 : t_m = 1
  · by_cases hsm1 : s_m = 1
    · left
      have h1 : u_m = 1 := by
        have ht1 : t_m_I = 1 := Subtype.ext htm1
        have := congrArg Subtype.val ht_m_eq; rw [ht1, hφ1] at this; exact this.symm
      rw [h1, hsm1, N1_1.part_zero_one, N1_1.part_zero_one] at hpre_m
      exact hpre_m
    · right; right; left
      refine ⟨s_m, ⟨hs_m0, lt_of_le_of_ne hs_m.2 hsm1⟩, ?_, by rwa [← htm1]⟩
      rw [htm1, N1_1.part_zero_one] at hpre_tm; exact hpre_tm
  by_cases hsm1 : s_m = 1
  · right; right; right
    refine ⟨t_m, ⟨ht_m0, lt_of_le_of_ne t_m_I.2.2 htm1⟩, ?_, by rwa [← hsm1]⟩
    rw [hsm1, N1_1.part_zero_one] at hpre_tm; exact hpre_tm
  -- Check if `b.path` already hit `sd.opp.physicalRay` at some earlier time `t' ∈ Ioo 0 t_m`!
  have ht_Ioo : t_m ∈ Ioo (0 : ℝ) 1 := ⟨ht_m0, lt_of_le_of_ne t_m_I.2.2 htm1⟩
  have hs_Ioo : s_m ∈ Ioo (0 : ℝ) 1 := ⟨hs_m0, lt_of_le_of_ne hs_m.2 hsm1⟩
  by_cases hhit_early : ∃ t' ∈ Ioo (0 : ℝ) t_m, b.path.run t' ∈ sd.opp.physicalRay
  · right; left
    obtain ⟨t', ht', ht'L⟩ := hhit_early
    have ht'_Ioo : t' ∈ Ioo (0 : ℝ) 1 := ⟨ht'.1, ht'.2.trans ht_Ioo.2⟩
    let t'I : unitInterval := ⟨t', Ioo_subset_Icc_self ht'_Ioo⟩
    have hφ_lt : (φ t'I : ℝ) < u_m := by rw [← ht_m_eq]; exact hφm (show t'I < t_m_I from ht'.2)
    have hφ_pos : (0 : ℝ) < φ t'I := by rw [← hφ0]; exact hφm (show (0 : unitInterval) < t'I from ht'.1)
    obtain ⟨s', hs'0, hs'lt, hs'_eq⟩ := N6_4.tail_of_prefix hK hb_tr hq_pc hq_pi hb_s ha_s
      ht_Ioo.1 ht_Ioo.2.le hs_Ioo.1 hs_Ioo.2.le ht'.1.le ht'.2 hpre_tm
    -- Wait: `tail_of_prefix` gives `a.path.part s' s_m = (b.path.part t' t_m).map q.chart`!
    -- From `a.path.part s' s_m = (b.path.part t' t_m).map q.chart` and `a.path.part 0 s_m = (b.path.part 0 t_m).map q.chart`,
    -- `a.path.part 0 s' = (b.path.part 0 t').map q.chart` (exact complement of simple curves with same start & split point)!
    have hend_t' : q.chart (b.path.run t') = a.path.run s' := by
      have h1 := congrArg Curve.start hs'_eq
      rw [N1_1J.part_start, (N6_4.map_simple_ends hK ((N6_4.part_trace_sub ht'.1.le ht'.2.le ht_Ioo.2.le).trans hb_tr)
        hq_pc hq_pi (N4_5B.simple_part hb_s ht'.1.le ht'.2 ht_Ioo.2.le)).2.1, N1_1J.part_start] at h1
      exact h1.symm
    have hs'_pos : 0 < s' := by
      by_contra hle; push_neg at hle
      have h0 : s' = 0 := le_antisymm hle hs'0
      rw [h0] at hend_t'
      have hbeq : b.path.run t' = pt 0 := hq_pi (hb_tr ⟨t', Ioo_subset_Icc_self ht'_Ioo, rfl⟩)
        N6_6.pt_zero_mem_closure_half (hend_t'.trans (ha_0.trans hq_0.symm))
      exact ht'.1.ne' (hb_s (Ioo_subset_Icc_self ht'_Ioo) unitInterval.zero_mem (hbeq.trans hb_0.symm))
    have hpre_t' : (b.path.part 0 t').map q.chart = a.path.part 0 s' := by
      have htr_eq_sub : ((b.path.part 0 t').map q.chart).trace = (a.path.part 0 s').trace := by
        have hbt'_K : (b.path.part 0 t').trace ⊆ closure half := (N6_4.part_trace_sub le_rfl ht'.1.le ht'_Ioo.2.le).trans hb_tr
        have hbt_K : (b.path.part 0 t_m).trace ⊆ closure half := (N6_4.part_trace_sub le_rfl ht_Ioo.1.le ht_Ioo.2.le).trans hb_tr
        have htr_all : q.chart '' (b.path.run '' Icc 0 t_m) = a.path.run '' Icc 0 s_m := by
          have := congrArg Curve.trace hpre_tm
          rwa [N4_1.trace_map_compact hK hbt_K hq_pc, N15_1.trace_part b.path le_rfl ht_Ioo.1.le ht_Ioo.2.le,
            N15_1.trace_part a.path le_rfl hs_Ioo.1.le hs_Ioo.2.le] at this
        have htr_tail : q.chart '' (b.path.run '' Icc t' t_m) = a.path.run '' Icc s' s_m := by
          have := congrArg Curve.trace hs'_eq
          rw [N4_1.trace_map_compact hK ((N6_4.part_trace_sub ht'.1.le ht'.2.le ht_Ioo.2.le).trans hb_tr) hq_pc,
            N15_1.trace_part b.path ht'.1.le ht'.2.le ht_Ioo.2.le,
            N15_1.trace_part a.path hs'0 hs'lt.le hs_Ioo.2.le] at this
          exact this.symm
        rw [N4_1.trace_map_compact hK hbt'_K hq_pc, N15_1.trace_part b.path le_rfl ht'.1.le ht'_Ioo.2.le,
          N15_1.trace_part a.path le_rfl hs'_pos.le (hs'lt.trans hs_Ioo.2).le]
        ext y; constructor
        · rintro ⟨_, ⟨τ', hτ', rfl⟩, rfl⟩
          have hm : q.chart (b.path.run τ') ∈ a.path.run '' Icc 0 s_m :=
            htr_all ▸ ⟨_, ⟨τ', ⟨hτ'.1, hτ'.2.trans ht'.2.le⟩, rfl⟩, rfl⟩
          obtain ⟨σ', hσ', hσeq⟩ := hm
          refine ⟨σ', ⟨hσ'.1, ?_⟩, hσeq⟩
          by_contra hgt; push_neg at hgt
          have hmt : a.path.run σ' ∈ q.chart '' (b.path.run '' Icc t' t_m) := htr_tail.symm ▸ ⟨σ', ⟨hgt.le, hσ'.2⟩, rfl⟩
          obtain ⟨_, ⟨τ'', hτ'', rfl⟩, hτeq⟩ := hmt
          have heqτ : τ'' = τ' := hb_s ⟨ht'.1.le.trans hτ''.1, hτ''.2.trans ht_Ioo.2.le⟩
            ⟨hτ'.1, hτ'.2.trans ht'_Ioo.2.le⟩ (hq_pi (hb_tr ⟨τ'', ⟨ht'.1.le.trans hτ''.1, hτ''.2.trans ht_Ioo.2.le⟩, rfl⟩)
              (hb_tr ⟨τ', ⟨hτ'.1, hτ'.2.trans ht'_Ioo.2.le⟩, rfl⟩) (hτeq.trans hσeq.symm))
          have h1 : τ' = t' := le_antisymm hτ'.2 (heqτ ▸ hτ''.1)
          rw [h1, hend_t'] at hσeq
          exact hgt.ne' (ha_s ⟨hσ'.1, hσ'.2.trans hs_Ioo.2.le⟩ ⟨hs'0, (hs'lt.trans hs_Ioo.2).le⟩ hσeq.symm)
        · rintro ⟨σ', hσ', rfl⟩
          have hm : a.path.run σ' ∈ q.chart '' (b.path.run '' Icc 0 t_m) :=
            htr_all.symm ▸ ⟨σ', ⟨hσ'.1, hσ'.2.trans hs'lt.le⟩, rfl⟩
          obtain ⟨_, ⟨τ', hτ', rfl⟩, hτeq⟩ := hm
          refine ⟨b.path.run τ', ⟨τ', ⟨hτ'.1, ?_⟩, rfl⟩, hτeq⟩
          by_contra hgt; push_neg at hgt
          have hmt : q.chart (b.path.run τ') ∈ a.path.run '' Icc s' s_m := htr_tail ▸ ⟨_, ⟨hgt.le, hτ'.2⟩, rfl⟩
          obtain ⟨σ'', hσ'', hσeq⟩ := hmt
          have heqσ : σ'' = σ' := ha_s ⟨hs'0.trans hσ''.1, hσ''.2.trans hs_Ioo.2.le⟩
            ⟨hσ'.1, hσ'.2.trans (hs'lt.trans hs_Ioo.2).le⟩ (hσeq.trans hτeq)
          have h1 : σ' = s' := le_antisymm hσ'.2 (heqσ ▸ hσ''.1)
          rw [h1, ← hend_t'] at hτeq
          exact hgt.ne' (hb_s ⟨hτ'.1, hτ'.2.trans ht_Ioo.2.le⟩ (Ioo_subset_Icc_self ht'_Ioo)
            (hq_pi (hb_tr ⟨τ', ⟨hτ'.1, hτ'.2.trans ht_Ioo.2.le⟩, rfl⟩) (hb_tr ⟨t', Ioo_subset_Icc_self ht'_Ioo, rfl⟩) hτeq))
      have hms := N6_4.map_simple_ends hK ((N6_4.part_trace_sub le_rfl ht'.1.le ht'_Ioo.2.le).trans hb_tr)
        hq_pc hq_pi (N4_5B.simple_part hb_s le_rfl ht'.1 ht'_Ioo.2.le)
      exact N6_4.eq_of_trace hms.1 (N4_5B.simple_part ha_s le_rfl hs'_pos (hs'lt.trans hs_Ioo.2).le)
        htr_eq_sub (by rw [hms.2.1, N1_1J.part_start, N1_1J.part_start]; change q.chart b.path.start = a.path.start; rw [hb_0, ha_0, hq_0])
        (by rw [hms.2.2, N1_1J.part_finish, N1_1J.part_finish]; exact hend_t')
    exact ⟨t', ht'_Ioo, s', ⟨hs'_pos, hs'lt.trans hs_Ioo.2⟩, hpre_t', ht'L, hend_t'.symm⟩
  push_neg at hhit_early
  -- Since `t_m < 1`, `b.path.run t_m = pt z` for some `z ∈ Hbar`!
  have hLb := N4_6PrefixGeom.clock_raw_pos_alive hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1
  have hLa := N4_6PrefixGeom.clock_raw_pos_alive hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1
  obtain ⟨τ, hτL, hτc, hτr⟩ := N4_6LandingDensity.exists_alive_time_of_run hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 ⟨ht_Ioo.1.le, ht_Ioo.2⟩
  obtain ⟨σ, hσL, hσc, hσr⟩ := N4_6LandingDensity.exists_alive_time_of_run hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1 ⟨hs_Ioo.1.le, hs_Ioo.2⟩
  have hbt_Hbar : 0 ≤ (b.η τ).im := N1_1.mem_closure_half (hτr ▸ hb_tr ⟨t_m, t_m_I.2, rfl⟩)
  -- Helper: any extension `(d, e)` past `(t_m, s_m)` contradicts maximality of `u_m = φ t_m_I`!
  have hno_ext : ∀ d e : ℝ, t_m < d → d ≤ 1 → s_m < e → e ≤ 1 → (b.path.part 0 d).map q.chart = a.path.part 0 e → False := by
    intro d e hd hd1 he he1 hde
    let dI : unitInterval := ⟨d, (ht_Ioo.1.trans hd).le, hd1⟩
    have hlt : t_m_I < dI := hd
    have hφlt : u_m < (φ dI : ℝ) := by rw [← ht_m_eq]; exact hφm hlt
    have hmem : ((φ dI : ℝ), e) ∈ E' := ⟨(φ dI).2, ⟨(hs_Ioo.1.trans he).le, he1⟩, by rw [← hpart_φ dI]; exact hde⟩
    exact not_lt.2 (hmax hmem) hφlt
  rcases hbt_Hbar.lt_or_eq with him_pos | him_zero
  · -- **CASE 1: Interior tip `b.η τ ∈ H`!**
    exfalso
    have hz0_dom : localCoord q.chart (b.η τ) ∈ points q.dom := by
      rw [← hpf.2.2.2.1]; exact ⟨b.η τ, him_pos, rfl⟩
    have hq_bt : q.chart (b.path.run t_m) = pt (localCoord q.chart (b.η τ)) := by
      rw [← hτr]
      have hne : q.chart (pt (b.η τ)) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨b.η τ, him_pos, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      exact (N17_2Chart.pt_value hne).symm
    obtain ⟨cs, hP_inj, hP_maps, hP_mono, hP_real, hP_deriv, ⟨p₀, hp₀_hd, hp₀_eq⟩⟩ :=
      exists_ratPoly_bank hUs hUh hUopp hq_of hq_s hq_b (N4_1.marks_finite w₀) hz0_dom
    have hA_g := polyBankA_good hw₀ hP_inj (fun z hz => (N4_5ZR.pocket_sub_offTr hq_of (hP_maps hz)).1) hP_mono hP_real hP_deriv
    have hB_g := polyBankB_good hw₀ hv₀ hq_of hq_s hq_b hq_1 hmk hcum hP_inj hP_maps hP_mono hP_real hP_deriv
    let csI : GoodPolyIndex w₀ sd := ⟨cs, _, hA_g⟩
    have hval_eq : w₀.cum sd |(ratPolyEval cs (-1 : ℂ)).re| = polyBankVal w₀ sd cs := polyBank_val_eq hA_g
    have hB_g' : (polyBankB v₀ q csI.1).good N6_4.stdCap (polyBankVal w₀ sd csI.1) sd := hval_eq ▸ hB_g
    have hA_g' : (polyBankA w₀ csI.1).good N6_4.stdCap (polyBankVal w₀ sd csI.1) sd := hval_eq ▸ hA_g
    have hfield_eq : (polyBankB v₀ q csI.1).read N6_4.stdCap k (q.inPocket k h) =
        (polyBankA w₀ csI.1).read N6_4.stdCap k h :=
      polyBank_read_eq hq_of hP_inj hP_maps hA_g.2.2.2.2.2.2.1.1 k h
    have hp₀_in : p₀ ∈ points N6_4.stdCap.inside := by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hp₀_hd
    have htip_B : pt (b.η τ) = (polyBankB v₀ q csI.1).f (pt p₀) := by
      have hne : q.chart (pt (b.η τ)) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨b.η τ, him_pos, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hq_eq : q.chart (pt (b.η τ)) = pt (ratPolyEval cs p₀) := by rw [hp₀_eq]; exact (N17_2Chart.pt_value hne).symm
      change pt (b.η τ) = InverseOn q.chart (closure half) (pt (ratPolyEval cs p₀))
      rw [← hq_eq, N6_6Branch.inverse_at hq_of (subset_closure ⟨b.η τ, him_pos, rfl⟩)]
    have htip_A : pt (a.η σ) = (polyBankA w₀ csI.1).f (pt p₀) := by
      rw [hσr, ← hend_m, hq_bt, ← hp₀_eq]; rfl
    have hτ0 : 0 < τ := pos_iff_ne_zero.2 fun h0 => by
      have h1 : (b.η τ).im = 0 := by rw [h0, hsb.1.1.1]; simp
      linarith
    have hseg : (b.segment τ).map q.chart = a.segment σ := by
      rw [N4_6PrefixGeom.segment_eq_part_alive hsb.1 hLb τ, N4_6PrefixGeom.segment_eq_part_alive hsa.1 hLa σ, hτc, hσc]
      exact hpre_tm
    -- Choose rational disk window `j` around `p₀` and fresh cut `Q ≤ τ` on `b` (exact `N6_4.int_extend` steps)!
    obtain ⟨r₀, hr₀, hr₀C⟩ := Metric.isOpen_iff.1 N6_4.stdCap.inside.isOpen p₀ hp₀_in
    obtain ⟨rw_q, hrw1, hrw2⟩ := exists_rat_btwn (show r₀ / 4 < r₀ / 2 by linarith)
    obtain ⟨cw₁, cw₂, hcw⟩ := WangWu.exists_ratPt_dist_lt p₀ (show (0 : ℝ) < r₀ / 4 by positivity)
    have hrw0 : (0 : ℚ) < rw_q := by exact_mod_cast (show (0 : ℝ) < rw_q by linarith)
    have hwin : N6_4.ratDisk ((cw₁, cw₂), rw_q) ⊆ points N6_4.stdCap.inside := fun z hz => hr₀C (by
      rw [Metric.mem_ball]; have h1 : dist z (WangWu.ratPt cw₁ cw₂) < rw_q := hz
      linarith [dist_triangle z (WangWu.ratPt cw₁ cw₂) p₀])
    let j : N6_4.IntWindowIndex N6_4.stdCap := ⟨((cw₁, cw₂), rw_q), hrw0, hwin⟩
    have hpj : p₀ ∈ N6_4.ratDisk j.1 := by show dist p₀ _ < _; rw [dist_comm]; linarith
    obtain ⟨cE, rE, hrE, hpE, hEsub, Q, hQτ, hQ0, hQL, hQseg, ⟨p₁, hp₁E, hQtip⟩, hobsB'⟩ :=
      N6_4.exists_int_fresh_cut hB_g' hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.2.1 hτ0 hτL hp₀_in htip_B
        (N6_4.ratDisk_open j.1) hpj
    have hEC : closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ) ⊆ points N6_4.stdCap.inside := fun z hz => (hEsub hz).2
    have hEj : closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ) ⊆ N6_4.ratDisk j.1 := fun z hz => (hEsub hz).1
    have hp₁C : p₁ ∈ points N6_4.stdCap.inside := hEC hp₁E
    have hHb : b.η Q ∈ H := by
      have h1 : (polyBankB v₀ q csI.1).f (pt p₁) ∈ half := hB_g'.2.2.2.1 ⟨p₁, hp₁C, rfl⟩
      rw [← hQtip] at h1; obtain ⟨u, hu, he⟩ := h1; rwa [← OnePoint.coe_injective he]
    have hQtr : (b.segment Q).trace ⊆ (b.segment τ).trace := by
      rw [N4_6PrefixGeom.trace_segment_generated hsb.1, N4_6PrefixGeom.trace_segment_generated hsb.1]
      exact image_mono (image_mono (Icc_subset_Icc_right hQτ))
    have hQne : ¬ (b.segment Q).trace.Subsingleton := fun hs => by
      have h1 : pt (b.η 0) ∈ (b.segment Q).trace := by
        rw [N4_6PrefixGeom.trace_segment_generated hsb.1]; exact ⟨_, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩, rfl⟩
      have h2 : pt (b.η Q) ∈ (b.segment Q).trace := by
        rw [N4_6PrefixGeom.trace_segment_generated hsb.1]; exact ⟨_, ⟨Q, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩
      have h3 := OnePoint.coe_injective (hs h1 h2)
      have h4 : (0 : ℝ) < (b.η Q).im := hHb; rw [← h3, hsb.1.1.1] at h4; simp at h4
    have hne_τ : ¬ (b.segment τ).trace.Subsingleton := fun hs => hQne (hs.anti hQtr)
    have hEcl : (fun z : ℂ => pt z) '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ) ⊆
        closure (onSphere N6_4.stdCap.inside) := by rintro _ ⟨z, hz, rfl⟩; exact subset_closure ⟨z, hEC hz, rfl⟩
    have hFc : IsClosed ((polyBankB v₀ q csI.1).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ))) :=
      (((isCompact_closedBall _ _).image OnePoint.continuous_coe).image_of_continuousOn (hB_g'.2.1.mono hEcl)).isClosed
    have hFK : (polyBankB v₀ q csI.1).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ)) ⊆ closure half := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact subset_closure (hB_g'.2.2.2.1 ⟨z, hEC hz, rfl⟩)
    have hτK : (b.segment τ).trace ⊆ closure half := by
      rw [N4_6PrefixGeom.segment_eq_part_alive hsb.1 hLb τ]
      exact (N6_4.part_trace_sub le_rfl (StrongMarkov.cl_mem b τ).1 (StrongMarkov.cl_mem b τ).2).trans hb_tr
    have hτF : pt (b.η τ) ∈ (polyBankB v₀ q csI.1).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ)) := by
      rw [htip_B]; exact ⟨pt p₀, ⟨p₀, hpE, rfl⟩, rfl⟩
    obtain ⟨T_t, hTσ, hTL, hTseg, hsegQ, hTtip⟩ :=
      N6_4.exists_matched_cut hK hq_pc hq_pi hsb.1 hsb.2.1 hsb.2.2.1 hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.2.1
        hτL hσL hτK hseg hFc hFK hτF hQτ hQseg hQne
    have hq_BA : ∀ z ∈ points N6_4.stdCap.inside, q.chart ((polyBankB v₀ q csI.1).f (pt z)) = (polyBankA w₀ csI.1).f (pt z) := by
      intro z hz
      have hzd : ratPolyEval cs z ∈ points q.dom := hP_maps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz)
      obtain ⟨ζ, hζH, hζeq⟩ := hpf.2.2.2.1.symm ▸ hzd
      have hne : q.chart (pt ζ) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hqζ : q.chart (pt ζ) = pt (ratPolyEval cs z) := by rw [← N17_2Chart.pt_value hne]; exact congrArg pt hζeq
      change q.chart (InverseOn q.chart (closure half) (pt (ratPolyEval cs z))) = pt (ratPolyEval cs z)
      rw [← hqζ, N6_6Branch.inverse_at hq_of (subset_closure ⟨ζ, hζH, rfl⟩)]
    have hBF : q.chart '' ((polyBankB v₀ q csI.1).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ))) =
        (polyBankA w₀ csI.1).f '' (pt '' closedBall (WangWu.ratPt cE.1 cE.2) (rE : ℝ)) := by
      rw [image_image]; refine image_congr fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := hy; exact hq_BA z (hEC hz)
    have hAt : pt (a.η T_t) = (polyBankA w₀ csI.1).f (pt p₁) := hTtip.trans ((congrArg q.chart hQtip).trans (hq_BA p₁ hp₁C))
    have hHa : a.η T_t ∈ H := by
      have h1 : (polyBankA w₀ csI.1).f (pt p₁) ∈ half := hA_g'.2.2.2.1 ⟨p₁, hp₁C, rfl⟩
      rw [← hAt] at h1; obtain ⟨u, hu, he⟩ := h1; rwa [← OnePoint.coe_injective he]
    have hT0 : 0 < T_t := pos_iff_ne_zero.2 fun h0 => by
      have h1 : (a.η T_t).im = 0 := by rw [h0, hsa.1.1.1]; simp
      linarith
    let jS : N6_4.IntStopIndex N6_4.stdCap := ⟨(cE, rE), hrE, hEC⟩
    have hhitB : b.path ∈ (N6_4.intStop N6_4.stdCap (polyBankB v₀ q csI.1) jS).hits :=
      not_disjoint_iff.2 ⟨_, mem_image_of_mem b.path.run (StrongMarkov.cl_mem b Q), by
        rw [N4_6ClockAlive.run_cl_eq hsb.1 hLb, hQtip]; exact ⟨pt p₁, ⟨p₁, hp₁E, rfl⟩, rfl⟩⟩
    obtain ⟨Kb, b', hKb⟩ := (hsb.2.2.2.2.2.2.1 csI hB_g').2.2.2.2.2.2 jS Q hQ0 hQL hhitB hQseg
    have hhitA : a.path ∈ (N6_4.intStop N6_4.stdCap (polyBankA w₀ csI.1) jS).hits :=
      not_disjoint_iff.2 ⟨_, mem_image_of_mem a.path.run (StrongMarkov.cl_mem a T_t), by
        rw [N4_6ClockAlive.run_cl_eq hsa.1 hLa, hAt]; exact ⟨pt p₁, ⟨p₁, hp₁E, rfl⟩, rfl⟩⟩
    obtain ⟨Ja, a', hJa⟩ := (hsa.2.2.2.2.2.2.1 csI).2.2.2.2.2.2 jS T_t hT0 hTL hhitA (by
      show a.segment T_t = a.path.through _; rw [hTseg, hBF])
    -- Build `TwoChart` on `q.chart` with `D = H`, `J = Ioi 0`!
    -- Live positive anchor `y > 0` for `b` at `Q` and `q.atReal y > 0` for `a` at `T_t`:
    have htrT : (a.segment T_t).trace = q.chart '' (b.segment Q).trace := by
      rw [← hsegQ]; exact N6_4.trace_map_of_injOn hK (hQtr.trans hτK) hq_pc hq_pi hQne
    have hpast : ∀ z ∈ N6_4.ratDisk j.1, (polyBankB v₀ q csI.1).f (pt z) ∈ (b.segment Q).trace ↔
        (polyBankA w₀ csI.1).f (pt z) ∈ (a.segment T_t).trace := fun z hz => by
      rw [htrT, ← hq_BA z (hwin hz)]
      exact (hq_pi.mem_image_iff (hQtr.trans hτK) (subset_closure (hB_g'.2.2.2.1 ⟨z, hwin hz, rfl⟩))).symm
    -- Pick `y > 0` strictly above `max (sup_{u ≤ Q} ‖b.η u‖) (q.atReal⁻¹ (sup_{u ≤ T_t} ‖a.η u‖))` so both are live!
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) Q) (N2_5.continuous_eta_of_generated hsb.1).continuousOn
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) T_t) (N2_5.continuous_eta_of_generated hsa.1).continuousOn
    have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 ⟨le_rfl, bot_le⟩)
    have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0 ⟨le_rfl, bot_le⟩)
    have hbase_surj : ∃ y ∈ sd.ray, B₁ + 1 < |y| ∧ B₂ + 1 < |q.atReal y| := by
      have hq_mono_r : StrictMonoOn q.atReal sd.ray := fun y₁ hy₁ y₂ hy₂ hlt => by
        have h1 := N5_3.pocket_atReal_strictMono hq_of; rw [hq_s] at h1; exact h1 hy₁ hy₂ hlt
      cases sd with
      | right =>
        have hm : realPt (max (q.atReal (B₁ + 2)) (B₂ + 2)) ∈ Side.right.physicalRay :=
          ⟨_, lt_of_lt_of_le (by linarith) (le_max_right _ _), rfl⟩
        rw [← hbase_eq] at hm; obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hm
        have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy
        have hat : q.atReal y = max (q.atReal (B₁ + 2)) (B₂ + 2) := by unfold Pocket.atReal; rw [hqy]; simp [realPt, value, pt]
        have hy_ge : B₁ + 2 ≤ y := by
          by_contra hlt; push_neg at hlt
          have h1 := hq_mono_r hy (by show 0 < (1 : ℝ) * (B₁ + 2); linarith) hlt
          linarith [le_max_left (q.atReal (B₁ + 2)) (B₂ + 2)]
        exact ⟨y, hy, by rw [abs_of_pos hy0]; linarith, by
          have hqp : 0 < q.atReal y := by rw [hat]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
          rw [abs_of_pos hqp, hat]; linarith [le_max_right (q.atReal (B₁ + 2)) (B₂ + 2)]⟩
      | left =>
        have hm : realPt (min (q.atReal (-(B₁ + 2))) (-(B₂ + 2))) ∈ Side.left.physicalRay :=
          ⟨_, show 0 < (-1 : ℝ) * _ by linarith [min_le_right (q.atReal (-(B₁ + 2))) (-(B₂ + 2))], rfl⟩
        rw [← hbase_eq] at hm; obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hm
        have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy
        have hat : q.atReal y = min (q.atReal (-(B₁ + 2))) (-(B₂ + 2)) := by unfold Pocket.atReal; rw [hqy]; simp [realPt, value, pt]
        have hy_le : y ≤ -(B₁ + 2) := by
          by_contra hgt; push_neg at hgt
          have h1 := hq_mono_r (by show 0 < (-1 : ℝ) * (-(B₁ + 2)); linarith) hy hgt
          linarith [min_le_left (q.atReal (-(B₁ + 2))) (-(B₂ + 2))]
        exact ⟨y, hy, by rw [abs_of_neg hy0]; linarith, by
          have hqn : q.atReal y < 0 := by rw [hat]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          rw [abs_of_neg hqn, hat]; linarith [min_le_right (q.atReal (-(B₁ + 2))) (-(B₂ + 2))]⟩
    obtain ⟨y, hy_ray, hyB₁, hyB₂⟩ := hbase_surj
    have hya : ∃ u, QuantumZipper.IsForwardSol b.toDrive.realDriver (y : ℂ) Q u := by
      by_contra hna
      cases sd with
      | right =>
        have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy_ray
        obtain ⟨s, hs, r, hyr, he⟩ := N6_4.int_visit_of_not_alive hsb.1 hsb.2.1 hsb.2.2.1 hQL hy0 hna
        have h1 := hB₁ s ⟨bot_le, hs⟩; rw [he, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [abs_of_pos hy0] at hyB₁; linarith [le_abs_self r]
      | left =>
        have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy_ray
        obtain ⟨s, hs, r, hyr, he⟩ := int_visit_of_not_alive_left hsb.1 hsb.2.1 hsb.2.2.1 hQL hy0 hna
        have h1 := hB₁ s ⟨bot_le, hs⟩; rw [he, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [abs_of_neg hy0] at hyB₁; linarith [neg_le_abs r]
    have hq_y_eq : localCoord q.chart (y : ℂ) = (q.atReal y : ℂ) := by
      have hm : q.chart (realPt y) ∈ sd.physicalRay := hbase_eq ▸ ⟨realPt y, ⟨y, hy_ray, rfl⟩, rfl⟩
      obtain ⟨r, -, hr⟩ := hm
      have hat : q.atReal y = r := by unfold Pocket.atReal; rw [← hr]; simp [realPt, value, pt]
      change value (q.chart (realPt y)) = _; rw [← hr, hat]; rfl
    have hqy_ray : q.atReal y ∈ sd.ray := by
      have hm : q.chart (realPt y) ∈ sd.physicalRay := hbase_eq ▸ ⟨realPt y, ⟨y, hy_ray, rfl⟩, rfl⟩
      obtain ⟨r, hr, hreq⟩ := hm
      have hat : q.atReal y = r := by unfold Pocket.atReal; rw [← hreq]; simp [realPt, value, pt]
      rwa [hat]
    have hyb : ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (localCoord q.chart (y : ℂ)) T_t u := by
      rw [hq_y_eq]; by_contra hna
      cases sd with
      | right =>
        have hqp : 0 < q.atReal y := by simpa [Side.ray, Side.sign] using hqy_ray
        obtain ⟨s, hs, r, hyr, he⟩ := N6_4.int_visit_of_not_alive hsa.1 hsa.2.1 hsa.2.2.1 hTL hqp hna
        have h1 := hB₂ s ⟨bot_le, hs⟩; rw [he, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [abs_of_pos hqp] at hyB₂; linarith [le_abs_self r]
      | left =>
        have hqn : q.atReal y < 0 := by simpa [Side.ray, Side.sign] using hqy_ray
        obtain ⟨s, hs, r, hyr, he⟩ := int_visit_of_not_alive_left hsa.1 hsa.2.1 hsa.2.2.1 hTL hqn hna
        have h1 := hB₂ s ⟨bot_le, hs⟩; rw [he, Complex.norm_real, Real.norm_eq_abs] at h1
        rw [abs_of_neg hqn] at hyB₂; linarith [neg_le_abs r]
    -- Apply `pocket_int_bridge` (zero `0 ∈ J` needed!), `N6_4.compare_interior_pieces`, `N6_4.equal_tail_after_contact`,
    -- `N14_1.bankPiece_physical_agreement`, and `N6_4.prefix_join`!
    have hsub_Q : ∀ u ≤ Q, b.η u ∈ H ∪ Complex.ofReal '' ({0} ∪ sd.ray) := fun u hu => by
      have huL : (u : ℝ≥0∞) < b.life := lt_of_le_of_lt (by exact_mod_cast hu) hQL
      have hcl_le : StrongMarkov.cl b u ≤ t_m := hτc ▸ StrongMarkov.cl_mono b (hu.trans hQτ)
      have hru : b.path.run (StrongMarkov.cl b u) = pt (b.η u) := N4_6ClockAlive.run_cl_eq hsb.1 hLb u
      have him_nn : 0 ≤ (b.η u).im := N1_1.mem_closure_half (hru ▸ hb_tr ⟨_, StrongMarkov.cl_mem b u, rfl⟩)
      rcases him_nn.lt_or_eq with hp | h0
      · exact Or.inl hp
      · right; refine ⟨(b.η u).re, ?_, Complex.ext rfl (by simp [h0])⟩
        by_contra hnot
        have hne0 : (b.η u).re ≠ 0 := fun h => hnot (Or.inl h)
        have hopp : (b.η u).re ∈ sd.opp.ray := (N4_5H.ray_cases sd hne0).resolve_left (fun h => hnot (Or.inr h))
        have hlt_tm : StrongMarkov.cl b u < t_m := by
          rcases hcl_le.lt_or_eq with hlt | heq
          · exact hlt
          · have : b.η u = b.η τ := OnePoint.coe_injective (by rw [← hru, heq, hτr])
            rw [this] at h0; linarith
        have hu_pos : 0 < StrongMarkov.cl b u := by
          by_contra hle0; push_neg at hle0
          have hc0 : StrongMarkov.cl b u = 0 := le_antisymm hle0 (StrongMarkov.cl_mem b u).1
          rw [hc0, hb_0] at hru; have h0z := OnePoint.coe_injective hru; rw [← h0z] at hne0; simp at hne0
        exact hhit_early (StrongMarkov.cl b u) ⟨hu_pos, hlt_tm⟩
          (by rw [hru]; exact ⟨(b.η u).re, hopp, Complex.ext rfl (by simp [h0]) |> congrArg pt⟩)
    have hf_ne_pole : ∀ z ∈ Hbar, q.chart (pt z) ≠ pole := fun z hz hp =>
      OnePoint.coe_ne_infty z (hq_pi (N1_1.pt_mem_cl hz) N17_2Chart.pole_mem (hp.trans hq_1.symm))
    have hf_pt : ∀ z ∈ Hbar, pt (localCoord q.chart z) = q.chart (pt z) := fun z hz => N17_2Chart.pt_value (hf_ne_pole z hz)
    have heq_tr_Q : localCoord q.chart '' (b.η '' Iic Q) = a.η '' Iic T_t := by
      have e1 : (fun z : ℂ => pt z) '' (a.η '' Icc 0 T_t) = q.chart '' ((fun z : ℂ => pt z) '' (b.η '' Icc 0 Q)) := by
        have := htrT; rwa [N4_6PrefixGeom.trace_segment_generated hsa.1, N4_6PrefixGeom.trace_segment_generated hsb.1] at this
      ext z; constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hm : q.chart (pt (b.η u)) ∈ (fun z : ℂ => pt z) '' (a.η '' Icc 0 T_t) :=
          e1 ▸ mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ ⟨bot_le, hu⟩))
        have huH : b.η u ∈ Hbar := by
          rcases hsub_Q u hu with h1 | ⟨r, -, hr⟩; · exact h1.le
          · rw [← hr]; simp [Hbar]
        rw [← hf_pt _ huH] at hm; obtain ⟨_, ⟨u', hu', rfl⟩, he⟩ := hm
        exact ⟨u', hu'.2, OnePoint.coe_injective he⟩
      · rintro ⟨u, hu, rfl⟩
        have hm : pt (a.η u) ∈ q.chart '' ((fun z : ℂ => pt z) '' (b.η '' Icc 0 Q)) :=
          e1.symm ▸ mem_image_of_mem _ (mem_image_of_mem _ ⟨bot_le, hu⟩)
        obtain ⟨_, ⟨_, ⟨u', hu', rfl⟩, rfl⟩, he⟩ := hm
        have hu'H : b.η u' ∈ Hbar := by
          rcases hsub_Q u' hu'.2 with h1 | ⟨r, -, hr⟩; · exact h1.le
          · rw [← hr]; simp [Hbar]
        rw [← hf_pt _ hu'H] at he
        exact ⟨b.η u', ⟨u', hu'.2, rfl⟩, OnePoint.coe_injective he⟩
    have htips_QT : localCoord q.chart (b.η Q) = a.η T_t :=
      OnePoint.coe_injective ((hf_pt _ hHb.le).trans hTtip.symm)
    have hfresh_A : a.η T_t ∉ a.η '' Iio T_t := by
      rintro ⟨u, hu, he⟩
      have huL : (u : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hu.le) hTL
      exact absurd (hsa.2.2.2.2.1.1 huL hTL he) (ne_of_lt hu)
    obtain ⟨χ, hχ, hχe, hμ⟩ := pocket_int_bridge hq_of hq_s hq_b hq_0 hq_1 hB_g' hA_g' hP_maps
      hsb.1 hsb.2.1 hsb.2.2.1 hsa.1 hsa.2.1 hsa.2.2.1 hQ0 hT0 hQL hTL hsub_Q heq_tr_Q
      htips_QT hHb hHa hfresh_A hy_ray hya hyb hp₁C hQtip
    obtain ⟨d_o, hd_o, hd_o1, hobsB⟩ := N6_4.exists_int_observation hB_g' hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.2.1
      hQτ hτL (N6_4.ratDisk_open j.1) hwin (fun u hu => by obtain ⟨p', hp', he⟩ := hobsB' u hu; exact ⟨p', hp'.1, he⟩)
    have hobsA' : ∀ u ∈ Icc T_t σ, ∃ p' ∈ N6_4.ratDisk j.1, pt (a.η u) = (polyBankA w₀ csI.1).f (pt p') := fun u hu => by
      obtain ⟨u', hu', he⟩ := N6_4.matched_track hK hq_pc hq_pi hsb.1 hsa.1 hsa.2.2.2.2.1 hQτ hTσ hσL hτK hQne hsegQ hseg hTtip u hu
      obtain ⟨p', hp', he'⟩ := hobsB' u' hu'
      exact ⟨p', hp'.1, he.trans ((congrArg q.chart he').trans (hq_BA p' (hwin hp'.1)))⟩
    obtain ⟨e_o, he_o, he_o1, hobsA⟩ := N6_4.exists_int_observation hA_g' hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.2.1
      hTσ hσL (N6_4.ratDisk_open j.1) hwin hobsA'
    obtain ⟨Ba, hpa⟩ := hsa.2.2.2.2.2.1
    obtain ⟨Bb, hpb⟩ := hsb.2.2.2.2.2.1
    obtain ⟨d', hd', e', he', hrunB, hrunA, hpiece⟩ := N6_4.compare_interior_pieces N6_4.stdCap_valid hB_g' hA_g'
      (D_polyB csI hB_g') (D_poly csI) (R_polyB csI hB_g') (R_poly csI) G_int
      hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.2.1 hpb hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.2.1 hpa
      hfield_eq j (hEj hp₁E) hQ0 hT0 hQL hTL hHb hHa hQtip hAt hpast hχ hχe hμ hKb hJa
      ((StrongMarkov.cl_mono b hQτ).trans_lt hd_o) hd_o1 ((StrongMarkov.cl_mono a hTσ).trans_lt he_o) he_o1 hobsB hobsA
    have hct_B : b.path.run t_m = (polyBankB v₀ q csI.1).f (pt p₀) := by rw [← hτr]; exact htip_B
    have hct_A : a.path.run s_m = (polyBankA w₀ csI.1).f (pt p₀) := by rw [← hσr]; exact htip_A
    have hclQ_le : StrongMarkov.cl b Q ≤ t_m := hτc ▸ StrongMarkov.cl_mono b hQτ
    have hclT_le : StrongMarkov.cl a T_t ≤ s_m := hσc ▸ StrongMarkov.cl_mono a hTσ
    have htm_lt_d' : t_m < d' := (hτc ▸ hd_o).trans_le hd'.1
    have hsm_lt_e' : s_m < e' := (hσc ▸ he_o).trans_le he'.1
    have htail := (N6_4.equal_tail_after_contact hB_g' hA_g' (subset_closure ⟨p₀, hp₀_in, rfl⟩)
      (StrongMarkov.cl_mem b Q).1 hclQ_le htm_lt_d' hd'.2
      (StrongMarkov.cl_mem a T_t).1 hclT_le hsm_lt_e' he'.2
      hrunB hrunA
      (hb_s.mono (fun x hx => ⟨(StrongMarkov.cl_mem b Q).1.trans hx.1, hx.2.le.trans hd'.2⟩))
      (ha_s.mono (fun x hx => ⟨(StrongMarkov.cl_mem a T_t).1.trans hx.1, hx.2.le.trans he'.2⟩))
      hct_B hct_A hpiece).1
    have hq_nb_P : ContinuousOn q.chart ((polyBankB v₀ q csI.1).neighborhood N6_4.stdCap) :=
      hq_pc.mono (by
        rintro _ ⟨p, hp, rfl⟩
        have h1 : (polyBankA w₀ csI.1).f p ∈ q.chart '' closure half := by
          rw [N6_6Branch.closed_image hq_of]
          exact closure_mono (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨ratPolyEval cs z, hP_maps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz), rfl⟩)
            (hA_g'.2.1.image_closure_subset_closure_image (mem_image_of_mem _ hp))
        obtain ⟨ζ, hζ, hζq⟩ := h1
        change InverseOn q.chart (closure half) ((polyBankA w₀ csI.1).f p) ∈ closure half
        rw [← hζq, N6_6Branch.inverse_at hq_of hζ]; exact hζ)
    have hq_eq_P : ∀ p ∈ closure (onSphere N6_4.stdCap.inside),
        q.chart ((polyBankB v₀ q csI.1).f p) = (polyBankA w₀ csI.1).f p := fun p hp => by
      have h1 : (polyBankA w₀ csI.1).f p ∈ q.chart '' closure half := by
        rw [N6_6Branch.closed_image hq_of]
        exact closure_mono (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨ratPolyEval cs z, hP_maps (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz), rfl⟩)
          (hA_g'.2.1.image_closure_subset_closure_image (mem_image_of_mem _ hp))
      obtain ⟨ζ, hζ, hζq⟩ := h1
      change q.chart (InverseOn q.chart (closure half) ((polyBankA w₀ csI.1).f p)) = _
      rw [← hζq, N6_6Branch.inverse_at hq_of hζ]
    have hphys := N14_1.bankPiece_physical_agreement hA_g' hB_g' hq_nb_P hq_eq_P
      hs_Ioo.1.le hsm_lt_e'.le he'.2 ht_Ioo.1.le htm_lt_d'.le hd'.2
      ((image_mono (Icc_subset_Icc_left hclT_le)).trans hrunA)
      ((image_mono (Icc_subset_Icc_left hclQ_le)).trans hrunB) htail.symm
    exact hno_ext d' e' htm_lt_d' hd'.2 hsm_lt_e' he'.2
      (N6_4.prefix_join hK hb_tr hq_pc hq_pi hb_s ha_s ht_Ioo.1 htm_lt_d' hd'.2 hs_Ioo.1 hsm_lt_e' he'.2 hpre_tm hphys.symm)
  · -- **CASE 2: Real tip `b.η τ = (x : ℝ)`!**
    by_cases hzero : (b.η τ).re = 0
    · -- `b.η τ = 0`: impossible since `t_m > 0` and `b.path` is simple with `b.path.run 0 = pt 0`!
      have h0 : b.path.run t_m = b.path.run 0 := by
        rw [← hτr, hb_0]; congr 1; exact Complex.ext (by simp [hzero]) (by simp [him_zero])
      exact absurd (hb_s t_m_I.2 unitInterval.zero_mem h0) ht_Ioo.1.ne'
    rcases N4_5H.ray_cases sd hzero with hsd | hopp
    · -- `b.η τ = (y₀ : ℝ)` with `y₀ ∈ sd.ray` (`y₀ ∉ v₀.marks`!): extend via `agreesPast_of_samples`!
      exfalso
      set y₀ : ℝ := (b.η τ).re
      have hrun_y : b.path.run t_m = realPt y₀ := by
        rw [← hτr]; congr 1; exact Complex.ext rfl (by simp [him_zero])
      have hy_nm : y₀ ∉ v₀.marks := fun hm => hb_mk t_m ht_Ioo s_m hs_Ioo hend_m y₀ hm hsd hrun_y
      have hz_nm : q.atReal y₀ ∉ w₀.marks := (hmk y₀ hsd).1 hy_nm
      have hz_ray : q.atReal y₀ ∈ sd.ray := by
        have hm : q.chart (realPt y₀) ∈ sd.physicalRay :=
          hbase_eq ▸ ⟨realPt y₀, ⟨y₀, hsd, rfl⟩, rfl⟩
        obtain ⟨r, hr, hreq⟩ := hm
        have : q.atReal y₀ = r := by unfold Pocket.atReal; rw [← hreq]; simp [realPt, value, pt]
        rwa [this]
      -- Pick rational `(x, ρ)` around `z₀ := q.atReal y₀` with `Icc (x - ρ) (x + ρ) ⊆ sd.ray \ w₀.marks`
      -- and `N6_4.aff x ρ '' halfDisk 1 ⊆ points q.dom`!
      have hopen_r : IsOpen (sd.ray ∩ w₀.marksᶜ) :=
        (N6_4.isOpen_ray sd).inter (N6_4.isClosed_marks w₀).isOpen_compl
      obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := Metric.isOpen_iff.1 hopen_r (q.atReal y₀) ⟨hz_ray, hz_nm⟩
      have hU_cl : IsClosed U.finiteTrace := (N9_8.isClosed_trace U).preimage OnePoint.continuous_coe
      have hz_off : ((q.atReal y₀ : ℝ) : ℂ) ∉ U.finiteTrace := fun hm =>
        Set.disjoint_left.1 hUopp hm hz_ray
      obtain ⟨δ₂, hδ₂, hδ₂_b⟩ := Metric.isOpen_iff.1 hU_cl.isOpen_compl ((q.atReal y₀ : ℝ) : ℂ) hz_off
      set δ := min δ₁ δ₂
      have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
      obtain ⟨x_q, hx1, hx2⟩ := exists_rat_btwn (show q.atReal y₀ - δ / 4 < q.atReal y₀ + δ / 4 by linarith)
      obtain ⟨ρ_q, hρ1, hρ2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
      have hρ_pos : (0 : ℝ) < ρ_q := by linarith
      have hseg_r : Icc ((x_q : ℝ) - ρ_q) ((x_q : ℝ) + ρ_q) ⊆ sd.ray ∩ w₀.marksᶜ := fun u hu =>
        hδ₁_b (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_left δ₁ δ₂])
      have hqy_eq : q.chart (realPt y₀) = realPt (q.atReal y₀) := by
        have hm : q.chart (realPt y₀) ∈ sd.physicalRay := hbase_eq ▸ ⟨realPt y₀, ⟨y₀, hsd, rfl⟩, rfl⟩
        obtain ⟨r, -, hreq⟩ := hm
        have : q.atReal y₀ = r := by unfold Pocket.atReal; rw [← hreq]; simp [realPt, value, pt]
        rw [this, hreq]
      have hcum_qr : -2 < w₀.cum sd |(x_q : ℝ) - ρ_q| := by
        have hc1 : w₀.cum sd |q.atReal y₀| = w₀.cum sd |(x_q : ℝ) - ρ_q| :=
          N6_4.cum_const_of_noMarks hw₀.1 (fun u hu => (hseg_r hu).1)
            (disjoint_left.2 fun u hu hm => (hseg_r hu).2 hm) ⟨by linarith, by linarith⟩
        rw [← hc1]
        exact hcum_gt s_m hs_Ioo (q.atReal y₀) hz_ray (by rw [← hend_m, hrun_y, hqy_eq])
      let qr : SideRealCapIndex w₀ sd := ⟨(x_q, ρ_q), hρ_pos, fun u hu => (hseg_r hu).1,
        disjoint_left.2 fun u hu hm => (hseg_r hu).2 hm, hcum_qr⟩
      have haff_dom : ∀ z ∈ halfDisk 1, N6_4.aff (x_q : ℝ) (ρ_q : ℝ) z ∈ points q.dom := by
        -- `ball (q.atReal y₀) δ₂ ∩ H` is connected, contained in `H \ U.finiteTrace`, and meets `points q.dom`!
        have hball_sub : ball ((q.atReal y₀ : ℝ) : ℂ) δ₂ ∩ H ⊆ H \ U.finiteTrace := fun w ⟨hw1, hw2⟩ => ⟨hw2, hδ₂_b hw1⟩
        have hmeet : (ball ((q.atReal y₀ : ℝ) : ℂ) δ₂ ∩ H ∩ points q.dom).Nonempty := by
          have hc0 : ContinuousWithinAt (fun z : ℂ => q.chart (pt z)) H (y₀ : ℂ) :=
            (hq_pc.mono subset_closure).comp OnePoint.continuous_coe.continuousWithinAt (fun z hz => ⟨z, hz, rfl⟩)
          have hqy : q.chart (realPt y₀) = realPt (q.atReal y₀) := by
            have hm : q.chart (realPt y₀) ∈ sd.physicalRay :=
              hbase_eq ▸ ⟨realPt y₀, ⟨y₀, hsd, rfl⟩, rfl⟩
            obtain ⟨r, -, hr⟩ := hm; have : q.atReal y₀ = r := by unfold Pocket.atReal; rw [← hr]; simp [realPt, value, pt]
            rw [this, hr]
          have hO : IsOpen (pt '' ball ((q.atReal y₀ : ℝ) : ℂ) δ₂) :=
            OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
          have hmem_O : q.chart (pt (y₀ : ℂ)) ∈ pt '' ball ((q.atReal y₀ : ℝ) : ℂ) δ₂ :=
            ⟨_, mem_ball_self hδ₂, by rw [← hqy]; rfl⟩
          obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1 (hc0 (hO.mem_nhds hmem_O))
          set w₁ : ℂ := (y₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I
          have hw₁H : w₁ ∈ H := by simp [w₁, H, hε]
          have hw₁d : dist w₁ (y₀ : ℂ) < ε := by
            rw [dist_eq_norm, show w₁ - (y₀ : ℂ) = ((ε / 2 : ℝ) : ℂ) * Complex.I by dsimp [w₁]; ring,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε), Complex.norm_I, mul_one]; linarith
          obtain ⟨u, hu, huq⟩ := hεb ⟨hw₁d, hw₁H⟩
          have hu_dom : u ∈ points q.dom := by
            have h1 : q.chart (pt w₁) ∈ onSphere q.dom := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 ⟨w₁, hw₁H, rfl⟩
            rw [← huq] at h1; obtain ⟨v', hv', hv'e⟩ := h1; rwa [← OnePoint.coe_injective hv'e]
          exact ⟨u, ⟨hu, (N4_5ZR.pocket_sub_offTr hq_of hu_dom).1⟩, hu_dom⟩
        obtain ⟨w, hw1, hw2⟩ := hmeet
        have hcomp_eq : connectedComponentIn (H \ U.finiteTrace) w = points q.dom := by
          have hcomp := hq_of.2.2.2.1
          have hsub_c : onSphere q.dom = connectedComponentIn (half \ U.trace) (pt w) :=
            (hcomp.2.connectedComponentIn_eq ⟨w, hw2, rfl⟩).symm
          ext u; constructor
          · intro hu
            have him : pt '' connectedComponentIn (H \ U.finiteTrace) w ⊆ connectedComponentIn (half \ U.trace) (pt w) :=
              (isConnected_connectedComponentIn_iff.2 (N4_5ZR.pocket_sub_offTr hq_of hw2)).image pt
                OnePoint.continuous_coe.continuousOn |>.subset_connectedComponentIn
                ⟨w, mem_connectedComponentIn (N4_5ZR.pocket_sub_offTr hq_of hw2), rfl⟩
                (by rintro _ ⟨v', hv', rfl⟩; have := connectedComponentIn_subset _ _ hv'; exact ⟨⟨v', this.1, rfl⟩, this.2⟩)
            have hu' := him ⟨u, hu, rfl⟩; rw [← hsub_c] at hu'
            obtain ⟨v', hv', hvu⟩ := hu'; rwa [← OnePoint.coe_injective hvu]
          · intro hu
            have hdom_conn : IsConnected (points q.dom) := by
              rw [← hpf.2.2.2.1]
              exact ⟨⟨_, ⟨Complex.I, by simp [H], rfl⟩⟩, InteractingSLE.convex_H.isPreconnected.image _ hpf.1.continuousOn⟩
            exact hdom_conn.subset_connectedComponentIn hw2 (fun v' hv' => N4_5ZR.pocket_sub_offTr hq_of hv') hu
        intro z hz
        have hdist : dist (N6_4.aff (x_q : ℝ) (ρ_q : ℝ) z) ((q.atReal y₀ : ℝ) : ℂ) < δ₂ := by
          rw [dist_eq_norm, N6_4.aff, show ((ρ_q : ℝ) : ℂ) * z + ((x_q : ℝ) : ℂ) - ((q.atReal y₀ : ℝ) : ℂ) =
            ((ρ_q : ℝ) : ℂ) * z + (((x_q : ℝ) - q.atReal y₀ : ℝ) : ℂ) by push_cast; ring]
          calc ‖((ρ_q : ℝ) : ℂ) * z + (((x_q : ℝ) - q.atReal y₀ : ℝ) : ℂ)‖
              ≤ ‖((ρ_q : ℝ) : ℂ) * z‖ + ‖(((x_q : ℝ) - q.atReal y₀ : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = (ρ_q : ℝ) * ‖z‖ + |(x_q : ℝ) - q.atReal y₀| := by
                rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ_pos]
            _ < (ρ_q : ℝ) * 1 + δ / 4 := by
                have h1 : (ρ_q : ℝ) * ‖z‖ < (ρ_q : ℝ) * 1 := mul_lt_mul_of_pos_left hz.2 hρ_pos
                have h2 : |(x_q : ℝ) - q.atReal y₀| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
                linarith
            _ < δ₂ := by linarith [min_le_right δ₁ δ₂]
        have him : 0 < (N6_4.aff (x_q : ℝ) (ρ_q : ℝ) z).im := by
          simp only [N6_4.aff, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
          exact mul_pos hρ_pos hz.1
        rw [← hcomp_eq]
        exact ⟨⟨w, hw1⟩, ((convex_ball _ _).inter InteractingSLE.convex_H).isPreconnected⟩.subset_connectedComponentIn
          hw1 hball_sub ⟨hdist, him⟩
      obtain ⟨hB_r, hB_ang, hB_read⟩ := bankB_inv_good_and_read hw₀ hv₀ hq_of hq_s hq_b hq_1 hmk hcum
        hρ_pos qr.2.2.1 qr.2.2.2.1 haff_dom
      have hA_r := N6_4.bankA_good hw₀ hρ_pos qr.2.2.1 qr.2.2.2.1
      have hagree := N4_6BoundaryContinuation.agreesPast_of_samples N6_4.stdCap_valid qr.2.2.2.2 hA_r hB_r
        (fun t ht => ⟨0, tendsto_const_nhds, hB_ang t ht⟩)
        (D_real qr) (D_realB qr hB_r) (R_real qr) (R_realB qr hB_r) (G_real qr)
        (hsa.2.2.2.2.2.2.2 qr) (hsb.2.2.2.2.2.2.2 qr hB_r) (hB_read k h).symm
      -- Apply `N14_1.physical_extension_of_bank_agreement` + `N6_4.prefix_join` (exact `N6_4.real_tip_next` lines)!
      have hzy : |q.atReal y₀ - (x_q : ℝ)| < (ρ_q : ℝ) := by rw [abs_lt]; constructor <;> linarith
      have ha_run : a.path.run s_m = realPt (q.atReal y₀) := by
        rw [← hend_m, hrun_y]
        have hm : q.chart (realPt y₀) ∈ sd.physicalRay :=
          hbase_eq ▸ ⟨realPt y₀, ⟨y₀, hsd, rfl⟩, rfl⟩
        obtain ⟨r, -, hr⟩ := hm; have : q.atReal y₀ = r := by unfold Pocket.atReal; rw [← hr]; simp [realPt, value, pt]
        rw [this, hr]
      obtain ⟨r_st, hr0, hrs, hAn⟩ := N6_4.exists_clear_start (v := w₀) ha_tr hρ_pos hzy hs_Ioo.1 hs_Ioo.2.le ha_run
      -- Match incoming piece on `b`:
      have hpre_inv : (a.path.part 0 s_m).map (InverseOn q.chart (closure half)) = b.path.part 0 t_m := by
        have hbt_sub : (b.path.part 0 t_m).trace ⊆ closure half := (N6_4.part_trace_sub le_rfl ht_Ioo.1.le ht_Ioo.2.le).trans hb_tr
        have hK1 : IsCompact (q.chart '' closure half) := hK.image_of_continuousOn hq_pc
        have hinv_c : ContinuousOn (InverseOn q.chart (closure half)) (q.chart '' closure half) :=
          N14_1.continuousOn_inverseOn hK hq_pc hq_pi
        rw [← hpre_tm, N17_2Chart.map_map hK hK1 hbt_sub hq_pc (mapsTo_image _ _) hinv_c]
        exact (N17_2Chart.map_congr hbt_sub (fun z hz => N6_6Branch.inverse_at hq_of hz)).trans (N1_1.map_id _)
      have hK1 : IsCompact (q.chart '' closure half) := hK.image_of_continuousOn hq_pc
      have hinv_c : ContinuousOn (InverseOn q.chart (closure half)) (q.chart '' closure half) :=
        N14_1.continuousOn_inverseOn hK hq_pc hq_pi
      have hinv_i : InjOn (InverseOn q.chart (closure half)) (q.chart '' closure half) := by
        rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
        rw [N6_6Branch.inverse_at hq_of hz₁, N6_6Branch.inverse_at hq_of hz₂] at heq; rw [heq]
      have hat_sub : (a.path.part 0 s_m).trace ⊆ q.chart '' closure half := by
        rw [← hpre_tm, N4_1.trace_map_compact hK ((N6_4.part_trace_sub le_rfl ht_Ioo.1.le ht_Ioo.2.le).trans hb_tr) hq_pc]
        exact image_mono ((N6_4.part_trace_sub le_rfl ht_Ioo.1.le ht_Ioo.2.le).trans hb_tr)
      -- Use `tail_of_prefix` on `(b.path, a.path)` in reverse via `N14_1`:
      obtain ⟨u_st, hu0, hut, hBu_eq⟩ :=
        N6_4.tail_of_prefix hK1 hat_sub hinv_c hinv_i (N4_5B.simple_part ha_s le_rfl hs_Ioo.1 hs_Ioo.2.le)
          (N4_5B.simple_part hb_s le_rfl ht_Ioo.1 ht_Ioo.2.le)
          -- Directly use `tail_of_prefix` on `hpre_tm` by taking `u_st` from `exists_clear_start` on `b`?
          -- Even cleaner: `φ` gives `u_st` directly from `r_st`!
          hs_Ioo.1 hs_Ioo.2.le ht_Ioo.1 ht_Ioo.2.le hr0 hrs hpre_inv
      -- Cleanly extract `u_st` from `φ` so `a.path.part r_st s_m = (b.path.part u_st t_m).map q.chart`!
      set yc := (q.atReal y₀ - (x_q : ℝ)) / (ρ_q : ℝ)
      have hycI : yc ∈ Ioo N6_4.stdCap.l N6_4.stdCap.r := by
        change -1 < yc ∧ yc < 1; rw [lt_div_iff₀ hρ_pos, div_lt_iff₀ hρ_pos]; constructor <;> linarith [abs_lt.1 hzy]
      have hAy : (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f (realPt yc) = realPt (q.atReal y₀) := by
        change pt (N6_4.aff (x_q : ℝ) (ρ_q : ℝ) (yc : ℂ)) = pt ((q.atReal y₀ : ℝ) : ℂ)
        rw [N6_4.aff_real]; congr 2; dsimp [yc]; field_simp [hρ_pos.ne']; ring
      have hBy : (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).f (realPt yc) = realPt y₀ := by
        change InverseOn q.chart (closure half) ((N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f (realPt yc)) = realPt y₀
        rw [hAy, ← ha_run, ← hend_m, hrun_y, N6_6Branch.inverse_at hq_of (N9_8.realPt_mem_closure_half y₀)]
      have hBn : b.path.run '' Icc u_st t_m ⊆ (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).neighborhood N6_4.stdCap := by
        -- `b.path.part u_st t_m = (a.path.part r_st s_m).map (InverseOn q.chart (closure half))`!
        have htr_sub : (a.path.part r_st s_m).trace ⊆ q.chart '' closure half :=
          (N6_4.part_trace_sub hr0 hrs.le hs_Ioo.2.le).trans (by
            have h1 := N15_1.trace_part a.path hr0 hrs.le hs_Ioo.2.le
            have h2 := N15_1.trace_part a.path le_rfl hs_Ioo.1.le hs_Ioo.2.le
            intro z hz; exact hat_sub (h2.symm ▸ by
              rw [h1] at hz; obtain ⟨τ', hτ', rfl⟩ := hz; exact ⟨τ', ⟨hr0.trans hτ'.1, hτ'.2⟩, rfl⟩))
        rw [← N15_1.trace_part b.path hu0 hut.le ht_Ioo.2.le, hBu_eq,
          N4_1.trace_map_compact hK1 htr_sub hinv_c, N15_1.trace_part a.path hr0 hrs.le hs_Ioo.2.le]
        exact (image_mono hAn).trans (by
          rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩)
      have hcA : (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).clear N6_4.stdCap a.path r_st s_m yc :=
        ⟨hr0, hrs, hs_Ioo.2, by rw [hAy, ha_run], hAn, by
          rintro ⟨σ', hσ', he⟩
          have := ha_s ⟨hσ'.1, hσ'.2.trans (hrs.le.trans hs_Ioo.2.le)⟩ hs_m (he.trans (hAy.trans ha_run.symm))
          linarith [hσ'.2], N4_5B.simple_part ha_s hr0 hrs hs_Ioo.2.le⟩
      have hcB : (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).clear N6_4.stdCap b.path u_st t_m yc :=
        ⟨hu0, hut, ht_Ioo.2, by rw [hBy, hrun_y], hBn, by
          rintro ⟨σ', hσ', he⟩
          have := hb_s ⟨hσ'.1, hσ'.2.trans (hut.le.trans ht_Ioo.2.le)⟩ t_m_I.2 (he.trans (hBy.trans hrun_y.symm))
          linarith [hσ'.2], N4_5B.simple_part hb_s hu0 hut ht_Ioo.2.le⟩
      have hpiece : (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).piece N6_4.stdCap a.path r_st s_m =
          (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).piece N6_4.stdCap b.path u_st t_m := by
        unfold BankView.piece
        have hNc : IsCompact ((N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).neighborhood N6_4.stdCap) :=
          isClosed_closure.isCompact.image_of_continuousOn hA_r.2.1
        have hPN : (a.path.part r_st s_m).trace ⊆ (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).neighborhood N6_4.stdCap := by
          rw [N15_1.trace_part a.path hr0 hrs.le hs_Ioo.2.le]; exact hAn
        have hsub_K1 : (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).neighborhood N6_4.stdCap ⊆ q.chart '' closure half := by
          rw [N6_6Branch.closed_image hq_of]; rintro _ ⟨p, hp, rfl⟩
          exact closure_mono (by
            rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨N6_4.aff (x_q : ℝ) (ρ_q : ℝ) z, haff_dom z (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz), rfl⟩)
            (hA_r.2.1.image_closure_subset_closure_image (mem_image_of_mem _ hp))
        rw [hBu_eq, N17_2Chart.map_map hNc (hNc.image_of_continuousOn (hinv_c.mono hsub_K1)) hPN (hinv_c.mono hsub_K1)
          (mapsTo_image _ _) (by
            have him : InverseOn q.chart (closure half) '' (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).neighborhood N6_4.stdCap =
                (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).f '' closure (onSphere N6_4.stdCap.inside) := by
              rw [BankView.neighborhood, image_image]; rfl
            rw [him]; exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hB_r.2.1 hB_r.2.2.1)]
        refine (N17_2Chart.map_congr hPN ?_).symm
        rintro _ ⟨p, hp, rfl⟩
        change InverseOn (bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).f (closure (onSphere N6_4.stdCap.inside))
            ((bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).f p) =
          InverseOn (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f (closure (onSphere N6_4.stdCap.inside))
            ((N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f p)
        rw [N6_4.inverseOn_self hp hB_r.2.2.1, N6_4.inverseOn_self hp hA_r.2.2.1]
      have hq_nb : ContinuousOn q.chart ((bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).neighborhood N6_4.stdCap) :=
        hq_pc.mono (by
          rintro _ ⟨p, hp, rfl⟩
          have h1 : (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f p ∈ q.chart '' closure half := by
            rw [N6_6Branch.closed_image hq_of]
            exact closure_mono (by
              rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨N6_4.aff (x_q : ℝ) (ρ_q : ℝ) z, haff_dom z (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz), rfl⟩)
              (hA_r.2.1.image_closure_subset_closure_image (mem_image_of_mem _ hp))
          obtain ⟨ζ, hζ, hζq⟩ := h1
          change InverseOn q.chart (closure half) ((N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f p) ∈ closure half
          rw [← hζq, N6_6Branch.inverse_at hq_of hζ]; exact hζ)
      have hq_eq_on : ∀ p ∈ closure (onSphere N6_4.stdCap.inside),
          q.chart ((bankB_inv v₀ q (x_q : ℝ) (ρ_q : ℝ)).f p) = (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f p := fun p hp => by
        have h1 : (N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f p ∈ q.chart '' closure half := by
          rw [N6_6Branch.closed_image hq_of]
          exact closure_mono (by
            rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨N6_4.aff (x_q : ℝ) (ρ_q : ℝ) z, haff_dom z (by simpa [N6_4.stdCap, N6_3Nest.semiCap] using hz), rfl⟩)
            (hA_r.2.1.image_closure_subset_closure_image (mem_image_of_mem _ hp))
        obtain ⟨ζ, hζ, hζq⟩ := h1
        change q.chart (InverseOn q.chart (closure half) ((N6_4.bankA w₀ (x_q : ℝ) (ρ_q : ℝ)).f p)) = _
        rw [← hζq, N6_6Branch.inverse_at hq_of hζ]
      obtain ⟨e, d, hs_e, he1, ht_d, hd1, hphys⟩ :=
        N14_1.physical_extension_of_bank_agreement hA_r hB_r hq_nb hq_eq_on hagree hycI hcA hcB hpiece
      exact hno_ext d e ht_d hd1 hs_e he1
        (N6_4.prefix_join hK hb_tr hq_pc hq_pi hb_s ha_s ht_Ioo.1 ht_d hd1 hs_Ioo.1 hs_e he1 hpre_tm hphys.symm)
    · -- `b.path.run t_m ∈ sd.opp.physicalRay`: 2nd disjunct!
      right; left
      refine ⟨t_m, ht_Ioo, s_m, hs_Ioo, hpre_tm, ?_, hend_m.symm⟩
      rw [← hτr]
      refine ⟨(b.η τ).re, hopp, ?_⟩
      congr 1; exact Complex.ext rfl (by simp [him_zero])

/-! ### 4. Universal `n4_1` launch graph, radial extension `q_{γ₀}`, and opening prefix agreement -/

/-- **Universal `n4_1` launch graph**: applying `IGBlueprint.n4_1` ONCE to `(idLaunch w_ref, idLaunch w_ref)`
on `N = semiNest η` yields ONE Borel function `G₀ : Fld N.middle.inside → Curve` (completely independent
of the target launch `B`!) that reads `B.segment N z.1` from `B.localField N k z.2` `paired k B.word`-a.s.
for EVERY valid launch `B` matching `idLaunch w_ref` on `N`! -/
theorem universal_launch_graph {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {w_ref : Word} (hw : w_ref.ready) :
    let N := N6_3Nest.semiNest η
    ∃ G₀ : Fld N.middle.inside → Curve, Measurable G₀ ∧
      ∀ (B : Launch), B.valid N → (N37_3.idLaunch w_ref).matchesOn N k B →
        ∀ᵐ z ∂paired k B.word, G₀ (B.localField N k z.2) = B.segment N z.1 := by
  intro N
  have hN : N.valid := N6_3Nest.semiNest_valid hη
  have hA : (N37_3.idLaunch w_ref).valid N := by
    refine ⟨hw, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
      fun ⟨y, hy, hp⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
      ⟨continuousOn_const, fun z hz => by
        have hd : deriv (localCoord id) z = 1 := by
          rw [EqOn.deriv (fun _ _ => rfl) N.outer.inside.isOpen hz, deriv_id'']
        rw [hd]; exact ⟨one_ne_zero, by simp [cis]⟩⟩,
      fun a _ b _ h => by simpa [Launch.wall, N37_3.idLaunch, realPt, value, pt] using h,
      fun x _ => by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]⟩
  have hAA : (N37_3.idLaunch w_ref).matchesOn N k (N37_3.idLaunch w_ref) :=
    fun x _ => ⟨Iff.rfl, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun _ => rfl⟩
  obtain ⟨-, G₀, hG₀m, hG₀A, -⟩ := (IGBlueprint.n4_1 k hk).1 N _ _ hN hA hA hAA
  refine ⟨G₀, hG₀m, fun B hB hAB => ?_⟩
  obtain ⟨hEq, -⟩ := (IGBlueprint.n4_1 k hk).1 N _ B hN hA hB hAB
  have hmeas_eq : MeasurableSet {p : Curve × Fld N.middle.inside | G₀ p.2 = p.1} :=
    measurableSet_eq_fun (hG₀m.comp measurable_snd) measurable_fst
  have hmap_Am : Measurable fun z : Curve × HField =>
      ((N37_3.idLaunch w_ref).segment N z.1, (N37_3.idLaunch w_ref).localField N k z.2) :=
    (N42_1StageCurve.measurable_segment hN hA).comp measurable_fst |>.prodMk
      ((N4_1.measurable_localField hN hA k).comp measurable_snd)
  have hnull_A : (N37_3.idLaunch w_ref).experiment N k {p | G₀ p.2 ≠ p.1} = 0 := by
    rw [Launch.experiment, Measure.map_apply hmap_Am hmeas_eq.compl]
    exact ae_iff.1 hG₀A.1
  have hnull_B : B.experiment N k {p | G₀ p.2 ≠ p.1} = 0 := hEq.2 hnull_A
  have hmap_Bm : Measurable fun z : Curve × HField => (B.segment N z.1, B.localField N k z.2) :=
    (N42_1StageCurve.measurable_segment hN hB).comp measurable_fst |>.prodMk
      ((N4_1.measurable_localField hN hB k).comp measurable_snd)
  rw [Launch.experiment, Measure.map_apply hmap_Bm hmeas_eq.compl] at hnull_B
  exact ae_iff.2 hnull_B

/-- Radial ray from `z_e ∈ Hbar \ {0}` to `pole`: `u ↦ pt ((1 / (1 - u)) * z_e)` on `[0, 1)`, `pole` at `1`. -/
def radialRayRaw (z_e : ℂ) (hz : z_e ≠ 0) : RawCurve where
  toFun u := if (u : ℝ) < 1 then pt (((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * z_e) else pole
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu1 : (u : ℝ) < 1
    · have hev : (fun v : unitInterval => if (v : ℝ) < 1 then pt (((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e) else pole)
          =ᶠ[𝓝 u] fun v : unitInterval => pt (((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e) := by
        filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hu1] with v hv
        exact if_pos hv
      refine ContinuousAt.congr ?_ hev.symm
      exact OnePoint.continuous_coe.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.sub continuous_subtype_val.continuousAt) (by linarith))).mul
          continuousAt_const)
    · have hu_eq : (u : ℝ) = 1 := le_antisymm u.2.2 (le_of_not_gt hu1)
      rw [ContinuousAt, if_neg hu1, OnePoint.tendsto_nhds_infty_iff]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      have hpos_z : 0 < ‖z_e‖ := norm_pos_iff.2 hz
      set δ : ℝ := ‖z_e‖ / (max R 0 + 1)
      have hδ : 0 < δ := by positivity
      filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds
        (show 1 - δ < (u : ℝ) by rw [hu_eq]; linarith)] with v hv
      by_cases hv1 : (v : ℝ) < 1
      · rw [if_pos hv1]; rintro ⟨w, hwK, hweq⟩
        have hw_eq : w = ((1 / (1 - (v : ℝ)) : ℝ) : ℂ) * z_e := OnePoint.coe_injective hweq
        have hnw : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hwK
        have hpos1 : 0 < 1 - (v : ℝ) := by linarith
        have hnorm : ‖w‖ = (1 / (1 - (v : ℝ))) * ‖z_e‖ := by
          rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hpos1)]
        have hlt : 1 - (v : ℝ) < δ := by linarith [show 1 - δ < (v : ℝ) from hv]
        have hgt : max R 0 + 1 < ‖w‖ := by
          rw [hnorm, one_div, inv_mul_eq_div, lt_div_iff₀ hpos1]
          have : (max R 0 + 1) * δ = ‖z_e‖ := by dsimp [δ]; field_simp [show max R 0 + 1 ≠ 0 by positivity]
          nlinarith [show 0 < max R 0 + 1 by positivity]
        linarith [le_max_left R 0]
      · rw [if_neg hv1]; rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw

/-- Deterministic radial extension of an inner-edge stopped curve `γ₀` to a simple half-chord
`radialExtend γ₀` avoiding `Ioi 0` and agreeing identically with `γ₀` inside a ball around `0`! -/
def radialExtend (γ₀ : Curve) : Curve :=
  if hz : value γ₀.finish = 0 then γ₀
  else N1_1J.joinC (γ₀, Curve.ofRaw (radialRayRaw (value γ₀.finish) hz))

theorem radialExtend_geom {sd : Side} {η : ℝ} (hη : 0 < η) {U : Curve}
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace sd.ray) :
    let N := N6_3Nest.semiNest η
    let γ₀ := U.through N.inner.edge.trace
    let U' := radialExtend γ₀
    U'.Simple ∧ halfChord U' ∧ Disjoint U'.realTrace sd.ray ∧
    ∃ η₁ > 0, η₁ ≤ η ∧
      (∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U'.trace ↔ pt z ∈ U.trace) ∧
      (∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U'.openTrace ↔ pt z ∈ U.openTrace) := by
  intro N γ₀ U'
  have ht_Ioo : U.firstTime N.inner.edge.trace ∈ Ioo (0 : ℝ) 1 :=
    N14_1.firstTime_semiCap_interior hUh hη
  set t₀ := U.firstTime N.inner.edge.trace
  have hγ₀_s : γ₀.Simple := N4_5B.simple_part hUs le_rfl ht_Ioo.1 ht_Ioo.2.le
  have hγ₀_st : γ₀.start = pt 0 := by rw [Curve.through, N1_1J.part_start]; exact hUh.1
  have hγ₀_fn : γ₀.finish = U.run t₀ := by rw [Curve.through, N1_1J.part_finish]
  have h_edge_eq : N.inner.edge.trace = pt '' (N6_3Nest.arcF η '' unitInterval) := by
    unfold N N6_3Nest.semiNest N6_3Nest.semiCap N6_3Nest.arc
    rw [N19_2.trace_ofRaw]; ext y; simp [N6_3Nest.arcRaw]
  have hfn_edge : γ₀.finish ∈ N.inner.edge.trace := by
    rw [hγ₀_fn]
    have hcl_e : IsClosed N.inner.edge.trace := N9_8.isClosed_trace _
    have hS : {t : ℝ | t ∈ unitInterval ∧ U.run t ∈ N.inner.edge.trace}.Nonempty := by
      by_contra hem
      have h1 : U.firstTime N.inner.edge.trace = 1 := dif_neg hem
      exact ht_Ioo.2.ne h1
    have hft : t₀ = sInf {t : ℝ | t ∈ unitInterval ∧ U.run t ∈ N.inner.edge.trace} := dif_pos hS
    rw [hft]
    exact ((isClosed_Icc.inter (hcl_e.preimage_continuousOn (N1_2.continuousOn_run U))).csInf_mem hS
      ⟨0, fun _ h => h.1.1⟩).2
  obtain ⟨z_e, ⟨u_e, hu_e, rfl⟩, hze_eq⟩ := h_edge_eq ▸ hfn_edge
  have hze_norm : ‖N6_3Nest.arcF η u_e‖ = η := N6_3Nest.norm_arcF hη.le u_e
  have hze_im : 0 ≤ (N6_3Nest.arcF η u_e).im := N6_3Nest.arcF_im_nonneg hη.le hu_e
  have hze_ne0 : N6_3Nest.arcF η u_e ≠ 0 := fun h0 => hη.ne' (by rw [← hze_norm, h0, norm_zero])
  have hval_fn : value γ₀.finish = N6_3Nest.arcF η u_e := by rw [← hze_eq]; rfl
  have hze_not_sd : ¬ ((N6_3Nest.arcF η u_e).re ∈ sd.ray ∧ (N6_3Nest.arcF η u_e).im = 0) := by
    rintro ⟨hre, him⟩
    have hpt : γ₀.finish = realPt (N6_3Nest.arcF η u_e).re := by
      rw [← hze_eq]; congr 1; exact Complex.ext rfl (by simp [him])
    have hm : realPt (N6_3Nest.arcF η u_e).re ∈ U.trace := by
      rw [← hpt, hγ₀_fn]; exact ⟨t₀, Ioo_subset_Icc_self ht_Ioo, rfl⟩
    exact Set.disjoint_left.1 hUopp hm hre
  have hne0 : value γ₀.finish ≠ 0 := hval_fn.symm ▸ hze_ne0
  set R_raw := radialRayRaw (value γ₀.finish) hne0
  have hR_inj : Function.Injective R_raw := by
    intro u₁ u₂ heq
    by_cases h1 : (u₁ : ℝ) < 1 <;> by_cases h2 : (u₂ : ℝ) < 1
    · simp only [R_raw, radialRayRaw, if_pos h1, if_pos h2] at heq
      have hmul := mul_right_cancel₀ hne0 (OnePoint.coe_injective heq)
      have hre := congrArg Complex.re hmul; simp only [Complex.ofReal_re] at hre
      have : 1 - (u₁ : ℝ) = 1 - (u₂ : ℝ) := inv_injective (by simpa [one_div] using hre)
      exact Subtype.ext (by linarith)
    · simp only [R_raw, radialRayRaw, if_pos h1, if_neg h2] at heq; exact absurd heq (OnePoint.coe_ne_infty _)
    · simp only [R_raw, radialRayRaw, if_neg h1, if_pos h2] at heq; exact absurd heq.symm (OnePoint.coe_ne_infty _)
    · exact Subtype.ext (le_antisymm u₁.2.2 (le_of_not_gt h1) |>.trans (le_antisymm u₂.2.2 (le_of_not_gt h2)).symm)
  set R := Curve.ofRaw R_raw
  have hR_s : R.Simple := N4_5B.simple_ofRaw hR_inj
  have hR_st : R.start = γ₀.finish := by
    rw [N4_3Rep.start_ofRaw]; show R_raw 0 = γ₀.finish
    simp only [R_raw, radialRayRaw, Set.Icc.coe_zero, zero_lt_one, ↓reduceIte, sub_zero, div_one,
      Complex.ofReal_one, one_mul, hval_fn, hze_eq]
  have hR_fn : R.finish = pole := by rw [N4_3Rep.finish_ofRaw]; simp [R_raw, radialRayRaw]
  have hR_tr : R.trace = range R_raw := N19_2.trace_ofRaw R_raw
  have hγ₀_tr_sub : γ₀.trace ⊆ closure (onSphere N.inner.inside) :=
    N37_3.through_trace_subset (N6_3Nest.semiNest_valid hη).1 hUh.1 hUh.2.2
  have hγ₀_le_η : ∀ z : ℂ, pt z ∈ γ₀.trace → ‖z‖ ≤ η := fun z hz => by
    have h1 := hγ₀_tr_sub hz
    have hcl : closure (onSphere N.inner.inside) = pt '' N6_3Nest.cdisk η := by
      simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap, onSphere] using N6_3Nest.closure_semi hη
    rw [hcl] at h1; obtain ⟨w, hw, hwz⟩ := h1; rw [← OnePoint.coe_injective hwz]; exact hw.2
  have hR_gt_η : ∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 →
      ‖((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * value γ₀.finish‖ > η := fun u hu0 hu1 => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 (by linarith)), hval_fn, hze_norm,
      gt_iff_lt, one_div, inv_mul_eq_div, lt_div_iff₀ (by linarith)]; nlinarith
  have hdisj_mid : γ₀.trace ∩ R.trace = {γ₀.finish} := by
    ext y; constructor
    · rintro ⟨h1, h2⟩; rw [hR_tr] at h2; obtain ⟨u, rfl⟩ := h2
      by_cases hu0 : (u : ℝ) = 0
      · have : u = 0 := Subtype.ext hu0; rw [this]; exact mem_singleton_iff.2 (by simpa [R] using hR_st)
      · by_cases hu1 : (u : ℝ) < 1
        · simp only [R_raw, radialRayRaw, if_pos hu1] at h1
          exact absurd (hγ₀_le_η _ h1) (not_le.2 (hR_gt_η u (lt_of_le_of_ne u.2.1 (Ne.symm hu0)) hu1))
        · simp only [R_raw, radialRayRaw, if_neg hu1] at h1
          exact absurd h1 (fun hp => (N6_3Nest.semiNest_valid hη).1.2.2.2.2.2.2.2 (hγ₀_tr_sub hp))
    · intro hy; rw [mem_singleton_iff] at hy; rw [hy]
      exact ⟨⟨1, unitInterval.one_mem, rfl⟩, hR_st ▸ ⟨0, unitInterval.zero_mem, rfl⟩⟩
  have hU'_eq : U' = N1_1J.joinC (γ₀, R) := dif_neg hne0
  have hrep_join : γ₀.rep 1 = R.rep 0 := by
    rw [← N1_2.run_eq_rep γ₀ 1, ← N1_2.run_eq_rep R 0]; exact hR_st.symm
  have hconc_inj : Function.Injective (N1_1J.conc (γ₀.rep, R.rep)) := by
    have hγi : Function.Injective γ₀.rep := N7_1C.injective_rep hγ₀_s
    have hRi : Function.Injective R.rep := N7_1C.injective_rep hR_s
    intro u₁ u₂ heq
    by_cases h1 : (u₁ : ℝ) ≤ 1 / 2 <;> by_cases h2 : (u₂ : ℝ) ≤ 1 / 2
    · have h := heq; simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, if_pos h1, if_pos h2] at h
      have hsub := congrArg Subtype.val (hγi h); exact Subtype.ext (by linarith)
    · have h := heq; simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, if_pos h1, if_neg h2] at h
      have hmem : γ₀.rep ⟨2 * u₁, by linarith [u₁.2.1], by linarith⟩ ∈ γ₀.trace ∩ R.trace :=
        ⟨N17_2Chart.rep_mem_trace γ₀ _, h ▸ N17_2Chart.rep_mem_trace R _⟩
      rw [hdisj_mid, mem_singleton_iff] at hmem
      have hR0 : R.rep ⟨2 * u₂ - 1, by linarith, by linarith [u₂.2.2]⟩ = R.rep 0 := by
        rw [← h, hmem, ← N1_2.run_eq_rep R 0]; exact hR_st.symm
      have := congrArg Subtype.val (hRi hR0); exfalso; linarith
    · have h := heq; simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, if_neg h1, if_pos h2] at h
      have hmem : γ₀.rep ⟨2 * u₂, by linarith [u₂.2.1], by linarith⟩ ∈ γ₀.trace ∩ R.trace :=
        ⟨N17_2Chart.rep_mem_trace γ₀ _, h.symm ▸ N17_2Chart.rep_mem_trace R _⟩
      rw [hdisj_mid, mem_singleton_iff] at hmem
      have hR0 : R.rep ⟨2 * u₁ - 1, by linarith, by linarith [u₁.2.2]⟩ = R.rep 0 := by
        rw [h, hmem, ← N1_2.run_eq_rep R 0]; exact hR_st.symm
      have := congrArg Subtype.val (hRi hR0); exfalso; linarith
    · have h := heq; simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, if_neg h1, if_neg h2] at h
      have hsub := congrArg Subtype.val (hRi h); exact Subtype.ext (by linarith)
  have hU'_s : U'.Simple := by rw [hU'_eq]; exact N4_5B.simple_ofRaw hconc_inj
  have hU'_tr : U'.trace = γ₀.trace ∪ R.trace := by
    rw [hU'_eq, N1_1J.joinC, N19_2.trace_ofRaw]
    ext y; constructor
    · rintro ⟨u, rfl⟩
      by_cases h1 : (u : ℝ) ≤ 1 / 2
      · left; simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, if_pos h1]; exact N17_2Chart.rep_mem_trace γ₀ _
      · right; simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, if_neg h1]; exact N17_2Chart.rep_mem_trace R _
    · rintro (hy | hy)
      · rw [N7_1C.trace_eq_range] at hy; obtain ⟨v, rfl⟩ := hy
        refine ⟨⟨(v : ℝ) / 2, by linarith [v.2.1], by linarith [v.2.2]⟩, ?_⟩
        simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, if_pos (by linarith [v.2.2] : (v : ℝ) / 2 ≤ 1 / 2)]
        congr 1; exact Subtype.ext (by ring)
      · rw [N7_1C.trace_eq_range] at hy; obtain ⟨v, rfl⟩ := hy
        by_cases hv0 : (v : ℝ) = 0
        · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
          simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, if_pos (le_refl (1 / 2 : ℝ))]
          have : v = 0 := Subtype.ext hv0
          rw [this, ← hrep_join]; congr 1; exact Subtype.ext (by norm_num)
        · refine ⟨⟨((v : ℝ) + 1) / 2, by linarith [v.2.1], by linarith [v.2.2]⟩, ?_⟩
          have hgt : ¬ (((v : ℝ) + 1) / 2 ≤ 1 / 2) := not_le.2 (by linarith [lt_of_le_of_ne v.2.1 (Ne.symm hv0)])
          simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, if_neg hgt]
          congr 1; exact Subtype.ext (by ring)
  have hU'_st : U'.start = pt 0 := by
    rw [hU'_eq, N1_1J.joinC, N4_3Rep.start_ofRaw]
    simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, Set.Icc.coe_zero,
      show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    have h0 : (⟨2 * (0 : ℝ), by norm_num, by norm_num⟩ : unitInterval) = 0 := Subtype.ext (by norm_num)
    rw [h0, ← N1_2.run_eq_rep γ₀ 0]; exact hγ₀_st
  have hU'_fn : U'.finish = pole := by
    rw [hU'_eq, N1_1J.joinC, N4_3Rep.finish_ofRaw]
    simp only [N1_1J.conc, dif_pos hrep_join, N1_1J.concF, Set.Icc.coe_one,
      show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
    have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    rw [h1, ← N1_2.run_eq_rep R 1]; exact hR_fn
  have hR_cl : R.trace ⊆ closure half := by
    rw [hR_tr]; rintro _ ⟨u, rfl⟩; by_cases hu1 : (u : ℝ) < 1
    · simp only [R_raw, radialRayRaw, if_pos hu1]
      exact N1_1.pt_mem_cl (by
        show 0 ≤ (((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * value γ₀.finish).im
        rw [hval_fn, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_nonneg (one_div_nonneg.2 (by linarith)) hze_im)
    · simp only [R_raw, radialRayRaw, if_neg hu1]; exact N17_2Chart.pole_mem
  have hU'_cl : U'.trace ⊆ closure half := by
    rw [hU'_tr]; exact union_subset (hγ₀_tr_sub.trans (closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid hη).1))) hR_cl
  have hU'_opp : Disjoint U'.realTrace sd.ray := by
    rw [Set.disjoint_left]; intro x hx hxr
    rcases (hU'_tr ▸ hx : realPt x ∈ γ₀.trace ∪ R.trace) with hm1 | hm2
    · exact Set.disjoint_left.1 hUopp ((N6_4.part_trace_sub le_rfl ht_Ioo.1.le ht_Ioo.2.le) hm1) hxr
    · rw [hR_tr] at hm2; obtain ⟨u, hu⟩ := hm2
      by_cases hu1 : (u : ℝ) < 1
      · simp only [R_raw, radialRayRaw, if_pos hu1] at hu
        have hEq := OnePoint.coe_injective hu
        have hpos : 0 < 1 / (1 - (u : ℝ)) := one_div_pos.2 (by linarith)
        have hre : (1 / (1 - (u : ℝ))) * (N6_3Nest.arcF η u_e).re = x := by
          have := congrArg Complex.re hEq; simpa [hval_fn] using this
        have him : (1 / (1 - (u : ℝ))) * (N6_3Nest.arcF η u_e).im = 0 := by
          have := congrArg Complex.im hEq; simpa [hval_fn] using this
        have hre_sd : (N6_3Nest.arcF η u_e).re ∈ sd.ray := by
          show 0 < sd.sign * (N6_3Nest.arcF η u_e).re
          have h1 : 0 < sd.sign * x := hxr
          rw [← hre, ← mul_assoc, mul_comm sd.sign, mul_assoc] at h1
          exact pos_of_mul_pos_right h1 hpos.le
        exact hze_not_sd ⟨hre_sd, (mul_eq_zero.1 him).resolve_left hpos.ne'⟩
      · simp only [R_raw, radialRayRaw, if_neg hu1] at hu; exact OnePoint.coe_ne_infty _ hu.symm
  have hR_off_ball : ∀ z ∈ ball (0 : ℂ) η, pt z ∉ R.trace := fun z hz hm => by
    rw [hR_tr] at hm; obtain ⟨u, hu⟩ := hm
    by_cases hu1 : (u : ℝ) < 1
    · simp only [R_raw, radialRayRaw, if_pos hu1] at hu
      have hEq := OnePoint.coe_injective hu
      have h1 : η ≤ ‖z‖ := by
        rw [← hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 (by linarith)), hval_fn, hze_norm]
        have hge1 : 1 ≤ 1 / (1 - (u : ℝ)) := (one_le_div (by linarith)).2 (by linarith [u.2.1])
        nlinarith
      exact not_lt.2 h1 (by simpa [mem_ball_zero_iff] using hz)
    · simp only [R_raw, radialRayRaw, if_neg hu1] at hu; exact OnePoint.coe_ne_infty z hu.symm
  -- Compact tail `U.run '' Icc t₀ 1` avoids `pt 0`, so there exists `η₁ ∈ (0, η]` with `pt '' ball 0 η₁` disjoint from it!
  have htail_cl : IsClosed (U.run '' Icc t₀ 1) :=
    (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run U).mono (Icc_subset_Icc_left ht_Ioo.1.le))).isClosed
  have h0_not_tail : pt 0 ∉ U.run '' Icc t₀ 1 := by
    rintro ⟨t, ht, ht0⟩
    have h1 : t = 0 := hUs ⟨ht_Ioo.1.le.trans ht.1, ht.2⟩ unitInterval.zero_mem (ht0.trans hUh.1.symm)
    linarith [ht.1, ht_Ioo.1]
  have hpre_open : IsOpen (pt ⁻¹' (U.run '' Icc t₀ 1)ᶜ) :=
    htail_cl.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨r_t, hr_t, hrt_sub⟩ := Metric.isOpen_iff.1 hpre_open 0 h0_not_tail
  set η₁ := min η r_t
  have hη₁ : 0 < η₁ := lt_min hη hr_t
  have hU_in_γ₀ : ∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U.trace → pt z ∈ γ₀.trace := fun z hz ⟨t, ht, htz⟩ => by
    by_cases hle : t ≤ t₀
    · rw [Curve.through, N15_1.trace_part U le_rfl ht_Ioo.1.le ht_Ioo.2.le]; exact ⟨t, ⟨ht.1, hle⟩, htz⟩
    · push_neg at hle
      exact absurd (htz ▸ ⟨t, ⟨hle.le, ht.2⟩, rfl⟩) (hrt_sub (ball_subset_ball (min_le_right _ _) hz))
  have htr_iff : ∀ z ∈ ball (0 : ℂ) η₁, pt z ∈ U'.trace ↔ pt z ∈ U.trace := fun z hz =>
    ⟨fun hm => (hU'_tr ▸ hm).elim (N6_4.part_trace_sub le_rfl ht_Ioo.1.le ht_Ioo.2.le)
      (fun hR => (hR_off_ball z (ball_subset_ball (min_le_left _ _) hz) hR).elim),
     fun hm => hU'_tr ▸ Or.inl (hU_in_γ₀ z hz hm)⟩
  refine ⟨hU'_s, ⟨hU'_st, hU'_fn, hU'_cl⟩, hU'_opp, η₁, hη₁, min_le_left _ _, htr_iff, fun z hz => ?_⟩
  have hopen_eq : ∀ c : Curve, c.Simple → ∀ y, y ∈ c.openTrace ↔ y ∈ c.trace ∧ y ≠ c.start ∧ y ≠ c.finish := fun c hc y => by
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩,
        fun h0 => ht.1.ne' (hc (Ioo_subset_Icc_self ht) unitInterval.zero_mem h0),
        fun h1 => ht.2.ne (hc (Ioo_subset_Icc_self ht) unitInterval.one_mem h1)⟩
    · rintro ⟨⟨t, ht, rfl⟩, h0, h1⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h => h0 (by rw [← h]; rfl)),
        lt_of_le_of_ne ht.2 (fun h => h1 (by rw [h]; rfl))⟩, rfl⟩
  rw [hopen_eq U' hU'_s, hopen_eq U hUs, hU'_st, hU'_fn, hUh.1, hUh.2.1]
  exact and_congr_left fun _ => htr_iff z hz

/-- **Opening prefix agreement when the chart is conformal at `0`** (`q.dom` contains a half-disk around `0`,
e.g. `(p.wall .left).bottom ≤ 0` or steps `n ≥ 1` of Comparison 2): for a fixed pocket `q` and ready words
`w₀, v₀` with matching cumulative weights at `0`, `IGBlueprint.n4_1` on a small `semiNest η` gives
matched valid launches on `semiNest η` reading the same local field via `G_id`! -/
theorem opening_prefix_match_at_zero {k : ℝ} (hk : 0 < k) {w₀ v₀ : Word}
    (hw₀ : w₀.ready) (hv₀ : v₀.ready) (heq0 : ∀ s, v₀.cum s 0 = w₀.cum s 0)
    {U : Curve} {q : Pocket} (hq_of : q.ofChord U)
    (hq0 : q.chart (pt 0) = pt 0) (hq1 : q.chart pole = pole)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal_both : ∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q.chart (realPt x) = realPt y ∧
      (x < 0 → y < 0) ∧ (0 < x → 0 < y))
    (harg0 : ∀ x ∈ Ioo (-r₀) r₀, Tendsto q.arg (𝓝[H] (x : ℂ)) (𝓝 0))
    (G_id : ∀ η : ℚ, 0 < η → Fld (N6_3Nest.semiNest (η : ℝ)).middle.inside → Curve)
    (hG_id : ∀ (η : ℚ) (hη : 0 < η) (B : Launch),
      B.valid (N6_3Nest.semiNest (η : ℝ)) →
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k B →
      ∀ᵐ z ∂paired k B.word, G_id η hη (B.localField (N6_3Nest.semiNest (η : ℝ)) k z.2) =
        B.segment (N6_3Nest.semiNest (η : ℝ)) z.1) :
    ∃ (η : ℚ) (hη : 0 < η),
      let N := N6_3Nest.semiNest (η : ℝ)
      (N37_3.idLaunch v₀).valid N ∧
      (Launch.mk w₀ q.chart q.arg).valid N ∧
      (∀ (h : HField), (N37_3.idLaunch v₀).localField N k (q.inPocket k h) =
        (Launch.mk w₀ q.chart q.arg).localField N k h) ∧
      (∀ᵐ z ∂paired k v₀, G_id η hη ((N37_3.idLaunch v₀).localField N k z.2) = (N37_3.idLaunch v₀).segment N z.1) ∧
      (∀ᵐ z ∂paired k w₀, G_id η hη ((Launch.mk w₀ q.chart q.arg).localField N k z.2) =
        (Launch.mk w₀ q.chart q.arg).segment N z.1) := by
  have hmk_v : (v₀.marks \ {0}).Finite := (N4_1.marks_finite v₀).subset diff_subset
  have hmk_w : (w₀.marks \ {0}).Finite := (N4_1.marks_finite w₀).subset diff_subset
  have hopen_v : IsOpen (Ioo (-r₀) r₀ \ (v₀.marks \ {0})) := isOpen_Ioo.sdiff hmk_v.isClosed
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.1 hopen_v 0 ⟨⟨by linarith, hr₀⟩, by simp⟩
  have hq_pc : ContinuousOn q.chart (closure half) := hq_of.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq_of.2.2.2.2.1.2
  have hq_0 : q.chart (pt 0) = pt 0 := hq0
  have hq_1 : q.chart pole = pole := hq1
  have hpf := N4_5J.pocket_facts hq_of
  have hcont_w : ContinuousOn (fun x : ℝ => (value (q.chart (realPt x))).re) (Ioo (-r₀) r₀) := by
    intro x hx
    obtain ⟨y, hy, -, -⟩ := hreal_both x hx
    have hc1 : ContinuousWithinAt (fun t : ℝ => q.chart (realPt t)) (Ioo (-r₀) r₀) x :=
      hq_pc.comp_continuousWithinAt (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
        (fun t _ => N9_8.realPt_mem_closure_half t)
    have hne : q.chart (realPt x) ≠ pole := by rw [hy]; exact OnePoint.coe_ne_infty (y : ℂ)
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
      ((SphereRiemann.continuousAt_value hne).comp_continuousWithinAt hc1)
  have hopen_w : IsOpen ((w₀.marks \ {0})ᶜ) := hmk_w.isClosed.isOpen_compl
  have h0_w : (value (q.chart (realPt 0))).re ∈ (w₀.marks \ {0})ᶜ := by
    have : (value (q.chart (realPt 0))).re = 0 := by show (value (q.chart (pt 0))).re = 0; rw [hq_0]; simp [value, pt]
    simp [this]
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont_w 0 ⟨by linarith, hr₀⟩) (hopen_w.mem_nhds h0_w))
  obtain ⟨η, hη1, hη2⟩ := exists_rat_btwn (show (0 : ℝ) < min (min δ₁ δ₂) r₀ / 4 by positivity)
  have hη_pos : (0 : ℚ) < η := by exact_mod_cast hη1
  have h3η_lt : 3 * (η : ℝ) < min (min δ₁ δ₂) r₀ := by linarith
  have h3η_r0 : 3 * (η : ℝ) < r₀ := h3η_lt.trans_le (min_le_right _ _)
  have h3η_δ1 : 3 * (η : ℝ) < δ₁ := h3η_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h3η_δ2 : 3 * (η : ℝ) < δ₂ := h3η_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨η, hη_pos, ?_⟩
  set N := N6_3Nest.semiNest (η : ℝ)
  have hN : N.valid := N6_3Nest.semiNest_valid hη1
  set w_ref := Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)
  have hA_v : (N37_3.idLaunch v₀).valid N :=
    ⟨hv₀, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
      fun ⟨y, hy, hp⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
      ⟨continuousOn_const, fun z hz => by
        rw [EqOn.deriv (fun _ _ => rfl) N.outer.inside.isOpen hz, deriv_id'']; exact ⟨one_ne_zero, by simp [cis]⟩⟩,
      fun a _ b _ h => by simpa [Launch.wall, N37_3.idLaunch, realPt, value, pt] using h,
      fun x _ => by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]⟩
  have hcl_sub : closure (onSphere N.outer.inside) ⊆ closure half :=
    closure_mono (N6_4.onSphere_sub_half hN.2.2.1)
  have hout_sub : points N.outer.inside ⊆ H := N4_1.inside_le_hWin hN.2.2.1
  have hflat_sub : N.outer.flat ⊆ Ioo (-r₀) r₀ := fun x hx => by
    have : x ∈ Icc (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat] using hx
    constructor <;> linarith [this.1, this.2]
  have hB_w : (Launch.mk w₀ q.chart q.arg).valid N := by
    have hwall_eq : ∀ x ∈ N.outer.flat, q.chart (realPt x) = realPt ((Launch.mk w₀ q.chart q.arg).wall x) := fun x hx => by
      obtain ⟨y, hy, -, -⟩ := hreal_both x (hflat_sub hx)
      have : (Launch.mk w₀ q.chart q.arg).wall x = y := by unfold Launch.wall; rw [hy]; simp [realPt, value, pt]
      rw [this, hy]
    have hwall_inj : InjOn (Launch.mk w₀ q.chart q.arg).wall N.outer.flat := fun x₁ hx₁ x₂ hx₂ heq =>
      N61_1.realPt_injective (hq_pi (N9_8.realPt_mem_closure_half x₁) (N9_8.realPt_mem_closure_half x₂)
        ((hwall_eq x₁ hx₁).trans ((congrArg realPt heq).trans (hwall_eq x₂ hx₂).symm)))
    have hwall_cont : ContinuousOn (Launch.mk w₀ q.chart q.arg).wall N.outer.flat := hcont_w.mono hflat_sub
    have hwall_mono : StrictMonoOn (Launch.mk w₀ q.chart q.arg).wall N.outer.flat := by
      have hne0 : (Launch.mk w₀ q.chart q.arg).wall 0 < (Launch.mk w₀ q.chart q.arg).wall (η : ℝ) := by
        have h0 : (Launch.mk w₀ q.chart q.arg).wall 0 = 0 := by
          unfold Launch.wall; change (value (q.chart (pt 0))).re = 0; rw [hq_0]; simp [value, pt]
        obtain ⟨y, hy, -, hpos⟩ := hreal_both (η : ℝ) ⟨by linarith, by linarith⟩
        have h1 : (Launch.mk w₀ q.chart q.arg).wall (η : ℝ) = y := by unfold Launch.wall; rw [hy]; simp [realPt, value, pt]
        rw [h0, h1]; exact hpos hη1
      have hflat_eq : N.outer.flat = Icc (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by
        simp [N, N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat]
      rw [hflat_eq] at hwall_cont hwall_inj ⊢
      rcases hwall_cont.strictMonoOn_of_injOn_Icc (by linarith) hwall_inj with hm | ha
      · exact hm
      · exfalso; linarith [ha ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hη1]
    refine ⟨hw₀, hq_0, hq_pc.mono hcl_sub, hq_pi.mono hcl_sub,
      fun y hy => by
        obtain ⟨z, hz, hzeq⟩ := hq_of.2.2.2.2.1.1.1.1.2.2.1.1 (N6_4.onSphere_sub_half hN.2.2.1 hy)
        exact hzeq ▸ ⟨z, (N4_5ZR.pocket_sub_offTr hq_of hz).1, rfl⟩,
      fun ⟨y, hy, hp⟩ => hN.2.2.1.2.2.2.2.2.2.2 (by
        have hye : y = pole := hq_pi (hcl_sub hy) N17_2Chart.pole_mem (hp.trans hq_1.symm)
        rwa [← hye]),
      hpf.1.mono hout_sub, ⟨hpf.2.2.2.2.1.mono hout_sub, fun z hz => hpf.2.2.2.2.2 z (hout_sub hz)⟩,
      hwall_mono, hwall_eq⟩
  have hmatch_v : (N37_3.idLaunch w_ref).matchesOn N k (N37_3.idLaunch v₀) := by
    intro x hx
    have hx_I : x ∈ Ioo (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
    have hx_d1 : dist x 0 < δ₁ := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
    have hx_nm : x ≠ 0 → x ∉ v₀.marks := fun hne hm => (hδ₁_sub hx_d1).2 ⟨hm, hne⟩
    have hw_eq : (N37_3.idLaunch w_ref).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
    have hv_eq : (N37_3.idLaunch v₀).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
    refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, ?_⟩
    · rw [hw_eq, hv_eq]; constructor
      · intro hm
        have hx0 : x = 0 := by
          have : w_ref.marks = {0} := by
            ext u; simp [w_ref, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
          rwa [this, mem_singleton_iff] at hm
        rw [hx0]; exact mem_insert 0 _
      · intro hm; by_contra hne
        exact hx_nm (fun h0 => hne (h0 ▸ mem_insert 0 _)) hm
    · intro hnm; rw [hw_eq, hv_eq] at hnm ⊢
      have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
      rw [N6_3Nest.adj_heights]
      by_cases hlt : x < 0
      · rw [if_pos hlt, N5_3.heights_left hv₀.1 k hlt (fun i hi => hx_nm hx0 (Or.inr (Or.inl ⟨i, hi⟩)))]
        have hc : v₀.cum .left |x| = v₀.cum .left 0 := by
          change (∑ i : Fin v₀.left.length, if |(v₀.left.get i).1| ≤ |x| then (v₀.left.get i).2 else 0) =
            ∑ i : Fin v₀.left.length, if |(v₀.left.get i).1| ≤ |0| then (v₀.left.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans (by simp)⟩ rfl rfl
          by_contra hne0; simp only [abs_zero, not_le] at hne0
          have hxi_ne : (v₀.left.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          have hxi_d : dist (v₀.left.get i).1 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero]; exact hle.trans_lt (by simpa [Real.dist_eq] using hx_d1)
          exact (hδ₁_sub hxi_d).2 ⟨N6_4.mem_marks_left i, hxi_ne⟩
        rw [hc, heq0 .left]; simp [lam, InteractingSLE.sleLambda]
      · rw [if_neg hlt, N5_3.heights_right hv₀.1 k (le_of_not_gt hlt)]
        have hpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) hx0.symm
        have hc : v₀.cum .right x = v₀.cum .right 0 := by
          change (∑ i : Fin v₀.right.length, if |(v₀.right.get i).1| ≤ x then (v₀.right.get i).2 else 0) =
            ∑ i : Fin v₀.right.length, if |(v₀.right.get i).1| ≤ 0 then (v₀.right.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hpos.le⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi_ne : (v₀.right.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          have hxi_d : dist (v₀.right.get i).1 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero]; exact hle.trans_lt (by rw [← abs_of_pos hpos]; simpa [Real.dist_eq] using hx_d1)
          exact (hδ₁_sub hxi_d).2 ⟨N6_4.mem_marks_right i, hxi_ne⟩
        rw [hc, heq0 .right]; simp [lam, InteractingSLE.sleLambda]
  have hmatch_w : (N37_3.idLaunch w_ref).matchesOn N k (Launch.mk w₀ q.chart q.arg) := by
    intro x hx
    have hx_I : x ∈ Ioo (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
    have hx_r0 : x ∈ Ioo (-r₀) r₀ := ⟨by linarith [hx_I.1], by linarith [hx_I.2]⟩
    have hx_d2 : dist x 0 < δ₂ := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
    set y := (Launch.mk w₀ q.chart q.arg).wall x
    have hy_nm : y ≠ 0 → y ∉ w₀.marks := fun hne hm => hδ₂_sub ⟨hx_d2, hx_r0⟩ ⟨hm, hne⟩
    have hy_0 : y = 0 ↔ x = 0 := by
      have h0 : (Launch.mk w₀ q.chart q.arg).wall 0 = 0 := by
        unfold Launch.wall; change (value (q.chart (pt 0))).re = 0; rw [hq_0]; simp [value, pt]
      constructor
      · intro hy0; by_contra hne
        obtain ⟨y', hy', hneg, hpos⟩ := hreal_both x hx_r0
        have hy_eq : y = y' := by dsimp [y]; unfold Launch.wall; rw [hy']; simp [realPt, value, pt]
        rw [hy_eq] at hy0
        rcases lt_or_gt_of_ne hne with hn | hp
        · linarith [hneg hn]
        · linarith [hpos hp]
      · intro hx0; rw [hx0] at h0 ⊢; exact h0
    have hw_eq : (N37_3.idLaunch w_ref).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
    refine ⟨?_, ⟨0, tendsto_const_nhds, (harg0 x hx_r0).mono_left (nhdsWithin_mono _ hout_sub)⟩, ?_⟩
    · rw [hw_eq]; constructor
      · intro hm
        have hx0 : x = 0 := by
          have : w_ref.marks = {0} := by
            ext u; simp [w_ref, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
          rwa [this, mem_singleton_iff] at hm
        rw [hy_0.2 hx0]; exact mem_insert 0 _
      · intro hm; by_contra hne
        exact hy_nm (mt hy_0.1 (fun h0 => hne (h0 ▸ mem_insert 0 _))) hm
    · intro hnm; rw [hw_eq] at hnm ⊢
      have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
      have hy0 : y ≠ 0 := mt hy_0.1 hx0
      obtain ⟨y', hy', hneg, hpos⟩ := hreal_both x hx_r0
      have hy_eq : y = y' := by dsimp [y]; unfold Launch.wall; rw [hy']; simp [realPt, value, pt]
      rw [N6_3Nest.adj_heights]
      by_cases hlt : x < 0
      · have hyn : y < 0 := hy_eq ▸ hneg hlt
        rw [if_pos hlt, N5_3.heights_left hw₀.1 k hyn (fun i hi => hy_nm hy0 (Or.inr (Or.inl ⟨i, hi⟩)))]
        have hc : w₀.cum .left |y| = w₀.cum .left 0 := by
          change (∑ i : Fin w₀.left.length, if |(w₀.left.get i).1| ≤ |y| then (w₀.left.get i).2 else 0) =
            ∑ i : Fin w₀.left.length, if |(w₀.left.get i).1| ≤ |0| then (w₀.left.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans (by simp)⟩ rfl rfl
          by_contra hne0; simp only [abs_zero, not_le] at hne0
          have hxi_ne : (w₀.left.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          have hxi_le0 : (w₀.left.get i).1 ≤ 0 := hw₀.1.2.1 i
          have hxi_in : (w₀.left.get i).1 ∈ Icc y 0 :=
            ⟨by rw [abs_of_nonpos hxi_le0, abs_of_neg hyn] at hle; linarith, hxi_le0⟩
          have h0w : (Launch.mk w₀ q.chart q.arg).wall 0 = 0 := by
            unfold Launch.wall; change (value (q.chart (pt 0))).re = 0; rw [hq_0]; simp [value, pt]
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hlt.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, hx_I.1], by linarith [hu.2, hr₀]⟩))
            (by rw [h0w]; exact hxi_in)
          exact hδ₂_sub ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.1],
            ⟨by linarith [ht.1, hx_I.1], by linarith [ht.2, hr₀]⟩⟩ ⟨htw ▸ N6_4.mem_marks_left i, htw ▸ hxi_ne⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
      · have hxp : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) hx0.symm
        have hyp : 0 < y := hy_eq ▸ hpos hxp
        rw [if_neg hlt, N5_3.heights_right hw₀.1 k hyp.le]
        have hc : w₀.cum .right y = w₀.cum .right 0 := by
          change (∑ i : Fin w₀.right.length, if |(w₀.right.get i).1| ≤ y then (w₀.right.get i).2 else 0) =
            ∑ i : Fin w₀.right.length, if |(w₀.right.get i).1| ≤ 0 then (w₀.right.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hyp.le⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi_ne : (w₀.right.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          have hxi_ge0 : 0 ≤ (w₀.right.get i).1 := hw₀.1.2.2.2 i
          have hxi_in : (w₀.right.get i).1 ∈ Icc 0 y :=
            ⟨hxi_ge0, by rw [abs_of_nonneg hxi_ge0] at hle; linarith⟩
          have h0w : (Launch.mk w₀ q.chart q.arg).wall 0 = 0 := by
            unfold Launch.wall; change (value (q.chart (pt 0))).re = 0; rw [hq_0]; simp [value, pt]
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hxp.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, hr₀], by linarith [hu.2, hx_I.2]⟩))
            (by rw [h0w]; exact hxi_in)
          exact hδ₂_sub ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.2],
            ⟨by linarith [ht.1, hr₀], by linarith [ht.2, hx_I.2]⟩⟩ ⟨htw ▸ N6_4.mem_marks_right i, htw ▸ hxi_ne⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
  refine ⟨hA_v, hB_w, fun h => ?_, hG_id η hη_pos _ hA_v hmatch_v, hG_id η hη_pos _ hB_w hmatch_w⟩
  have hmid_sub : N.middle.inside ≤ hWin := N4_1.inside_le_hWin hN.2.1
  rw [N37_3.localField_id hN k v₀ (q.inPocket k h)]
  unfold Launch.localField Pocket.inPocket coordField
  rw [← N21_2.pullAdd_id_restrict hmid_sub,
    N4_6FieldCompose.pullAdd_comp hpf.1 hpf.2.2.1 hpf.2.1 (continuousOn_const.mul hpf.2.2.2.2.1)
      differentiableOn_id (injOn_id _) (fun z hz => hmid_sub hz) continuousOn_const]
  exact N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) (fun _ _ => by ring)

/-- **Intermediate-chart launch for two-angle opening**: given `U` (simple half-chord avoiding `Ioi 0`),
`γ₀ := U.through (semiNest η).inner.edge.trace`, `q_U := incident U 1`, and `q_γ := incident (radialExtend γ₀) 1`,
for ALL sufficiently small `η' > 0` (`η' < η₀`), the transition map `Ψ := InverseOn q_U.chart (closure half) ∘ q_γ.chart`
defines a valid `Launch` on `semiNest η'` for any ready word `v_U` matching `w_ref` at `0`, with:
- `Launch.localField (semiNest η') k (q_U.inPocket k h) = coordField (semiNest η').middle.inside (localCoord q_γ.chart) q_γ.arg (chi k) h`,
- and `(Launch.segment (semiNest η') M').map q_γ.chart = (M'.through (Ψ '' (semiNest η').inner.edge.trace)).map q_U.chart`! -/
theorem exists_intermediate_chart_launch {sd : Side} {k η : ℝ} (hk : 0 < k) (hη : 0 < η)
    {U : Curve} (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace sd.ray)
    {v_U w_ref : Word} (hv : v_U.ready) (hw_ref : w_ref = Word.adjacent (v_U.cum .left 0) (v_U.cum .right 0)) :
    let γ₀ := U.through (N6_3Nest.semiNest η).inner.edge.trace
    let q_U := incident U sd.sign
    let q_γ := incident (radialExtend γ₀) sd.sign
    let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
    let Ψ_arg : ℂ → ℝ := fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)
    let L : Launch := ⟨v_U, Ψ, Ψ_arg⟩
    ∃ η₀ > 0, ∀ η' : ℝ, 0 < η' → η' < η₀ →
      let N' := N6_3Nest.semiNest η'
      q_γ.chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) ∧
      L.valid N' ∧ (N37_3.idLaunch w_ref).matchesOn N' k L ∧
      (∀ h : HField, L.localField N' k (q_U.inPocket k h) =
        coordField N'.middle.inside (localCoord q_γ.chart) q_γ.arg (chi k) h) ∧
      (∀ M' : Curve, M'.start = pt 0 → M'.trace ⊆ closure half →
        (L.segment N' M').map q_γ.chart = (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart) ∧
      (∀ M' : Curve, halfChord M' → M'.Simple →
        (M'.map q_U.chart).through (q_γ.chart '' N'.inner.edge.trace) =
          (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart) ∧
      (∀ p₀ : Sph, p₀ ≠ pt 0 → ∃ η_p > 0, ∀ η'' : ℝ, 0 < η'' → η'' < min η₀ η_p →
        p₀ ∉ Ψ '' closure (onSphere (N6_3Nest.semiNest η'').inner.inside)) := by
  intro γ₀ q_U q_γ Ψ Ψ_arg L
  obtain ⟨hU's, hU'h, hU'opp, η₁, hη₁, hη₁_le, htr_iff, hop_iff⟩ := radialExtend_geom hη hUs hUh hUopp
  have hsd_opp_opp : sd.opp.opp = sd := by cases sd <;> rfl
  obtain ⟨-, hqU, hqU_s, -, -, hqU_0, hqU_1, hbaseU', hbankU'⟩ :=
    incident_side_of_free (s := sd.opp) hUs hUh (hsd_opp_opp ▸ hUopp)
  obtain ⟨-, hqγ, hqγ_s, -, -, hqγ_0, hqγ_1, hbaseγ', hbankγ'⟩ :=
    incident_side_of_free (s := sd.opp) hU's hU'h (hsd_opp_opp ▸ hU'opp)
  rw [hsd_opp_opp] at hqU_s hbaseU' hqγ_s hbaseγ'
  have hqU_pc := hqU.2.2.2.2.1.1.1.2; have hqU_pi := hqU.2.2.2.2.1.2
  have hqγ_pc := hqγ.2.2.2.2.1.1.1.2; have hqγ_pi := hqγ.2.2.2.2.1.2
  have hpfU := N4_5J.pocket_facts hqU
  have hpfγ := N4_5J.pocket_facts hqγ
  have hbaseU : q_U.chart '' sd.physicalRay = sd.physicalRay := by
    have := hbaseU'; unfold Pocket.base bank at this; rwa [hqU_s] at this
  have hbaseγ : q_γ.chart '' sd.physicalRay = sd.physicalRay := by
    have := hbaseγ'; unfold Pocket.base bank at this; rwa [hqγ_s] at this
  have hbankU : q_U.chart '' sd.opp.physicalRay = U.openTrace := hbankU'
  have hbankγ : q_γ.chart '' sd.opp.physicalRay = (radialExtend γ₀).openTrace := hbankγ'
  -- Choose `r₁ > 0` so `q_γ.chart '' (pt '' cdisk r₁) ⊆ pt '' (ball 0 η₁ ∩ Hbar)`!
  have hO_ball : IsOpen (pt '' ball (0 : ℂ) η₁) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hc0 : ContinuousWithinAt (fun z : ℂ => q_γ.chart (pt z)) Hbar 0 :=
    hqγ_pc.comp_continuousWithinAt OnePoint.continuous_coe.continuousWithinAt (fun z hz => N1_1.pt_mem_cl hz)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.1 (hc0 (hO_ball.mem_nhds ⟨0, mem_ball_self hη₁, hqγ_0.symm⟩))
  -- Show `q_γ.chart '' (pt '' halfDisk r₁) ⊆ onSphere q_U.dom` by connectedness!
  have hγ_into_qU : ∀ z ∈ halfDisk r₁, localCoord q_γ.chart z ∈ points q_U.dom := by
    have hsub_off : localCoord q_γ.chart '' halfDisk r₁ ⊆ H \ U.finiteTrace := by
      rintro _ ⟨z, hz, rfl⟩
      have hzd : localCoord q_γ.chart z ∈ points q_γ.dom := hpfγ.2.2.2.1 ▸ ⟨z, hz.1, rfl⟩
      have hpt_z : pt (localCoord q_γ.chart z) = q_γ.chart (pt z) := by
        have hne : q_γ.chart (pt z) ≠ pole := fun hp => by
          obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
        exact N17_2Chart.pt_value hne
      have hz_b : localCoord q_γ.chart z ∈ ball (0 : ℂ) η₁ := by
        obtain ⟨w, hw, hwq⟩ := hr₁_sub ⟨by simpa [mem_ball_zero_iff] using hz.2, hz.1.le⟩
        rwa [← OnePoint.coe_injective (hpt_z.trans hwq.symm)]
      refine ⟨(N4_5ZR.pocket_sub_offTr hqγ hzd).1, fun hm => (N4_5ZR.pocket_sub_offTr hqγ hzd).2 ?_⟩
      exact (htr_iff _ hz_b).2 hm
    have hmeet : (localCoord q_γ.chart '' halfDisk r₁ ∩ points q_U.dom).Nonempty := by
      have hx_ray : sd.sign * (r₁ / 2) ∈ sd.ray := by
        show 0 < sd.sign * (sd.sign * (r₁ / 2)); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact half_pos hr₁
      have hqm : q_γ.chart (realPt (sd.sign * (r₁ / 2))) ∈ sd.physicalRay :=
        hbaseγ ▸ ⟨realPt (sd.sign * (r₁ / 2)), ⟨_, hx_ray, rfl⟩, rfl⟩
      obtain ⟨y₀, hy₀, hy₀q⟩ := hqm
      have hU_cl : IsClosed U.finiteTrace := (N9_8.isClosed_trace U).preimage OnePoint.continuous_coe
      have hy₀_off : (y₀ : ℂ) ∉ U.finiteTrace := fun hm => Set.disjoint_left.1 hUopp hm hy₀
      obtain ⟨δ_y, hδy, hδy_b⟩ := Metric.isOpen_iff.1 hU_cl.isOpen_compl (y₀ : ℂ) hy₀_off
      have hball_dom : ball (y₀ : ℂ) δ_y ∩ H ⊆ points q_U.dom := by
        have hmeetU : (ball (y₀ : ℂ) δ_y ∩ H ∩ points q_U.dom).Nonempty := by
          obtain ⟨_, ⟨x_u, hxu, rfl⟩, hqxu⟩ := hbaseU.symm ▸ (⟨y₀, hy₀, rfl⟩ : realPt y₀ ∈ sd.physicalRay)
          have hO' : IsOpen (pt '' ball (y₀ : ℂ) δ_y) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
          have hcU : ContinuousWithinAt (fun z : ℂ => q_U.chart (pt z)) H (x_u : ℂ) :=
            (hqU_pc.mono subset_closure).comp OnePoint.continuous_coe.continuousWithinAt (fun z hz => ⟨z, hz, rfl⟩)
          obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1 (hcU (hO'.mem_nhds ⟨y₀, mem_ball_self hδy, hqxu.symm⟩))
          set w₁ := (x_u : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I
          have hw₁H : w₁ ∈ H := by simp [w₁, H, hε]
          obtain ⟨u, hu, huq⟩ := hεb ⟨by
            rw [dist_eq_norm, show w₁ - (x_u : ℂ) = ((ε / 2 : ℝ) : ℂ) * Complex.I by dsimp [w₁]; ring,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε), Complex.norm_I, mul_one]; linarith, hw₁H⟩
          have hu_d : u ∈ points q_U.dom := by
            obtain ⟨v', hv', hv'e⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨w₁, hw₁H, rfl⟩
            rwa [← OnePoint.coe_injective (huq.trans hv'e.symm)] at hv'
          exact ⟨u, ⟨hu, (N4_5ZR.pocket_sub_offTr hqU hu_d).1⟩, hu_d⟩
        obtain ⟨w, hw1, hw2⟩ := hmeetU
        have hcomp_eq : connectedComponentIn (H \ U.finiteTrace) w = points q_U.dom := by
          have hsub_c : onSphere q_U.dom = connectedComponentIn (half \ U.trace) (pt w) :=
            (hqU.2.2.2.1.2.connectedComponentIn_eq ⟨w, hw2, rfl⟩).symm
          ext u; constructor
          · intro hu
            have him : pt '' connectedComponentIn (H \ U.finiteTrace) w ⊆ connectedComponentIn (half \ U.trace) (pt w) :=
              (isConnected_connectedComponentIn_iff.2 (N4_5ZR.pocket_sub_offTr hqU hw2)).image pt
                OnePoint.continuous_coe.continuousOn |>.subset_connectedComponentIn
                ⟨w, mem_connectedComponentIn (N4_5ZR.pocket_sub_offTr hqU hw2), rfl⟩
                (by rintro _ ⟨v', hv', rfl⟩; have := connectedComponentIn_subset _ _ hv'; exact ⟨⟨v', this.1, rfl⟩, this.2⟩)
            have hu' := him ⟨u, hu, rfl⟩; rw [← hsub_c] at hu'
            obtain ⟨v', hv', hvu⟩ := hu'; rwa [← OnePoint.coe_injective hvu]
          · intro hu
            have hdom_c : IsConnected (points q_U.dom) := by
              rw [← hpfU.2.2.2.1]
              exact ⟨⟨_, ⟨Complex.I, by simp [H], rfl⟩⟩, InteractingSLE.convex_H.isPreconnected.image _ hpfU.1.continuousOn⟩
            exact hdom_c.subset_connectedComponentIn hw2 (fun v' hv' => N4_5ZR.pocket_sub_offTr hqU hv') hu
        rw [← hcomp_eq]
        exact ⟨⟨w, hw1⟩, ((convex_ball _ _).inter InteractingSLE.convex_H).isPreconnected⟩.subset_connectedComponentIn
          hw1 (fun z ⟨hz1, hz2⟩ => ⟨hz2, hδy_b hz1⟩)
      have hcγ : ContinuousWithinAt (fun z : ℂ => q_γ.chart (pt z)) H ((sd.sign * (r₁ / 2) : ℝ) : ℂ) :=
        (hqγ_pc.mono subset_closure).comp OnePoint.continuous_coe.continuousWithinAt (fun z hz => ⟨z, hz, rfl⟩)
      have hO' : IsOpen (pt '' ball (y₀ : ℂ) δ_y) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
      obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1 (hcγ (hO'.mem_nhds ⟨y₀, mem_ball_self hδy, hy₀q⟩))
      set τ := min (ε / 2) (r₁ / 4)
      have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
      set w₁ := ((sd.sign * (r₁ / 2) : ℝ) : ℂ) + (τ : ℂ) * Complex.I
      have hw₁_hd : w₁ ∈ halfDisk r₁ := by
        refine ⟨by simp [w₁, hτ0], ?_⟩
        rw [mem_ball_zero_iff]
        have habs : |sd.sign * (r₁ / 2)| = r₁ / 2 := by
          rw [abs_mul, abs_of_pos (half_pos hr₁)]; cases sd <;> simp [Side.sign]
        calc ‖w₁‖ ≤ ‖((sd.sign * (r₁ / 2) : ℝ) : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = r₁ / 2 + τ := by simp [Complex.norm_real, habs, abs_of_pos hτ0]
          _ < r₁ := by linarith [min_le_right (ε / 2) (r₁ / 4)]
      obtain ⟨u, hu, huq⟩ := hεb ⟨by
        rw [dist_eq_norm, show w₁ - ((sd.sign * (r₁ / 2) : ℝ) : ℂ) = (τ : ℂ) * Complex.I by dsimp [w₁]; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0, Complex.norm_I, mul_one]
        linarith [min_le_left (ε / 2) (r₁ / 4)], hw₁_hd.1⟩
      have hu_eq : localCoord q_γ.chart w₁ = u := by change value (q_γ.chart (pt w₁)) = u; rw [← huq]; rfl
      have huH : u ∈ H := hu_eq ▸ (N4_5ZR.pocket_sub_offTr hqγ (hpfγ.2.2.2.1 ▸ ⟨w₁, hw₁_hd.1, rfl⟩)).1
      exact ⟨u, ⟨w₁, hw₁_hd, hu_eq⟩, hball_dom ⟨hu, huH⟩⟩
    obtain ⟨w, hw1, hw2⟩ := hmeet
    have hcomp_eq : connectedComponentIn (H \ U.finiteTrace) w = points q_U.dom := by
      have hsub_c : onSphere q_U.dom = connectedComponentIn (half \ U.trace) (pt w) :=
        (hqU.2.2.2.1.2.connectedComponentIn_eq ⟨w, hw2, rfl⟩).symm
      ext u; constructor
      · intro hu
        have him : pt '' connectedComponentIn (H \ U.finiteTrace) w ⊆ connectedComponentIn (half \ U.trace) (pt w) :=
          (isConnected_connectedComponentIn_iff.2 (N4_5ZR.pocket_sub_offTr hqU hw2)).image pt
            OnePoint.continuous_coe.continuousOn |>.subset_connectedComponentIn
            ⟨w, mem_connectedComponentIn (N4_5ZR.pocket_sub_offTr hqU hw2), rfl⟩
            (by rintro _ ⟨v', hv', rfl⟩; have := connectedComponentIn_subset _ _ hv'; exact ⟨⟨v', this.1, rfl⟩, this.2⟩)
        have hu' := him ⟨u, hu, rfl⟩; rw [← hsub_c] at hu'
        obtain ⟨v', hv', hvu⟩ := hu'; rwa [← OnePoint.coe_injective hvu]
      · intro hu
        have hdom_c : IsConnected (points q_U.dom) := by
          rw [← hpfU.2.2.2.1]
          exact ⟨⟨_, ⟨Complex.I, by simp [H], rfl⟩⟩, InteractingSLE.convex_H.isPreconnected.image _ hpfU.1.continuousOn⟩
        exact hdom_c.subset_connectedComponentIn hw2 (fun v' hv' => N4_5ZR.pocket_sub_offTr hqU hv') hu
    have hhd_conn : IsPreconnected (halfDisk r₁) :=
      (InteractingSLE.convex_H.inter (convex_ball (0 : ℂ) r₁)).isPreconnected
    intro z hz
    rw [← hcomp_eq]
    exact ⟨⟨w, hw1⟩, hhd_conn.image _ (hpfγ.1.continuousOn.mono fun u hu => hu.1)⟩.subset_connectedComponentIn
      hw1 hsub_off ⟨z, hz, rfl⟩
  -- `q_γ.chart` maps `closure (pt '' halfDisk (r₁ / 2))` into `q_U.chart '' closure half`,
  -- maps `(-r₁/2, 0)` into `U.openTrace = q_U.chart '' Side.left.physicalRay` and `(0, r₁/2)` into `Side.right.physicalRay`!
  have hΨ_real : ∀ x ∈ Ioo (-(r₁ / 2)) (r₁ / 2), ∃ y : ℝ, Ψ (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨0, ?_, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩
      change InverseOn q_U.chart (closure half) (q_γ.chart (pt 0)) = pt 0
      rw [hqγ_0, ← hqU_0, N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half]
    rcases N4_5H.ray_cases sd hx0 with hsd | hopp
    · have hm : q_γ.chart (realPt x) ∈ sd.physicalRay := hbaseγ ▸ ⟨realPt x, ⟨x, hsd, rfl⟩, rfl⟩
      rw [← hbaseU] at hm; obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hm
      refine ⟨y, ?_, fun hx_n => ?_, fun hx_p => ?_⟩
      · change InverseOn q_U.chart (closure half) (q_γ.chart (realPt x)) = realPt y
        rw [← hqy, N6_6Branch.inverse_at hqU (N9_8.realPt_mem_closure_half y)]
      · cases sd <;> simp [Side.ray, Side.sign] at hsd hy <;> linarith
      · cases sd <;> simp [Side.ray, Side.sign] at hsd hy <;> linarith
    · have hm : q_γ.chart (realPt x) ∈ (radialExtend γ₀).openTrace := hbankγ ▸ ⟨realPt x, ⟨x, hopp, rfl⟩, rfl⟩
      have hxb : dist (x : ℂ) 0 < r₁ := by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
      obtain ⟨w, hw, hwq⟩ := hr₁_sub ⟨hxb, by simp [Hbar]⟩
      have hmU : q_γ.chart (realPt x) ∈ U.openTrace := by rw [← hwq] at hm ⊢; exact (hop_iff w hw).1 hm
      rw [← hbankU] at hmU; obtain ⟨_, ⟨y, hy, rfl⟩, hqy⟩ := hmU
      refine ⟨y, ?_, fun hx_n => ?_, fun hx_p => ?_⟩
      · change InverseOn q_U.chart (closure half) (q_γ.chart (realPt x)) = realPt y
        rw [← hqy, N6_6Branch.inverse_at hqU (N9_8.realPt_mem_closure_half y)]
      · cases sd <;> simp [Side.ray, Side.sign, Side.opp] at hopp hy <;> linarith
      · cases sd <;> simp [Side.ray, Side.sign, Side.opp] at hopp hy <;> linarith
  -- `Ψ` is holomorphic & injective on `halfDisk (r₁ / 2)`, continuous on `cdisk (r₁ / 2)`, real on `(-r₁/2, r₁/2)`,
  -- and `Ψ_arg` is a lift on `halfDisk (r₁ / 2)` tending to `0` at EVERY `x ∈ (-r₁/2, r₁/2)` (by `N15_4.chart_reflection`!)!
  have hcl_into_qU : MapsTo q_γ.chart (pt '' N6_3Nest.cdisk (r₁ / 2)) (q_U.chart '' closure half) := by
    rw [N6_6Branch.closed_image hqU, ← N6_3Nest.closure_semi (half_pos hr₁)]
    have h1 : q_γ.chart '' (pt '' halfDisk (r₁ / 2)) ⊆ onSphere q_U.dom := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, (mem_ball_zero_iff.1 hz.2).trans (by linarith)⟩
      have hne : q_γ.chart (pt z) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      rw [← N17_2Chart.pt_value hne]; exact ⟨_, hγ_into_qU z hz1, rfl⟩
    intro y hy
    have hsub_cl : closure (pt '' halfDisk (r₁ / 2)) ⊆ closure half :=
      closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩)
    exact closure_mono h1 ((hqγ_pc.mono hsub_cl).image_closure_subset_closure_image (mem_image_of_mem _ hy))
  have hinvU_c : ContinuousOn (InverseOn q_U.chart (closure half)) (q_U.chart '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hqU_pc hqU_pi
  have hinvU_i : InjOn (InverseOn q_U.chart (closure half)) (q_U.chart '' closure half) := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    rw [N6_6Branch.inverse_at hqU hz₁, N6_6Branch.inverse_at hqU hz₂] at heq; rw [heq]
  have hΨ_cont_cd : ContinuousOn (localCoord Ψ) (N6_3Nest.cdisk (r₁ / 2)) := by
    intro z hz
    have hc1 : ContinuousWithinAt (fun w : ℂ => Ψ (pt w)) (N6_3Nest.cdisk (r₁ / 2)) z :=
      (hinvU_c.comp (hqγ_pc.mono (by rw [← N6_3Nest.closure_semi (half_pos hr₁)]; exact closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu.1, rfl⟩)))
        hcl_into_qU).comp_continuousWithinAt OnePoint.continuous_coe.continuousWithinAt (fun w hw => ⟨w, hw, rfl⟩)
    have hne : Ψ (pt z) ≠ pole := fun hp => by
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU ⟨z, hz, rfl⟩
      have hζp : ζ = pole := by
        change InverseOn q_U.chart (closure half) (q_γ.chart (pt z)) = pole at hp
        rwa [← hζq, N6_6Branch.inverse_at hqU hζ] at hp
      have hγp : q_γ.chart (pt z) = pole := by rw [← hζq, hζp, hqU_1]
      exact OnePoint.coe_ne_infty z (hqγ_pi (N1_1.pt_mem_cl hz.1) N17_2Chart.pole_mem (hγp.trans hqγ_1.symm))
    exact (SphereRiemann.continuousAt_value hne).comp_continuousWithinAt hc1
  have hΨ_maps_hd : MapsTo (localCoord Ψ) (halfDisk (r₁ / 2)) H := fun z hz => by
    have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, (mem_ball_zero_iff.1 hz.2).trans (by linarith)⟩
    have hzd : localCoord q_γ.chart z ∈ points q_U.dom := hγ_into_qU z hz1
    obtain ⟨ζ, hζH, hζeq⟩ := hpfU.2.2.2.1.symm ▸ hzd
    have hneγ : q_γ.chart (pt z) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hneU : q_U.chart (pt ζ) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hqeq : q_γ.chart (pt z) = q_U.chart (pt ζ) := by
      rw [← N17_2Chart.pt_value hneγ, ← N17_2Chart.pt_value hneU, hζeq]
    change (value (InverseOn q_U.chart (closure half) (q_γ.chart (pt z)))).im > 0
    rw [hqeq, N6_6Branch.inverse_at hqU (subset_closure ⟨ζ, hζH, rfl⟩)]; simpa [value, pt] using hζH
  have hΨ_diff_hd : DifferentiableOn ℂ (localCoord Ψ) (halfDisk (r₁ / 2)) := by
    intro z hz
    have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, (mem_ball_zero_iff.1 hz.2).trans (by linarith)⟩
    have hzd : localCoord q_γ.chart z ∈ points q_U.dom := hγ_into_qU z hz1
    obtain ⟨ζ, hζH, hζeq⟩ := hpfU.2.2.2.1.symm ▸ hzd
    have hda_U : DifferentiableAt ℂ (localCoord q_U.chart) ζ := (hpfU.1 ζ hζH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζH)
    have hda_γ : DifferentiableAt ℂ (localCoord q_γ.chart) z := (hpfγ.1 z hz.1).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz.1)
    have hcont_inv : ContinuousAt (localCoord (InverseOn q_U.chart (closure half))) (localCoord q_γ.chart z) := by
      have hc1 := hinvU_c.continuousAt (by rw [N6_6Branch.closed_image hqU]; exact Filter.mem_of_superset ((isOpen_onSphere q_U.dom).mem_nhds ⟨_, hzd, rfl⟩) subset_closure)
      have hneU : q_U.chart (pt ζ) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hne_i : InverseOn q_U.chart (closure half) (pt (localCoord q_γ.chart z)) ≠ pole := by
        rw [← hζeq, N17_2Chart.pt_value hneU, N6_6Branch.inverse_at hqU (subset_closure ⟨ζ, hζH, rfl⟩)]; exact OnePoint.coe_ne_infty ζ
      exact (SphereRiemann.continuousAt_value hne_i).comp (hc1.comp OnePoint.continuous_coe.continuousAt)
    have hleft : LeftInvOn (localCoord (InverseOn q_U.chart (closure half))) (localCoord q_U.chart) H := fun u hu => by
      have hne : q_U.chart (pt u) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      show value (InverseOn q_U.chart (closure half) (pt (value (q_U.chart (pt u))))) = u
      rw [N17_2Chart.pt_value hne, N6_6Branch.inverse_at hqU (subset_closure ⟨u, hu, rfl⟩)]; rfl
    have hright : RightInvOn (localCoord (InverseOn q_U.chart (closure half))) (localCoord q_U.chart) (points q_U.dom) := fun v' hv' => by
      obtain ⟨u, hu, rfl⟩ := hpfU.2.2.2.1.symm ▸ hv'; rw [hleft hu]
    have hinv_hd : HasDerivAt (localCoord (InverseOn q_U.chart (closure half))) (deriv (localCoord q_U.chart) ζ)⁻¹ (localCoord q_γ.chart z) :=
      HasDerivAt.of_local_left_inverse hcont_inv (by rw [← hζeq, hleft hζH]; exact hda_U.hasDerivAt)
        (Filter.eventually_of_mem (q_U.dom.isOpen.mem_nhds hzd) fun v' hv' => hright hv')
    have heq_nb : localCoord Ψ =ᶠ[𝓝 z] (localCoord (InverseOn q_U.chart (closure half)) ∘ localCoord q_γ.chart) := by
      filter_upwards [(N26_2.isOpen_halfDisk (r₁ / 2)).mem_nhds hz] with u hu
      have hneγ : q_γ.chart (pt u) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu.1, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      change value (InverseOn q_U.chart (closure half) (q_γ.chart (pt u))) =
        value (InverseOn q_U.chart (closure half) (pt (value (q_γ.chart (pt u)))))
      rw [N17_2Chart.pt_value hneγ]
    exact ((hinv_hd.comp z hda_γ.hasDerivAt).congr_of_eventuallyEq heq_nb).differentiableAt.differentiableWithinAt
  have hΨ_inj_hd : InjOn (localCoord Ψ) (halfDisk (r₁ / 2)) := fun z₁ hz₁ z₂ hz₂ heq => by
    have hne : ∀ z ∈ halfDisk (r₁ / 2), Ψ (pt z) ≠ pole := fun z hz hp => by
      have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, (mem_ball_zero_iff.1 hz.2).trans (by linarith)⟩
      obtain ⟨ζ, hζH, hζeq⟩ := hpfU.2.2.2.1.symm ▸ hγ_into_qU z hz1
      have hneγ : q_γ.chart (pt z) ≠ pole := fun h => by
        obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans h)
      have hneU : q_U.chart (pt ζ) ≠ pole := fun h => by
        obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans h)
      change InverseOn q_U.chart (closure half) (q_γ.chart (pt z)) = pole at hp
      rw [← N17_2Chart.pt_value hneγ, ← hζeq, N17_2Chart.pt_value hneU,
        N6_6Branch.inverse_at hqU (subset_closure ⟨ζ, hζH, rfl⟩)] at hp
      exact OnePoint.coe_ne_infty ζ hp
    have h1 : Ψ (pt z₁) = Ψ (pt z₂) := by rw [← N17_2Chart.pt_value (hne z₁ hz₁), ← N17_2Chart.pt_value (hne z₂ hz₂), heq]
    have h2 : q_γ.chart (pt z₁) = q_γ.chart (pt z₂) :=
      hinvU_i (hcl_into_qU ⟨z₁, halfDisk_sub_cdisk _ hz₁, rfl⟩)
        (hcl_into_qU ⟨z₂, halfDisk_sub_cdisk _ hz₂, rfl⟩) h1
    exact OnePoint.coe_injective (hqγ_pi (subset_closure ⟨z₁, hz₁.1, rfl⟩) (subset_closure ⟨z₂, hz₂.1, rfl⟩) h2)
  -- `Ψ_arg` is a lift of `localCoord Ψ` on `halfDisk (r₁ / 2)` AND tends to `0` on `(-r₁ / 2, r₁ / 2)`!
  have hΨ_lift : Lift (halfDisk (r₁ / 2)) (localCoord Ψ) Ψ_arg := by
    refine ⟨(hpfγ.2.2.2.2.1.mono fun z hz => hz.1).sub (hpfU.2.2.2.2.1.comp hΨ_diff_hd.continuousOn hΨ_maps_hd), fun z hz => ?_⟩
    set ζ := localCoord Ψ z
    have hζH : ζ ∈ H := hΨ_maps_hd hz
    have hqζ : localCoord q_U.chart ζ = localCoord q_γ.chart z := by
      have hz1 : z ∈ halfDisk r₁ := ⟨hz.1, (mem_ball_zero_iff.1 hz.2).trans (by linarith)⟩
      obtain ⟨ζ', hζ'H, hζ'eq⟩ := hpfU.2.2.2.1.symm ▸ hγ_into_qU z hz1
      have hneγ : q_γ.chart (pt z) ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, hz.1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hneU : q_U.chart (pt ζ') ≠ pole := fun hp => by
        obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ', hζ'H, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
      have hζeq' : ζ = ζ' := by
        change value (InverseOn q_U.chart (closure half) (q_γ.chart (pt z))) = ζ'
        rw [← N17_2Chart.pt_value hneγ, ← hζ'eq, N17_2Chart.pt_value hneU,
          N6_6Branch.inverse_at hqU (subset_closure ⟨ζ', hζ'H, rfl⟩)]; rfl
      rw [hζeq', hζ'eq]
    have hda_U := (hpfU.1 ζ hζH).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hζH)
    have hda_Ψ := (hΨ_diff_hd z hz).differentiableAt ((N26_2.isOpen_halfDisk (r₁ / 2)).mem_nhds hz)
    have hcomp_eq : (localCoord q_U.chart ∘ localCoord Ψ) =ᶠ[𝓝 z] localCoord q_γ.chart := by
      filter_upwards [(N26_2.isOpen_halfDisk (r₁ / 2)).mem_nhds hz] with u hu
      have hu1 : u ∈ halfDisk r₁ := ⟨hu.1, (mem_ball_zero_iff.1 hu.2).trans (by linarith)⟩
      obtain ⟨ζ', hζ'H, hζ'eq⟩ := hpfU.2.2.2.1.symm ▸ hγ_into_qU u hu1
      have hneγ : q_γ.chart (pt u) ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨u, hu.1, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      have hneU : q_U.chart (pt ζ') ≠ pole := fun hp => by
        obtain ⟨v', -, hv'⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ', hζ'H, rfl⟩; exact OnePoint.coe_ne_infty v' (hv'.trans hp)
      have h1 : localCoord Ψ u = ζ' := by
        change value (InverseOn q_U.chart (closure half) (q_γ.chart (pt u))) = ζ'
        rw [← N17_2Chart.pt_value hneγ, ← hζ'eq, N17_2Chart.pt_value hneU,
          N6_6Branch.inverse_at hqU (subset_closure ⟨ζ', hζ'H, rfl⟩)]; rfl
      simp only [Function.comp_apply, h1, hζ'eq]
    have hprod := ((hda_U.hasDerivAt.comp z hda_Ψ.hasDerivAt).congr_of_eventuallyEq hcomp_eq).deriv
    obtain ⟨hne_γ, harg_γ⟩ := hpfγ.2.2.2.2.2 z hz.1
    obtain ⟨hne_U, harg_U⟩ := hpfU.2.2.2.2.2 ζ hζH
    have hd_Ψ : deriv (localCoord Ψ) z = (deriv (localCoord q_U.chart) ζ)⁻¹ * deriv (localCoord q_γ.chart) z :=
      eq_inv_mul_of_mul_eq hne_U hprod
    rw [hd_Ψ]
    refine ⟨mul_ne_zero (inv_ne_zero hne_U) hne_γ, ?_⟩
    rw [norm_mul, norm_inv]
    have hcis_sub : cis (q_γ.arg z - q_U.arg ζ) = cis (q_γ.arg z) * (cis (q_U.arg ζ))⁻¹ := by
      unfold cis; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [show Ψ_arg z = q_γ.arg z - q_U.arg ζ from rfl, hcis_sub,
      show ((‖deriv (localCoord q_U.chart) ζ‖⁻¹ * ‖deriv (localCoord q_γ.chart) z‖ : ℝ) : ℂ) =
        ((‖deriv (localCoord q_U.chart) ζ‖ : ℂ))⁻¹ * (‖deriv (localCoord q_γ.chart) z‖ : ℂ) by push_cast; ring]
    calc (deriv (localCoord q_U.chart) ζ)⁻¹ * deriv (localCoord q_γ.chart) z
        = ((‖deriv (localCoord q_U.chart) ζ‖ : ℂ) * cis (q_U.arg ζ))⁻¹ * ((‖deriv (localCoord q_γ.chart) z‖ : ℂ) * cis (q_γ.arg z)) := by
            rw [← harg_U, ← harg_γ]
      _ = ((‖deriv (localCoord q_U.chart) ζ‖ : ℂ)⁻¹ * (‖deriv (localCoord q_γ.chart) z‖ : ℂ)) *
            (cis (q_γ.arg z) * (cis (q_U.arg ζ))⁻¹) := by rw [mul_inv]; ring
  -- By Schwarz reflection (`BasicsReflection`) of `localCoord Ψ` on `ball 0 (r₁ / 2)` + `N6_4.anchored_turn` from `r₁ / 4 > 0`:
  have hΨ_arg_0 : ∀ x ∈ Ioo (-(r₁ / 2)) (r₁ / 2), Tendsto Ψ_arg (𝓝[halfDisk (r₁ / 2)] (x : ℂ)) (𝓝 0) := by
    have hreg : ∀ x ∈ Ioo (-(r₁ / 2)) (r₁ / 2), N6_4.TurnRegular (localCoord Ψ) Ψ_arg x := fun x hx => by
      let ρ := min (x - (-(r₁ / 2))) ((r₁ / 2) - x)
      have hρ : 0 < ρ := lt_min (by linarith [hx.1]) (by linarith [hx.2])
      have hb_sub : ball (x : ℂ) ρ ∩ H ⊆ halfDisk (r₁ / 2) := fun z ⟨hz1, hz2⟩ => ⟨hz2, by
        rw [mem_ball_zero_iff]
        have h1 : ‖z - (x : ℂ)‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz1
        have h2 : |x| + ρ ≤ r₁ / 2 := by
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]; linarith [min_le_right (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
          · rw [abs_of_neg hx0]; linarith [min_le_left (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
        calc ‖z‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_le_insert' z (x : ℂ)
          _ < ρ + |x| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          _ ≤ r₁ / 2 := by linarith⟩
      have hcd_sub : Hbar ∩ ball (x : ℂ) ρ ⊆ N6_3Nest.cdisk (r₁ / 2) := fun z ⟨hz1, hz2⟩ => ⟨hz1, by
        have h1 : ‖z - (x : ℂ)‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz2
        have h2 : |x| + ρ ≤ r₁ / 2 := by
          rcases le_or_gt 0 x with hx0 | hx0
          · rw [abs_of_nonneg hx0]; linarith [min_le_right (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
          · rw [abs_of_neg hx0]; linarith [min_le_left (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
        calc ‖z‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_le_insert' z (x : ℂ)
          _ ≤ ρ + |x| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          _ ≤ r₁ / 2 := by linarith⟩
      have hreal_b : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → (localCoord Ψ z).im = 0 := fun z hz hz0 => by
        have hz_re : z.re ∈ Ioo (-(r₁ / 2)) (r₁ / 2) := by
          have h1 : |z.re - x| < ρ := (Complex.abs_re_le_norm (z - (x : ℂ))).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
          rw [abs_lt] at h1; constructor <;> linarith [min_le_left (x - (-(r₁ / 2))) ((r₁ / 2) - x), min_le_right (x - (-(r₁ / 2))) ((r₁ / 2) - x)]
        obtain ⟨y, hy, -, -⟩ := hΨ_real z.re hz_re
        rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hz0])]
        change (value (Ψ (realPt z.re))).im = 0; rw [hy]; simp [realPt, value, pt]
      obtain ⟨G, hGd, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension
        (hΨ_diff_hd.mono (by rw [inter_comm]; exact hb_sub)) (hΨ_cont_cd.mono hcd_sub) hreal_b
      have hGΨ : EqOn G (localCoord Ψ) (ball (x : ℂ) ρ ∩ H) := fun z hz => hGe ⟨hz.2.le, hz.1⟩
      refine ⟨ρ, hρ, G, ⟨hΨ_lift.1.mono hb_sub, fun z hz => hΨ_lift.2 z (hb_sub hz)⟩, hGd, hGΨ,
        fun z hz hz0 => by rw [hGe ⟨hz0.symm.le, hz⟩]; exact hreal_b z hz hz0,
        (hΨ_maps_hd.mono_left hb_sub).congr hGΨ.symm, (hΨ_inj_hd.mono hb_sub).congr hGΨ.symm⟩
    have hanc : Tendsto Ψ_arg (𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ))) (𝓝 0) := by
      have hx_ray : sd.sign * (r₁ / 4) ∈ sd.ray := by
        show 0 < sd.sign * (sd.sign * (r₁ / 4)); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; positivity
      have hx_in : sd.sign * (r₁ / 4) ∈ Ioo (-(r₁ / 2)) (r₁ / 2) := by
        cases sd <;> simp [Side.sign] <;> constructor <;> linarith
      obtain ⟨y, hy, hneg, hpos⟩ := hΨ_real (sd.sign * (r₁ / 4)) hx_in
      have hy_ray : y ∈ sd.ray := by
        cases sd with
        | right => simp [Side.ray, Side.sign] at *; exact hpos (by positivity)
        | left => simp [Side.ray, Side.sign] at *; exact hneg (by linarith)
      have h1 : Tendsto q_γ.arg (𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ))) (𝓝 0) := by
        have h := hqγ.2.2.2.2.2.2.2.2.2.2; rw [hqγ_s] at h; exact h _ hx_ray
      have h2 : Tendsto (localCoord Ψ) (𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ))) (𝓝[H] (y : ℂ)) := by
        have habs : |sd.sign * (r₁ / 4)| = r₁ / 4 := by
          rw [abs_mul, abs_of_pos (by positivity)]; cases sd <;> simp [Side.sign]
        have hmem_nh : halfDisk (r₁ / 2) ∈ 𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ)) :=
          Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds
            (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, habs]; linarith)))
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.eventually_of_mem hmem_nh fun z hz => hΨ_maps_hd hz⟩
        have hval : localCoord Ψ ((sd.sign * (r₁ / 4) : ℝ) : ℂ) = (y : ℂ) := by
          change value (Ψ (realPt (sd.sign * (r₁ / 4)))) = (y : ℂ); rw [hy]; rfl
        have hc := (hΨ_cont_cd ((sd.sign * (r₁ / 4) : ℝ) : ℂ) ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, habs]; linarith⟩).tendsto
        rw [hval] at hc
        exact hc.mono_left (nhdsWithin_mono_of_mem (Filter.mem_of_superset hmem_nh (halfDisk_sub_cdisk _)))
      have h3 : Tendsto (fun z => q_U.arg (localCoord Ψ z)) (𝓝[H] (((sd.sign * (r₁ / 4) : ℝ) : ℂ))) (𝓝 0) :=
        (by have h := hqU.2.2.2.2.2.2.2.2.2.2; rw [hqU_s] at h; exact h y hy_ray).comp h2
      simpa only [sub_zero] using h1.sub h3
    intro x hx
    have hx_in : sd.sign * (r₁ / 4) ∈ Ioo (-(r₁ / 2)) (r₁ / 2) := by
      cases sd <;> simp [Side.sign] <;> constructor <;> linarith
    exact (N6_4.anchored_turn hreg hx_in hanc x hx).mono_left
      (nhdsWithin_mono _ fun z hz => hz.1)
  -- Pick `η₀ > 0` small enough that `3 * η₀ < r₁ / 2` AND `L.wall '' Ioo (-3η₀) (3η₀)` avoids all nonzero marks of `v_U`!
  have hmk_v : (v_U.marks \ {0}).Finite := (N4_1.marks_finite v_U).subset diff_subset
  have hcont_w : ContinuousOn L.wall (Ioo (-(r₁ / 2)) (r₁ / 2)) :=
    Complex.continuous_re.continuousOn.comp
      (hΨ_cont_cd.comp Complex.continuous_ofReal.continuousOn fun x hx =>
        ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 hx).le⟩)
      (fun _ _ => mem_univ _)
  have h0_w : L.wall 0 = 0 := by
    obtain ⟨y, hy, -, -⟩ := hΨ_real 0 ⟨by linarith, by linarith⟩
    have : Ψ (pt 0) = pt 0 := by
      change InverseOn q_U.chart (closure half) (q_γ.chart (pt 0)) = pt 0
      rw [hqγ_0, ← hqU_0, N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half]
    show (value (Ψ (pt 0))).re = 0; rw [this]; simp [value, pt]
  obtain ⟨δ_m, hδm, hδm_sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont_w 0 ⟨by linarith, by linarith⟩) (hmk_v.isClosed.isOpen_compl.mem_nhds (by simp [h0_w])))
  refine ⟨min (r₁ / 2) δ_m / 4, by positivity, fun η' hη' hη'_lt => ?_⟩
  set N' := N6_3Nest.semiNest η'
  have hN' : N'.valid := N6_3Nest.semiNest_valid hη'
  have h3η' : 3 * η' < min (r₁ / 2) δ_m := by linarith
  have h3η'_r : 3 * η' < r₁ / 2 := h3η'.trans_le (min_le_left _ _)
  have h3η'_δ : 3 * η' < δ_m := h3η'.trans_le (min_le_right _ _)
  have hcl_sub_cd : closure (onSphere N'.outer.inside) ⊆ pt '' N6_3Nest.cdisk (r₁ / 2) := by
    have h1 : closure (onSphere N'.outer.inside) = pt '' N6_3Nest.cdisk (3 * η') := by
      simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap, onSphere] using N6_3Nest.closure_semi (show 0 < 3 * η' by linarith)
    rw [h1]; exact image_mono fun z hz => ⟨hz.1, hz.2.trans h3η'_r.le⟩
  have hout_sub_hd : points N'.outer.inside ⊆ halfDisk (r₁ / 2) := fun z hz => by
    have h1 : z ∈ halfDisk (3 * η') := by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hz
    exact ⟨h1.1, (mem_ball_zero_iff.1 h1.2).trans h3η'_r⟩
  have hflat_sub : N'.outer.flat ⊆ Ioo (-(r₁ / 2)) (r₁ / 2) := fun x hx => by
    have : x ∈ Icc (-(3 * η')) (3 * η') := by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat] using hx
    constructor <;> linarith [this.1, this.2]
  have hball_im : q_γ.chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hcl_sub_cd hy
    have hz_r1 : dist z 0 < r₁ := by rw [dist_zero_right]; linarith [hz.2]
    obtain ⟨w, hw, hwq⟩ := hr₁_sub ⟨hz_r1, hz.1⟩
    have hwH : w ∈ Hbar := N1_1.mem_closure_half (hwq ▸
      closure_mono (fun _ ⟨u, hu, hue⟩ => hue ▸ ⟨u, (N9_8.dom_subset hqγ hu).1, rfl⟩)
        (ChartChoice.chart_mem_closure hqγ.2.2.2.2.1 (N1_1.pt_mem_cl hz.1)))
    exact ⟨w, ⟨ball_subset_ball hη₁_le hw, hwH⟩, hwq⟩
  have hL_valid : L.valid N' := by
    have hwall_eq : ∀ x ∈ N'.outer.flat, Ψ (realPt x) = realPt (L.wall x) := fun x hx => by
      obtain ⟨y, hy, -, -⟩ := hΨ_real x (hflat_sub hx)
      have : L.wall x = y := by unfold Launch.wall; rw [hy]; simp [realPt, value, pt]
      rw [this, hy]
    have hwall_inj : InjOn L.wall N'.outer.flat := fun x₁ hx₁ x₂ hx₂ heq => by
      have h1 : Ψ (realPt x₁) = Ψ (realPt x₂) := (hwall_eq x₁ hx₁).trans ((congrArg realPt heq).trans (hwall_eq x₂ hx₂).symm)
      have h2 := hinvU_i (hcl_into_qU ⟨(x₁ : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 (hflat_sub hx₁)).le⟩, rfl⟩)
        (hcl_into_qU ⟨(x₂ : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 (hflat_sub hx₂)).le⟩, rfl⟩) h1
      exact N61_1.realPt_injective (hqγ_pi (N9_8.realPt_mem_closure_half x₁) (N9_8.realPt_mem_closure_half x₂) h2)
    have hwall_mono : StrictMonoOn L.wall N'.outer.flat := by
      have hflat_eq : N'.outer.flat = Icc (-(3 * η')) (3 * η') := by simp [N', N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat]
      rw [hflat_eq] at hwall_inj ⊢
      rcases (hcont_w.mono (hflat_eq ▸ hflat_sub)).strictMonoOn_of_injOn_Icc (by linarith) hwall_inj with hm | ha
      · exact hm
      · exfalso
        obtain ⟨y, hy, -, hyp⟩ := hΨ_real η' ⟨by linarith, by linarith⟩
        have h1 : L.wall η' = y := by unfold Launch.wall; rw [hy]; simp [realPt, value, pt]
        have := ha ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hη'
        linarith [h0_w, hyp hη']
    refine ⟨hv, by
        change InverseOn q_U.chart (closure half) (q_γ.chart (pt 0)) = pt 0
        rw [hqγ_0, ← hqU_0, N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half],
      (hinvU_c.comp (hqγ_pc.mono (closure_mono (N6_4.onSphere_sub_half hN'.2.2.1)))
        (hcl_into_qU.mono_left hcl_sub_cd)),
      (hinvU_i.comp (hqγ_pi.mono (closure_mono (N6_4.onSphere_sub_half hN'.2.2.1)))
        (hcl_into_qU.mono_left hcl_sub_cd)),
      fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hy
        have h1 : localCoord Ψ z ∈ H := hΨ_maps_hd (hout_sub_hd hz)
        have hne : Ψ (pt z) ≠ pole := fun hp => by
          obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd (subset_closure ⟨z, hz, rfl⟩))
          change InverseOn q_U.chart (closure half) (q_γ.chart (pt z)) = pole at hp
          rw [← hζq, N6_6Branch.inverse_at hqU hζ] at hp
          exact OnePoint.coe_ne_infty z (hqγ_pi (subset_closure ⟨z, (hout_sub_hd hz).1, rfl⟩) N17_2Chart.pole_mem
            (hζq.symm.trans ((congrArg q_U.chart hp).trans hqU_1) |>.trans hqγ_1.symm))
        rw [← N17_2Chart.pt_value hne]; exact ⟨_, h1, rfl⟩,
      fun ⟨y, hy, hp⟩ => by
        obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
        change InverseOn q_U.chart (closure half) (q_γ.chart y) = pole at hp
        rw [← hζq, N6_6Branch.inverse_at hqU hζ] at hp
        have hγp : q_γ.chart y = pole := by rw [← hζq, hp, hqU_1]
        have hyp : y = pole := hqγ_pi (closure_mono (N6_4.onSphere_sub_half hN'.2.2.1) hy) N17_2Chart.pole_mem (hγp.trans hqγ_1.symm)
        exact hN'.2.2.1.2.2.2.2.2.2.2 (hyp ▸ hy),
      hΨ_diff_hd.mono hout_sub_hd, ⟨hΨ_lift.1.mono hout_sub_hd, fun z hz => hΨ_lift.2 z (hout_sub_hd hz)⟩,
      hwall_mono, hwall_eq⟩
  have hmatch : (N37_3.idLaunch w_ref).matchesOn N' k L := by
    intro x hx
    have hx_I : x ∈ Ioo (-(3 * η')) (3 * η') := by simpa [N', N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
    have hx_r : x ∈ Ioo (-(r₁ / 2)) (r₁ / 2) := ⟨by linarith [hx_I.1], by linarith [hx_I.2]⟩
    have hx_d : dist x 0 < δ_m := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
    set y := L.wall x
    have hy_nm : y ≠ 0 → y ∉ v_U.marks := fun hne hm => hδm_sub ⟨hx_d, hx_r⟩ ⟨hm, hne⟩
    have hy_0 : y = 0 ↔ x = 0 := by
      constructor
      · intro hy0; by_contra hne
        obtain ⟨y', hy', hneg, hpos⟩ := hΨ_real x hx_r
        have : y = y' := by dsimp [y]; unfold Launch.wall; rw [hy']; simp [realPt, value, pt]
        rw [this] at hy0
        rcases lt_or_gt_of_ne hne with hn | hp <;> linarith [hneg hn, hpos hp]
      · intro hx0; rw [hx0]; exact h0_w
    have hw_eq : (N37_3.idLaunch w_ref).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
    refine ⟨?_, ⟨0, tendsto_const_nhds, (hΨ_arg_0 x hx_r).mono_left (nhdsWithin_mono _ hout_sub_hd)⟩, ?_⟩
    · rw [hw_eq]; constructor
      · intro hm
        have hx0 : x = 0 := by
          have : w_ref.marks = {0} := by
            rw [hw_ref]; ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
          rwa [this, mem_singleton_iff] at hm
        rw [hy_0.2 hx0]; exact mem_insert 0 _
      · intro hm; by_contra hne
        exact hy_nm (mt hy_0.1 (fun h0 => hne (h0 ▸ mem_insert 0 _))) hm
    · intro hnm; rw [hw_eq] at hnm ⊢
      have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
      have hy0 : y ≠ 0 := mt hy_0.1 hx0
      obtain ⟨y', hy', hneg, hpos⟩ := hΨ_real x hx_r
      have hy_eq : y = y' := by dsimp [y]; unfold Launch.wall; rw [hy']; simp [realPt, value, pt]
      rw [hw_ref, N6_3Nest.adj_heights]
      by_cases hlt : x < 0
      · have hyn : y < 0 := hy_eq ▸ hneg hlt
        rw [if_pos hlt, N5_3.heights_left hv.1 k hyn (fun i hi => hy_nm hy0 (Or.inr (Or.inl ⟨i, hi⟩)))]
        have hc : v_U.cum .left |y| = v_U.cum .left 0 := by
          change (∑ i : Fin v_U.left.length, if |(v_U.left.get i).1| ≤ |y| then (v_U.left.get i).2 else 0) =
            ∑ i : Fin v_U.left.length, if |(v_U.left.get i).1| ≤ |0| then (v_U.left.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans (by simp)⟩ rfl rfl
          by_contra hne0; simp only [abs_zero, not_le] at hne0
          have hxi_ne : (v_U.left.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          have hxi_le0 : (v_U.left.get i).1 ≤ 0 := hv.1.2.1 i
          have hxi_in : (v_U.left.get i).1 ∈ Icc y 0 :=
            ⟨by rw [abs_of_nonpos hxi_le0, abs_of_neg hyn] at hle; linarith, hxi_le0⟩
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hlt.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, hx_I.1], by linarith [hu.2, hr₁]⟩))
            (by rw [h0_w]; exact hxi_in)
          exact hδm_sub ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.1],
            ⟨by linarith [ht.1, hx_I.1], by linarith [ht.2, hr₁]⟩⟩ ⟨htw ▸ N6_4.mem_marks_left i, htw ▸ hxi_ne⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
      · have hxp : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) hx0.symm
        have hyp : 0 < y := hy_eq ▸ hpos hxp
        rw [if_neg hlt, N5_3.heights_right hv.1 k hyp.le]
        have hc : v_U.cum .right y = v_U.cum .right 0 := by
          change (∑ i : Fin v_U.right.length, if |(v_U.right.get i).1| ≤ y then (v_U.right.get i).2 else 0) =
            ∑ i : Fin v_U.right.length, if |(v_U.right.get i).1| ≤ 0 then (v_U.right.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hyp.le⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi_ne : (v_U.right.get i).1 ≠ 0 := fun h0 => by simp [h0] at hne0
          have hxi_ge0 : 0 ≤ (v_U.right.get i).1 := hv.1.2.2.2 i
          have hxi_in : (v_U.right.get i).1 ∈ Icc 0 y := ⟨hxi_ge0, by rw [abs_of_nonneg hxi_ge0] at hle; linarith⟩
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hxp.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, hr₁], by linarith [hu.2, hx_I.2]⟩))
            (by rw [h0_w]; exact hxi_in)
          exact hδm_sub ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.2],
            ⟨by linarith [ht.1, hr₁], by linarith [ht.2, hx_I.2]⟩⟩ ⟨htw ▸ N6_4.mem_marks_right i, htw ▸ hxi_ne⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
  refine ⟨hball_im, hL_valid, hmatch, fun h => ?_, fun M' hM'0 hM'tr => ?_, fun M' hM'h hM's => ?_, fun p₀ hp₀ => ?_⟩
  · -- Field identity: `L.localField N' k (q_U.inPocket k h) = coordField N'.middle.inside (localCoord q_γ.chart) q_γ.arg (chi k) h`!
    have hmid_sub_hd : points N'.middle.inside ⊆ halfDisk (r₁ / 2) :=
      (N4_1.middle_subset_outer hN').trans hout_sub_hd
    unfold Launch.localField Pocket.inPocket coordField
    rw [N4_6FieldCompose.pullAdd_comp hpfU.1 hpfU.2.2.1 hpfU.2.1 (continuousOn_const.mul hpfU.2.2.2.2.1)
      (hΨ_diff_hd.mono hmid_sub_hd) (hΨ_inj_hd.mono hmid_sub_hd) (hΨ_maps_hd.mono_left hmid_sub_hd)
      (continuousOn_const.mul (hΨ_lift.1.mono hmid_sub_hd))]
    refine N4_6FieldRead.pullAdd_congr_on h (fun z hz => ?_) (fun z _ => by simp only [L, Ψ_arg, Function.comp_apply]; ring)
    have hz1 : z ∈ halfDisk r₁ := ⟨(hmid_sub_hd hz).1, (mem_ball_zero_iff.1 (hmid_sub_hd hz).2).trans (by linarith)⟩
    obtain ⟨ζ, hζH, hζeq⟩ := hpfU.2.2.2.1.symm ▸ hγ_into_qU z hz1
    have hneγ : q_γ.chart (pt z) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hqγ.2.2.2.2.1.1.1.1.2.2.1.1 ⟨z, (hmid_sub_hd hz).1, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have hneU : q_U.chart (pt ζ) ≠ pole := fun hp => by
      obtain ⟨u, -, hu⟩ := hqU.2.2.2.2.1.1.1.1.2.2.1.1 ⟨ζ, hζH, rfl⟩; exact OnePoint.coe_ne_infty u (hu.trans hp)
    have h1 : localCoord Ψ z = ζ := by
      change value (InverseOn q_U.chart (closure half) (q_γ.chart (pt z))) = ζ
      rw [← N17_2Chart.pt_value hneγ, ← hζeq, N17_2Chart.pt_value hneU,
        N6_6Branch.inverse_at hqU (subset_closure ⟨ζ, hζH, rfl⟩)]; rfl
    simp only [Function.comp_apply, h1, hζeq]
  · -- Segment restoration: `(L.segment N' M').map q_γ.chart = (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart`
    -- and `(M'.map q_U.chart).through (q_γ.chart '' N'.inner.edge.trace) = (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart`!
    have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
    have hseg_tr : (M'.through (Ψ '' N'.inner.edge.trace)).trace ⊆ Ψ '' closure (onSphere N'.outer.inside) :=
      (N4_1.segment_trace_subset hN' hL_valid hM'0 hM'tr).trans (image_mono (N4_1.closure_inner_subset hN'))
    have hL_rest : (L.segment N' M').map Ψ = M'.through (Ψ '' N'.inner.edge.trace) :=
      N6_4.launch_restore hN' hL_valid hM'0 hM'tr
    have hL_tr : (L.segment N' M').trace ⊆ closure (onSphere N'.outer.inside) := by
      unfold Launch.segment
      have hK_im : IsCompact (Ψ '' closure (onSphere N'.outer.inside)) := hK_cl.image_of_continuousOn hL_valid.2.2.1
      rw [N4_1.trace_map_compact hK_im hseg_tr (N14_1.continuousOn_inverseOn hK_cl hL_valid.2.2.1 hL_valid.2.2.2.1)]
      rintro _ ⟨y, hy, rfl⟩; exact (N14_1.inverseOn_spec (hseg_tr hy)).1
    have hΨ_sub_cl : Ψ '' closure (onSphere N'.outer.inside) ⊆ closure half := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
      change InverseOn q_U.chart (closure half) (q_γ.chart y) ∈ closure half
      rw [← hζq, N6_6Branch.inverse_at hqU hζ]; exact hζ
    have hcomp_q : ∀ y ∈ closure (onSphere N'.outer.inside), q_U.chart (Ψ y) = q_γ.chart y := fun y hy => by
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
      change q_U.chart (InverseOn q_U.chart (closure half) (q_γ.chart y)) = q_γ.chart y
      rw [← hζq, N6_6Branch.inverse_at hqU hζ]
    rw [← hL_rest, N17_2Chart.map_map hK_cl isClosed_closure.isCompact hL_tr hL_valid.2.2.1
      (fun y hy => hΨ_sub_cl (mem_image_of_mem Ψ hy)) hqU_pc]
    exact (N17_2Chart.map_congr hL_tr (fun y hy => (hcomp_q y hy).symm))
  · have hΨ_sub_cl : Ψ '' closure (onSphere N'.outer.inside) ⊆ closure half := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
      change InverseOn q_U.chart (closure half) (q_γ.chart y) ∈ closure half
      rw [← hζq, N6_6Branch.inverse_at hqU hζ]; exact hζ
    have hcomp_q : ∀ y ∈ closure (onSphere N'.outer.inside), q_U.chart (Ψ y) = q_γ.chart y := fun y hy => by
      obtain ⟨ζ, hζ, hζq⟩ := hcl_into_qU (hcl_sub_cd hy)
      change q_U.chart (InverseOn q_U.chart (closure half) (q_γ.chart y)) = q_γ.chart y
      rw [← hζq, N6_6Branch.inverse_at hqU hζ]
    have h2 : (M'.map q_U.chart).through (q_γ.chart '' N'.inner.edge.trace) =
        (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart := by
      have hK_half : IsCompact (closure half) := isClosed_closure.isCompact
      obtain ⟨φ, hφm, -, hφs, hφ0, -, hrun_φ, hpart_φ⟩ :=
        N6_4.exists_map_clock hK_half hM'h.2.2 hqU_pc hqU_pi (N6_4.not_subsingleton_of_simple hM's)
      have hq_edge : q_γ.chart '' N'.inner.edge.trace = q_U.chart '' (Ψ '' N'.inner.edge.trace) := by
        rw [image_image]; refine image_congr fun y hy => ?_
        exact (hcomp_q y (N4_1.closure_inner_subset hN' (N37_3Ed.edge_subset_closure hN'.1 hy))).symm
      have hhit_iff : ∀ u : unitInterval, (M'.map q_U.chart).run (φ u) ∈ q_γ.chart '' N'.inner.edge.trace ↔
          M'.run u ∈ Ψ '' N'.inner.edge.trace := fun u => by
        rw [hrun_φ u, hq_edge]
        exact hqU_pi.mem_image_iff (hΨ_sub_cl.trans' (image_mono (N4_1.closure_inner_subset hN' |>.trans' (N37_3Ed.edge_subset_closure hN'.1))))
          (hM'h.2.2 ⟨u, u.2, rfl⟩)
      -- First hit time under strict-monotone clock `φ`: `firstTime (M'.map q_U.chart) (q_γ '' E) = φ (firstTime M' (Ψ '' E))`!
      set t_M := M'.firstTime (Ψ '' N'.inner.edge.trace)
      set t_M_I : unitInterval := ⟨t_M, N15_3G1Cut.firstTime_mem M' _⟩
      have hft_eq : (M'.map q_U.chart).firstTime (q_γ.chart '' N'.inner.edge.trace) = (φ t_M_I : ℝ) := by
        unfold Curve.firstTime
        have hS1 : {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace}.Nonempty := by
          have hmem := N4_1.segment_trace_subset hN' hL_valid hM'h.1 hM'h.2.2
          have hne_t : t_M < 1 := by
            -- `M'` starts at `pt 0 = Ψ (pt 0)` inside `Ψ '' N'.inner.inside` and finishes at `pole` outside `Ψ '' closure N'.inner.inside`!
            by_contra hge; push_neg at hge
            have ht1 : t_M = 1 := le_antisymm (N15_3G1Cut.firstTime_mem M' _).2 hge
            have htr_all : M'.trace ⊆ Ψ '' closure (onSphere N'.inner.inside) := by
              have hsub := N4_1.segment_trace_subset hN' hL_valid hM'h.1 hM'h.2.2
              rwa [Curve.through, ht1, N1_1.part_zero_one] at hsub
            exact hL_valid.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset hN') (htr_all (hM'h.2.1 ▸ ⟨1, unitInterval.one_mem, rfl⟩)))
          have hcl_E : IsClosed (Ψ '' N'.inner.edge.trace) :=
            ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn
              (hL_valid.2.2.1.mono ((N37_3Ed.edge_subset_closure hN'.1).trans (N4_1.closure_inner_subset hN')))).isClosed
          exact ⟨t_M, N15_3G1Cut.firstTime_mem M' _, by
            have hS' : {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace}.Nonempty := by
              by_contra hem; exact hne_t.ne (dif_neg hem)
            have hft : t_M = sInf {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace} := dif_pos hS'
            rw [hft]
            exact ((isClosed_Icc.inter (hcl_E.preimage_continuousOn (N1_2.continuousOn_run M'))).csInf_mem hS'
              ⟨0, fun _ h => h.1.1⟩).2⟩
        have hS2 : {s : ℝ | s ∈ unitInterval ∧ (M'.map q_U.chart).run s ∈ q_γ.chart '' N'.inner.edge.trace}.Nonempty := by
          obtain ⟨t, ht, htm⟩ := hS1
          exact ⟨φ ⟨t, ht⟩, (φ ⟨t, ht⟩).2, (hhit_iff ⟨t, ht⟩).2 htm⟩
        have hcl_E1 : IsClosed (Ψ '' N'.inner.edge.trace) :=
          ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn
            (hL_valid.2.2.1.mono ((N37_3Ed.edge_subset_closure hN'.1).trans (N4_1.closure_inner_subset hN')))).isClosed
        have hcl_E2 : IsClosed (q_γ.chart '' N'.inner.edge.trace) :=
          ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn
            (hqγ_pc.mono (((N37_3Ed.edge_subset_closure hN'.1).trans (N4_1.closure_inner_subset hN')).trans
              (closure_mono (N6_4.onSphere_sub_half hN'.2.2.1))))).isClosed
        have hm1 : M'.run t_M ∈ Ψ '' N'.inner.edge.trace := by
          have : t_M = sInf {t : ℝ | t ∈ unitInterval ∧ M'.run t ∈ Ψ '' N'.inner.edge.trace} := dif_pos hS1
          rw [this]
          exact ((isClosed_Icc.inter (hcl_E1.preimage_continuousOn (N1_2.continuousOn_run M'))).csInf_mem hS1
            ⟨0, fun _ h => h.1.1⟩).2
        rw [dif_pos hS2]
        refine le_antisymm (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨(φ t_M_I).2, (hhit_iff t_M_I).2 hm1⟩)
          (le_csInf hS2 fun s ⟨hsI, hsm⟩ => ?_)
        obtain ⟨u, hu⟩ := hφs ⟨s, hsI⟩
        have hum : M'.run u ∈ Ψ '' N'.inner.edge.trace := (hhit_iff u).1 (by rw [hu]; exact hsm)
        have hle_u : t_M_I ≤ u := by
          change t_M ≤ (u : ℝ); unfold t_M Curve.firstTime; rw [dif_pos hS1]
          exact csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨u.2, hum⟩
        have hle_φ := hφm.monotone hle_u
        simpa [hu] using hle_φ
      unfold Curve.through; rw [hft_eq, ← hpart_φ t_M_I]
    exact h2
  · -- For any `p₀ ≠ pt 0`, `Ψ '' closure (onSphere (semiNest η'').inner.inside)` avoids `p₀` for all small `η''`!
    have hΨ0 : Ψ (pt 0) = pt 0 := by
      change InverseOn q_U.chart (closure half) (q_γ.chart (pt 0)) = pt 0
      rw [hqγ_0, ← hqU_0, N6_6Branch.inverse_at hqU N6_6.pt_zero_mem_closure_half]
    have hcont0 : ContinuousWithinAt (fun z : ℂ => Ψ (pt z)) Hbar 0 := by
      have hcd_sub : pt '' (Hbar ∩ ball (0 : ℂ) (r₁ / 2)) ⊆ pt '' cdisk r₁ := by
        rintro _ ⟨z, ⟨hzH, hzB⟩, rfl⟩; exact ⟨z, ⟨hzH, by have := mem_ball_zero_iff.1 hzB; linarith⟩, rfl⟩
      have hcΨ : ContinuousOn Ψ (pt '' cdisk r₁) :=
        (N14_1.continuousOn_inverseOn isClosed_closure.isCompact hqU_pc hqU_pi).comp
          (hqγ_pc.mono (by rintro _ ⟨z, ⟨hzH, -⟩, rfl⟩; exact N1_1.pt_mem_cl hzH))
          (fun y hy => hcl_into_qU hy)
      have h0_mem : pt 0 ∈ pt '' cdisk r₁ := ⟨0, ⟨by simp [Hbar], by positivity⟩, rfl⟩
      exact (hcΨ (pt 0) h0_mem).comp_continuousWithinAt OnePoint.continuous_coe.continuousWithinAt
        (by filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₁))),
              self_mem_nhdsWithin] with z hzB hzH
            exact ⟨z, ⟨hzH, by have := mem_ball_zero_iff.1 hzB; linarith⟩, rfl⟩)
    obtain ⟨δ_p, hδp, hδp_sub⟩ := Metric.mem_nhdsWithin_iff.1
      (hcont0 ((isOpen_compl_singleton (x := p₀)).mem_nhds (by rw [hΨ0]; exact hp₀.symm)))
    refine ⟨δ_p / 2, half_pos hδp, fun η'' hη'' hη''_lt => ?_⟩
    rintro ⟨y, hy, rfl⟩
    have hy_cd : y ∈ pt '' (Hbar ∩ ball (0 : ℂ) δ_p) := by
      have hy_in : y ∈ closure (onSphere (N6_3Nest.semiNest η'').inner.inside) := hy
      have h1 : closure (onSphere (N6_3Nest.semiNest η'').inner.inside) ⊆ pt '' (Hbar ∩ closedBall (0 : ℂ) η'') := by
        -- `inner = semiCap η''`, so every point has `‖z‖ ≤ η'' < δ_p`!
        have hcomp : IsCompact (pt '' (Hbar ∩ closedBall (0 : ℂ) η'')) :=
          ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall).isCompact_of_subset_isCompact
            (isCompact_closedBall (0 : ℂ) η'') inter_subset_right |>.image OnePoint.continuous_coe
        exact closure_minimal (by
          rintro _ ⟨z, hz, rfl⟩
          have hz' : z ∈ halfDisk η'' := by simpa [N6_3Nest.semiNest, N6_3Nest.semiCap] using hz
          exact ⟨z, ⟨hz'.1.le, by simpa [mem_closedBall, dist_zero_right] using hz'.2.le⟩, rfl⟩) hcomp.isClosed
      obtain ⟨z, ⟨hzH, hzB⟩, rfl⟩ := h1 hy_in
      refine ⟨z, ⟨hzH, ?_⟩, rfl⟩
      rw [mem_ball_zero_iff]
      have hz_le : ‖z‖ ≤ η'' := by simpa [mem_closedBall, dist_zero_right] using hzB
      have hlt_dp : η'' < δ_p / 2 := lt_of_lt_of_le hη''_lt (min_le_right _ _)
      linarith
    obtain ⟨z, ⟨hzH, hzB⟩, rfl⟩ := hy_cd
    exact hδp_sub ⟨hzB, hzH⟩ rfl

end IGBlueprint.Lib.N7_4
