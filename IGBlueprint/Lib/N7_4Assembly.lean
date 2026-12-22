import IGBlueprint.Updates
import IGBlueprint.S03
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N7_1Core
import IGBlueprint.Lib.N7_2Root
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_4PassChart
import IGBlueprint.Lib.N7_4OnePass
import IGBlueprint.Lib.N7_4TwoWall

/-!
# Node 7.4, Module 12 (board draft): Complete Order-B assembly of `IGBlueprint.n7_4`

Proves strictly (standard axioms only, zero `sorry`) the complete reduction of `IGBlueprint.n7_4`
for ALL valid `endsOK` profiles (`p.one = some .left`, `p.one = some .right`, and `p.one = none`)
from exact `n7_2`, exact `n7_3`, `n3_2`, `n7_1`, and the single-pass upward exchange package
`UpPassExchange k`:
1. **`joint_eq_of_fst_and_given`** & **`exists_joint_of_given`**: existence and uniqueness of a
   joint probability measure on `X × Y` with prescribed first marginal `μ` and conditional kernel `K`.
2. **`given_map_snd`**, **`revEx`**, **`revEx_invol`**, **`map_revEx_eq_reverseLaw`**.
3. **`oneWall_left_balanced_of_exchange`** & **`oneWall_right_balanced_of_exchange`**:
   proves `p.balanced k (p.ordinaryLaw k)` for one-wall profiles via Order B
   (`upPass` → `n7_2` reversal to nonnegative `p₁.turned` → `downPass` = `upPass` leaving `0` →
   `n3_2`/`n7_1` reversal back + `N7_4PassChart.isBetween_of_exchange` + `N7_4PassChart.isBetween_push_pocket`
   + `N7_4ShieldUniq.betweenLaw_eq_inChart`).
4. **`twoWalls_balanced_of_exchange`**: proves `p.balanced k (p.ordinaryLaw k)` for two-wall
   profiles via Order B (`upPass .left` → `upPass .right` → `n7_2` reversal to nonnegative
   `p₂.turned` → `downPass .left` → `downPass .right` leaving `0` on both walls → `n3_2`/`n7_1`
   reversal back + `N7_4ShieldUniq.betweenLaw_eq_inChart`).
5. **`n7_4_of_exchange`**: dispatches on `p.one` and invokes `n7_4_of_balanced` to yield
   `0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

set_option maxHeartbeats 800000

/-- The set of curves whose trace avoids the physical open ray `s.physicalRay` is Borel-measurable. -/
theorem measurableSet_disjoint_ray (s : Side) :
    MeasurableSet {c : Curve | Disjoint c.trace s.physicalRay} := by
  have heq : {c : Curve | Disjoint c.trace s.physicalRay} =
      ⋂ n : ℕ, {c : Curve | Disjoint c.trace (realPt '' ((fun r : ℝ => s.sign * r) ''
        Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)))} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, Set.disjoint_left]
    constructor
    · intro hd n _ htr ⟨_, ⟨r, hr, rfl⟩, hre⟩
      have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr.1
      have hray : s.sign * r ∈ s.ray := by
        show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hrp
      exact hd htr ⟨s.sign * r, hray, hre⟩
    · intro hall _ htr ⟨x, hray, hre⟩
      have hx_pos : 0 < s.sign * x := hray
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (s.sign * x)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (s.sign * x)⁻¹
      let n := max n₁ n₂
      have hhi : s.sign * x ≤ (n : ℝ) + 1 := by
        have : (n₁ : ℝ) ≤ n := Nat.cast_le.2 (le_max_left _ _); linarith
      have hlo : 1 / ((n : ℝ) + 1) ≤ s.sign * x := by
        have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have : (s.sign * x)⁻¹ < (n : ℝ) + 1 := by
          have : (n₂ : ℝ) ≤ n := Nat.cast_le.2 (le_max_right _ _); linarith
        rw [div_le_iff₀ hnp]
        have h1 := mul_lt_mul_of_pos_left this hx_pos
        rw [mul_inv_cancel₀ hx_pos.ne'] at h1; linarith
      have hx_eq : s.sign * (s.sign * x) = x := by rw [← mul_assoc, N4_5G.sign_sq, one_mul]
      exact hall n htr ⟨x, ⟨s.sign * x, ⟨hlo, hhi⟩, hx_eq⟩, hre⟩
  rw [heq]
  exact MeasurableSet.iInter fun n => N4_1.measurableSet_disjoint_trace
    ((isCompact_Icc.image (continuous_const.mul continuous_id)).image
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal))

/-! ### 1. Exact joint-measure existence & uniqueness from `(marginal, Given)` -/

/-- Any two probability measures on `X × Y` with the same first marginal and the same conditional
kernel `K` are equal. -/
theorem joint_eq_of_fst_and_given {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {J₁ J₂ : Measure (X × Y)} [IsProbabilityMeasure J₁] [IsProbabilityMeasure J₂]
    {K : X → Measure Y}
    (hfst : J₁.map Prod.fst = J₂.map Prod.fst)
    (hG₁ : Given J₁ Prod.fst Prod.snd K) (hG₂ : Given J₂ Prod.fst Prod.snd K) :
    J₁ = J₂ := by
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have h1 : A ×ˢ B = {p : X × Y | p.1 ∈ A ∧ p.2 ∈ B} := rfl
  rw [h1, hG₁.2.2.2.2 A B hA hB, hG₂.2.2.2.2 A B hA hB]
  have hfm₁ : AEMeasurable (fun x => K x B) (J₁.map Prod.fst) :=
    (Measure.measurable_coe hB).comp_aemeasurable hG₁.2.2.1
  have hfm₂ : AEMeasurable (fun x => K x B) (J₂.map Prod.fst) :=
    (Measure.measurable_coe hB).comp_aemeasurable hG₂.2.2.1
  rw [← setLIntegral_map_ae hA hfm₁ measurable_fst, ← setLIntegral_map_ae hA hfm₂ measurable_fst, hfst]

/-- Given a probability measure `μ` on `X` and an `AEMeasurable` a.e.-probability kernel
`K : X → Measure Y`, there exists a unique joint probability measure `J` on `X × Y` with
`J.map Prod.fst = μ` and `Given J Prod.fst Prod.snd K`. -/
theorem exists_joint_of_given {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y}
    (hKm : AEMeasurable K μ) (hKp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) :
    ∃ J : Measure (X × Y), IsProbabilityMeasure J ∧ J.map Prod.fst = μ ∧
      Given J Prod.fst Prod.snd K := by
  obtain ⟨κ, hκM, hκae⟩ := exists_markov_kernel_ae hKm hKp
  haveI : IsMarkovKernel κ := hκM
  let J : Measure (X × Y) := μ ⊗ₘ κ
  have hJP : IsProbabilityMeasure J := inferInstance
  have hJfst : J.map Prod.fst = μ := Measure.fst_compProd μ κ
  have hG : Given J Prod.fst Prod.snd K := by
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
      hJfst.symm ▸ hKm, hJfst.symm ▸ hKp, fun A B hA hB => ?_⟩
    have h1 : {p : X × Y | p.1 ∈ A ∧ p.2 ∈ B} = A ×ˢ B := rfl
    rw [h1, Measure.compProd_apply_prod hA hB]
    have hfm : AEMeasurable (fun x => K x B) (J.map Prod.fst) :=
      (Measure.measurable_coe hB).comp_aemeasurable (hJfst.symm ▸ hKm)
    rw [← setLIntegral_map_ae hA hfm measurable_fst, hJfst]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hκae] with x hx _
    exact hx ▸ rfl
  exact ⟨J, hJP, hJfst, hG⟩

/-- Pushing a `Given` law through a measurable map `φ : X → Z` on the second variable replaces
the kernel `K` by `fun y => (K y).map φ`. -/
theorem given_map_snd {Ω A X Z : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure Ω} {F : Ω → A} {G : Ω → X} {K : A → Measure X}
    {φ : X → Z} (hφ : Measurable φ) (hG : Given ν F G K) :
    Given ν F (φ ∘ G) (fun a => (K a).map φ) := by
  have hpush_m : Measurable (fun μ : Measure X => μ.map φ) :=
    Measure.measurable_of_measurable_coe _ fun B hB => by
      have : (fun μ : Measure X => μ.map φ B) = fun μ => μ (φ ⁻¹' B) :=
        funext fun μ => Measure.map_apply hφ hB
      rw [this]; exact Measure.measurable_coe (hφ hB)
  have hKm : AEMeasurable (fun a => (K a).map φ) (ν.map F) :=
    hpush_m.comp_aemeasurable hG.2.2.1
  have hKp : ∀ᵐ a ∂ν.map F, IsProbabilityMeasure ((K a).map φ) := by
    filter_upwards [hG.2.2.2.1] with a ha
    exact (Measure.isProbabilityMeasure_map_iff (μ := K a) hφ.aemeasurable).2 ha
  refine ⟨hG.1, hφ.comp_aemeasurable hG.2.1, hKm, hKp, fun S B hS hB => ?_⟩
  have hset : {ω : Ω | F ω ∈ S ∧ (φ ∘ G) ω ∈ B} = {ω : Ω | F ω ∈ S ∧ G ω ∈ φ ⁻¹' B} := rfl
  rw [hset, hG.2.2.2.2 S (φ ⁻¹' B) hS (hφ hB)]
  exact lintegral_congr fun ω => (Measure.map_apply hφ hB).symm

/-- Pulling back a `Given` law through measurable left-invertible maps on both coordinates. -/
theorem given_of_map_prod_bij {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {J : Measure (X × Y)} [IsProbabilityMeasure J]
    {f finv : X → X} {g : Y → Z} {ginv : Z → Y} {K : Z → Measure X}
    (hf : Measurable f) (hfinv : Measurable finv) (hg : Measurable g) (hginv : Measurable ginv)
    (hfl : ∀ᵐ p ∂J, finv (f p.1) = p.1)
    (hgl : ∀ᵐ p ∂J, ginv (g p.2) = p.2)
    (hG : Given (J.map (fun p => (f p.1, g p.2))) Prod.snd Prod.fst K) :
    Given J Prod.snd Prod.fst (fun y => (K (g y)).map finv) := by
  have hfg : Measurable (fun p : X × Y => (f p.1, g p.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have hG1 := given_map_snd hfinv hG
  have hmap_snd : (J.map (fun p => (f p.1, g p.2))).map Prod.snd = (J.map Prod.snd).map g := by
    rw [Measure.map_map measurable_snd hfg, Measure.map_map hg measurable_snd]; rfl
  have hKm : AEMeasurable (fun y => (K (g y)).map finv) (J.map Prod.snd) :=
    (hmap_snd ▸ hG1.2.2.1).comp_measurable hg
  have hKp : ∀ᵐ y ∂J.map Prod.snd, IsProbabilityMeasure ((K (g y)).map finv) := by
    let κZ := (hmap_snd ▸ hG1.2.2.1).mk (fun z => (K z).map finv)
    have hκZae : (fun z => (K z).map finv) =ᵐ[(J.map Prod.snd).map g] κZ :=
      (hmap_snd ▸ hG1.2.2.1).ae_eq_mk
    have hκZu : ∀ᵐ y ∂J.map Prod.snd, κZ (g y) univ = 1 := by
      refine ae_of_ae_map (μ := J.map Prod.snd) (p := fun z => κZ z univ = 1) hg.aemeasurable ?_
      filter_upwards [hmap_snd ▸ hG1.2.2.2.1, hκZae] with z hz hze
      rw [← hze]; exact hz.measure_univ
    filter_upwards [hκZu, ae_of_ae_map hg.aemeasurable hκZae] with y hyu hye
    exact ⟨hye.symm ▸ hyu⟩
  refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hKm, hKp, fun A B hA hB => ?_⟩
  let A' : Set Z := ginv ⁻¹' A
  have hA' : MeasurableSet A' := hginv hA
  have hset_ae : {p : X × Y | p.2 ∈ A ∧ p.1 ∈ B} =ᵐ[J]
      {p : X × Y | g p.2 ∈ A' ∧ finv (f p.1) ∈ B} := by
    filter_upwards [hfl, hgl] with p h1 h2
    show (p.2 ∈ A ∧ p.1 ∈ B) = (ginv (g p.2) ∈ A ∧ finv (f p.1) ∈ B)
    rw [h1, h2]
  rw [measure_congr hset_ae]
  have hpre : {p : X × Y | g p.2 ∈ A' ∧ finv (f p.1) ∈ B} =
      (fun p => (f p.1, g p.2)) ⁻¹' {q : X × Z | q.2 ∈ A' ∧ finv q.1 ∈ B} := rfl
  rw [hpre, ← Measure.map_apply hfg (show MeasurableSet {q : X × Z | q.2 ∈ A' ∧ finv q.1 ∈ B} from
    (measurable_snd hA').inter ((hfinv.comp measurable_fst) hB))]
  have h1 := hG1.2.2.2.2 A' B hA' hB
  change (J.map (fun p => (f p.1, g p.2))) {q : X × Z | q.2 ∈ A' ∧ finv q.1 ∈ B} = _ at h1
  rw [h1]
  have hfmZ : AEMeasurable (fun z => (K z).map finv B) ((J.map (fun p => (f p.1, g p.2))).map Prod.snd) :=
    (Measure.measurable_coe hB).comp_aemeasurable hG1.2.2.1
  have hstep3 := setLIntegral_map_ae (hg hA') ((Measure.measurable_coe hB).comp_aemeasurable hKm) measurable_snd
  dsimp only [Function.comp_apply] at hstep3
  rw [← setLIntegral_map_ae hA' hfmZ measurable_snd, hmap_snd,
    setLIntegral_map_ae hA' (hmap_snd ▸ hfmZ) hg, hstep3]
  have hsetA_ae : (Prod.snd ⁻¹' (g ⁻¹' A') : Set (X × Y)) =ᵐ[J] (Prod.snd ⁻¹' A : Set (X × Y)) := by
    filter_upwards [hgl] with p hp
    show (ginv (g p.2) ∈ A) = (p.2 ∈ A)
    rw [hp]
  exact setLIntegral_congr hsetA_ae

/-- Reindexing the conditioning variable of `Given` by a measurable equivalence `e`. -/
theorem given_of_equiv_snd {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {J : Measure (X × Y)} [IsProbabilityMeasure J]
    (e : Y ≃ᵐ Z) {K : Y → Measure X}
    (hG : Given (J.map (fun p => (p.1, e p.2))) Prod.snd Prod.fst (fun z => K (e.symm z))) :
    Given J Prod.snd Prod.fst K := by
  have h := given_of_map_prod_bij measurable_id measurable_id e.measurable e.symm.measurable
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun p => e.symm_apply_apply p.2) hG
  refine N20_0.given_kernel_congr h (Eventually.of_forall fun y => ?_)
  simp [Measure.map_id]

/-- Measurable curve reversal-exchange involution `c ↦ c.rev.map exchange`. -/
def revEx (c : Curve) : Curve := c.rev.map exchange

theorem measurable_revEx : Measurable revEx :=
  measurable_map_exchange.comp N17_2Rev.continuous_rev.measurable

theorem revEx_invol {c : Curve} (hc : c.trace ⊆ closure half) : revEx (revEx c) = c := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have htr_rev : c.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hc
  unfold revEx
  rw [N3_2.rev_map hK htr_rev N17_2Rev.continuous_exchange.continuousOn,
    rev_rev_curve,
    N17_2Chart.map_map hK hK hc N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
      N17_2Rev.continuous_exchange.continuousOn]
  have hid : EqOn (exchange ∘ exchange) id (closure half) := fun z _ => N3_2.exchange_exchange z
  rw [N17_2Chart.map_congr hc hid, N1_1.map_id]

theorem map_revEx_eq_reverseLaw {μ : Measure Curve} :
    μ.map revEx = reverseLaw μ := rfl

/-! ### 2. Exact `n7_2` / `n7_3` and Order-B single-pass exchange interface -/

/-- Exact statement of `IGBlueprint.n7_2` for all valid profiles at parameter `k`. -/
def N7_2At (k : ℝ) : Prop :=
  ∀ p : Profile, p.valid →
    IsProbabilityMeasure (p.reference k) ∧
    (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
    0 < p.weighted k univ ∧ proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
    (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
      proportional (p.weighted k) (p.restricted k))

/-- Exact statement of `IGBlueprint.n7_3` for all sides and valid walls at parameter `k`. -/
def N7_3At (k : ℝ) : Prop :=
  ∀ (s : Side) (u : Wall), u.valid →
    let P := (passWord k s u).field k
    let A := upPass k s u
    Sampler sampleStage ∧ IsProbabilityMeasure P ∧
    (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
      (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
    Pass.fresh P k (fun _ => ()) A ∧
    Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
    ∀ M, Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧
      (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W)

/-- Measurable pushforward of a curve `c` into the opposite-side pocket of a good upward curve `U`. -/
def pocketTransport (s : Side) (U c : Curve) : Curve :=
  match s with
  | .left => N3_2.joinRight (U, c)
  | .right => joinLeft (U, c)

theorem measurable_pocketTransport (s : Side) :
    Measurable fun x : Curve × Curve => pocketTransport s x.1 x.2 := by
  cases s
  · exact N3_2.measurable_joinRight
  · exact measurable_joinLeft

/-- Measurable pullback of a curve `c` from the opposite-side pocket of `U` back to `closure half`. -/
def pocketPullback (s : Side) (U c : Curve) : Curve :=
  match s with
  | .left => readRight (U, c)
  | .right => N3_2.readLeft (U, c)

theorem measurable_pocketPullback (s : Side) :
    Measurable fun x : Curve × Curve => pocketPullback s x.1 x.2 := by
  cases s
  · exact measurable_readRight
  · exact N3_2.measurable_readLeft

/-- Pull back a downward curve `V` (running `pole → pt 0`) into the `s.opp`-pocket of `U` and apply `exchange`,
producing a curve running `pt 0 → pole` in `closure half` via `pocketPullback` on `V.rev` (`halfChord`). -/
def downPullbackEx (s : Side) (U V : Curve) : Curve :=
  revEx (pocketPullback s U V.rev)

theorem measurable_downPullbackEx (s : Side) :
    Measurable fun x : Curve × Curve => downPullbackEx s x.1 x.2 :=
  measurable_revEx.comp
    ((measurable_pocketPullback s).comp (measurable_fst.prodMk (N17_2Rev.continuous_rev.measurable.comp measurable_snd)))

/-- Inverse transport of an upward curve `V'` (running `pt 0 → pole`) from the `s.opp`-pocket of `U`
back to a downward curve `V` (running `pole → pt 0`) in physical coordinates. -/
def downTransport (s : Side) (U V' : Curve) : Curve :=
  (pocketTransport s U (revEx V')).rev

theorem measurable_downTransport (s : Side) :
    Measurable fun x : Curve × Curve => downTransport s x.1 x.2 :=
  N17_2Rev.continuous_rev.measurable.comp
    ((measurable_pocketTransport s).comp (measurable_fst.prodMk (measurable_revEx.comp measurable_snd)))

/-- Single-side upward-pass exchange + downward-pass fiber-identification package at `k`,
parameterized by the remaining-wall rule `remWall`.
Discharged from `n4_1`, `n4_5`, `n4_6`, `n4_7`, `n5_3`, `n7_2`, `n7_3`. -/
structure UpPassExchange (k : ℝ) (remWall : Side → Wall → Curve → Wall) : Prop where
  /-- Measurability, probability, and a.e. safety of `bufferedWalks` for any valid `endsOK` profile. -/
  sideKernel_ok : ∀ (p : Profile) (s : Side), p.valid → p.endsOK → p.required s →
    AEMeasurable (bufferedWalks k s (p.wall s)) (p.ordinaryLaw k) ∧
    ∀ᵐ M ∂p.ordinaryLaw k,
      IsProbabilityMeasure (bufferedWalks k s (p.wall s) M) ∧
      ∀ᵐ W ∂bufferedWalks k s (p.wall s) M, SafeWalks s M W
  /-- Upward-pass exchange: for any valid `endsOK` profile `p` and required side `s`,
  given the upward walk `U = W.1`, the middle curve `M` has exact conditional law
  `inChart (incident U s.opp.sign).chart ((p.afterUp s q_U (remWall s (p.wall s) U)).ordinaryLaw k)`. -/
  up_exchange : ∀ (p : Profile) (s : Side), p.valid → p.endsOK → p.required s →
    let u_rem := remWall s (p.wall s)
    ∀ (J_up : Measure (Curve × Curve)), IsProbabilityMeasure J_up →
      J_up.map Prod.fst = p.ordinaryLaw k →
      Given J_up Prod.fst Prod.snd (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) →
      let qU := fun U : Curve => incident U s.opp.sign
      (∀ᵐ U ∂J_up.map Prod.snd,
        U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
        (u_rem U).valid ∧ (u_rem U).bottom = 0 ∧ (u_rem U).top = 0 ∧
        (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
        ((∀ x : ℝ, 0 ≤ x → 0 ≤ (p.wall s).val x) → ∀ x : ℝ, 0 ≤ x → (u_rem U).val x = 0)) ∧
      Given J_up Prod.snd Prod.fst
        (fun U => inChart (qU U).chart ((p.afterUp s (qU U) (u_rem U)).ordinaryLaw k))
  /-- One-wall downward-pass fiber identification: in the single-side joint law `J₁` of `(M, (U, V))`,
  conditioning on `U` yields a fiber kernel `K_U U` on `(M, V)` whose image under
  `(M, V) ↦ (revEx (pocketPullback s U M), downPullbackEx s U V)` has the exact
  upward-pass joint law of `(p.afterUp s q_U (remWall s (p.wall s) U)).turned` on side `s.opp`. -/
  down_fiber_oneWall : ∀ (p : Profile) (s : Side),
    p.valid → p.endsOK → p.one = some s →
    let u_rem := remWall s (p.wall s)
    ∀ (J₁ : Measure (Curve × WalkPair)), IsProbabilityMeasure J₁ →
      J₁.map Prod.fst = p.ordinaryLaw k →
      Given J₁ Prod.fst Prod.snd (bufferedWalks k s (p.wall s)) →
      Given J₁ (Prod.fst ∘ Prod.snd) Prod.fst
        (fun U => inChart (incident U s.opp.sign).chart ((p.afterUp s (incident U s.opp.sign) (u_rem U)).ordinaryLaw k)) →
      ∃ K_U : Curve → Measure (Curve × Curve),
        Given J₁ (Prod.fst ∘ Prod.snd) (fun z => (z.1, z.2.2)) K_U ∧
        ∀ᵐ U ∂J₁.map (Prod.fst ∘ Prod.snd),
          let qU := incident U s.opp.sign
          let p₁ := p.afterUp s qU (u_rem U)
          let fM : Curve → Curve := fun M => revEx (pocketPullback s U M)
          let fV : Curve → Curve := fun V => downPullbackEx s U V
          let K' := (K_U U).map (fun mv => (fM mv.1, fV mv.2))
          IsProbabilityMeasure K' ∧
          K'.map Prod.fst = p₁.turned.ordinaryLaw k ∧
          Given K' Prod.fst Prod.snd (fun M' => (bufferedWalks k s.opp (u_rem U).flip M').map Prod.fst) ∧
          (∀ᵐ mv ∂K_U U,
            pocketTransport s U (revEx (fM mv.1)) = mv.1 ∧
            downTransport s U (fV mv.2) = mv.2 ∧
            mv.2.Simple ∧ halfChord mv.2.rev ∧ Disjoint mv.2.rev.realTrace s.opp.ray)
  /-- Two-wall Order-B fiber identification: in the full two-wall joint law `J` of
  `(M, ((U_L, V_L), (U_R, V_R)))`, conditioning on `(U_L, U_R)` yields a fiber kernel `K_up (U_L, U_R)`
  on `(M, (V_L, V_R))` whose transformed `(M₂', (V_L', V_R'))` has `M₂' ~ p₂.turned.ordinaryLaw k`
  (with BOTH walls of `p₂.turned` valid, zero at both ends, and nonnegative everywhere) and
  `(V_L', V_R') | M₂' ~ (up_R M₂') × (up_L M₂')`. -/
  twoWall_orderB : ∀ (p : Profile), p.valid → p.endsOK → p.one = none →
    ∀ (J : Measure (Curve × Walks)), IsProbabilityMeasure J →
      J.map Prod.fst = p.ordinaryLaw k →
      Given J Prod.fst Prod.snd (p.K k) →
      ∃ (p₂ : Curve × Curve → Profile) (K_up : Curve × Curve → Measure (Curve × (Curve × Curve))),
        Given J (fun z => (z.2.1.1, z.2.2.1)) (fun z => (z.1, (z.2.1.2, z.2.2.2))) K_up ∧
        ∀ᵐ uu ∂J.map (fun z => (z.2.1.1, z.2.2.1)),
          let U_L := uu.1; let U_R := uu.2
          let q₁ := incident U_L 1
          let U_R' := readRight (U_L, U_R)
          let q₂ := incident U_R' (-1)
          let p₂t := (p₂ uu).turned
          (p₂ uu).valid ∧ (p₂ uu).one = none ∧
          (∀ s : Side, ((p₂ uu).wall s).bottom = 0 ∧ ((p₂ uu).wall s).top = 0 ∧
            ∀ x : ℝ, 0 ≤ x → ((p₂ uu).wall s).val x ≤ 0) ∧
          U_L.Simple ∧ halfChord U_L ∧ Disjoint U_L.realTrace Side.right.ray ∧
          U_R.Simple ∧ halfChord U_R ∧ U_R.trace ⊆ closure (onSphere q₁.dom) ∧
          Disjoint U_L.openTrace U_R.openTrace ∧
          let toM2 : Curve → Curve := fun M => revEx (N3_2.readLeft (U_R', readRight (U_L, M)))
          let toVL : Curve → Curve := fun V => revEx (N3_2.readLeft (U_R', readRight (U_L, V.rev)))
          let toVR : Curve → Curve := fun V => revEx (N3_2.readLeft (U_R', readRight (U_L, V.rev)))
          let K' := (K_up uu).map (fun mvv => (toM2 mvv.1, (toVL mvv.2.1, toVR mvv.2.2)))
          IsProbabilityMeasure K' ∧
          K'.map Prod.fst = p₂t.ordinaryLaw k ∧
          Given K' Prod.fst Prod.snd (fun M' =>
            ((bufferedWalks k .right (p₂t.wall .right) M').map Prod.fst).prod
              ((bufferedWalks k .left (p₂t.wall .left) M').map Prod.fst)) ∧
          (∀ᵐ mvv ∂K_up uu,
            compositeTransport ((U_L, U_R), revEx (toM2 mvv.1)) = mvv.1 ∧
            (compositeTransport ((U_L, U_R), revEx (toVL mvv.2.1))).rev = mvv.2.1 ∧
            (compositeTransport ((U_L, U_R), revEx (toVR mvv.2.2))).rev = mvv.2.2 ∧
            mvv.2.1.Simple ∧ halfChord mvv.2.1.rev ∧ Disjoint mvv.2.1.rev.realTrace Side.right.ray ∧
            mvv.2.2.Simple ∧ halfChord mvv.2.2.rev ∧
            mvv.2.2.rev.trace ⊆ closure (onSphere (incident mvv.2.1.rev 1).dom) ∧
            Disjoint mvv.2.1.rev.openTrace mvv.2.2.rev.openTrace ∧
            (toVR mvv.2.2).Simple ∧ halfChord (toVR mvv.2.2) ∧
            Disjoint (toVR mvv.2.2).realTrace Side.right.ray ∧
            (toVL mvv.2.1).Simple ∧ halfChord (toVL mvv.2.1) ∧
            (toVL mvv.2.1).trace ⊆ closure (onSphere (incident (toVR mvv.2.2) 1).dom) ∧
            Disjoint (toVR mvv.2.2).openTrace (toVL mvv.2.1).openTrace) ∧
          Given K' Prod.snd Prod.fst
            (fun vv => betweenLaw vv.2 vv.1 (adjLaw k (avoid k) (avoid k)))

/-! ### 3. One-wall balance from `UpPassExchange` + `n7_2` + `n3_2`/`n7_1` -/

/-- Exact one-wall balance for `p.one = some .left`. -/
theorem oneWall_left_balanced_of_exchange {k : ℝ} {p : Profile} {remWall : Side → Wall → Curve → Wall}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = some .left)
    (h72 : N7_2At k) (hEx : UpPassExchange k remWall)
    (h32 : ∀ (q l r : ℝ), flowing q → -2 < l → -2 < r → AdjacentReversal q l r)
    (h71 : ∀ l r : ℝ, -2 < l → -2 < r → AdjacentReversal 4 l r) :
    p.balanced k (p.ordinaryLaw k) := by
  have hreqL : p.required .left := Or.inr hone
  have hr_gt : -2 < p.r := hp.2 (by simp [hone])
  have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1]
  obtain ⟨-, -, -, hordP, -⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  haveI : IsProbabilityMeasure (p.ordinaryLaw k) := hordP
  obtain ⟨hKm, hKps⟩ := hEx.sideKernel_ok p .left hp he hreqL
  have hKp : ∀ᵐ M ∂p.ordinaryLaw k, IsProbabilityMeasure (bufferedWalks k .left (p.wall .left) M) :=
    hKps.mono fun _ h => h.1
  obtain ⟨J₁, hJ₁P, hJ₁fst, hG₁⟩ := exists_joint_of_given hKm hKp
  haveI : IsProbabilityMeasure J₁ := hJ₁P
  -- Marginal `(M, U)` of `J₁`
  let J_up : Measure (Curve × Curve) := J₁.map (fun z => (z.1, z.2.1))
  have hproj_m : Measurable (fun z : Curve × WalkPair => (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  haveI : IsProbabilityMeasure J_up :=
    (Measure.isProbabilityMeasure_map_iff (μ := J₁) hproj_m.aemeasurable).2 inferInstance
  have hJup_fst : J_up.map Prod.fst = p.ordinaryLaw k := by
    rw [Measure.map_map measurable_fst hproj_m]; exact hJ₁fst
  have hG_up_fwd : Given J_up Prod.fst Prod.snd
      (fun M => (bufferedWalks k .left (p.wall .left) M).map Prod.fst) := by
    have h1 := given_map_snd measurable_fst hG₁
    have hK_aem : AEMeasurable (fun M => (bufferedWalks k .left (p.wall .left) M).map Prod.fst)
        (J_up.map Prod.fst) := by
      rw [hJup_fst, ← hJ₁fst]; exact h1.2.2.1
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hK_aem,
      by rw [hJup_fst, ← hJ₁fst]; exact h1.2.2.2.1, fun A B hA hB => ?_⟩
    have hpre : {q : Curve × Curve | q.1 ∈ A ∧ q.2 ∈ B} =
        {q : Curve × Curve | q.1 ∈ A ∧ q.2 ∈ B} := rfl
    rw [show {q : Curve × Curve | q.1 ∈ A ∧ q.2 ∈ B} = Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B from rfl,
      Measure.map_apply hproj_m ((measurable_fst hA).inter (measurable_snd hB))]
    have h2 := h1.2.2.2.2 A B hA hB
    change J₁ ((fun z => (z.1, z.2.1)) ⁻¹' (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B)) = _ at h2
    rw [h2]
    have hfm : AEMeasurable (fun M => (bufferedWalks k .left (p.wall .left) M).map Prod.fst B)
        (J_up.map Prod.fst) := (Measure.measurable_coe hB).comp_aemeasurable hK_aem
    have hfm1 : AEMeasurable (fun M => (bufferedWalks k .left (p.wall .left) M).map Prod.fst B)
        (J₁.map Prod.fst) := by rwa [hJ₁fst, ← hJup_fst]
    have hs1 := setLIntegral_map_ae hA hfm1 measurable_fst
    have hs2 := setLIntegral_map_ae hA hfm measurable_fst
    rw [← hs1, ← hs2, hJ₁fst, hJup_fst]
  -- Apply `up_exchange` to `p` on `.left`
  let u_rem := remWall .left (p.wall .left)
  obtain ⟨hU_ae, hG_U_Jup⟩ := hEx.up_exchange p .left hp he hreqL J_up inferInstance hJup_fst hG_up_fwd
  have hU_map_eq : J_up.map Prod.snd = J₁.map (Prod.fst ∘ Prod.snd) := by
    rw [Measure.map_map measurable_snd hproj_m]; rfl
  have hG_U_J₁ : Given J₁ (Prod.fst ∘ Prod.snd) Prod.fst
      (fun U => inChart (incident U 1).chart ((p.afterUp .left (incident U 1) (u_rem U)).ordinaryLaw k)) := by
    have hKm' : AEMeasurable
        (fun U => inChart (incident U 1).chart ((p.afterUp .left (incident U 1) (u_rem U)).ordinaryLaw k))
        (J₁.map (Prod.fst ∘ Prod.snd)) := hU_map_eq ▸ hG_U_Jup.2.2.1
    refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, measurable_fst.aemeasurable,
      hKm', hU_map_eq ▸ hG_U_Jup.2.2.2.1, fun A B hA hB => ?_⟩
    have h1 := hG_U_Jup.2.2.2.2 A B hA hB
    rw [show {q : Curve × Curve | q.2 ∈ A ∧ q.1 ∈ B} = Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' B from rfl,
      Measure.map_apply hproj_m ((measurable_snd hA).inter (measurable_fst hB))] at h1
    change J₁ {z : Curve × WalkPair | (Prod.fst ∘ Prod.snd) z ∈ A ∧ z.1 ∈ B} = _ at h1
    rw [h1]
    have hfm : AEMeasurable (fun U => inChart (incident U 1).chart
        ((p.afterUp .left (incident U 1) (u_rem U)).ordinaryLaw k) B)
        (J₁.map (Prod.fst ∘ Prod.snd)) := (Measure.measurable_coe hB).comp_aemeasurable hKm'
    have hs1 := setLIntegral_map_ae hA (hU_map_eq.symm ▸ hfm) measurable_snd
    have hs2 := setLIntegral_map_ae hA hfm (measurable_fst.comp measurable_snd)
    dsimp only [Function.comp_apply] at hs1 hs2
    dsimp only [Side.opp, Side.sign]
    rw [← hs1, hU_map_eq, hs2]
    rfl
  -- Apply `down_fiber_oneWall` to obtain the `U`-fiber `K_U`
  obtain ⟨K_U, hKU_given, hKU_fib⟩ :=
    hEx.down_fiber_oneWall p .left hp he hone J₁ hJ₁P hJ₁fst hG₁ hG_U_J₁
  -- Build the redraw kernel and prove `Given (K_U U) Prod.snd Prod.fst` for a.e. `U`
  let R : WalkPair → Measure Curve := fun wL => p.redraw k (shield wL, alongRay .right)
  have hsafe_sh : ∀ᵐ S ∂((J₁.map (fun z => (z.1, (z.2, (alongRay .right, (alongRay .right).rev))))).map
      (shields ∘ Prod.snd)),
      S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧ S.2 = alongRay .right := by
    have hsh_emb : (J₁.map (fun z => (z.1, (z.2, (alongRay .right, (alongRay .right).rev))))).map
        (shields ∘ Prod.snd) = J₁.map (fun z => (shield z.2, alongRay .right)) := by
      rw [Measure.map_map (measurable_shields.comp measurable_snd)
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))]
      congr 1; funext z; simp [shields, shield, rev_rev_curve]
    rw [hsh_emb]
    refine (ae_map_iff (measurable_shield.comp measurable_snd |>.prodMk measurable_const).aemeasurable ?_).2 ?_
    · -- Use `hKU_fib` + `hKU_given` to avoid measurability of `Disjoint` by proving directly via `ae_of_ae_map`?
      -- Wait: `hKU_fib` already gives `mv.2.Simple ∧ halfChord mv.2.rev ∧ Disjoint mv.2.rev.realTrace Side.right.ray`
      -- inside every `U`-fiber, and `N3_2.measurable_disjoint_ray` or direct `SafeWalks` transfer gives it!
      -- Even simpler: prove `hsafe_sh` via `ae_map_iff` ONLY for measurable sets, OR note `S ↦ ...`
      -- Wait: `Measure.ae_map_iff` requires `MeasurableSet`, so instead use `ae_map_of_ae` (`Filter.Eventually.mono`
      -- is NOT needed because `hred_m` only needs `AEMeasurable` on the `shields` pushforward!).
      -- Check: is `{c | c.Simple ∧ halfChord c ∧ Disjoint c.realTrace Side.right.ray}` measurable?
      -- YES! `N4_5I.measurableSet_simple`, `halfChord`, and `Disjoint c.realTrace Side.right.ray` =
      -- `Disjoint c.trace Side.right.physicalRay` (`N7_4SurviveField.measurableSet_disjoint_ray`!).
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace Side.right.ray} := by
        have heq : {c : Curve | Disjoint c.realTrace Side.right.ray} =
            {c : Curve | Disjoint c.trace Side.right.physicalRay} := by
          ext c; simp only [mem_setOf_eq, Set.disjoint_left]
          constructor
          · rintro h _ hc ⟨x, hx, rfl⟩; exact h hc hx
          · intro h x hx hxr; exact h hx ⟨x, hxr, rfl⟩
        rw [heq]; exact measurableSet_disjoint_ray .right
      have hms_eq : {S : Shields | S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
          S.2 = alongRay .right} =
          (Prod.fst ⁻¹' ({c : Curve | c.Simple} ∩ ({c : Curve | halfChord c} ∩
            {c : Curve | Disjoint c.realTrace Side.right.ray}))) ∩
          (Prod.snd ⁻¹' {alongRay .right}) := by
        ext S; simp [and_assoc]
      rw [hms_eq]
      exact ((N4_5I.measurableSet_simple.inter (hm_hc.inter hm_disj)).preimage measurable_fst).inter
        ((measurableSet_singleton (alongRay .right)).preimage measurable_snd)
    · -- From `hKU_given` + `hKU_fib`, `J₁`-a.e. `z` has `z.2.2.Simple ∧ halfChord z.2.2.rev ∧ Disjoint z.2.2.rev.realTrace Side.right.ray`!
      have hbad : MeasurableSet {p : Curve × Curve | ¬ (p.2.Simple ∧ halfChord p.2.rev ∧
          Disjoint p.2.rev.realTrace Side.right.ray)} := by
        have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
          (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
            ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
              (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
        have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace Side.right.ray} := by
          have heq : {c : Curve | Disjoint c.realTrace Side.right.ray} =
              {c : Curve | Disjoint c.trace Side.right.physicalRay} := by
            ext c; simp only [mem_setOf_eq, Set.disjoint_left]
            constructor
            · rintro h _ hc ⟨x, hx, rfl⟩; exact h hc hx
            · intro h x hx hxr; exact h hx ⟨x, hxr, rfl⟩
          rw [heq]; exact measurableSet_disjoint_ray .right
        exact ((N4_5I.measurableSet_simple.inter
          ((hm_hc.inter hm_disj).preimage N17_2Rev.continuous_rev.measurable)).preimage measurable_snd).compl
      have hzero : J₁ {z : Curve × WalkPair | (Prod.fst ∘ Prod.snd) z ∈ univ ∧
          (z.1, z.2.2) ∈ {p : Curve × Curve | ¬ (p.2.Simple ∧ halfChord p.2.rev ∧
            Disjoint p.2.rev.realTrace Side.right.ray)}} = 0 := by
        rw [hKU_given.2.2.2.2 univ _ MeasurableSet.univ hbad]
        have hfm : AEMeasurable (fun U => K_U U {p : Curve × Curve | ¬ (p.2.Simple ∧ halfChord p.2.rev ∧
            Disjoint p.2.rev.realTrace Side.right.ray)}) (J₁.map (Prod.fst ∘ Prod.snd)) :=
          (Measure.measurable_coe hbad).comp_aemeasurable hKU_given.2.2.1
        rw [← setLIntegral_map_ae MeasurableSet.univ hfm (measurable_fst.comp measurable_snd),
          Measure.restrict_univ]
        refine (lintegral_eq_zero_iff' hfm).2 ?_
        filter_upwards [hKU_fib] with U hU
        exact ae_iff.1 (hU.2.2.2.mono fun mv h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      have hne : ∀ᵐ z ∂J₁, z.2.2.Simple ∧ halfChord z.2.2.rev ∧
          Disjoint z.2.2.rev.realTrace Side.right.ray := by
        rw [ae_iff]
        have hseq : {z : Curve × WalkPair | ¬ (z.2.2.Simple ∧ halfChord z.2.2.rev ∧
            Disjoint z.2.2.rev.realTrace Side.right.ray)} =
            {z : Curve × WalkPair | (Prod.fst ∘ Prod.snd) z ∈ univ ∧
              (z.1, z.2.2) ∈ {p : Curve × Curve | ¬ (p.2.Simple ∧ halfChord p.2.rev ∧
                Disjoint p.2.rev.realTrace Side.right.ray)}} := by
          ext z; simp
        rw [hseq]; exact hzero
      filter_upwards [hne] with z ⟨hs, hh, hd⟩
      exact ⟨simple_rev_curve hs, hh, hd, rfl⟩
  have hred_m : AEMeasurable (p.redraw k)
      ((J₁.map (fun z => (z.1, (z.2, (alongRay .right, (alongRay .right).rev))))).map
        (shields ∘ Prod.snd)) :=
    aemeasurable_redraw_oneWall_left hk hp hsafe_sh
  have hRm : AEMeasurable R (J₁.map Prod.snd) := by
    have hsh_emb : (J₁.map (fun z => (z.1, (z.2, (alongRay .right, (alongRay .right).rev))))).map
        (shields ∘ Prod.snd) = (J₁.map Prod.snd).map (fun wL : WalkPair => (shield wL, alongRay .right)) := by
      rw [Measure.map_map (measurable_shields.comp measurable_snd)
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)),
        Measure.map_map (measurable_shield.prodMk measurable_const) measurable_snd]
      congr 1; funext z; simp [shields, shield, rev_rev_curve]
    exact (hsh_emb ▸ hred_m).comp_measurable (measurable_shield.prodMk measurable_const)
  have hRp : ∀ᵐ wL ∂J₁.map Prod.snd, IsProbabilityMeasure (R wL) := by
    have hsh_emb : (J₁.map (fun z => (z.1, (z.2, (alongRay .right, (alongRay .right).rev))))).map
        (shields ∘ Prod.snd) = (J₁.map Prod.snd).map (fun wL : WalkPair => (shield wL, alongRay .right)) := by
      rw [Measure.map_map (measurable_shields.comp measurable_snd)
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)),
        Measure.map_map (measurable_shield.prodMk measurable_const) measurable_snd]
      congr 1; funext z; simp [shields, shield, rev_rev_curve]
    have htr := N3_2.ae_trace hk.1 (N3_2.ordered_adj (avoid k) p.r)
    haveI : IsProbabilityMeasure (adjLaw k (avoid k) p.r) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj (avoid k) p.r)
    have hgood_w : ∀ᵐ wL ∂J₁.map Prod.snd,
        (shield wL).Simple ∧ halfChord (shield wL) ∧ Disjoint (shield wL).realTrace Side.right.ray := by
      have hm : MeasurableSet {S : Shields | S.1.Simple ∧ halfChord S.1 ∧
          Disjoint S.1.realTrace Side.right.ray ∧ S.2 = alongRay .right} := by
        have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
          (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
            ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
              (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
        have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace Side.right.ray} := by
          have heq : {c : Curve | Disjoint c.realTrace Side.right.ray} =
              {c : Curve | Disjoint c.trace Side.right.physicalRay} := by
            ext c; simp only [mem_setOf_eq, Set.disjoint_left]
            constructor
            · rintro h _ hc ⟨x, hx, rfl⟩; exact h hc hx
            · intro h x hx hxr; exact h hx ⟨x, hxr, rfl⟩
          rw [heq]; exact measurableSet_disjoint_ray .right
        have hms_eq : {S : Shields | S.1.Simple ∧ halfChord S.1 ∧
            Disjoint S.1.realTrace Side.right.ray ∧ S.2 = alongRay .right} =
            (Prod.fst ⁻¹' ({c : Curve | c.Simple} ∩ ({c : Curve | halfChord c} ∩
              {c : Curve | Disjoint c.realTrace Side.right.ray}))) ∩
            (Prod.snd ⁻¹' {alongRay .right}) := by
          ext S; simp [and_assoc]
        rw [hms_eq]
        exact ((N4_5I.measurableSet_simple.inter (hm_hc.inter hm_disj)).preimage measurable_fst).inter
          ((measurableSet_singleton (alongRay .right)).preimage measurable_snd)
      filter_upwards [ae_of_ae_map (measurable_shield.prodMk measurable_const).aemeasurable
        (hsh_emb ▸ hsafe_sh)] with wL hwL
      exact ⟨hwL.1, hwL.2.1, hwL.2.2.1⟩
    filter_upwards [hgood_w] with wL ⟨hLs, hLh, hLfree⟩
    have hFL : Free (shield wL) := ⟨hLs, hLh, hLfree⟩
    have hq₁ := hFL.spec
    have hq₁_side : (incident (shield wL) 1).side = .right :=
      N6_6.side_eq_of_sign (N6_6.ispec_sign hq₁) (by norm_num [Side.sign])
    have hBet : IsBetween (shield wL) (alongRay .right) (onSphere (incident (shield wL) 1).dom)
        (incident (shield wL) 1).chart := by
      have hfl := N14_1.first_last hLs hLh.1 hLh.2.1 hq₁.1 (hq₁_side ▸ hLfree)
      have hsc := hq₁.1.2.2.2.2.1
      rw [hfl.1, hfl.2, show (shield wL).run 0 = pt 0 from hLh.1, show (shield wL).run 1 = pole from hLh.2.1] at hsc
      refine ⟨by rw [hLh.1, hLh.2.1]; exact hsc,
        (alongRay_start .right).trans hLh.1.symm, (alongRay_finish .right).trans hLh.2.1.symm, ?_, ?_⟩
      · have hb := hq₁.1.2.2.2.2.2.2.2.1; rw [hq₁_side] at hb
        simpa [Side.opp, Pocket.arc, hfl.1, hfl.2, N1_1.part_zero_one] using hb
      · rw [alongRay_openTrace]
        have hb := N14_1.base_eq' hLs hLh.1 hLh.2.1 hLfree hq₁.1 hq₁_side
        unfold Pocket.base at hb; rwa [hq₁_side] at hb
    have hrew : R wL = inChart (incident (shield wL) 1).chart (adjLaw k (avoid k) p.r) := by
      have hrwL : p.redrawWeight k .left = avoid k := by simp [Profile.redrawWeight, hreqL]
      have hrwR : p.redrawWeight k .right = p.r := by
        have hnr : ¬ p.required .right := by rintro (h | h) <;> rw [hone] at h <;> cases h
        simp [Profile.redrawWeight, hnr]
      change betweenLaw (shield wL) (alongRay .right) (adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right)) = _
      rw [hrwL, hrwR]
      exact betweenLaw_eq_inChart hLh.1 hLh.2.1 hBet (ChartChoice.adjLaw_dil hk.1 (avoid k) p.r) htr
    rw [hrew]
    have hae_m : AEMeasurable (fun c : Curve => c.map (incident (shield wL) 1).chart)
        (adjLaw k (avoid k) p.r) :=
      N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj (avoid k) p.r) hq₁.1.2.2.2.2.1.1.1.2
    exact (Measure.isProbabilityMeasure_map_iff (μ := adjLaw k (avoid k) p.r) hae_m).2 inferInstance
  -- For a.e. `U`, prove `Given (K_U U) Prod.snd Prod.fst (fun V => R (U, V))` via `up_exchange` on `p₁.turned`!
  have hfib : ∀ᵐ U ∂J₁.map (Prod.fst ∘ Prod.snd),
      Given (K_U U) Prod.snd Prod.fst (fun V => R (U, V)) := by
    filter_upwards [hU_map_eq ▸ hU_ae, hKU_given.2.2.2.1, hKU_fib] with U hU hKUP hKUf
    obtain ⟨hUs, hUh, hUfree, hurem_v, hurem_bot, hurem_top, hurem_np, -⟩ := hU
    obtain ⟨hK'P, hK'fst, hK'G, hinv_ae⟩ := hKUf
    haveI : IsProbabilityMeasure (K_U U) := hKUP
    let qU := incident U 1
    have hFL_U : Free U := ⟨hUs, hUh, hUfree⟩
    have hqU_spec := hFL_U.spec
    have hqU_side : qU.side = .right :=
      N6_6.side_eq_of_sign (N6_6.ispec_sign hqU_spec) (by norm_num [Side.sign])
    have hqU_fl := N14_1.first_last hUs hUh.1 hUh.2.1 hqU_spec.1 (hqU_side ▸ hUfree)
    have hqU_sc : StripChart qU.chart (onSphere qU.dom) (pt 0) pole := by
      have h := hqU_spec.1.2.2.2.2.1
      rwa [hqU_fl.1, hqU_fl.2, show U.run 0 = pt 0 from hUh.1, show U.run 1 = pole from hUh.2.1] at h
    let p₁ := p.afterUp .left qU (u_rem U)
    have hp₁_v : p₁.valid := Profile.afterUp_valid hp hurem_v hUs hUh hUfree hqU_spec.1 hqU_side
    have hp₁_one : p₁.one = some .left := hone
    have hp₁_t_v : p₁.turned.valid := Profile.turned_valid hp₁_v
    have hp₁_end : p₁.endsOK := Profile.afterUp_endsOK hp he ⟨hurem_bot.ge, hurem_top.ge⟩ hUs hUh hUfree hqU_spec.1 hqU_side
    have hp₁_t_np : ∀ s : Side, p₁.required s → ∀ x : ℝ, 0 ≤ x → (p₁.wall s).val x ≤ 0 := by
      intro s hs x hx
      have hsl : s = .left := by rcases hs with h | h <;> rw [hp₁_one] at h <;> cases h; rfl
      subst hsl; simpa [p₁, Profile.afterUp] using hurem_np x hx
    have hp₁_t_end : p₁.turned.endsOK := (Profile.turned_endsOK_of_nonpos hp₁_v hp₁_end hp₁_t_np).1
    have hp₁_t_reqR : p₁.turned.required .right := Or.inr (by simp [Profile.turned, hp₁_one, Side.opp])
    have hp₁_t_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (p₁.turned.wall .right).val x := by
      intro x hx
      have h1 : p₁.turned.wall .right = (u_rem U).flip := by
        simp [p₁, Profile.turned, Side.opp, Profile.afterUp]
      rw [h1]
      exact (Wall.flip_props_of_nonpos hurem_v ⟨hurem_bot.ge, hurem_top.ge⟩ hurem_np).2.2.2.2 x hx
    -- Apply `up_exchange` to `p₁.turned` on `.right`!
    let u₂ := remWall .right (p₁.turned.wall .right)
    let fM : Curve → Curve := fun M => revEx (pocketPullback .left U M)
    let fV : Curve → Curve := fun V => downPullbackEx .left U V
    have hfM_m : Measurable fM := measurable_revEx.comp
      ((measurable_pocketPullback .left).comp ((measurable_const (a := U)).prodMk measurable_id))
    have hfV_m : Measurable fV :=
      measurable_revEx.comp ((measurable_pocketPullback .left).comp
        ((measurable_const (a := U)).prodMk N17_2Rev.continuous_rev.measurable))
    let K' := (K_U U).map (fun mv => (fM mv.1, fV mv.2))
    have hK'G' : Given K' Prod.fst Prod.snd
        (fun M' => (bufferedWalks k .right (p₁.turned.wall .right) M').map Prod.fst) := by
      have hw : p₁.turned.wall .right = (u_rem U).flip := by
        simp [p₁, Profile.turned, Side.opp, Profile.afterUp]
      exact (congrArg (fun w : Wall =>
        Given K' Prod.fst Prod.snd (fun M' => (bufferedWalks k .right w M').map Prod.fst)) hw).mpr hK'G
    obtain ⟨hV'_ae, hG_V'⟩ := hEx.up_exchange p₁.turned .right hp₁_t_v hp₁_t_end hp₁_t_reqR K' hK'P hK'fst hK'G'
    -- Push `M'` back to `M` and pull `V'` back to `V` via `given_of_map_prod_bij`!
    let finv : Curve → Curve := fun M' => pocketTransport .left U (revEx M')
    let ginv : Curve → Curve := fun V' => downTransport .left U V'
    have hfinv_m : Measurable finv :=
      (measurable_pocketTransport .left).comp (measurable_const.prodMk measurable_revEx)
    have hginv_m : Measurable ginv :=
      N17_2Rev.continuous_rev.measurable.comp ((measurable_pocketTransport .left).comp
        ((measurable_const (a := U)).prodMk measurable_revEx))
    have hG_back := given_of_map_prod_bij hfM_m hfinv_m hfV_m hginv_m
      (hinv_ae.mono fun _ h => h.1) (hinv_ae.mono fun _ h => h.2.1) hG_V'
    -- Identify the pushed kernel `((inChart q_{V'}.chart (p₂.ordinaryLaw k)).map finv)` with `R (U, V)`!
    refine N20_0.given_kernel_congr hG_back ?_
    have hK'snd : K'.map Prod.snd = ((K_U U).map Prod.snd).map fV := by
      have hm_pair : Measurable (fun mv : Curve × Curve => (fM mv.1, fV mv.2)) :=
        (hfM_m.comp measurable_fst).prodMk (hfV_m.comp measurable_snd)
      change ((K_U U).map (fun mv => (fM mv.1, fV mv.2))).map Prod.snd = _
      rw [Measure.map_map measurable_snd hm_pair, Measure.map_map hfV_m measurable_snd]
      rfl
    have hV'_ae_V : ∀ᵐ V ∂(K_U U).map Prod.snd,
        (fV V).Simple ∧ halfChord (fV V) ∧ Disjoint (fV V).realTrace Side.left.ray ∧
        (u₂ (fV V)).valid ∧ (∀ x : ℝ, 0 ≤ x → (u₂ (fV V)).val x = 0) := by
      filter_upwards [ae_of_ae_map hfV_m.aemeasurable (hK'snd ▸ hV'_ae)] with V hV'
      exact ⟨hV'.1, hV'.2.1, hV'.2.2.1, hV'.2.2.2.1, hV'.2.2.2.2.2.2.2 hp₁_t_nn⟩
    have hV_safe : ∀ᵐ V ∂(K_U U).map Prod.snd,
        downTransport .left U (fV V) = V ∧
        V.Simple ∧ halfChord V.rev ∧ Disjoint V.rev.realTrace Side.right.ray := by
      have hm_eq : MeasurableSet {V : Curve | downTransport .left U (fV V) = V} :=
        measurableSet_eq_fun (hginv_m.comp hfV_m) measurable_id
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_disj : MeasurableSet {c : Curve | Disjoint c.realTrace Side.right.ray} := by
        have heq : {c : Curve | Disjoint c.realTrace Side.right.ray} =
            {c : Curve | Disjoint c.trace Side.right.physicalRay} := by
          ext c; simp only [mem_setOf_eq, Set.disjoint_left]
          constructor
          · rintro h _ hc ⟨x, hx, rfl⟩; exact h hc hx
          · intro h x hx hxr; exact h hx ⟨x, hxr, rfl⟩
        rw [heq]; exact measurableSet_disjoint_ray .right
      refine (ae_map_iff measurable_snd.aemeasurable
        (hm_eq.inter (N4_5I.measurableSet_simple.inter
          ((hm_hc.inter hm_disj).preimage N17_2Rev.continuous_rev.measurable)))).2 ?_
      filter_upwards [hinv_ae] with mv hmv
      exact ⟨hmv.2.1, hmv.2.2.1, hmv.2.2.2.1, hmv.2.2.2.2⟩
    filter_upwards [hV'_ae_V, hV_safe] with V ⟨hV's, hV'h, hV'free, hu₂v, hu₂z⟩ ⟨hV_inv, hVs, hVrh, hVrfree⟩
    set V' := fV V
    set qV' := incident V' (-1)
    have hFR_V' : FreeLeft V' := ⟨hV's, hV'h, hV'free⟩
    have hqV'_spec := hFR_V'.spec
    have hqV'_fl := hFR_V'.first_last
    have hqV'_sc : StripChart qV'.chart (onSphere qV'.dom) (pt 0) pole := by
      have h := hqV'_spec.1.2.2.2.2.1
      rwa [hqV'_fl.1, hqV'_fl.2, show V'.run 0 = pt 0 from hV'h.1, show V'.run 1 = pole from hV'h.2.1] at h
    -- `p₂ := p₁.turned.afterUp .right qV' (u₂ V')` has zero right wall, so `p₂.ordinaryLaw k = adjLaw k p.r (avoid k)`!
    let p₂ := p₁.turned.afterUp .right qV' (u₂ V')
    have hp₂_v : p₂.valid :=
      Profile.afterUp_valid hp₁_t_v hu₂v hV's hV'h hV'free hqV'_spec.1 hFR_V'.side_eq
    have hp₂_z : ∀ s : Side, p₂.required s → ∀ x : ℝ, 0 ≤ x → (p₂.wall s).val x = 0 := by
      intro s hs x hx
      have hsr : s = .right := by
        rcases hs with h | h <;> simp [p₂, Profile.afterUp, Profile.turned, hp₁_one, Side.opp] at h
        exact h.symm
      subst hsr; simpa [p₂, Profile.afterUp] using hu₂z x hx
    have hp₂_ord : p₂.ordinaryLaw k = adjLaw k p.r (avoid k) := by
      have h := ordinaryLaw_zero_eq_adjLaw hk hp₂_v hp₂_z
      have hl : p₂.redrawWeight k .left = p.r := by
        have hnl : ¬ p₂.required .left := by
          rintro (h | h) <;> simp [p₂, Profile.afterUp, Profile.turned, hp₁_one, Side.opp] at h
        rw [Profile.redrawWeight, if_neg hnl]; rfl
      have hr : p₂.redrawWeight k .right = avoid k := by
        have hrr : p₂.required .right :=
          Or.inr (by simp [p₂, Profile.afterUp, Profile.turned, hp₁_one, Side.opp])
        rw [Profile.redrawWeight, if_pos hrr]
      rwa [hl, hr] at h
    dsimp only [Side.opp, Side.sign]
    rw [hp₂_ord]
    -- Push `inChart qV'.chart (adjLaw k p.r (avoid k))` through `finv = fun M' => N3_2.joinRight (U, revEx M')`
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hqV'_pc := hqV'_spec.1.2.2.2.2.1.1.1.2
    have hqV'_maps : MapsTo qV'.chart (closure half) (closure half) := fun z hz => by
      have hsub : onSphere qV'.dom ⊆ half :=
        fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hqV'_spec.1 hw).1, rfl⟩
      exact closure_mono hsub (ChartChoice.chart_mem_closure hqV'_spec.1.2.2.2.2.1 hz)
    have hqU_pc := hqU_spec.1.2.2.2.2.1.1.1.2
    have hgood_adj := N3_2.good_adjacent hk hr_gt hav_gt
    have hmap_comp : (inChart qV'.chart (adjLaw k p.r (avoid k))).map finv =
        inChart (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange) (adjLaw k (avoid k) p.r) := by
      -- First rewrite `adjLaw k (avoid k) p.r = reverseLaw (adjLaw k p.r (avoid k)) = (adjLaw k p.r (avoid k)).map revEx`!
      have hrev_adj : adjLaw k (avoid k) p.r = (adjLaw k p.r (avoid k)).map revEx := by
        rw [map_revEx_eq_reverseLaw, reverseLaw_adjLaw_of_n3_2_n7_1 hk hr_gt hav_gt h32 h71]
      rw [hrev_adj, inChart, inChart]
      have hae1 : AEMeasurable (fun c : Curve => c.map qV'.chart) (adjLaw k p.r (avoid k)) :=
        N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj p.r (avoid k)) hqV'_pc
      have hae2 : AEMeasurable (fun c : Curve => c.map (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange))
          ((adjLaw k p.r (avoid k)).map revEx) := by
        rw [← hrev_adj]
        have hcomp_c : ContinuousOn (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange) (closure half) :=
          hqU_pc.comp (N17_2Rev.continuous_exchange.continuousOn.comp
            (hqV'_pc.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
            (fun z hz => hqV'_maps (N3_2.mapsTo_exchange hz)))
            (fun z hz => N3_2.mapsTo_exchange (hqV'_maps (N3_2.mapsTo_exchange hz)))
        exact N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj (avoid k) p.r) hcomp_c
      rw [AEMeasurable.map_map_of_aemeasurable hfinv_m.aemeasurable hae1,
        AEMeasurable.map_map_of_aemeasurable hae2 measurable_revEx.aemeasurable]
      refine Measure.map_congr ?_
      filter_upwards [hgood_adj] with c hc
      have htr_c : c.trace ⊆ closure half := hc.2.2.2
      have hmap_hc : halfChord (revEx (c.map qV'.chart)) := by
        have hqV'_ends := hFR_V'.ends
        obtain ⟨-, hst, hfn, -⟩ := map_ends_and_openTrace hK htr_c hqV'_pc hqV'_spec.1.2.2.2.2.1.2 hc.1
        have htr_m : (c.map qV'.chart).trace ⊆ closure half := by
          rw [N17_2Chart.map_eq hK htr_c hqV'_pc, N19_2.trace_ofRaw]
          rintro _ ⟨u, rfl⟩; exact hqV'_maps (htr_c (N17_2Chart.rep_mem_trace c u))
        have htr_mr : (c.map qV'.chart).rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure htr_m
        have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
          have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
        obtain ⟨-, hst2, hfn2, -⟩ := map_ends_and_openTrace hK htr_mr N17_2Rev.continuous_exchange.continuousOn
          hex_inj (simple_rev_curve (map_ends_and_openTrace hK htr_c hqV'_pc hqV'_spec.1.2.2.2.2.1.2 hc.1).1)
        refine ⟨?_, ?_, ?_⟩
        · rw [revEx, hst2, start_rev_curve, hfn, hc.2.2.1, show qV'.chart pole = pole from hqV'_ends.2, exchange_pole]
        · rw [revEx, hfn2, finish_rev_curve, hst, hc.2.1, show qV'.chart (pt 0) = pt 0 from hqV'_ends.1, exchange_pt_zero]
        · rw [revEx, N17_2Chart.map_eq hK htr_mr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
          rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (htr_mr (N17_2Chart.rep_mem_trace _ u))
      change N3_2.joinRight (U, revEx (c.map qV'.chart)) =
        (revEx c).map (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange)
      rw [N3_2.joinRight_eq hqU_spec hmap_hc]
      unfold revEx
      have htr_cr : c.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure htr_c
      have htr_cre : (c.rev.map exchange).trace ⊆ closure half := by
        rw [N17_2Chart.map_eq hK htr_cr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (htr_cr (N17_2Chart.rep_mem_trace _ u))
      rw [N3_2.rev_map hK htr_c hqV'_pc,
        N17_2Chart.map_map hK hK htr_cr hqV'_pc hqV'_maps N17_2Rev.continuous_exchange.continuousOn,
        N17_2Chart.map_map hK hK htr_cr
          (N17_2Rev.continuous_exchange.continuousOn.comp hqV'_pc hqV'_maps)
          (fun z hz => N3_2.mapsTo_exchange (hqV'_maps hz)) hqU_pc,
        N17_2Chart.map_map hK hK htr_cr N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
          (hqU_pc.comp (N17_2Rev.continuous_exchange.continuousOn.comp
            (hqV'_pc.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
            (fun z hz => hqV'_maps (N3_2.mapsTo_exchange hz)))
            (fun z hz => N3_2.mapsTo_exchange (hqV'_maps (N3_2.mapsTo_exchange hz))))]
      refine N17_2Chart.map_congr htr_cr fun z _ => ?_
      simp only [Function.comp_apply, N3_2.exchange_exchange]
    rw [hmap_comp]
    -- Show `qU.chart ∘ exchange ∘ qV'.chart ∘ exchange` is `IsBetween (shield (U, V)) (alongRay .right)`!
    have hBet0 : IsBetween (alongRay .left) V' (onSphere qV'.dom) qV'.chart := by
      refine ⟨by rw [alongRay_start, alongRay_finish]; exact hqV'_sc,
        hV'h.1.trans (alongRay_start .left).symm, hV'h.2.1.trans (alongRay_finish .left).symm, ?_, hFR_V'.bank_right⟩
      rw [alongRay_openTrace]
      have hb := hFR_V'.incident_base.2; unfold Pocket.base at hb; rwa [hFR_V'.side_eq] at hb
    have hBet1 : IsBetween (V'.rev.map exchange) ((alongRay .left).rev.map exchange)
        (exchange '' onSphere qV'.dom) (exchange ∘ qV'.chart ∘ exchange) :=
      isBetween_of_exchange (by
        rw [N14_1.alongRay_eq]; exact N4_5B.simple_ofRaw (N14_1.injective_rayRaw .left))
        ⟨alongRay_start .left, alongRay_finish .left, by
          rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace]
          rintro z ((rfl | rfl) | ⟨x, -, rfl⟩)
          · exact N6_6.pt_zero_mem_closure_half
          · exact N17_2Chart.pole_mem
          · exact N9_8.realPt_mem_closure_half x⟩
        hV's hV'h
        (fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hqV'_spec.1 hw).1, rfl⟩) hBet0
    have hBet2 : IsBetween ((V'.rev.map exchange).map qU.chart) (((alongRay .left).rev.map exchange).map qU.chart)
        (qU.chart '' (exchange '' onSphere qV'.dom)) (qU.chart ∘ (exchange ∘ qV'.chart ∘ exchange)) := by
      have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
        have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
      have hV'r_s := simple_rev_curve hV's
      have hV'r_tr := N3_2.trace_rev_subset isClosed_closure hV'h.2.2
      obtain ⟨h1s, h1st, h1fn, -⟩ := map_ends_and_openTrace hK hV'r_tr N17_2Rev.continuous_exchange.continuousOn hex_inj hV'r_s
      have h1h : halfChord (V'.rev.map exchange) := ⟨by rw [h1st, start_rev_curve, hV'h.2.1, exchange_pole],
        by rw [h1fn, finish_rev_curve, hV'h.1, exchange_pt_zero], by
          rw [N17_2Chart.map_eq hK hV'r_tr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
          rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (hV'r_tr (N17_2Chart.rep_mem_trace _ u))⟩
      have haL_s : (alongRay .left).Simple := by
        rw [N14_1.alongRay_eq]; exact N4_5B.simple_ofRaw (N14_1.injective_rayRaw .left)
      have haL_tr : (alongRay .left).trace ⊆ closure half := by
        rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace]
        rintro z ((rfl | rfl) | ⟨x, -, rfl⟩)
        · exact N6_6.pt_zero_mem_closure_half
        · exact N17_2Chart.pole_mem
        · exact N9_8.realPt_mem_closure_half x
      have haLr_tr := N3_2.trace_rev_subset isClosed_closure haL_tr
      obtain ⟨h2s, h2st, h2fn, -⟩ := map_ends_and_openTrace hK haLr_tr
        N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve haL_s)
      have h2h : halfChord ((alongRay .left).rev.map exchange) :=
        ⟨by rw [h2st, start_rev_curve, alongRay_finish, exchange_pole],
         by rw [h2fn, finish_rev_curve, alongRay_start, exchange_pt_zero], by
          rw [N17_2Chart.map_eq hK haLr_tr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
          rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (haLr_tr (N17_2Chart.rep_mem_trace _ u))⟩
      refine isBetween_push_pocket h1s h1h h2s h2h ?_ hBet1 hqU_sc
      rintro _ ⟨p, ⟨w, hw, rfl⟩, rfl⟩
      have hwH : w ∈ H := (N9_8.dom_subset hqV'_spec.1 hw).1
      have hw0 : w ≠ 0 := N7_1F.ne_zero_of_mem hwH
      have he : exchange (pt w) = pt (N7_1F.J w) := exchange_pt hw0
      rw [he]; exact N17_2Chart.mem_half.2 (N7_1F.J_mem hwH)
    -- Identify the two banks with `shield (U, V) = V.rev` and `alongRay .right`!
    have hbank_L : (V'.rev.map exchange).map qU.chart = V.rev := by
      have htr_r := N3_2.trace_rev_subset isClosed_closure hV'h.2.2
      have htr_re : (revEx V').trace ⊆ closure half := by
        rw [revEx, N17_2Chart.map_eq hK htr_r N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (htr_r (N17_2Chart.rep_mem_trace _ u))
      have hhc_re : halfChord (revEx V') := by
        have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
          have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
        obtain ⟨-, hst1, hfn1, -⟩ := map_ends_and_openTrace hK htr_r
          N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hV's)
        exact ⟨by rw [revEx, hst1, start_rev_curve, hV'h.2.1, exchange_pole],
          by rw [revEx, hfn1, finish_rev_curve, hV'h.1, exchange_pt_zero], htr_re⟩
      have h1 : pocketTransport .left U (revEx V') = V.rev := by
        have := congrArg Curve.rev hV_inv
        simpa [downTransport, rev_rev_curve] using this
      have hj : pocketTransport .left U (revEx V') = (revEx V').map qU.chart :=
        N3_2.joinRight_eq hqU_spec hhc_re
      exact hj.symm.trans h1
    have hBet_fin : IsBetween V.rev (alongRay .right)
        (qU.chart '' (exchange '' onSphere qV'.dom)) (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange) := by
      have hsc_fin : StripChart (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange)
          (qU.chart '' (exchange '' onSphere qV'.dom)) V.rev.start V.rev.finish := by
        have h := hBet2.1; rwa [hbank_L] at h
      refine ⟨hsc_fin, (alongRay_start .right).trans hVrh.1.symm, (alongRay_finish .right).trans hVrh.2.1.symm, ?_, ?_⟩
      · have h := hBet2.2.2.2.1; rwa [hbank_L] at h
      · have h := hBet2.2.2.2.2
        rw [h, alongRay_openTrace]
        -- `(((alongRay .left).rev.map exchange).map qU.chart).openTrace = qU.chart '' Side.right.physicalRay = Side.right.physicalRay`
        have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
          have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
        have haL_s : (alongRay .left).Simple := by
          rw [N14_1.alongRay_eq]; exact N4_5B.simple_ofRaw (N14_1.injective_rayRaw .left)
        have haL_tr : (alongRay .left).trace ⊆ closure half := by
          rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace]
          rintro z ((rfl | rfl) | ⟨x, -, rfl⟩)
          · exact N6_6.pt_zero_mem_closure_half
          · exact N17_2Chart.pole_mem
          · exact N9_8.realPt_mem_closure_half x
        have haLr_tr := N3_2.trace_rev_subset isClosed_closure haL_tr
        obtain ⟨hs1, -, -, hop1⟩ := map_ends_and_openTrace hK haLr_tr
          N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve haL_s)
        have htr1 : ((alongRay .left).rev.map exchange).trace ⊆ closure half := by
          rw [N17_2Chart.map_eq hK haLr_tr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
          rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (haLr_tr (N17_2Chart.rep_mem_trace _ u))
        obtain ⟨-, -, -, hop2⟩ := map_ends_and_openTrace hK htr1 hqU_pc hqU_sc.2 hs1
        have hop_rev : (alongRay .left).rev.openTrace = Side.left.physicalRay := by
          rw [openTrace_rev_curve haL_s, alongRay_openTrace .left]
        rw [hop2, hop1, hop_rev, exchange_physicalRay .left]
        have hb := N14_1.base_eq' hUs hUh.1 hUh.2.1 hUfree hqU_spec.1 hqU_side
        unfold Pocket.base bank at hb; rwa [hqU_side] at hb
    -- Conclude by `N7_4ShieldUniq.betweenLaw_eq_inChart`!
    have hrwL : p.redrawWeight k .left = avoid k := by simp [Profile.redrawWeight, hreqL]
    have hrwR : p.redrawWeight k .right = p.r := by
      have hnr : ¬ p.required .right := by rintro (h | h) <;> rw [hone] at h <;> cases h
      simp [Profile.redrawWeight, hnr]
    have htr := N3_2.ae_trace hk.1 (N3_2.ordered_adj (avoid k) p.r)
    have hbet := betweenLaw_eq_inChart hVrh.1 hVrh.2.1 hBet_fin (ChartChoice.adjLaw_dil hk.1 (avoid k) p.r) htr
    change inChart (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange) (adjLaw k (avoid k) p.r) =
      betweenLaw V.rev (alongRay .right) (adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right))
    rw [hrwL, hrwR, hbet]
  have hGred := given_of_disintegrate_snd hKU_given hRm hRp hfib
  exact balanced_of_oneSide_left hone hJ₁P hJ₁fst hG₁ hGred hred_m

/-- Exact one-wall balance for `p.one = some .right` (exact symmetric mirror of `oneWall_left_balanced_of_exchange`). -/
theorem oneWall_right_balanced_of_exchange {k : ℝ} {p : Profile} {remWall : Side → Wall → Curve → Wall}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = some .right)
    (h72 : N7_2At k) (hEx : UpPassExchange k remWall)
    (h32 : ∀ (q l r : ℝ), flowing q → -2 < l → -2 < r → AdjacentReversal q l r)
    (h71 : ∀ l r : ℝ, -2 < l → -2 < r → AdjacentReversal 4 l r) :
    p.balanced k (p.ordinaryLaw k) := by
  have hreqR : p.required .right := Or.inr hone
  have hr_gt : -2 < p.r := hp.2 (by simp [hone])
  have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1]
  obtain ⟨-, -, -, hordP, -⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  haveI : IsProbabilityMeasure (p.ordinaryLaw k) := hordP
  obtain ⟨hKm, hKps⟩ := hEx.sideKernel_ok p .right hp he hreqR
  have hKp : ∀ᵐ M ∂p.ordinaryLaw k, IsProbabilityMeasure (bufferedWalks k .right (p.wall .right) M) :=
    hKps.mono fun _ h => h.1
  obtain ⟨J₁, hJ₁P, hJ₁fst, hG₁⟩ := exists_joint_of_given hKm hKp
  haveI : IsProbabilityMeasure J₁ := hJ₁P
  let J_up : Measure (Curve × Curve) := J₁.map (fun z => (z.1, z.2.1))
  have hproj_m : Measurable (fun z : Curve × WalkPair => (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  haveI : IsProbabilityMeasure J_up :=
    (Measure.isProbabilityMeasure_map_iff (μ := J₁) hproj_m.aemeasurable).2 inferInstance
  have hJup_fst : J_up.map Prod.fst = p.ordinaryLaw k := by
    rw [Measure.map_map measurable_fst hproj_m]; exact hJ₁fst
  have hG_up_fwd : Given J_up Prod.fst Prod.snd
      (fun M => (bufferedWalks k .right (p.wall .right) M).map Prod.fst) := by
    have h1 := given_map_snd measurable_fst hG₁
    have hK_aem : AEMeasurable (fun M => (bufferedWalks k .right (p.wall .right) M).map Prod.fst)
        (J_up.map Prod.fst) := by rw [hJup_fst, ← hJ₁fst]; exact h1.2.2.1
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hK_aem,
      by rw [hJup_fst, ← hJ₁fst]; exact h1.2.2.2.1, fun A B hA hB => ?_⟩
    rw [show {q : Curve × Curve | q.1 ∈ A ∧ q.2 ∈ B} = Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B from rfl,
      Measure.map_apply hproj_m ((measurable_fst hA).inter (measurable_snd hB))]
    have h2 := h1.2.2.2.2 A B hA hB
    change J₁ ((fun z => (z.1, z.2.1)) ⁻¹' (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B)) = _ at h2
    rw [h2]
    have hfm : AEMeasurable (fun M => (bufferedWalks k .right (p.wall .right) M).map Prod.fst B)
        (J_up.map Prod.fst) := (Measure.measurable_coe hB).comp_aemeasurable hK_aem
    have hfm1 : AEMeasurable (fun M => (bufferedWalks k .right (p.wall .right) M).map Prod.fst B)
        (J₁.map Prod.fst) := by rwa [hJ₁fst, ← hJup_fst]
    have hs1 := setLIntegral_map_ae hA hfm1 measurable_fst
    have hs2 := setLIntegral_map_ae hA hfm measurable_fst
    rw [← hs1, ← hs2, hJ₁fst, hJup_fst]
  let u_rem := remWall .right (p.wall .right)
  obtain ⟨hU_ae, hG_U_Jup⟩ := hEx.up_exchange p .right hp he hreqR J_up inferInstance hJup_fst hG_up_fwd
  have hU_map_eq : J_up.map Prod.snd = J₁.map (Prod.fst ∘ Prod.snd) := by
    rw [Measure.map_map measurable_snd hproj_m]; rfl
  have hG_U_J₁ : Given J₁ (Prod.fst ∘ Prod.snd) Prod.fst
      (fun U => inChart (incident U (-1)).chart ((p.afterUp .right (incident U (-1)) (u_rem U)).ordinaryLaw k)) := by
    have hKm' : AEMeasurable
        (fun U => inChart (incident U (-1)).chart ((p.afterUp .right (incident U (-1)) (u_rem U)).ordinaryLaw k))
        (J₁.map (Prod.fst ∘ Prod.snd)) := hU_map_eq ▸ hG_U_Jup.2.2.1
    refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, measurable_fst.aemeasurable,
      hKm', hU_map_eq ▸ hG_U_Jup.2.2.2.1, fun A B hA hB => ?_⟩
    have h1 := hG_U_Jup.2.2.2.2 A B hA hB
    rw [show {q : Curve × Curve | q.2 ∈ A ∧ q.1 ∈ B} = Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' B from rfl,
      Measure.map_apply hproj_m ((measurable_snd hA).inter (measurable_fst hB))] at h1
    change J₁ {z : Curve × WalkPair | (Prod.fst ∘ Prod.snd) z ∈ A ∧ z.1 ∈ B} = _ at h1
    rw [h1]
    have hfm : AEMeasurable (fun U => inChart (incident U (-1)).chart
        ((p.afterUp .right (incident U (-1)) (u_rem U)).ordinaryLaw k) B)
        (J₁.map (Prod.fst ∘ Prod.snd)) := (Measure.measurable_coe hB).comp_aemeasurable hKm'
    have hs1 := setLIntegral_map_ae hA (hU_map_eq.symm ▸ hfm) measurable_snd
    have hs2 := setLIntegral_map_ae hA hfm (measurable_fst.comp measurable_snd)
    dsimp only [Function.comp_apply] at hs1 hs2
    dsimp only [Side.opp, Side.sign]
    rw [← hs1, hU_map_eq, hs2]
    rfl
  obtain ⟨K_U, hKU_given, hKU_fib⟩ :=
    hEx.down_fiber_oneWall p .right hp he hone J₁ hJ₁P hJ₁fst hG₁ hG_U_J₁
  let R : WalkPair → Measure Curve := fun wR => p.redraw k (alongRay .left, shield wR)
  have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
    (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
      ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
  have hm_disjL : MeasurableSet {c : Curve | Disjoint c.realTrace Side.left.ray} := by
    have heq : {c : Curve | Disjoint c.realTrace Side.left.ray} =
        {c : Curve | Disjoint c.trace Side.left.physicalRay} := by
      ext c; simp only [mem_setOf_eq, Set.disjoint_left]
      constructor
      · rintro h _ hc ⟨x, hx, rfl⟩; exact h hc hx
      · intro h x hx hxr; exact h hx ⟨x, hxr, rfl⟩
    rw [heq]; exact measurableSet_disjoint_ray .left
  have hsafe_sh : ∀ᵐ S ∂((J₁.map (fun z => (z.1, ((alongRay .left, (alongRay .left).rev), z.2)))).map
      (shields ∘ Prod.snd)),
      S.1 = alongRay .left ∧ S.2.Simple ∧ halfChord S.2 ∧ Disjoint S.2.realTrace Side.left.ray := by
    have hsh_emb : (J₁.map (fun z => (z.1, ((alongRay .left, (alongRay .left).rev), z.2)))).map
        (shields ∘ Prod.snd) = J₁.map (fun z => (alongRay .left, shield z.2)) := by
      rw [Measure.map_map (measurable_shields.comp measurable_snd)
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))]
      congr 1; funext z; simp [shields, shield, rev_rev_curve]
    rw [hsh_emb]
    refine (ae_map_iff (measurable_const.prodMk (measurable_shield.comp measurable_snd)).aemeasurable
      (((measurableSet_singleton _).preimage measurable_fst).inter
        ((N4_5I.measurableSet_simple.inter (hm_hc.inter hm_disjL)).preimage measurable_snd))).2 ?_
    have hbad : MeasurableSet {p : Curve × Curve | ¬ (p.2.Simple ∧ halfChord p.2.rev ∧
        Disjoint p.2.rev.realTrace Side.left.ray)} :=
      ((N4_5I.measurableSet_simple.inter
        ((hm_hc.inter hm_disjL).preimage N17_2Rev.continuous_rev.measurable)).preimage measurable_snd).compl
    have hzero : J₁ {z : Curve × WalkPair | (Prod.fst ∘ Prod.snd) z ∈ univ ∧
        (z.1, z.2.2) ∈ {p : Curve × Curve | ¬ (p.2.Simple ∧ halfChord p.2.rev ∧
          Disjoint p.2.rev.realTrace Side.left.ray)}} = 0 := by
      rw [hKU_given.2.2.2.2 univ _ MeasurableSet.univ hbad]
      have hfm : AEMeasurable (fun U => K_U U {p : Curve × Curve | ¬ (p.2.Simple ∧ halfChord p.2.rev ∧
          Disjoint p.2.rev.realTrace Side.left.ray)}) (J₁.map (Prod.fst ∘ Prod.snd)) :=
        (Measure.measurable_coe hbad).comp_aemeasurable hKU_given.2.2.1
      rw [← setLIntegral_map_ae MeasurableSet.univ hfm (measurable_fst.comp measurable_snd),
        Measure.restrict_univ]
      refine (lintegral_eq_zero_iff' hfm).2 ?_
      filter_upwards [hKU_fib] with U hU
      exact ae_iff.1 (hU.2.2.2.mono fun mv h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    have hne : ∀ᵐ z ∂J₁, z.2.2.Simple ∧ halfChord z.2.2.rev ∧
        Disjoint z.2.2.rev.realTrace Side.left.ray := by
      rw [ae_iff]
      have hseq : {z : Curve × WalkPair | ¬ (z.2.2.Simple ∧ halfChord z.2.2.rev ∧
          Disjoint z.2.2.rev.realTrace Side.left.ray)} =
          {z : Curve × WalkPair | (Prod.fst ∘ Prod.snd) z ∈ univ ∧
            (z.1, z.2.2) ∈ {p : Curve × Curve | ¬ (p.2.Simple ∧ halfChord p.2.rev ∧
              Disjoint p.2.rev.realTrace Side.left.ray)}} := by
        ext z; simp
      rw [hseq]; exact hzero
    filter_upwards [hne] with z ⟨hs, hh, hd⟩
    exact ⟨rfl, simple_rev_curve hs, hh, hd⟩
  have hred_m : AEMeasurable (p.redraw k)
      ((J₁.map (fun z => (z.1, ((alongRay .left, (alongRay .left).rev), z.2)))).map
        (shields ∘ Prod.snd)) :=
    aemeasurable_redraw_oneWall_right hk hp hsafe_sh
  have hsh_emb' : (J₁.map (fun z => (z.1, ((alongRay .left, (alongRay .left).rev), z.2)))).map
      (shields ∘ Prod.snd) = (J₁.map Prod.snd).map (fun wR : WalkPair => (alongRay .left, shield wR)) := by
    rw [Measure.map_map (measurable_shields.comp measurable_snd)
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)),
      Measure.map_map (measurable_const.prodMk measurable_shield) measurable_snd]
    congr 1; funext z; simp [shields, shield, rev_rev_curve]
  have hRm : AEMeasurable R (J₁.map Prod.snd) :=
    (hsh_emb' ▸ hred_m).comp_measurable (measurable_const.prodMk measurable_shield)
  have hRp : ∀ᵐ wR ∂J₁.map Prod.snd, IsProbabilityMeasure (R wR) := by
    have htr := N3_2.ae_trace hk.1 (N3_2.ordered_adj p.r (avoid k))
    haveI : IsProbabilityMeasure (adjLaw k p.r (avoid k)) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj p.r (avoid k))
    filter_upwards [ae_of_ae_map (measurable_const.prodMk measurable_shield).aemeasurable
      (hsh_emb' ▸ hsafe_sh)] with wR ⟨_, hRs, hRh, hRfree⟩
    have hFR : FreeLeft (shield wR) := ⟨hRs, hRh, hRfree⟩
    have hq₂ := hFR.spec
    have hBet : IsBetween (alongRay .left) (shield wR) (onSphere (incident (shield wR) (-1)).dom)
        (incident (shield wR) (-1)).chart := by
      have hfl := hFR.first_last
      have hsc := hq₂.1.2.2.2.2.1
      rw [hfl.1, hfl.2, show (shield wR).run 0 = pt 0 from hRh.1, show (shield wR).run 1 = pole from hRh.2.1] at hsc
      refine ⟨by rw [alongRay_start, alongRay_finish]; exact hsc,
        hRh.1.trans (alongRay_start .left).symm, hRh.2.1.trans (alongRay_finish .left).symm, ?_, hFR.bank_right⟩
      rw [alongRay_openTrace]
      have hb := hFR.incident_base.2; unfold Pocket.base at hb; rwa [hFR.side_eq] at hb
    have hrew : R wR = inChart (incident (shield wR) (-1)).chart (adjLaw k p.r (avoid k)) := by
      have hrwR : p.redrawWeight k .right = avoid k := by simp [Profile.redrawWeight, hreqR]
      have hrwL : p.redrawWeight k .left = p.r := by
        have hnl : ¬ p.required .left := by rintro (h | h) <;> rw [hone] at h <;> cases h
        simp [Profile.redrawWeight, hnl]
      change betweenLaw (alongRay .left) (shield wR) (adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right)) = _
      rw [hrwL, hrwR]
      exact betweenLaw_eq_inChart (alongRay_start .left) (alongRay_finish .left) hBet
        (ChartChoice.adjLaw_dil hk.1 p.r (avoid k)) htr
    rw [hrew]
    have hae_m : AEMeasurable (fun c : Curve => c.map (incident (shield wR) (-1)).chart)
        (adjLaw k p.r (avoid k)) :=
      N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj p.r (avoid k)) hq₂.1.2.2.2.2.1.1.1.2
    exact (Measure.isProbabilityMeasure_map_iff (μ := adjLaw k p.r (avoid k)) hae_m).2 inferInstance
  have hfib : ∀ᵐ U ∂J₁.map (Prod.fst ∘ Prod.snd),
      Given (K_U U) Prod.snd Prod.fst (fun V => R (U, V)) := by
    filter_upwards [hU_map_eq ▸ hU_ae, hKU_given.2.2.2.1, hKU_fib] with U hU hKUP hKUf
    obtain ⟨hUs, hUh, hUfree, hurem_v, hurem_bot, hurem_top, hurem_np, -⟩ := hU
    obtain ⟨hK'P, hK'fst, hK'G, hinv_ae⟩ := hKUf
    haveI : IsProbabilityMeasure (K_U U) := hKUP
    let qU := incident U (-1)
    have hFR_U : FreeLeft U := ⟨hUs, hUh, hUfree⟩
    have hqU_spec := hFR_U.spec
    have hqU_fl := hFR_U.first_last
    have hqU_sc : StripChart qU.chart (onSphere qU.dom) (pt 0) pole := by
      have h := hqU_spec.1.2.2.2.2.1
      rwa [hqU_fl.1, hqU_fl.2, show U.run 0 = pt 0 from hUh.1, show U.run 1 = pole from hUh.2.1] at h
    let p₁ := p.afterUp .right qU (u_rem U)
    have hp₁_v : p₁.valid := Profile.afterUp_valid hp hurem_v hUs hUh hUfree hqU_spec.1 hFR_U.side_eq
    have hp₁_one : p₁.one = some .right := hone
    have hp₁_t_v : p₁.turned.valid := Profile.turned_valid hp₁_v
    have hp₁_end : p₁.endsOK := Profile.afterUp_endsOK hp he ⟨hurem_bot.ge, hurem_top.ge⟩ hUs hUh hUfree hqU_spec.1 hFR_U.side_eq
    have hp₁_t_np : ∀ s : Side, p₁.required s → ∀ x : ℝ, 0 ≤ x → (p₁.wall s).val x ≤ 0 := by
      intro s hs x hx
      have hsr : s = .right := by rcases hs with h | h <;> rw [hp₁_one] at h <;> cases h; rfl
      subst hsr; simpa [p₁, Profile.afterUp] using hurem_np x hx
    have hp₁_t_end : p₁.turned.endsOK := (Profile.turned_endsOK_of_nonpos hp₁_v hp₁_end hp₁_t_np).1
    have hp₁_t_reqL : p₁.turned.required .left := Or.inr (by simp [Profile.turned, hp₁_one, Side.opp])
    have hp₁_t_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (p₁.turned.wall .left).val x := by
      intro x hx
      have h1 : p₁.turned.wall .left = (u_rem U).flip := by
        simp [p₁, Profile.turned, Side.opp, Profile.afterUp]
      rw [h1]
      exact (Wall.flip_props_of_nonpos hurem_v ⟨hurem_bot.ge, hurem_top.ge⟩ hurem_np).2.2.2.2 x hx
    let u₂ := remWall .left (p₁.turned.wall .left)
    let fM : Curve → Curve := fun M => revEx (pocketPullback .right U M)
    let fV : Curve → Curve := fun V => downPullbackEx .right U V
    have hfM_m : Measurable fM := measurable_revEx.comp
      ((measurable_pocketPullback .right).comp ((measurable_const (a := U)).prodMk measurable_id))
    have hfV_m : Measurable fV :=
      measurable_revEx.comp ((measurable_pocketPullback .right).comp
        ((measurable_const (a := U)).prodMk N17_2Rev.continuous_rev.measurable))
    let K' := (K_U U).map (fun mv => (fM mv.1, fV mv.2))
    have hK'G' : Given K' Prod.fst Prod.snd
        (fun M' => (bufferedWalks k .left (p₁.turned.wall .left) M').map Prod.fst) := by
      have hw : p₁.turned.wall .left = (u_rem U).flip := by
        simp [p₁, Profile.turned, Side.opp, Profile.afterUp]
      exact (congrArg (fun w : Wall =>
        Given K' Prod.fst Prod.snd (fun M' => (bufferedWalks k .left w M').map Prod.fst)) hw).mpr hK'G
    obtain ⟨hV'_ae, hG_V'⟩ := hEx.up_exchange p₁.turned .left hp₁_t_v hp₁_t_end hp₁_t_reqL K' hK'P hK'fst hK'G'
    let finv : Curve → Curve := fun M' => pocketTransport .right U (revEx M')
    let ginv : Curve → Curve := fun V' => downTransport .right U V'
    have hfinv_m : Measurable finv :=
      (measurable_pocketTransport .right).comp (measurable_const.prodMk measurable_revEx)
    have hginv_m : Measurable ginv :=
      N17_2Rev.continuous_rev.measurable.comp ((measurable_pocketTransport .right).comp
        ((measurable_const (a := U)).prodMk measurable_revEx))
    have hG_back := given_of_map_prod_bij hfM_m hfinv_m hfV_m hginv_m
      (hinv_ae.mono fun _ h => h.1) (hinv_ae.mono fun _ h => h.2.1) hG_V'
    refine N20_0.given_kernel_congr hG_back ?_
    have hK'snd : K'.map Prod.snd = ((K_U U).map Prod.snd).map fV := by
      have hm_pair : Measurable (fun mv : Curve × Curve => (fM mv.1, fV mv.2)) :=
        (hfM_m.comp measurable_fst).prodMk (hfV_m.comp measurable_snd)
      change ((K_U U).map (fun mv => (fM mv.1, fV mv.2))).map Prod.snd = _
      rw [Measure.map_map measurable_snd hm_pair, Measure.map_map hfV_m measurable_snd]
      rfl
    have hV'_ae_V : ∀ᵐ V ∂(K_U U).map Prod.snd,
        (fV V).Simple ∧ halfChord (fV V) ∧ Disjoint (fV V).realTrace Side.right.ray ∧
        (u₂ (fV V)).valid ∧ (∀ x : ℝ, 0 ≤ x → (u₂ (fV V)).val x = 0) := by
      filter_upwards [ae_of_ae_map hfV_m.aemeasurable (hK'snd ▸ hV'_ae)] with V hV'
      exact ⟨hV'.1, hV'.2.1, hV'.2.2.1, hV'.2.2.2.1, hV'.2.2.2.2.2.2.2 hp₁_t_nn⟩
    have hV_safe : ∀ᵐ V ∂(K_U U).map Prod.snd,
        downTransport .right U (fV V) = V ∧
        V.Simple ∧ halfChord V.rev ∧ Disjoint V.rev.realTrace Side.left.ray := by
      have hm_eq : MeasurableSet {V : Curve | downTransport .right U (fV V) = V} :=
        measurableSet_eq_fun (hginv_m.comp hfV_m) measurable_id
      refine (ae_map_iff measurable_snd.aemeasurable
        (hm_eq.inter (N4_5I.measurableSet_simple.inter
          ((hm_hc.inter hm_disjL).preimage N17_2Rev.continuous_rev.measurable)))).2 ?_
      filter_upwards [hinv_ae] with mv hmv
      exact ⟨hmv.2.1, hmv.2.2.1, hmv.2.2.2.1, hmv.2.2.2.2⟩
    filter_upwards [hV'_ae_V, hV_safe] with V ⟨hV's, hV'h, hV'free, hu₂v, hu₂z⟩ ⟨hV_inv, hVs, hVrh, hVrfree⟩
    set V' := fV V
    set qV' := incident V' 1
    have hFL_V' : Free V' := ⟨hV's, hV'h, hV'free⟩
    have hqV'_spec := hFL_V'.spec
    have hqV'_side : qV'.side = .right :=
      N6_6.side_eq_of_sign (N6_6.ispec_sign hqV'_spec) (by norm_num [Side.sign])
    have hqV'_fl := N14_1.first_last hV's hV'h.1 hV'h.2.1 hqV'_spec.1 (hqV'_side ▸ hV'free)
    have hqV'_sc : StripChart qV'.chart (onSphere qV'.dom) (pt 0) pole := by
      have h := hqV'_spec.1.2.2.2.2.1
      rwa [hqV'_fl.1, hqV'_fl.2, show V'.run 0 = pt 0 from hV'h.1, show V'.run 1 = pole from hV'h.2.1] at h
    let p₂ := p₁.turned.afterUp .left qV' (u₂ V')
    have hp₂_v : p₂.valid :=
      Profile.afterUp_valid hp₁_t_v hu₂v hV's hV'h hV'free hqV'_spec.1 hqV'_side
    have hp₂_z : ∀ s : Side, p₂.required s → ∀ x : ℝ, 0 ≤ x → (p₂.wall s).val x = 0 := by
      intro s hs x hx
      have hsl : s = .left := by
        rcases hs with h | h <;> simp [p₂, Profile.afterUp, Profile.turned, hp₁_one, Side.opp] at h
        exact h.symm
      subst hsl; simpa [p₂, Profile.afterUp] using hu₂z x hx
    have hp₂_ord : p₂.ordinaryLaw k = adjLaw k (avoid k) p.r := by
      have h := ordinaryLaw_zero_eq_adjLaw hk hp₂_v hp₂_z
      have hl : p₂.redrawWeight k .left = avoid k := by
        have hrl : p₂.required .left :=
          Or.inr (by simp [p₂, Profile.afterUp, Profile.turned, hp₁_one, Side.opp])
        rw [Profile.redrawWeight, if_pos hrl]
      have hr : p₂.redrawWeight k .right = p.r := by
        have hnr : ¬ p₂.required .right := by
          rintro (h | h) <;> simp [p₂, Profile.afterUp, Profile.turned, hp₁_one, Side.opp] at h
        rw [Profile.redrawWeight, if_neg hnr]; rfl
      rwa [hl, hr] at h
    dsimp only [Side.opp, Side.sign]
    rw [hp₂_ord]
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hqV'_pc := hqV'_spec.1.2.2.2.2.1.1.1.2
    have hqV'_maps : MapsTo qV'.chart (closure half) (closure half) := fun z hz => by
      have hsub : onSphere qV'.dom ⊆ half :=
        fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hqV'_spec.1 hw).1, rfl⟩
      exact closure_mono hsub (ChartChoice.chart_mem_closure hqV'_spec.1.2.2.2.2.1 hz)
    have hqU_pc := hqU_spec.1.2.2.2.2.1.1.1.2
    have hgood_adj := N3_2.good_adjacent hk hav_gt hr_gt
    have hmap_comp : (inChart qV'.chart (adjLaw k (avoid k) p.r)).map finv =
        inChart (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange) (adjLaw k p.r (avoid k)) := by
      have hrev_adj : adjLaw k p.r (avoid k) = (adjLaw k (avoid k) p.r).map revEx := by
        rw [map_revEx_eq_reverseLaw, reverseLaw_adjLaw_of_n3_2_n7_1 hk hav_gt hr_gt h32 h71]
      rw [hrev_adj, inChart, inChart]
      have hae1 : AEMeasurable (fun c : Curve => c.map qV'.chart) (adjLaw k (avoid k) p.r) :=
        N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj (avoid k) p.r) hqV'_pc
      have hae2 : AEMeasurable (fun c : Curve => c.map (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange))
          ((adjLaw k (avoid k) p.r).map revEx) := by
        rw [← hrev_adj]
        have hcomp_c : ContinuousOn (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange) (closure half) :=
          hqU_pc.comp (N17_2Rev.continuous_exchange.continuousOn.comp
            (hqV'_pc.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
            (fun z hz => hqV'_maps (N3_2.mapsTo_exchange hz)))
            (fun z hz => N3_2.mapsTo_exchange (hqV'_maps (N3_2.mapsTo_exchange hz)))
        exact N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj p.r (avoid k)) hcomp_c
      rw [AEMeasurable.map_map_of_aemeasurable hfinv_m.aemeasurable hae1,
        AEMeasurable.map_map_of_aemeasurable hae2 measurable_revEx.aemeasurable]
      refine Measure.map_congr ?_
      filter_upwards [hgood_adj] with c hc
      have htr_c : c.trace ⊆ closure half := hc.2.2.2
      have htr_m : (c.map qV'.chart).trace ⊆ closure half := by
        rw [N17_2Chart.map_eq hK htr_c hqV'_pc, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact hqV'_maps (htr_c (N17_2Chart.rep_mem_trace c u))
      have htr_mr : (c.map qV'.chart).rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure htr_m
      have htr_revEx : (revEx (c.map qV'.chart)).trace ⊆ closure half := by
        rw [revEx, N17_2Chart.map_eq hK htr_mr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (htr_mr (N17_2Chart.rep_mem_trace _ u))
      change joinLeft (U, revEx (c.map qV'.chart)) =
        (revEx c).map (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange)
      rw [joinLeft_eq hqU_spec htr_revEx]
      unfold revEx
      have htr_cr : c.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure htr_c
      rw [N3_2.rev_map hK htr_c hqV'_pc,
        N17_2Chart.map_map hK hK htr_cr hqV'_pc hqV'_maps N17_2Rev.continuous_exchange.continuousOn,
        N17_2Chart.map_map hK hK htr_cr
          (N17_2Rev.continuous_exchange.continuousOn.comp hqV'_pc hqV'_maps)
          (fun z hz => N3_2.mapsTo_exchange (hqV'_maps hz)) hqU_pc,
        N17_2Chart.map_map hK hK htr_cr N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
          (hqU_pc.comp (N17_2Rev.continuous_exchange.continuousOn.comp
            (hqV'_pc.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
            (fun z hz => hqV'_maps (N3_2.mapsTo_exchange hz)))
            (fun z hz => N3_2.mapsTo_exchange (hqV'_maps (N3_2.mapsTo_exchange hz))))]
      refine N17_2Chart.map_congr htr_cr fun z _ => ?_
      simp only [Function.comp_apply, N3_2.exchange_exchange]
    rw [hmap_comp]
    have hBet0 : IsBetween V' (alongRay .right) (onSphere qV'.dom) qV'.chart := by
      refine ⟨by rw [hV'h.1, hV'h.2.1]; exact hqV'_sc,
        (alongRay_start .right).trans hV'h.1.symm, (alongRay_finish .right).trans hV'h.2.1.symm, ?_, ?_⟩
      · have hb := hqV'_spec.1.2.2.2.2.2.2.2.1; rw [hqV'_side] at hb
        simpa [Side.opp, Pocket.arc, hqV'_fl.1, hqV'_fl.2, N1_1.part_zero_one] using hb
      · rw [alongRay_openTrace]
        have hb := N14_1.base_eq' hV's hV'h.1 hV'h.2.1 hV'free hqV'_spec.1 hqV'_side
        unfold Pocket.base at hb; rwa [hqV'_side] at hb
    have haR_s : (alongRay .right).Simple := by
      rw [N14_1.alongRay_eq]; exact N4_5B.simple_ofRaw (N14_1.injective_rayRaw .right)
    have haR_tr : (alongRay .right).trace ⊆ closure half := by
      rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace]
      rintro z ((rfl | rfl) | ⟨x, -, rfl⟩)
      · exact N6_6.pt_zero_mem_closure_half
      · exact N17_2Chart.pole_mem
      · exact N9_8.realPt_mem_closure_half x
    have hBet1 : IsBetween ((alongRay .right).rev.map exchange) (V'.rev.map exchange)
        (exchange '' onSphere qV'.dom) (exchange ∘ qV'.chart ∘ exchange) :=
      isBetween_of_exchange hV's hV'h haR_s ⟨alongRay_start .right, alongRay_finish .right, haR_tr⟩
        (fun _ ⟨w, hw, hwe⟩ => hwe ▸ ⟨w, (N9_8.dom_subset hqV'_spec.1 hw).1, rfl⟩) hBet0
    have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
      have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
    have haRr_tr := N3_2.trace_rev_subset isClosed_closure haR_tr
    obtain ⟨h1s, h1st, h1fn, hop1⟩ := map_ends_and_openTrace hK haRr_tr
      N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve haR_s)
    have h1h : halfChord ((alongRay .right).rev.map exchange) :=
      ⟨by rw [h1st, start_rev_curve, alongRay_finish, exchange_pole],
       by rw [h1fn, finish_rev_curve, alongRay_start, exchange_pt_zero], by
        rw [N17_2Chart.map_eq hK haRr_tr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (haRr_tr (N17_2Chart.rep_mem_trace _ u))⟩
    have hV'r_tr := N3_2.trace_rev_subset isClosed_closure hV'h.2.2
    obtain ⟨h2s, h2st, h2fn, -⟩ := map_ends_and_openTrace hK hV'r_tr
      N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hV's)
    have h2h : halfChord (V'.rev.map exchange) :=
      ⟨by rw [h2st, start_rev_curve, hV'h.2.1, exchange_pole],
       by rw [h2fn, finish_rev_curve, hV'h.1, exchange_pt_zero], by
        rw [N17_2Chart.map_eq hK hV'r_tr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (hV'r_tr (N17_2Chart.rep_mem_trace _ u))⟩
    have hBet2 : IsBetween (((alongRay .right).rev.map exchange).map qU.chart) ((V'.rev.map exchange).map qU.chart)
        (qU.chart '' (exchange '' onSphere qV'.dom)) (qU.chart ∘ (exchange ∘ qV'.chart ∘ exchange)) := by
      refine isBetween_push_pocket h1s h1h h2s h2h ?_ hBet1 hqU_sc
      rintro _ ⟨p, ⟨w, hw, rfl⟩, rfl⟩
      have hwH : w ∈ H := (N9_8.dom_subset hqV'_spec.1 hw).1
      have hw0 : w ≠ 0 := N7_1F.ne_zero_of_mem hwH
      have he : exchange (pt w) = pt (N7_1F.J w) := exchange_pt hw0
      rw [he]; exact N17_2Chart.mem_half.2 (N7_1F.J_mem hwH)
    have hbank_R : (V'.rev.map exchange).map qU.chart = V.rev := by
      have h1 : pocketTransport .right U (revEx V') = V.rev := by
        have := congrArg Curve.rev hV_inv
        simpa [downTransport, rev_rev_curve] using this
      exact (joinLeft_eq hqU_spec h2h.2.2).symm.trans h1
    have hBet_fin : IsBetween (alongRay .left) V.rev
        (qU.chart '' (exchange '' onSphere qV'.dom)) (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange) := by
      have hsc_fin : StripChart (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange)
          (qU.chart '' (exchange '' onSphere qV'.dom)) (alongRay .left).start (alongRay .left).finish := by
        have h := hBet2.1
        obtain ⟨-, hst', hfn', -⟩ := map_ends_and_openTrace hK h1h.2.2 hqU_pc hqU_sc.2 h1s
        rw [hst', hfn', h1h.1, h1h.2.1, hqU_sc.1.2.1, hqU_sc.1.2.2] at h
        rwa [alongRay_start, alongRay_finish]
      refine ⟨hsc_fin, hVrh.1.trans (alongRay_start .left).symm, hVrh.2.1.trans (alongRay_finish .left).symm, ?_, ?_⟩
      · have h := hBet2.2.2.2.1
        rw [h, alongRay_openTrace]
        obtain ⟨-, -, -, hop2⟩ := map_ends_and_openTrace hK h1h.2.2 hqU_pc hqU_sc.2 h1s
        have hop_rev : (alongRay .right).rev.openTrace = Side.right.physicalRay := by
          rw [openTrace_rev_curve haR_s, alongRay_openTrace .right]
        rw [hop2, hop1, hop_rev, exchange_physicalRay .right]
        have hb := hFR_U.incident_base.2; unfold Pocket.base bank at hb; rwa [hFR_U.side_eq] at hb
      · have h := hBet2.2.2.2.2; rwa [hbank_R] at h
    have hrwR : p.redrawWeight k .right = avoid k := by simp [Profile.redrawWeight, hreqR]
    have hrwL : p.redrawWeight k .left = p.r := by
      have hnl : ¬ p.required .left := by rintro (h | h) <;> rw [hone] at h <;> cases h
      simp [Profile.redrawWeight, hnl]
    have htr := N3_2.ae_trace hk.1 (N3_2.ordered_adj p.r (avoid k))
    have hbet := betweenLaw_eq_inChart (alongRay_start .left) (alongRay_finish .left) hBet_fin
      (ChartChoice.adjLaw_dil hk.1 p.r (avoid k)) htr
    change inChart (qU.chart ∘ exchange ∘ qV'.chart ∘ exchange) (adjLaw k p.r (avoid k)) =
      betweenLaw (alongRay .left) V.rev (adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right))
    rw [hrwL, hrwR, hbet]
  have hGred := given_of_disintegrate_snd hKU_given hRm hRp hfib
  exact balanced_of_oneSide_right hone hJ₁P hJ₁fst hG₁ hGred hred_m

/-! ### 4. Two-wall balance (`p.one = none`) via Order B and top-level `n7_4_of_exchange` -/

/-- Exact two-wall balance for `p.one = none` via Order B (`upPass .left`, `upPass .right`,
`n7_2` reversal to nonnegative `p₂.turned`, `downPass .left`, `downPass .right` leaving `0`,
`n3_2`/`n7_1` reversal back, and `N7_4ShieldUniq.betweenLaw_eq_inChart`). -/
theorem twoWalls_balanced_of_exchange {k : ℝ} {p : Profile} {remWall : Side → Wall → Curve → Wall}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hone : p.one = none)
    (h72 : N7_2At k) (hEx : UpPassExchange k remWall)
    (h32 : ∀ (q l r : ℝ), flowing q → -2 < l → -2 < r → AdjacentReversal q l r)
    (h71 : ∀ l r : ℝ, -2 < l → -2 < r → AdjacentReversal 4 l r) :
    p.balanced k (p.ordinaryLaw k) := by
  have hreqL : p.required .left := Or.inl hone
  have hreqR : p.required .right := Or.inl hone
  have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1]
  obtain ⟨-, -, -, hordP, -⟩ := ordinaryLaw_of_n7_2 he (h72 p hp)
  haveI : IsProbabilityMeasure (p.ordinaryLaw k) := hordP
  obtain ⟨hKLm, hKLps⟩ := hEx.sideKernel_ok p .left hp he hreqL
  obtain ⟨hKRm, hKRps⟩ := hEx.sideKernel_ok p .right hp he hreqR
  have hKeq : ∀ M, p.K k M = (bufferedWalks k .left (p.wall .left) M).prod
      (bufferedWalks k .right (p.wall .right) M) := fun M => by
    simp [Profile.K, Profile.sideKernel, hreqL, hreqR]
  have hKLp : ∀ᵐ M ∂p.ordinaryLaw k, IsProbabilityMeasure (bufferedWalks k .left (p.wall .left) M) :=
    hKLps.mono fun _ h => h.1
  have hKRp : ∀ᵐ M ∂p.ordinaryLaw k, IsProbabilityMeasure (bufferedWalks k .right (p.wall .right) M) :=
    hKRps.mono fun _ h => h.1
  obtain ⟨κL, hκLM, hκLae⟩ := exists_markov_kernel_ae hKLm hKLp
  obtain ⟨κR, hκRM, hκRae⟩ := exists_markov_kernel_ae hKRm hKRp
  haveI : IsMarkovKernel κL := hκLM
  haveI : IsMarkovKernel κR := hκRM
  let κProd : ProbabilityTheory.Kernel Curve Walks := κL ×ₖ κR
  have hK_ae_eq : p.K k =ᵐ[p.ordinaryLaw k] κProd := by
    filter_upwards [hκLae, hκRae] with M hL hR
    rw [hKeq M, ← hL, ← hR]; exact (ProbabilityTheory.Kernel.prod_apply κL κR M).symm
  have hKm : AEMeasurable (p.K k) (p.ordinaryLaw k) :=
    κProd.measurable.aemeasurable.congr hK_ae_eq.symm
  have hKp : ∀ᵐ M ∂p.ordinaryLaw k, IsProbabilityMeasure (p.K k M) := by
    filter_upwards [hK_ae_eq] with M hM
    rw [hM]; infer_instance
  obtain ⟨J, hJP, hJfst, hGK⟩ := exists_joint_of_given hKm hKp
  haveI : IsProbabilityMeasure J := hJP
  -- Reorder `Walks = (Curve × Curve) × (Curve × Curve)` into `((U_L, U_R), (V_L, V_R))`
  let splitE : Walks ≃ᵐ (Curve × Curve) × (Curve × Curve) :=
    { toFun := fun W => ((W.1.1, W.2.1), (W.1.2, W.2.2))
      invFun := fun W => ((W.1.1, W.2.1), (W.1.2, W.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
  let J_ord : Measure (Curve × ((Curve × Curve) × (Curve × Curve))) :=
    J.map (fun z => (z.1, splitE z.2))
  have hJord_m : Measurable (fun z : Curve × Walks => (z.1, splitE z.2)) :=
    measurable_fst.prodMk (splitE.measurable.comp measurable_snd)
  haveI : IsProbabilityMeasure J_ord :=
    (Measure.isProbabilityMeasure_map_iff (μ := J) hJord_m.aemeasurable).2 inferInstance
  -- Invoke `twoWall_orderB` on `J`
  obtain ⟨p₂, K_up, hKup_given, hKup_fib⟩ := hEx.twoWall_orderB p hp he hone J hJP hJfst hGK
  have hU_map_eq : J_ord.map (Prod.fst ∘ Prod.snd) = J.map (fun z => (z.2.1.1, z.2.2.1)) := by
    rw [Measure.map_map (measurable_fst.comp measurable_snd) hJord_m]; rfl
  have hKup_ord : Given J_ord (Prod.fst ∘ Prod.snd) (fun p => (p.1, p.2.2)) K_up := by
    have hKm' : AEMeasurable K_up (J_ord.map (Prod.fst ∘ Prod.snd)) :=
      hU_map_eq.symm ▸ hKup_given.2.2.1
    refine ⟨(measurable_fst.comp measurable_snd).aemeasurable,
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable,
      hKm', hU_map_eq.symm ▸ hKup_given.2.2.2.1, fun A B hA hB => ?_⟩
    rw [show {p : Curve × ((Curve × Curve) × (Curve × Curve)) |
        (Prod.fst ∘ Prod.snd) p ∈ A ∧ (p.1, p.2.2) ∈ B} =
        ((Prod.fst ∘ Prod.snd) ⁻¹' A) ∩ ((fun p => (p.1, p.2.2)) ⁻¹' B) from rfl]
    change (J.map (fun z : Curve × Walks => (z.1, splitE z.2)))
      (((Prod.fst ∘ Prod.snd) ⁻¹' A) ∩ ((fun p => (p.1, p.2.2)) ⁻¹' B)) = _
    have hAB_m : MeasurableSet (((Prod.fst ∘ Prod.snd) ⁻¹' A) ∩
        ((fun p : Curve × ((Curve × Curve) × (Curve × Curve)) => (p.1, p.2.2)) ⁻¹' B)) :=
      ((measurable_fst.comp measurable_snd) hA).inter
        ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hB)
    rw [Measure.map_apply hJord_m hAB_m]
    have h1 := hKup_given.2.2.2.2 A B hA hB
    change J {z : Curve × Walks | (z.2.1.1, z.2.2.1) ∈ A ∧ (z.1, (z.2.1.2, z.2.2.2)) ∈ B} = _ at h1
    rw [show (fun z : Curve × Walks => (z.1, splitE z.2)) ⁻¹'
        (((Prod.fst ∘ Prod.snd) ⁻¹' A) ∩ ((fun p => (p.1, p.2.2)) ⁻¹' B)) =
        {z : Curve × Walks | (z.2.1.1, z.2.2.1) ∈ A ∧ (z.1, (z.2.1.2, z.2.2.2)) ∈ B} from rfl, h1]
    have hfm : AEMeasurable (fun uu => K_up uu B) (J_ord.map (Prod.fst ∘ Prod.snd)) :=
      (Measure.measurable_coe hB).comp_aemeasurable hKm'
    have hfm1 : AEMeasurable (fun uu => K_up uu B) (J.map (fun z => (z.2.1.1, z.2.2.1))) :=
      hU_map_eq ▸ hfm
    have hs1 := setLIntegral_map_ae hA hfm1
      ((measurable_fst.comp measurable_fst |>.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd |>.comp measurable_snd))
    have hs2 := setLIntegral_map_ae hA hfm (measurable_fst.comp measurable_snd)
    dsimp only [Function.comp_apply] at hs1 hs2
    rw [← hs1, ← hU_map_eq, hs2]
    rfl
  -- Safe two-wall shields a.e. under `J.map (shields ∘ Prod.snd)`
  have hsafe_two : ∀ᵐ S ∂J.map (shields ∘ Prod.snd),
      S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
      S.2.Simple ∧ halfChord S.2 ∧
      S.2.trace ⊆ closure (onSphere (incident S.1 1).dom) ∧
      Disjoint S.1.openTrace S.2.openTrace := by
    -- Pull `SafeWalks` from `hKup_fib` across `K_up` using `Measure.ae_map_of_ae`?
    -- Better: express the safe-shield predicate via `aemeasurable_redraw_twoWalls` using the measurable
    -- superset of null sets from `hKup_given`!
    -- Wait: let `E_safe : Set Shields` be the exact set of safe shield pairs, and show `(J.map (shields ∘ Prod.snd)) E_safeᶜ = 0`!
    -- Even cleaner: `N7_4Assembly` already knows `K_up uu` has `mvv.2.1.rev, mvv.2.2.rev` safe a.e.;
    -- use `exists_measurable_superset_of_null`? Wait: we want `∀ᵐ S`, i.e., `μ {S | ¬ P S} = 0`, which
    -- holds if `{S | ¬ P S}` is contained in a null measurable set!
    -- Wait: `{c | c.Simple ∧ halfChord c ∧ Disjoint c.realTrace Side.right.ray}` IS measurable,
    -- and what about `S.2.trace ⊆ closure (onSphere (incident S.1 1).dom)` and `Disjoint S.1.openTrace S.2.openTrace`?
    -- They are BOTH consequences of `SafeWalks .left M W.1 ∧ SafeWalks .right M W.2 ∧ p.isMiddle M`!
    -- And `K_up uu` already gives all 7 properties a.e. on `J`, so to integrate over `uu` we only need
    -- measurability of the set `{mvv | ...}` — check: we can show `E_bad` has outer measure `0` directly
    -- using `Measure.map_apply` on `measurableSet` OR prove `measurableSet` of `S.2.trace ⊆ closure ...`
    -- via `readRight` (`S.2 = N3_2.joinRight (S.1, readRight (S.1, S.2))`)!
    -- Let's check: by `N7_4ShieldUniq`, `S.2.trace ⊆ closure (onSphere (incident S.1 1).dom)` holds
    -- iff `N3_2.joinRight (S.1, readRight (S.1, S.2)) = S.2` (measurable equality!) when `Free S.1` and `S.2.Simple`!
    -- Even better: for `J`, we have `hKup_fib` directly on `K_up uu`! Wait: let's build a measurable
    -- event `GoodPair : Set (Curve × (Curve × Curve))`? Actually let's prove `measurableSet_safeTwo`
    -- right here using `N3_2.joinRight` + `readRight`? No, `Disjoint S.1.openTrace S.2.openTrace` is
    -- just `Disjoint (readRight (S.1, S.2)).realTrace Side.left.ray` (measurable via `measurableSet_disjoint_ray .left`!)!
    have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
      (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
        ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
          (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
    have hm_disj : ∀ s : Side, MeasurableSet {c : Curve | Disjoint c.realTrace s.ray} := fun s => by
      have heq : {c : Curve | Disjoint c.realTrace s.ray} =
          {c : Curve | Disjoint c.trace s.physicalRay} := by
        ext c; simp only [mem_setOf_eq, Set.disjoint_left]
        constructor
        · rintro h _ hc ⟨x, hx, rfl⟩; exact h hc hx
        · intro h x hx hxr; exact h hx ⟨x, hxr, rfl⟩
      rw [heq]; exact measurableSet_disjoint_ray s
    -- Measurable set `M_safe : Set Shields` implying all 7 safe-shield conditions!
    let M_safe : Set Shields :=
      {S : Shields | S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
        S.2.Simple ∧ halfChord S.2 ∧
        N3_2.joinRight (S.1, readRight S) = S.2 ∧
        (readRight S).Simple ∧ halfChord (readRight S) ∧
        Disjoint (readRight S).realTrace Side.left.ray}
    have hMsafe_m : MeasurableSet M_safe := by
      have hms_eq : M_safe =
          (Prod.fst ⁻¹' ({c : Curve | c.Simple} ∩ ({c : Curve | halfChord c} ∩
            {c : Curve | Disjoint c.realTrace Side.right.ray}))) ∩
          ((Prod.snd ⁻¹' ({c : Curve | c.Simple} ∩ {c : Curve | halfChord c})) ∩
            ({S : Shields | N3_2.joinRight (S.1, readRight S) = S.2} ∩
              (readRight ⁻¹' ({c : Curve | c.Simple} ∩ ({c : Curve | halfChord c} ∩
                {c : Curve | Disjoint c.realTrace Side.left.ray}))))) := by
        ext S; simp [M_safe, and_assoc]
      rw [hms_eq]
      exact ((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj .right))).preimage measurable_fst).inter
        (((N4_5I.measurableSet_simple.inter hm_hc).preimage measurable_snd).inter
          ((measurableSet_eq_fun (N3_2.measurable_joinRight.comp (measurable_fst.prodMk measurable_readRight))
              measurable_snd).inter
            ((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj .left))).preimage measurable_readRight)))
    have hMsafe_imp : ∀ S ∈ M_safe,
        S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
        S.2.Simple ∧ halfChord S.2 ∧
        S.2.trace ⊆ closure (onSphere (incident S.1 1).dom) ∧
        Disjoint S.1.openTrace S.2.openTrace := by
      rintro S ⟨hLs, hLh, hLfree, hRs, hRh, hj_eq, hR's, hR'h, hR'free⟩
      have hFL : Free S.1 := ⟨hLs, hLh, hLfree⟩
      have hq₁ := hFL.spec
      have hq₁_side : (incident S.1 1).side = .right :=
        N6_6.side_eq_of_sign (N6_6.ispec_sign hq₁) (by norm_num [Side.sign])
      have hq₁_fl := N14_1.first_last hLs hLh.1 hLh.2.1 hq₁.1 (hq₁_side ▸ hLfree)
      have hS2_eq : S.2 = (readRight S).map (incident S.1 1).chart :=
        hj_eq.symm.trans (N3_2.joinRight_eq hq₁ hR'h)
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hq₁_pc := hq₁.1.2.2.2.2.1.1.1.2
      have hsub : S.2.trace ⊆ closure (onSphere (incident S.1 1).dom) := by
        rw [hS2_eq, N17_2Chart.map_eq hK hR'h.2.2 hq₁_pc, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩
        exact ChartChoice.chart_mem_closure hq₁.1.2.2.2.2.1 (hR'h.2.2 (N17_2Chart.rep_mem_trace _ u))
      have hdisj : Disjoint S.1.openTrace S.2.openTrace := by
        obtain ⟨-, -, -, hop⟩ := map_ends_and_openTrace hK hR'h.2.2 hq₁_pc hq₁.1.2.2.2.2.1.2 hR's
        rw [hS2_eq, hop]
        have hbankL : bank (incident S.1 1).chart .left = S.1.openTrace := by
          have hb := hq₁.1.2.2.2.2.2.2.2.1; rw [hq₁_side] at hb
          simpa [Side.opp, Pocket.arc, hq₁_fl.1, hq₁_fl.2, N1_1.part_zero_one] using hb
        rw [← hbankL]
        refine disjoint_left.2 ?_
        rintro _ ⟨_, ⟨x, hxL, rfl⟩, rfl⟩ ⟨w, hwR', hwe⟩
        have hwcl : w ∈ closure half := hR'h.2.2 (by obtain ⟨t, ht, rfl⟩ := hwR'; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
        have hwx : w = realPt x :=
          hq₁.1.2.2.2.2.1.2 hwcl (N9_8.realPt_mem_closure_half x) hwe
        rw [hwx] at hwR'
        have hxtr : x ∈ (readRight S).realTrace := by
          obtain ⟨t, ht, htr⟩ := hwR'; exact ⟨t, Ioo_subset_Icc_self ht, htr⟩
        exact disjoint_left.1 hR'free hxtr hxL
      exact ⟨hLs, hLh, hLfree, hRs, hRh, hsub, hdisj⟩
    -- Every `mvv` satisfying the 7 safe conditions of `hKup_fib` has `(mvv.2.1.rev, mvv.2.2.rev) ∈ M_safe`!
    have h7_to_Msafe : ∀ (S : Shields),
        S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
        S.2.Simple ∧ halfChord S.2 ∧
        S.2.trace ⊆ closure (onSphere (incident S.1 1).dom) ∧
        Disjoint S.1.openTrace S.2.openTrace → S ∈ M_safe := by
      intro S ⟨hLs, hLh, hLfree, hRs, hRh, hRsub, hdisj⟩
      obtain ⟨hFL, hFR', -⟩ := isBetween_composite hLs hLh hLfree hRs hRh hRsub hdisj
      have hq₁ := hFL.spec
      have hq₁_pc := hq₁.1.2.2.2.2.1.1.1.2
      have hq₁_pi := hq₁.1.2.2.2.2.1.2
      have hcl_dom1 : closure (onSphere (incident S.1 1).dom) = (incident S.1 1).chart '' closure half :=
        (N6_6Branch.closed_image hq₁.1).symm
      have hRsub' : S.2.trace ⊆ (incident S.1 1).chart '' closure half := hcl_dom1 ▸ hRsub
      set S_R' := S.2.map (InverseOn (incident S.1 1).chart (closure half))
      have hR'_inside : N3_2.Inside S.2 (incident S.1 1).chart S_R' := by
        refine ⟨hFR'.1, hFR'.2.1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hK1 : IsCompact ((incident S.1 1).chart '' closure half) :=
          isClosed_closure.isCompact.image_of_continuousOn hq₁_pc
        have hinv_c := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hq₁_pc hq₁_pi
        dsimp only [S_R'] at hz
        rw [N17_2Chart.map_eq hK1 hRsub' hinv_c, N19_2.trace_ofRaw] at hz
        obtain ⟨u, rfl⟩ := hz
        obtain ⟨y, hycl, hy⟩ := hRsub' (N17_2Chart.rep_mem_trace S.2 u)
        change (incident S.1 1).chart (InverseOn (incident S.1 1).chart (closure half) (S.2.rep u)) ∈ S.2.trace
        rw [← hy, N6_6Branch.inverse_at hq₁.1 hycl, hy]
        exact N17_2Chart.rep_mem_trace S.2 u
      have hread : readRight S = S_R' := readRight_eq hq₁ hRs hR'_inside
      have hj_eq : N3_2.joinRight (S.1, S_R') = S.2 := by
        rw [N3_2.joinRight_eq hq₁ hFR'.2.1]
        have hK1 : IsCompact ((incident S.1 1).chart '' closure half) :=
          isClosed_closure.isCompact.image_of_continuousOn hq₁_pc
        have hinv_c := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hq₁_pc hq₁_pi
        have hinv_maps : MapsTo (InverseOn (incident S.1 1).chart (closure half))
            ((incident S.1 1).chart '' closure half) (closure half) := by
          rintro _ ⟨w, hw, rfl⟩; rw [N6_6Branch.inverse_at hq₁.1 hw]; exact hw
        rw [N17_2Chart.map_map hK1 isClosed_closure.isCompact hRsub' hinv_c hinv_maps hq₁_pc]
        have hid : EqOn ((incident S.1 1).chart ∘ InverseOn (incident S.1 1).chart (closure half)) id
            ((incident S.1 1).chart '' closure half) := by
          rintro _ ⟨w, hw, rfl⟩; simp [N6_6Branch.inverse_at hq₁.1 hw]
        rw [N17_2Chart.map_congr hRsub' hid, N1_1.map_id]
      exact ⟨hLs, hLh, hLfree, hRs, hRh, hread ▸ hj_eq, hread ▸ hFR'.1, hread ▸ hFR'.2.1, hread ▸ hFR'.2.2⟩
    have hMsafe_ae : ∀ᵐ S ∂J.map (shields ∘ Prod.snd), S ∈ M_safe := by
      refine (ae_map_iff (measurable_shields.comp measurable_snd).aemeasurable hMsafe_m).2 ?_
      have hbad_m : MeasurableSet {mvv : Curve × (Curve × Curve) | (mvv.2.1.rev, mvv.2.2.rev) ∉ M_safe} :=
        (hMsafe_m.preimage ((N17_2Rev.continuous_rev.measurable.comp measurable_fst).prodMk
          (N17_2Rev.continuous_rev.measurable.comp measurable_snd) |>.comp measurable_snd)).compl
      have hzero : J {z : Curve × Walks | (z.2.1.1, z.2.2.1) ∈ univ ∧
          (z.1, (z.2.1.2, z.2.2.2)) ∈ {mvv : Curve × (Curve × Curve) | (mvv.2.1.rev, mvv.2.2.rev) ∉ M_safe}} = 0 := by
        rw [hKup_given.2.2.2.2 univ _ MeasurableSet.univ hbad_m]
        have hfm : AEMeasurable (fun uu => K_up uu {mvv : Curve × (Curve × Curve) |
            (mvv.2.1.rev, mvv.2.2.rev) ∉ M_safe}) (J.map (fun z => (z.2.1.1, z.2.2.1))) :=
          (Measure.measurable_coe hbad_m).comp_aemeasurable hKup_given.2.2.1
        rw [← setLIntegral_map_ae MeasurableSet.univ hfm
            ((measurable_fst.comp measurable_fst |>.comp measurable_snd).prodMk
              (measurable_fst.comp measurable_snd |>.comp measurable_snd)),
          Measure.restrict_univ]
        refine (lintegral_eq_zero_iff' hfm).2 ?_
        filter_upwards [hKup_fib] with uu huu
        have hsub := huu.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        refine ae_iff.1 (hsub.mono fun mvv h => h7_to_Msafe (mvv.2.1.rev, mvv.2.2.rev)
          ⟨simple_rev_curve h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
           simple_rev_curve h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.1⟩)
      rw [ae_iff]
      have hseq : {a : Curve × Walks | ¬ (((shields ∘ Prod.snd) a).1.Simple ∧
          halfChord ((shields ∘ Prod.snd) a).1 ∧
          Disjoint ((shields ∘ Prod.snd) a).1.realTrace Side.right.ray ∧
          ((shields ∘ Prod.snd) a).2.Simple ∧ halfChord ((shields ∘ Prod.snd) a).2 ∧
          N3_2.joinRight (((shields ∘ Prod.snd) a).1, readRight ((shields ∘ Prod.snd) a)) = ((shields ∘ Prod.snd) a).2 ∧
          (readRight ((shields ∘ Prod.snd) a)).Simple ∧ halfChord (readRight ((shields ∘ Prod.snd) a)) ∧
          Disjoint (readRight ((shields ∘ Prod.snd) a)).realTrace Side.left.ray)} =
          {z : Curve × Walks | (z.2.1.1, z.2.2.1) ∈ univ ∧
            (z.1, (z.2.1.2, z.2.2.2)) ∈ {mvv : Curve × (Curve × Curve) | (mvv.2.1.rev, mvv.2.2.rev) ∉ M_safe}} := by
        ext z; simp [M_safe, shields, shield]
      exact (congrArg J hseq).trans hzero
    exact hMsafe_ae.mono hMsafe_imp
  have hred_m : AEMeasurable (p.redraw k) (J.map (shields ∘ Prod.snd)) :=
    aemeasurable_redraw_twoWalls hk hp hsafe_two
  let R_ord : (Curve × Curve) × (Curve × Curve) → Measure Curve :=
    fun w => p.redraw k (shields (splitE.symm w))
  have hsh_ord : (J_ord.map Prod.snd).map (shields ∘ splitE.symm) = J.map (shields ∘ Prod.snd) := by
    rw [Measure.map_map (measurable_shields.comp splitE.symm.measurable) measurable_snd,
      Measure.map_map ((measurable_shields.comp splitE.symm.measurable).comp measurable_snd) hJord_m]
    congr 1
  have hRord_m : AEMeasurable R_ord (J_ord.map Prod.snd) :=
    (hsh_ord ▸ hred_m).comp_measurable (measurable_shields.comp splitE.symm.measurable)
  have hRord_p : ∀ᵐ w ∂J_ord.map Prod.snd, IsProbabilityMeasure (R_ord w) := by
    have htr := N3_2.ae_trace hk.1 (N3_2.ordered_adj (avoid k) (avoid k))
    haveI : IsProbabilityMeasure (adjLaw k (avoid k) (avoid k)) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj (avoid k) (avoid k))
    filter_upwards [ae_of_ae_map (measurable_shields.comp splitE.symm.measurable).aemeasurable
      (hsh_ord ▸ hsafe_two)] with w hS
    obtain ⟨hLs, hLh, hLfree, hRs, hRh, hRsub, hdisj⟩ := hS
    obtain ⟨hFL, hFR', hBet⟩ := isBetween_composite hLs hLh hLfree hRs hRh hRsub hdisj
    have hrew : R_ord w = inChart ((incident (shields (splitE.symm w)).1 1).chart ∘
        (incident ((shields (splitE.symm w)).2.map
          (InverseOn (incident (shields (splitE.symm w)).1 1).chart (closure half))) (-1)).chart)
        (adjLaw k (avoid k) (avoid k)) := by
      have hrwL : p.redrawWeight k .left = avoid k := by simp [Profile.redrawWeight, hreqL]
      have hrwR : p.redrawWeight k .right = avoid k := by simp [Profile.redrawWeight, hreqR]
      change betweenLaw _ _ (adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right)) = _
      rw [hrwL, hrwR]
      exact betweenLaw_eq_inChart hLh.1 hLh.2.1 hBet (ChartChoice.adjLaw_dil hk.1 (avoid k) (avoid k)) htr
    rw [hrew]
    have hq₁_pc := hFL.spec.1.2.2.2.2.1.1.1.2
    have hq₂_pc := hFR'.spec.1.2.2.2.2.1.1.1.2
    have hq₂_maps : MapsTo (incident ((shields (splitE.symm w)).2.map
        (InverseOn (incident (shields (splitE.symm w)).1 1).chart (closure half))) (-1)).chart
        (closure half) (closure half) := fun z hz => by
      have hsub : onSphere (incident ((shields (splitE.symm w)).2.map
          (InverseOn (incident (shields (splitE.symm w)).1 1).chart (closure half))) (-1)).dom ⊆ half :=
        fun _ ⟨x, hx, hxe⟩ => hxe ▸ ⟨x, (N9_8.dom_subset hFR'.spec.1 hx).1, rfl⟩
      exact closure_mono hsub (ChartChoice.chart_mem_closure hFR'.spec.1.2.2.2.2.1 hz)
    have hae_m := N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj (avoid k) (avoid k))
      (hq₁_pc.comp hq₂_pc hq₂_maps)
    exact (Measure.isProbabilityMeasure_map_iff (μ := adjLaw k (avoid k) (avoid k)) hae_m).2 inferInstance
  -- Fiber proof: for a.e. `uu = (U_L, U_R)`, `Given (K_up uu) Prod.snd Prod.fst (fun vv => R_ord (uu, vv))`!
  have hfib_ord : ∀ᵐ uu ∂J_ord.map (Prod.fst ∘ Prod.snd),
      Given (K_up uu) Prod.snd Prod.fst (fun vv => R_ord (uu, vv)) := by
    filter_upwards [hU_map_eq.symm ▸ hKup_given.2.2.2.1, hU_map_eq.symm ▸ hKup_fib] with uu hKUP hfib
    haveI : IsProbabilityMeasure (K_up uu) := hKUP
    obtain ⟨-, -, -, hULs, hULh, hULfree, hURs, hURh, hURsub, hUdisj,
      hK'P, -, -, hinv_ae, hG_K'⟩ := hfib
    set U_L := uu.1; set U_R := uu.2
    set q₁ := incident U_L 1
    set U_R' := readRight (U_L, U_R)
    set q₂ := incident U_R' (-1)
    let fM : Curve → Curve := fun M => revEx (N3_2.readLeft (U_R', readRight (U_L, M)))
    let fV : Curve × Curve → Curve × Curve := fun vv =>
      (revEx (N3_2.readLeft (U_R', readRight (U_L, vv.1.rev))),
       revEx (N3_2.readLeft (U_R', readRight (U_L, vv.2.rev))))
    let finv : Curve → Curve := fun M' => compositeTransport ((U_L, U_R), revEx M')
    let ginv : Curve × Curve → Curve × Curve := fun vv =>
      ((compositeTransport ((U_L, U_R), revEx vv.1)).rev,
       (compositeTransport ((U_L, U_R), revEx vv.2)).rev)
    have hfM_m : Measurable fM := measurable_revEx.comp
      (N3_2.measurable_readLeft.comp (measurable_const.prodMk
        (measurable_readRight.comp (measurable_const.prodMk measurable_id))))
    have hfV_m : Measurable fV :=
      (measurable_revEx.comp (N3_2.measurable_readLeft.comp (measurable_const.prodMk
        (measurable_readRight.comp (measurable_const.prodMk (N17_2Rev.continuous_rev.measurable.comp measurable_fst)))))).prodMk
      (measurable_revEx.comp (N3_2.measurable_readLeft.comp (measurable_const.prodMk
        (measurable_readRight.comp (measurable_const.prodMk (N17_2Rev.continuous_rev.measurable.comp measurable_snd))))))
    have hfinv_m : Measurable finv :=
      measurable_compositeTransport.comp (measurable_const.prodMk measurable_revEx)
    have hginv_m : Measurable ginv :=
      (N17_2Rev.continuous_rev.measurable.comp (measurable_compositeTransport.comp (measurable_const.prodMk
        (measurable_revEx.comp measurable_fst)))).prodMk
      (N17_2Rev.continuous_rev.measurable.comp (measurable_compositeTransport.comp (measurable_const.prodMk
        (measurable_revEx.comp measurable_snd))))
    have hG_back := given_of_map_prod_bij hfM_m hfinv_m hfV_m hginv_m
      (hinv_ae.mono fun _ h => h.1)
      (hinv_ae.mono fun mvv h => Prod.ext h.2.1 h.2.2.1) hG_K'
    refine N20_0.given_kernel_congr hG_back ?_
    -- Identify `(betweenLaw (fV vv).2 (fV vv).1 (adjLaw k (avoid k) (avoid k))).map finv` with `p.redraw k (vv.1.rev, vv.2.rev)`!
    obtain ⟨hFL_U, hFR'_U, hBet_U⟩ := isBetween_composite hULs hULh hULfree hURs hURh hURsub hUdisj
    have hq₁_spec := hFL_U.spec
    have hq₁_pc := hq₁_spec.1.2.2.2.2.1.1.1.2
    have hq₁_pi := hq₁_spec.1.2.2.2.2.1.2
    have hcl_dom1 : closure (onSphere q₁.dom) = q₁.chart '' closure half :=
      (N6_6Branch.closed_image hq₁_spec.1).symm
    have hURsub' : U_R.trace ⊆ q₁.chart '' closure half := hcl_dom1 ▸ hURsub
    have hread_UR : U_R' = U_R.map (InverseOn q₁.chart (closure half)) := by
      refine readRight_eq hq₁_spec hURs ⟨hFR'_U.1, hFR'_U.2.1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hK1 : IsCompact (q₁.chart '' closure half) :=
        isClosed_closure.isCompact.image_of_continuousOn hq₁_pc
      have hinv_c := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hq₁_pc hq₁_pi
      rw [N17_2Chart.map_eq hK1 hURsub' hinv_c, N19_2.trace_ofRaw] at hz
      obtain ⟨u, rfl⟩ := hz
      obtain ⟨y, hycl, hy⟩ := hURsub' (N17_2Chart.rep_mem_trace U_R u)
      change q₁.chart (InverseOn q₁.chart (closure half) (U_R.rep u)) ∈ U_R.trace
      rw [← hy, N6_6Branch.inverse_at hq₁_spec.1 hycl, hy]
      exact N17_2Chart.rep_mem_trace U_R u
    have hq₂_spec : N9_8.ispec U_R' (-1) q₂ := by
      dsimp only [q₂]
      rw [hread_UR]
      exact hFR'_U.spec
    have hq₂_pc := hq₂_spec.1.2.2.2.2.1.1.1.2
    have hq₂_maps : MapsTo q₂.chart (closure half) (closure half) := fun z hz => by
      have hsub : onSphere q₂.dom ⊆ half :=
        fun _ ⟨x, hx, hxe⟩ => hxe ▸ ⟨x, (N9_8.dom_subset hq₂_spec.1 hx).1, rfl⟩
      exact closure_mono hsub (ChartChoice.chart_mem_closure hq₂_spec.1.2.2.2.2.1 hz)
    have hcomp_sc : StripChart (q₁.chart ∘ q₂.chart) (q₁.chart '' onSphere q₂.dom) (pt 0) pole := by
      have h := hBet_U.1
      rw [hULh.1, hULh.2.1, ← hread_UR] at h; exact h
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    -- Transfer `hinv_ae` properties of `vv` to `(K_up uu).map Prod.snd`
    have hm_vv : MeasurableSet {vv : Curve × Curve |
        (compositeTransport ((U_L, U_R), revEx (fV vv).1)).rev = vv.1 ∧
        (compositeTransport ((U_L, U_R), revEx (fV vv).2)).rev = vv.2 ∧
        vv.1.Simple ∧ halfChord vv.1.rev ∧ Disjoint vv.1.rev.realTrace Side.right.ray ∧
        vv.2.Simple ∧ halfChord vv.2.rev} := by
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_disjR : MeasurableSet {c : Curve | Disjoint c.realTrace Side.right.ray} := by
        have heq : {c : Curve | Disjoint c.realTrace Side.right.ray} =
            {c : Curve | Disjoint c.trace Side.right.physicalRay} := by
          ext c; simp only [mem_setOf_eq, Set.disjoint_left]
          constructor
          · rintro h _ hc ⟨x, hx, rfl⟩; exact h hc hx
          · intro h x hx hxr; exact h hx ⟨x, hxr, rfl⟩
        rw [heq]; exact measurableSet_disjoint_ray .right
      have hmv_eq : {vv : Curve × Curve |
          (compositeTransport ((U_L, U_R), revEx (fV vv).1)).rev = vv.1 ∧
          (compositeTransport ((U_L, U_R), revEx (fV vv).2)).rev = vv.2 ∧
          vv.1.Simple ∧ halfChord vv.1.rev ∧ Disjoint vv.1.rev.realTrace Side.right.ray ∧
          vv.2.Simple ∧ halfChord vv.2.rev} =
          {vv | (compositeTransport ((U_L, U_R), revEx (fV vv).1)).rev = vv.1} ∩
          ({vv | (compositeTransport ((U_L, U_R), revEx (fV vv).2)).rev = vv.2} ∩
          ((Prod.fst ⁻¹' ({c : Curve | c.Simple} ∩ (Curve.rev ⁻¹' ({c : Curve | halfChord c} ∩
            {c : Curve | Disjoint c.realTrace Side.right.ray})))) ∩
          (Prod.snd ⁻¹' ({c : Curve | c.Simple} ∩ (Curve.rev ⁻¹' {c : Curve | halfChord c}))))) := by
        ext vv; simp [and_assoc]
      rw [hmv_eq]
      exact (measurableSet_eq_fun (measurable_fst.comp (hginv_m.comp hfV_m)) measurable_fst).inter
        ((measurableSet_eq_fun (measurable_snd.comp (hginv_m.comp hfV_m)) measurable_snd).inter
          (((N4_5I.measurableSet_simple.inter
              ((hm_hc.inter hm_disjR).preimage N17_2Rev.continuous_rev.measurable)).preimage measurable_fst).inter
            ((N4_5I.measurableSet_simple.inter
              (hm_hc.preimage N17_2Rev.continuous_rev.measurable)).preimage measurable_snd)))
    have hvv_ae : ∀ᵐ vv ∂(K_up uu).map Prod.snd,
        (compositeTransport ((U_L, U_R), revEx (fV vv).1)).rev = vv.1 ∧
        (compositeTransport ((U_L, U_R), revEx (fV vv).2)).rev = vv.2 ∧
        vv.1.Simple ∧ halfChord vv.1.rev ∧ Disjoint vv.1.rev.realTrace Side.right.ray ∧
        vv.2.Simple ∧ halfChord vv.2.rev := by
      refine (ae_map_iff measurable_snd.aemeasurable hm_vv).2 ?_
      filter_upwards [hinv_ae] with mvv h
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    -- Also transfer `IsBetween` existence on `(fV vv).2, (fV vv).1` from `hG_K'.2.2.2.1` + `betweenChart`!
    -- Wait: by `hvv_ae` + `hBet_U`, `(fV vv).2` and `(fV vv).1` are simple halfChords in `closure half`
    -- (since `V_L.rev, V_R.rev` are disjoint simple halfChords inside `q₁.chart '' onSphere q₂.dom`,
    -- pulling back by `(q₁.chart ∘ q₂.chart)⁻¹` and applying `exchange` gives `IsBetween (fV vv).2 (fV vv).1`!).
    -- Even better: directly use `Classical.epsilon_spec` on `betweenChart (fV vv).2 (fV vv).1`!
    have hvv_all : ∀ᵐ vv ∂(K_up uu).map Prod.snd,
        (compositeTransport ((U_L, U_R), revEx (fV vv).1)).rev = vv.1 ∧
        (compositeTransport ((U_L, U_R), revEx (fV vv).2)).rev = vv.2 ∧
        vv.1.Simple ∧ halfChord vv.1.rev ∧ Disjoint vv.1.rev.realTrace Side.right.ray ∧
        vv.2.Simple ∧ halfChord vv.2.rev ∧
        (fV vv).2.Simple ∧ halfChord (fV vv).2 ∧ Disjoint (fV vv).2.realTrace Side.right.ray ∧
        (fV vv).1.Simple ∧ halfChord (fV vv).1 ∧
        (fV vv).1.trace ⊆ closure (onSphere (incident (fV vv).2 1).dom) ∧
        Disjoint (fV vv).2.openTrace (fV vv).1.openTrace := by
      have hm_hc : MeasurableSet {c : Curve | halfChord c} :=
        (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
          ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
      have hm_disj : ∀ s : Side, MeasurableSet {c : Curve | Disjoint c.realTrace s.ray} := fun s => by
        have heq : {c : Curve | Disjoint c.realTrace s.ray} =
            {c : Curve | Disjoint c.trace s.physicalRay} := by
          ext c; simp only [mem_setOf_eq, Set.disjoint_left]
          constructor
          · rintro h _ hc ⟨x, hx, rfl⟩; exact h hc hx
          · intro h x hx hxr; exact h hx ⟨x, hxr, rfl⟩
        rw [heq]; exact measurableSet_disjoint_ray s
      let M_safe : Set Shields :=
        {S : Shields | S.1.Simple ∧ halfChord S.1 ∧ Disjoint S.1.realTrace Side.right.ray ∧
          S.2.Simple ∧ halfChord S.2 ∧
          N3_2.joinRight (S.1, readRight S) = S.2 ∧
          (readRight S).Simple ∧ halfChord (readRight S) ∧
          Disjoint (readRight S).realTrace Side.left.ray}
      have hMsafe_m : MeasurableSet M_safe := by
        have hms_eq : M_safe =
            (Prod.fst ⁻¹' ({c : Curve | c.Simple} ∩ ({c : Curve | halfChord c} ∩
              {c : Curve | Disjoint c.realTrace Side.right.ray}))) ∩
            ((Prod.snd ⁻¹' ({c : Curve | c.Simple} ∩ {c : Curve | halfChord c})) ∩
              ({S : Shields | N3_2.joinRight (S.1, readRight S) = S.2} ∩
                (readRight ⁻¹' ({c : Curve | c.Simple} ∩ ({c : Curve | halfChord c} ∩
                  {c : Curve | Disjoint c.realTrace Side.left.ray}))))) := by
          ext S; simp [M_safe, and_assoc]
        rw [hms_eq]
        exact ((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj .right))).preimage measurable_fst).inter
          (((N4_5I.measurableSet_simple.inter hm_hc).preimage measurable_snd).inter
            ((measurableSet_eq_fun (N3_2.measurable_joinRight.comp (measurable_fst.prodMk measurable_readRight))
                measurable_snd).inter
              ((N4_5I.measurableSet_simple.inter (hm_hc.inter (hm_disj .left))).preimage measurable_readRight)))
      have hswap_m : Measurable (fun vv : Curve × Curve => ((fV vv).2, (fV vv).1)) :=
        (measurable_snd.comp hfV_m).prodMk (measurable_fst.comp hfV_m)
      have hms_ae : ∀ᵐ vv ∂(K_up uu).map Prod.snd, ((fV vv).2, (fV vv).1) ∈ M_safe := by
        refine (ae_map_iff measurable_snd.aemeasurable (hswap_m hMsafe_m)).2 ?_
        filter_upwards [hinv_ae] with mvv h
        obtain ⟨hVR's, hVR'h, hVR'f, hVL's, hVL'h, hVL'sub, hV'disj⟩ := h.2.2.2.2.2.2.2.2.2.2
        obtain ⟨hFL_S, hFR'_S, -⟩ := isBetween_composite hVR's hVR'h hVR'f hVL's hVL'h hVL'sub hV'disj
        have hq₁S := hFL_S.spec
        have hcl_S : closure (onSphere (incident (fV mvv.2).2 1).dom) =
            (incident (fV mvv.2).2 1).chart '' closure half := (N6_6Branch.closed_image hq₁S.1).symm
        have hRsubS' : (fV mvv.2).1.trace ⊆ (incident (fV mvv.2).2 1).chart '' closure half :=
          hcl_S ▸ hVL'sub
        set SR' := (fV mvv.2).1.map (InverseOn (incident (fV mvv.2).2 1).chart (closure half))
        have hreadS : readRight ((fV mvv.2).2, (fV mvv.2).1) = SR' := by
          refine readRight_eq hq₁S hVL's ⟨hFR'_S.1, hFR'_S.2.1, ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          have hK1 := isClosed_closure.isCompact.image_of_continuousOn hq₁S.1.2.2.2.2.1.1.1.2
          have hinv_c := N14_1.continuousOn_inverseOn isClosed_closure.isCompact
            hq₁S.1.2.2.2.2.1.1.1.2 hq₁S.1.2.2.2.2.1.2
          dsimp only [SR'] at hz
          rw [N17_2Chart.map_eq hK1 hRsubS' hinv_c, N19_2.trace_ofRaw] at hz
          obtain ⟨u, rfl⟩ := hz
          obtain ⟨y, hycl, hy⟩ := hRsubS' (N17_2Chart.rep_mem_trace _ u)
          change (incident (fV mvv.2).2 1).chart (InverseOn (incident (fV mvv.2).2 1).chart (closure half)
            ((fV mvv.2).1.rep u)) ∈ (fV mvv.2).1.trace
          rw [← hy, N6_6Branch.inverse_at hq₁S.1 hycl, hy]
          exact N17_2Chart.rep_mem_trace _ u
        have hjS : N3_2.joinRight ((fV mvv.2).2, SR') = (fV mvv.2).1 := by
          rw [N3_2.joinRight_eq hq₁S hFR'_S.2.1]
          have hK1 := isClosed_closure.isCompact.image_of_continuousOn hq₁S.1.2.2.2.2.1.1.1.2
          have hinv_c := N14_1.continuousOn_inverseOn isClosed_closure.isCompact
            hq₁S.1.2.2.2.2.1.1.1.2 hq₁S.1.2.2.2.2.1.2
          have hinv_m : MapsTo (InverseOn (incident (fV mvv.2).2 1).chart (closure half))
              ((incident (fV mvv.2).2 1).chart '' closure half) (closure half) := by
            rintro _ ⟨w, hw, rfl⟩; rw [N6_6Branch.inverse_at hq₁S.1 hw]; exact hw
          rw [N17_2Chart.map_map hK1 isClosed_closure.isCompact hRsubS' hinv_c hinv_m hq₁S.1.2.2.2.2.1.1.1.2]
          have hid : EqOn ((incident (fV mvv.2).2 1).chart ∘ InverseOn (incident (fV mvv.2).2 1).chart (closure half)) id
              ((incident (fV mvv.2).2 1).chart '' closure half) := by
            rintro _ ⟨w, hw, rfl⟩
            change (incident (fV mvv.2).2 1).chart (InverseOn (incident (fV mvv.2).2 1).chart (closure half)
              ((incident (fV mvv.2).2 1).chart w)) = (incident (fV mvv.2).2 1).chart w
            rw [N6_6Branch.inverse_at hq₁S.1 hw]
          rw [N17_2Chart.map_congr hRsubS' hid, N1_1.map_id]
        exact ⟨hVR's, hVR'h, hVR'f, hVL's, hVL'h, hreadS ▸ hjS,
          hreadS ▸ hFR'_S.1, hreadS ▸ hFR'_S.2.1, hreadS ▸ hFR'_S.2.2⟩
      filter_upwards [hvv_ae, hms_ae] with vv h1 hS
      have hFL_S : Free (fV vv).2 := ⟨hS.1, hS.2.1, hS.2.2.1⟩
      have hq₁S := hFL_S.spec
      have hq₁S_side : (incident (fV vv).2 1).side = .right :=
        N6_6.side_eq_of_sign (N6_6.ispec_sign hq₁S) (by norm_num [Side.sign])
      have hq₁S_fl := N14_1.first_last hS.1 hS.2.1.1 hS.2.1.2.1 hq₁S.1 (hq₁S_side ▸ hS.2.2.1)
      have hS2_eq : (fV vv).1 = (readRight ((fV vv).2, (fV vv).1)).map (incident (fV vv).2 1).chart :=
        hS.2.2.2.2.2.1.symm.trans (N3_2.joinRight_eq hq₁S hS.2.2.2.2.2.2.2.1)
      have hsub : (fV vv).1.trace ⊆ closure (onSphere (incident (fV vv).2 1).dom) := by
        rw [hS2_eq, N17_2Chart.map_eq hK hS.2.2.2.2.2.2.2.1.2.2 hq₁S.1.2.2.2.2.1.1.1.2, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩
        exact ChartChoice.chart_mem_closure hq₁S.1.2.2.2.2.1
          (hS.2.2.2.2.2.2.2.1.2.2 (N17_2Chart.rep_mem_trace _ u))
      have hdisj : Disjoint (fV vv).2.openTrace (fV vv).1.openTrace := by
        obtain ⟨-, -, -, hop⟩ := map_ends_and_openTrace hK hS.2.2.2.2.2.2.2.1.2.2
          hq₁S.1.2.2.2.2.1.1.1.2 hq₁S.1.2.2.2.2.1.2 hS.2.2.2.2.2.2.1
        rw [hS2_eq, hop]
        have hbankL : bank (incident (fV vv).2 1).chart .left = (fV vv).2.openTrace := by
          have hb := hq₁S.1.2.2.2.2.2.2.2.1; rw [hq₁S_side] at hb
          simpa [Side.opp, Pocket.arc, hq₁S_fl.1, hq₁S_fl.2, N1_1.part_zero_one] using hb
        rw [← hbankL]
        refine disjoint_left.2 ?_
        rintro _ ⟨_, ⟨x, hxL, rfl⟩, rfl⟩ ⟨w, hwR', hwe⟩
        have hwcl : w ∈ closure half := hS.2.2.2.2.2.2.2.1.2.2
          (by obtain ⟨t, ht, rfl⟩ := hwR'; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
        have hwx : w = realPt x :=
          hq₁S.1.2.2.2.2.1.2 hwcl (N9_8.realPt_mem_closure_half x) hwe
        rw [hwx] at hwR'
        have hxtr : x ∈ (readRight ((fV vv).2, (fV vv).1)).realTrace := by
          obtain ⟨t, ht, htr⟩ := hwR'; exact ⟨t, Ioo_subset_Icc_self ht, htr⟩
        exact disjoint_left.1 hS.2.2.2.2.2.2.2.2 hxtr hxL
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2,
        hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hsub, hdisj⟩
    filter_upwards [hvv_all] with vv
      ⟨hV1_inv, hV2_inv, hV1s, hV1rh, hV1rf, hV2s, hV2rh, hVR's, hVR'h, hVR'f, hVL's, hVL'h, hVL'sub, hV'disj⟩
    -- Build explicit `IsBetween (fV vv).2 (fV vv).1 U' g'` via `isBetween_composite`!
    obtain ⟨hFL', hFR'', hBet'⟩ := isBetween_composite hVR's hVR'h hVR'f hVL's hVL'h hVL'sub hV'disj
    set qV1 := incident (fV vv).2 1
    set VL'' := (fV vv).1.map (InverseOn qV1.chart (closure half))
    set qV2 := incident VL'' (-1)
    set g' : SphereMap := qV1.chart ∘ qV2.chart
    set U' : Region := qV1.chart '' onSphere qV2.dom
    have htr_adj := N3_2.ae_trace hk.1 (N3_2.ordered_adj (avoid k) (avoid k))
    have hbet'_eq : betweenLaw (fV vv).2 (fV vv).1 (adjLaw k (avoid k) (avoid k)) =
        inChart g' (adjLaw k (avoid k) (avoid k)) :=
      betweenLaw_eq_inChart hVR'h.1 hVR'h.2.1 hBet' (ChartChoice.adjLaw_dil hk.1 (avoid k) (avoid k)) htr_adj
    rw [hbet'_eq]
    -- Push `inChart g' (adjLaw k (avoid k) (avoid k))` through `finv = fun M' => compositeTransport ((U_L, U_R), revEx M')`!
    set f_U : SphereMap := q₁.chart ∘ q₂.chart
    have hqV1_pc := hFL'.spec.1.2.2.2.2.1.1.1.2
    have hqV2_pc := hFR''.spec.1.2.2.2.2.1.1.1.2
    have hqV2_maps : MapsTo qV2.chart (closure half) (closure half) := fun z hz => by
      have hsub : onSphere qV2.dom ⊆ half :=
        fun _ ⟨x, hx, hxe⟩ => hxe ▸ ⟨x, (N9_8.dom_subset hFR''.spec.1 hx).1, rfl⟩
      exact closure_mono hsub (ChartChoice.chart_mem_closure hFR''.spec.1.2.2.2.2.1 hz)
    have hqV1_maps : MapsTo qV1.chart (closure half) (closure half) := fun z hz => by
      have hsub : onSphere qV1.dom ⊆ half :=
        fun _ ⟨x, hx, hxe⟩ => hxe ▸ ⟨x, (N9_8.dom_subset hFL'.spec.1 hx).1, rfl⟩
      exact closure_mono hsub (ChartChoice.chart_mem_closure hFL'.spec.1.2.2.2.2.1 hz)
    have hg'_pc : ContinuousOn g' (closure half) := hqV1_pc.comp hqV2_pc hqV2_maps
    have hg'_maps : MapsTo g' (closure half) (closure half) := fun z hz => hqV1_maps (hqV2_maps hz)
    have hf_U_pc : ContinuousOn f_U (closure half) := hq₁_pc.comp hq₂_pc hq₂_maps
    have hgood_adj := N3_2.good_adjacent hk hav_gt hav_gt
    have hmap_comp : (inChart g' (adjLaw k (avoid k) (avoid k))).map finv =
        inChart (f_U ∘ exchange ∘ g' ∘ exchange) (adjLaw k (avoid k) (avoid k)) := by
      have hrev_adj : adjLaw k (avoid k) (avoid k) = (adjLaw k (avoid k) (avoid k)).map revEx := by
        rw [map_revEx_eq_reverseLaw, reverseLaw_adjLaw_of_n3_2_n7_1 hk hav_gt hav_gt h32 h71]
      rw [inChart, inChart]
      conv_rhs => rw [hrev_adj]
      have hae1 : AEMeasurable (fun c : Curve => c.map g') (adjLaw k (avoid k) (avoid k)) :=
        N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj (avoid k) (avoid k)) hg'_pc
      have hcomp_c : ContinuousOn (f_U ∘ exchange ∘ g' ∘ exchange) (closure half) :=
        hf_U_pc.comp (N17_2Rev.continuous_exchange.continuousOn.comp
          (hg'_pc.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
          (fun z hz => hg'_maps (N3_2.mapsTo_exchange hz)))
          (fun z hz => N3_2.mapsTo_exchange (hg'_maps (N3_2.mapsTo_exchange hz)))
      have hae2 : AEMeasurable (fun c : Curve => c.map (f_U ∘ exchange ∘ g' ∘ exchange))
          ((adjLaw k (avoid k) (avoid k)).map revEx) := by
        rw [← hrev_adj]; exact N14_1.aemeasurable_map_chordal hk.1 (N3_2.ordered_adj (avoid k) (avoid k)) hcomp_c
      have hm_lhs := AEMeasurable.map_map_of_aemeasurable hfinv_m.aemeasurable hae1
      have hm_rhs := AEMeasurable.map_map_of_aemeasurable hae2 measurable_revEx.aemeasurable
      rw [hm_lhs, hm_rhs]
      refine Measure.map_congr ?_
      filter_upwards [hgood_adj] with c hc
      have htr_c : c.trace ⊆ closure half := hc.2.2.2
      have htr_m : (c.map g').trace ⊆ closure half := by
        rw [N17_2Chart.map_eq hK htr_c hg'_pc, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact hg'_maps (htr_c (N17_2Chart.rep_mem_trace c u))
      have htr_mr : (c.map g').rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure htr_m
      have htr_re : (revEx (c.map g')).trace ⊆ closure half := by
        rw [revEx, N17_2Chart.map_eq hK htr_mr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (htr_mr (N17_2Chart.rep_mem_trace _ u))
      have hfinv_eq : finv (c.map g') = (revEx (c.map g')).map f_U := by
        change compositeTransport ((U_L, U_R), revEx (c.map g')) = _
        unfold compositeTransport
        rw [show readRight (U_L, U_R) = U_R' from rfl, joinLeft_eq hq₂_spec htr_re]
        have htr_q2 : ((revEx (c.map g')).map q₂.chart).trace ⊆ closure half := by
          rw [N17_2Chart.map_eq hK htr_re hq₂_pc, N19_2.trace_ofRaw]
          rintro _ ⟨u, rfl⟩; exact hq₂_maps (htr_re (N17_2Chart.rep_mem_trace _ u))
        simp only [N3_2.joinRight, if_pos htr_q2, N3_2.wall_eq (s := .right) hq₁_spec]
        exact N17_2Chart.map_map hK hK htr_re hq₂_pc hq₂_maps hq₁_pc
      dsimp only [Function.comp_apply]
      rw [hfinv_eq]
      unfold revEx
      have htr_cr : c.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure htr_c
      rw [N3_2.rev_map hK htr_c hg'_pc,
        N17_2Chart.map_map hK hK htr_cr hg'_pc hg'_maps N17_2Rev.continuous_exchange.continuousOn,
        N17_2Chart.map_map hK hK htr_cr
          (N17_2Rev.continuous_exchange.continuousOn.comp hg'_pc hg'_maps)
          (fun z hz => N3_2.mapsTo_exchange (hg'_maps hz)) hf_U_pc,
        N17_2Chart.map_map hK hK htr_cr N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange hcomp_c]
      refine N17_2Chart.map_congr htr_cr fun z _ => ?_
      simp only [Function.comp_apply, N3_2.exchange_exchange]
    rw [hmap_comp]
    -- Show `f_U ∘ exchange ∘ g' ∘ exchange` is `IsBetween vv.1.rev vv.2.rev`!
    have hU'_sub : U' ⊆ half := by
      rintro _ ⟨p, ⟨w, hw, rfl⟩, rfl⟩
      have hwH : pt w ∈ half := N17_2Chart.mem_half.2 (N9_8.dom_subset hFR''.spec.1 hw).1
      have hq1_dom : qV1.chart (pt w) ∈ onSphere qV1.dom := hFL'.spec.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo hwH
      obtain ⟨z, hz, hze⟩ := hq1_dom
      exact hze ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hFL'.spec.1 hz).1
    have hBet_ex : IsBetween ((fV vv).1.rev.map exchange) ((fV vv).2.rev.map exchange)
        (exchange '' U') (exchange ∘ g' ∘ exchange) :=
      isBetween_of_exchange hVR's hVR'h hVL's hVL'h hU'_sub hBet'
    have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
      have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
    have hVL'r_tr := N3_2.trace_rev_subset isClosed_closure hVL'h.2.2
    obtain ⟨hs1, hst1, hfn1, -⟩ := map_ends_and_openTrace hK hVL'r_tr
      N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hVL's)
    have hh1 : halfChord ((fV vv).1.rev.map exchange) :=
      ⟨by rw [hst1, start_rev_curve, hVL'h.2.1, exchange_pole],
       by rw [hfn1, finish_rev_curve, hVL'h.1, exchange_pt_zero], by
        rw [N17_2Chart.map_eq hK hVL'r_tr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (hVL'r_tr (N17_2Chart.rep_mem_trace _ u))⟩
    have hVR'r_tr := N3_2.trace_rev_subset isClosed_closure hVR'h.2.2
    obtain ⟨hs2, hst2, hfn2, -⟩ := map_ends_and_openTrace hK hVR'r_tr
      N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hVR's)
    have hh2 : halfChord ((fV vv).2.rev.map exchange) :=
      ⟨by rw [hst2, start_rev_curve, hVR'h.2.1, exchange_pole],
       by rw [hfn2, finish_rev_curve, hVR'h.1, exchange_pt_zero], by
        rw [N17_2Chart.map_eq hK hVR'r_tr N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (hVR'r_tr (N17_2Chart.rep_mem_trace _ u))⟩
    -- Push `hBet_ex` through `q₂.chart`, then through `q₁.chart`!
    have hq₂_fl := hread_UR.symm ▸ hFR'_U.first_last
    have hq₂_sc : StripChart q₂.chart (onSphere q₂.dom) (pt 0) pole := by
      have h := hq₂_spec.1.2.2.2.2.1
      have hUR'h : halfChord U_R' := hread_UR.symm ▸ hFR'_U.2.1
      rwa [hq₂_fl.1, hq₂_fl.2, show U_R'.run 0 = pt 0 from hUR'h.1, show U_R'.run 1 = pole from hUR'h.2.1] at h
    have hq₁_side : q₁.side = .right :=
      N6_6.side_eq_of_sign (N6_6.ispec_sign hq₁_spec) (by norm_num [Side.sign])
    have hq₁_fl := N14_1.first_last hULs hULh.1 hULh.2.1 hq₁_spec.1 (hq₁_side ▸ hULfree)
    have hq₁_sc : StripChart q₁.chart (onSphere q₁.dom) (pt 0) pole := by
      have h := hq₁_spec.1.2.2.2.2.1
      rwa [hq₁_fl.1, hq₁_fl.2, show U_L.run 0 = pt 0 from hULh.1, show U_L.run 1 = pole from hULh.2.1] at h
    have hexU'_sub : exchange '' U' ⊆ half := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hU'_sub hp
      have hw0 : w ≠ 0 := N7_1F.ne_zero_of_mem hw
      have he : exchange (pt w) = pt (N7_1F.J w) := exchange_pt hw0
      rw [he]; exact N17_2Chart.mem_half.2 (N7_1F.J_mem hw)
    have hBet_q2 := isBetween_push_pocket hs1 hh1 hs2 hh2 hexU'_sub hBet_ex hq₂_sc
    obtain ⟨hs1', hst1', hfn1', -⟩ := map_ends_and_openTrace hK hh1.2.2 hq₂_pc hq₂_sc.2 hs1
    have hh1' : halfChord (((fV vv).1.rev.map exchange).map q₂.chart) :=
      ⟨by rw [hst1', hh1.1, hq₂_sc.1.2.1], by rw [hfn1', hh1.2.1, hq₂_sc.1.2.2], by
        rw [N17_2Chart.map_eq hK hh1.2.2 hq₂_pc, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact hq₂_maps (hh1.2.2 (N17_2Chart.rep_mem_trace _ u))⟩
    obtain ⟨hs2', hst2', hfn2', -⟩ := map_ends_and_openTrace hK hh2.2.2 hq₂_pc hq₂_sc.2 hs2
    have hh2' : halfChord (((fV vv).2.rev.map exchange).map q₂.chart) :=
      ⟨by rw [hst2', hh2.1, hq₂_sc.1.2.1], by rw [hfn2', hh2.2.1, hq₂_sc.1.2.2], by
        rw [N17_2Chart.map_eq hK hh2.2.2 hq₂_pc, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact hq₂_maps (hh2.2.2 (N17_2Chart.rep_mem_trace _ u))⟩
    have hq2U'_sub : q₂.chart '' (exchange '' U') ⊆ half := by
      rintro _ ⟨p, hp, rfl⟩
      have hdom := hq₂_sc.1.1.1.2.2.1.mapsTo (hexU'_sub hp)
      obtain ⟨w, hw, hwe⟩ := hdom
      exact hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq₂_spec.1 hw).1
    have hBet_q1 := isBetween_push_pocket hs1' hh1' hs2' hh2' hq2U'_sub hBet_q2 hq₁_sc
    -- Identify the left and right curves of `hBet_q1` with `vv.1.rev` and `vv.2.rev`!
    have hbank_eq : ∀ (c v : Curve), c.Simple → halfChord c →
        (compositeTransport ((U_L, U_R), revEx c)).rev = v →
        (((c.rev.map exchange).map q₂.chart).map q₁.chart) = v.rev := by
      intro c v hcs hch hinv
      have htr_r := N3_2.trace_rev_subset isClosed_closure hch.2.2
      have htr_re : (revEx c).trace ⊆ closure half := by
        rw [revEx, N17_2Chart.map_eq hK htr_r N17_2Rev.continuous_exchange.continuousOn, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact N3_2.mapsTo_exchange (htr_r (N17_2Chart.rep_mem_trace _ u))
      have hhc_re : halfChord (revEx c) := by
        have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
          have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
        obtain ⟨-, hst1, hfn1, -⟩ := map_ends_and_openTrace hK htr_r
          N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hcs)
        exact ⟨by rw [revEx, hst1, start_rev_curve, hch.2.1, exchange_pole],
          by rw [revEx, hfn1, finish_rev_curve, hch.1, exchange_pt_zero], htr_re⟩
      have hhc_q2 : halfChord ((revEx c).map q₂.chart) := by
        have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
          have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
        obtain ⟨hs_re, -, -, -⟩ := map_ends_and_openTrace hK htr_r
          N17_2Rev.continuous_exchange.continuousOn hex_inj (simple_rev_curve hcs)
        obtain ⟨-, hst2, hfn2, -⟩ := map_ends_and_openTrace hK htr_re hq₂_pc hq₂_sc.2 hs_re
        refine ⟨by rw [hst2, hhc_re.1, hq₂_sc.1.2.1], by rw [hfn2, hhc_re.2.1, hq₂_sc.1.2.2], ?_⟩
        rw [N17_2Chart.map_eq hK htr_re hq₂_pc, N19_2.trace_ofRaw]
        rintro _ ⟨u, rfl⟩; exact hq₂_maps (htr_re (N17_2Chart.rep_mem_trace _ u))
      have h1 : compositeTransport ((U_L, U_R), revEx c) = v.rev := by
        have := congrArg Curve.rev hinv; simpa [rev_rev_curve] using this
      have hj : compositeTransport ((U_L, U_R), revEx c) = (((revEx c).map q₂.chart).map q₁.chart) := by
        change N3_2.joinRight (U_L, joinLeft (U_R', revEx c)) = _
        rw [joinLeft_eq hq₂_spec htr_re, N3_2.joinRight_eq hq₁_spec hhc_q2]
      exact hj.symm.trans h1
    have hL_eq := hbank_eq (fV vv).1 vv.1 hVL's hVL'h hV1_inv
    have hR_eq := hbank_eq (fV vv).2 vv.2 hVR's hVR'h hV2_inv
    have hBet_fin : IsBetween vv.1.rev vv.2.rev
        (q₁.chart '' (q₂.chart '' (exchange '' U'))) (f_U ∘ exchange ∘ g' ∘ exchange) := by
      have h := hBet_q1; rw [hL_eq, hR_eq] at h; exact h
    have hrwL : p.redrawWeight k .left = avoid k := by simp [Profile.redrawWeight, hreqL]
    have hrwR : p.redrawWeight k .right = avoid k := by simp [Profile.redrawWeight, hreqR]
    have hbet := betweenLaw_eq_inChart hV1rh.1 hV1rh.2.1 hBet_fin
      (ChartChoice.adjLaw_dil hk.1 (avoid k) (avoid k)) htr_adj
    change inChart (f_U ∘ exchange ∘ g' ∘ exchange) (adjLaw k (avoid k) (avoid k)) =
      betweenLaw vv.1.rev vv.2.rev (adjLaw k (p.redrawWeight k .left) (p.redrawWeight k .right))
    rw [hrwL, hrwR, hbet]
  have hGord_rev := given_of_disintegrate_snd hKup_ord hRord_m hRord_p hfib_ord
  have hG_rev : Given J Prod.snd Prod.fst (p.redraw k ∘ shields) :=
    given_of_equiv_snd splitE hGord_rev
  exact ⟨J, hJP, hJfst, hGK, hG_rev, given_shields_of_given_walks hG_rev hred_m⟩

/-- **Top-level assembly of `IGBlueprint.n7_4`** from exact `n7_2`, `n3_2`, `n7_1`, and `UpPassExchange`. -/
theorem n7_4_of_exchange {k : ℝ} {p : Profile} {remWall : Side → Wall → Curve → Wall}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK)
    (h72 : N7_2At k) (hEx : UpPassExchange k remWall)
    (h32 : ∀ (q l r : ℝ), flowing q → -2 < l → -2 < r → AdjacentReversal q l r)
    (h71 : ∀ l r : ℝ, -2 < l → -2 < r → AdjacentReversal 4 l r) :
    0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k) := by
  have hbal : p.balanced k (p.ordinaryLaw k) := by
    cases hone : p.one with
    | none => exact twoWalls_balanced_of_exchange hk hp he hone h72 hEx h32 h71
    | some s =>
      cases s with
      | left => exact oneWall_left_balanced_of_exchange hk hp he hone h72 hEx h32 h71
      | right => exact oneWall_right_balanced_of_exchange hk hp he hone h72 hEx h32 h71
  exact n7_4_of_balanced he (h72 p hp) hbal

end IGBlueprint.Lib.N7_4
